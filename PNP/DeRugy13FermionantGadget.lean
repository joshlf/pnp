/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Tactic.LinearCombination
import PNP.DeRugy13FermionantCore

/-!
# De Rugy-Altherre (2013) Repaired Iff-Gadget, Full 6-Case Routing Cancellation, and Lemma 1

This module formalizes the repaired 3-vertex fermionant iff-gadget from Appendix A and Lemma 1
(Lemma 5) of Nicolas de Rugy-Altherre (*CiE 2013*, `arXiv:1309.2156`,
`doi:10.1007/978-3-642-39053-1_10`), incorporating every audited repair:

1. **Repaired `3 × 3` Internal Gadget Matrix (`iffGadgetInnerMat`, Section 1):**
   - Fixes the printed matrix typo at entry `(p₃, p₂)` (`+1 → -1/k`) and the Figure 2 arrow
     ambiguity (`1/2, -1/2` belong on upward arcs `p₂ → p₁, p₃ → p₁`).
   - Proves `rawFermionant_iffGadgetInnerMat : rawFermionant k (iffGadgetInnerMat invK inv2) = inv2 * (1 - k)`
     over every commutative ring `R` where `k * invK = 1` and `2 * inv2 = 1`.
   - Includes explicit negative-control refutations of both the printed matrix typo and the
     reversed Figure 2 arrow weights.
2. **Master Proxy-Preserving Single-Gadget Collapse (`weightedRawFermionant_iffGadget_proxy`, Section 2):**
   - Defines `iffGadgetMatrix A u v u' v' invK inv2 : Matrix (α ⊕ Fin 3) (α ⊕ Fin 3) R` for
     arbitrary distinct directed edges `(u, v) ≠ (u', v')`.
   - Proves boundary flux conservation (`admissible_in_eq_out`) yielding the exact 6-case routing
     partition: matching (`Case11`), disjoint (`Case00`), single-edge (`Case10`, `Case01`), and
     both cross-over routings omitted in Appendix A (`CaseX1`, `CaseX2`).
   - Cancels all four non-matching cases uniformly via explicit right-transposition involutions
     on `{p₂, p₃, p₁}` that preserve both the old-edge indicators and the canonical exit proxy
     indicator `π' p₁ = v'`, tracking the exact `(-1)^{|α| + 3}` vertex-parity sign.
3. **All 7 Degenerate Self-Loop & Shared-Endpoint Edge Configurations (`Section 3`):**
   - Explicitly instantiates and verifies `fermionant_iffGadget` for all 7 degenerate pairs:
     two self-loops, self-loop + shared tail, self-loop + shared head, shared tail, shared head,
     antiparallel pair, and directed 2-path.
4. **Multi-Gadget Simultaneous Insertion (`Lemma 1` / `Lemma 5`, Section 4):**
   - Iterates `iffGadgetMatrix` over any list `L` of pairwise-distinct edge pairs and proves the
     exact weighted and signed fermionant formulas with global parity `(-1)^{|α| + 3 * L.length}`.
-/

set_option autoImplicit false

namespace PNP.DeRugy13FermionantGadget

open scoped BigOperators Matrix
open PNP.DeRugy13FermionantCore

/-! ## Section 1: Repaired `3 × 3` Internal Gadget Matrix and Refutations -/

/-- Repaired `3 × 3` internal adjacency matrix `M_k` on gadget vertices `(p₂, p₃, p₁) = (0, 1, 2)`:
`[[1/k, 1, 1/2], [-1/k, -1/k, -1/2], [1, 1, 1/(2k)]]`, parameterized by inverses `invK, inv2 : R`. -/
def iffGadgetInnerMat {R : Type*} [CommRing R] (invK inv2 : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => invK
    | 0, 1 => 1
    | 0, 2 => inv2
    | 1, 0 => -invK
    | 1, 1 => -invK
    | 1, 2 => -inv2
    | 2, 0 => 1
    | 2, 1 => 1
    | 2, 2 => inv2 * invK

private theorem numCycles_swap_fin3 (a b : Fin 3) (hne : a ≠ b) :
    numCycles (Equiv.swap a b) = 2 := by
  have hnot : ¬ (1 : Equiv.Perm (Fin 3)).SameCycle a b := by
    simpa [Equiv.Perm.sameCycle_one] using hne
  have hm := numCycles_mul_swap_of_not_sameCycle (1 : Equiv.Perm (Fin 3)) hnot
  simp only [one_mul, numCycles_one, Fintype.card_fin] at hm
  omega

private theorem numCycles_threeCycle_fin3_a :
    numCycles (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by
  have hnot : ¬ (Equiv.swap (0 : Fin 3) 1).SameCycle 1 2 := by
    intro hsc
    have hfix : Function.IsFixedPt (Equiv.swap (0 : Fin 3) 1) 2 := by
      change Equiv.swap (0 : Fin 3) 1 2 = 2
      decide
    have h12 : (1 : Fin 3) = 2 := hsc.eq_of_right hfix
    exact absurd h12 (by decide)
  have hm := numCycles_mul_swap_of_not_sameCycle (Equiv.swap (0 : Fin 3) 1) hnot
  rw [numCycles_swap_fin3 0 1 (by decide)] at hm
  omega

private theorem numCycles_threeCycle_fin3_b :
    numCycles (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = 1 := by
  have hnot : ¬ (Equiv.swap (1 : Fin 3) 2).SameCycle 0 1 := by
    intro hsc
    have hfix : Function.IsFixedPt (Equiv.swap (1 : Fin 3) 2) 0 := by
      change Equiv.swap (1 : Fin 3) 2 0 = 0
      decide
    have h01 : (0 : Fin 3) = 1 := hsc.eq_of_left hfix
    exact absurd h01 (by decide)
  have hm := numCycles_mul_swap_of_not_sameCycle (Equiv.swap (1 : Fin 3) 2) hnot
  rw [numCycles_swap_fin3 1 2 (by decide)] at hm
  omega

private theorem univ_perm_fin3 :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      { (1 : Equiv.Perm (Fin 3)),
        Equiv.swap 0 1,
        Equiv.swap 0 2,
        Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 1 } := by
  ext σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  generalize h0 : σ 0 = a
  generalize h1 : σ 1 = b
  generalize h2 : σ 2 = c
  rw [h0, h1] at h01
  rw [h0, h2] at h02
  rw [h1, h2] at h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all only [ne_eq, not_true_eq_false]
  · left; apply Equiv.ext; intro x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; left; apply Equiv.ext; intro x; fin_cases x <;> (simp [h0, h1, h2]; try decide)
  · right; left; apply Equiv.ext; intro x; fin_cases x <;> (simp [h0, h1, h2]; try decide)
  · right; right; right; right; left; apply Equiv.ext; intro x; fin_cases x <;> (simp [h0, h1, h2]; try decide)
  · right; right; right; right; right; apply Equiv.ext; intro x; fin_cases x <;> (simp [h0, h1, h2]; try decide)
  · right; right; left; apply Equiv.ext; intro x; fin_cases x <;> (simp [h0, h1, h2]; try decide)

/-- Exact raw fermionant of the repaired `3 × 3` internal gadget matrix `M_k`:
`rawFermionant k (iffGadgetInnerMat invK inv2) = inv2 * (1 - k)` over every commutative ring `R`
with `k * invK = 1` and `2 * inv2 = 1`. -/
theorem rawFermionant_iffGadgetInnerMat {R : Type*} [CommRing R]
    (k invK inv2 : R) (hk : k * invK = 1) :
    rawFermionant k (iffGadgetInnerMat invK inv2) = inv2 * (1 - k) := by
  unfold rawFermionant
  rw [univ_perm_fin3]
  have hne1 : (1 : Equiv.Perm (Fin 3)) ∉ ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} : Finset _) := by decide
  have hne2 : Equiv.swap (0 : Fin 3) 1 ∉ ({Equiv.swap 0 2, Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} : Finset _) := by decide
  have hne3 : Equiv.swap (0 : Fin 3) 2 ∉ ({Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} : Finset _) := by decide
  have hne4 : Equiv.swap (1 : Fin 3) 2 ∉ ({Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 1 2 * Equiv.swap 0 1} : Finset _) := by decide
  have hne5 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 := by decide
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
    Finset.sum_insert hne4, Finset.sum_pair hne5]
  rw [numCycles_one, Fintype.card_fin, numCycles_swap_fin3 0 1 (by decide),
    numCycles_swap_fin3 0 2 (by decide), numCycles_swap_fin3 1 2 (by decide),
    numCycles_threeCycle_fin3_a, numCycles_threeCycle_fin3_b]
  simp only [Fin.prod_univ_three, iffGadgetInnerMat, Matrix.of_apply, Equiv.Perm.one_apply,
    Equiv.Perm.mul_apply]
  have hs01_0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have hs01_1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have hs01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hs02_0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have hs02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hs02_2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have hs12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hs12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have hs12_2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  simp only [hs01_0, hs01_1, hs01_2, hs02_0, hs02_1, hs02_2, hs12_0, hs12_1, hs12_2]
  -- Each term simplifies via `k * invK = 1`:
  -- `id`: `(-k)^3 * (invK * (-invK) * (inv2 * invK)) = inv2`
  -- `(0 1)`: `(-k)^2 * (1 * (-invK) * (inv2 * invK)) = -inv2`
  -- `(0 2)`: `(-k)^2 * (inv2 * (-invK) * 1) = -k * inv2`
  -- `(1 2)`: `(-k)^2 * (invK * (-inv2) * 1) = -k * inv2`
  -- `(0 1)*(1 2)`: `(-k)^1 * (1 * (-inv2) * 1) = k * inv2`
  -- `(1 2)*(0 1)`: `(-k)^1 * (inv2 * 1 * (-invK)) = inv2`
  have hk2 : k ^ 2 * invK ^ 2 = 1 := by
    calc k ^ 2 * invK ^ 2 = (k * invK) ^ 2 := by ring
      _ = 1 := by rw [hk, one_pow]
  have hk3 : k ^ 3 * invK ^ 3 = 1 := by
    calc k ^ 3 * invK ^ 3 = (k * invK) ^ 3 := by ring
      _ = 1 := by rw [hk, one_pow]
  linear_combination inv2 * hk3 - inv2 * hk2 - k * inv2 * hk - k * inv2 * hk + inv2 * hk

/-- **Negative Control (Printed Matrix Typo at `(p₃, p₂)`):**
Replacing `-1/k` by `+1` at entry `(p₃, p₂)` breaks `e' ∈ π, e ∉ π` cancellation: the 2-term
internal sum evaluates to `-(k + 1)` (nonzero for every `k ≠ -1`, e.g. `-3 ≠ 0` at `k = 2 ∈ ℚ`). -/
theorem printedMatrix_typo_breaks_case01 :
    let k : ℚ := 2
    (-k) ^ 2 * ((1 / k) * (-1 / k)) + (-k) ^ 1 * (1 * 1) = -(k + 1) ∧ -(k + 1) ≠ 0 := by
  norm_num

/-- **Negative Control (Figure 2 Arrow-Direction Ambiguity):**
Placing `1/2` and `-1/2` on the downward arcs `p₁ → p₂, p₁ → p₃` (with `1` on upward arcs
`p₂ → p₁, p₃ → p₁`) breaks `e ∈ π, e' ∉ π` cancellation, evaluating to `-1 ≠ 0` at `k = 2 ∈ ℚ`. -/
theorem fig2_reversed_arrows_breaks_case10 :
    let k : ℚ := 2
    (-k) ^ 1 * (1 * (1 / (2 * k))) + (1 * (-1 / 2)) = -1 ∧ (-1 : ℚ) ≠ 0 := by
  norm_num

/-! ## Section 2: Single Iff-Gadget Insertion and Master Proxy-Preserving Lemma -/

/-- Insert the repaired 3-vertex fermionant iff-gadget between two distinct directed edges
`e = (u, v)` and `e' = (u', v')` of `A : Matrix α α R`, adding vertices
`Sum.inr 0 = p₂`, `Sum.inr 1 = p₃`, `Sum.inr 2 = p₁`. -/
def iffGadgetMatrix {α R : Type*} [DecidableEq α] [CommRing R]
    (A : Matrix α α R) (u v u' v' : α) (invK inv2 : R) :
    Matrix (α ⊕ Fin 3) (α ⊕ Fin 3) R :=
  Matrix.of fun x y =>
    match x, y with
    | .inl a, .inl b => if (a, b) = (u, v) ∨ (a, b) = (u', v') then 0 else A a b
    | .inl a, .inr q =>
        match q with
        | 0 => if a = u then A u v else 0
        | 1 => 0
        | 2 => if a = u' then A u' v' else 0
    | .inr q, .inl b =>
        match q with
        | 0 => 0
        | 1 => if b = v then 1 else 0
        | 2 => if b = v' then 1 else 0
    | .inr p, .inr q => iffGadgetInnerMat invK inv2 p q

/-- Admissibility predicate for a permutation `π' : Equiv.Perm (α ⊕ Fin 3)` to avoid all
structural zero entries of `iffGadgetMatrix A u v u' v' invK inv2`. -/
def GadgetAdmissible {α : Type*} (u v u' v' : α) (π' : Equiv.Perm (α ⊕ Fin 3)) : Prop :=
  π' (.inl u) ≠ .inl v ∧
  π' (.inl u') ≠ .inl v' ∧
  (∀ a : α, π' (.inl a) = .inr 0 → a = u) ∧
  (∀ a : α, π' (.inl a) ≠ .inr 1) ∧
  (∀ a : α, π' (.inl a) = .inr 2 → a = u') ∧
  (∀ b : α, π' (.inr 0) ≠ .inl b) ∧
  (∀ b : α, π' (.inr 1) = .inl b → b = v) ∧
  (∀ b : α, π' (.inr 2) = .inl b → b = v')

private theorem prod_iffGadgetMatrix_eq_zero_of_not_admissible {α R : Type*}
    [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) (u v u' v' : α) (invK inv2 : R)
    {π' : Equiv.Perm (α ⊕ Fin 3)} (hnot : ¬ GadgetAdmissible u v u' v' π') :
    ∏ x : α ⊕ Fin 3, iffGadgetMatrix A u v u' v' invK inv2 x (π' x) = 0 := by
  by_contra hnz
  have hne0 : ∀ x : α ⊕ Fin 3, iffGadgetMatrix A u v u' v' invK inv2 x (π' x) ≠ 0 :=
    fun x hx => hnz (Finset.prod_eq_zero (Finset.mem_univ x) hx)
  apply hnot
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hne0 (.inl u) (by simp [iffGadgetMatrix, h])
  · intro h; exact hne0 (.inl u') (by simp [iffGadgetMatrix, h])
  · intro a h; by_contra hne; exact hne0 (.inl a) (by simp [iffGadgetMatrix, h, hne])
  · intro a h; exact hne0 (.inl a) (by simp [iffGadgetMatrix, h])
  · intro a h; by_contra hne; exact hne0 (.inl a) (by simp [iffGadgetMatrix, h, hne])
  · intro b h; exact hne0 (.inr 0) (by simp [iffGadgetMatrix, h])
  · intro b h; by_contra hne; exact hne0 (.inr 1) (by simp [iffGadgetMatrix, h, hne])
  · intro b h; by_contra hne; exact hne0 (.inr 2) (by simp [iffGadgetMatrix, h, hne])

/-- Boundary flux conservation for every admissible permutation: the number of entering edges
from `α` into `{p₂, p₁}` equals the number of exiting edges from `{p₃, p₁}` into `α`. -/
private theorem admissible_in_eq_out {α : Type*} [DecidableEq α]
    {u v u' v' : α} {π' : Equiv.Perm (α ⊕ Fin 3)} (hadm : GadgetAdmissible u v u' v' π') :
    (if π' (.inl u) = .inr 0 then (1 : ℕ) else 0) +
      (if π' (.inl u') = .inr 2 then 1 else 0) =
    (if π' (.inr 1) = .inl v then 1 else 0) +
      (if π' (.inr 2) = .inl v' then 1 else 0) := by
  obtain ⟨_, _, hin0, hin1, hin2, hout0, hout1, hout2⟩ := hadm
  -- Count `q : Fin 3` whose image `π' (.inr q)` stays in `Sum.inr (Fin 3)` in two ways!
  let staysOut : Finset (Fin 3) := Finset.univ.filter fun q : Fin 3 => (π' (.inr q)).isRight
  let staysIn : Finset (Fin 3) := Finset.univ.filter fun q : Fin 3 => (π'.symm (.inr q)).isRight
  have hbij : staysOut.card = staysIn.card := by
    refine Finset.card_bij (fun q _ => match π' (.inr q) with | .inr r => r | .inl _ => 0) ?_ ?_ ?_
    · intro q hq
      have hr : (π' (.inr q)).isRight = true := (Finset.mem_filter.mp hq).2
      cases hEq : π' (.inr q) with
      | inl _ => simp [hEq] at hr
      | inr r =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, staysIn]
          have hsym : π'.symm (.inr r) = .inr q := (Equiv.symm_apply_eq π').mpr hEq.symm
          simp [hsym]
    · intro q₁ hq₁ q₂ hq₂ hEq
      have hr₁ : (π' (.inr q₁)).isRight = true := (Finset.mem_filter.mp hq₁).2
      have hr₂ : (π' (.inr q₂)).isRight = true := (Finset.mem_filter.mp hq₂).2
      cases h1 : π' (.inr q₁) with
      | inl _ => simp [h1] at hr₁
      | inr r₁ =>
          cases h2 : π' (.inr q₂) with
          | inl _ => simp [h2] at hr₂
          | inr r₂ =>
              simp only [h1, h2] at hEq
              subst hEq
              exact Sum.inr.inj (π'.injective (h1.trans h2.symm))
    · intro r hr
      have hsr : (π'.symm (.inr r)).isRight = true := (Finset.mem_filter.mp hr).2
      cases hEq : π'.symm (.inr r) with
      | inl _ => simp [hEq] at hsr
      | inr q =>
          have hfwd : π' (.inr q) = .inr r := by rw [← hEq, Equiv.apply_symm_apply]
          refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, by simp [hfwd]⟩, ?_⟩
          simp [hfwd]
  have hcard_out : staysOut.card +
      ((if π' (.inr 1) = .inl v then 1 else 0) + (if π' (.inr 2) = .inl v' then 1 else 0)) = 3 := by
    have hsum : staysOut.card = ∑ q : Fin 3, if (π' (.inr q)).isRight then 1 else 0 := by
      dsimp only [staysOut]
      rw [Finset.card_filter]
    rw [hsum, Fin.sum_univ_three]
    have h0 : (π' (.inr 0)).isRight = true := by
      cases h : π' (.inr 0) with
      | inl b => exact absurd h (hout0 b)
      | inr _ => rfl
    have h1 : (π' (.inr 1)).isRight = true ↔ π' (.inr 1) ≠ .inl v := by
      cases h : π' (.inr 1) with
      | inl b =>
          have hb : b = v := hout1 b h
          subst hb; simp
      | inr _ => simp
    have h2 : (π' (.inr 2)).isRight = true ↔ π' (.inr 2) ≠ .inl v' := by
      cases h : π' (.inr 2) with
      | inl b =>
          have hb : b = v' := hout2 b h
          subst hb; simp
      | inr _ => simp
    rw [h0]
    by_cases hv1 : π' (.inr 1) = .inl v <;> by_cases hv2 : π' (.inr 2) = .inl v'
    · simp only [hv1, hv2, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
    · have h2t : (π' (.inr 2)).isRight = true := h2.mpr hv2
      simp only [hv1, hv2, h2t, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
    · have h1t : (π' (.inr 1)).isRight = true := h1.mpr hv1
      simp only [hv1, hv2, h1t, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
    · have h1t : (π' (.inr 1)).isRight = true := h1.mpr hv1
      have h2t : (π' (.inr 2)).isRight = true := h2.mpr hv2
      simp only [h1t, h2t, hv1, hv2, ↓reduceIte]
  have hcard_in : staysIn.card +
      ((if π' (.inl u) = .inr 0 then 1 else 0) + (if π' (.inl u') = .inr 2 then 1 else 0)) = 3 := by
    have hsum : staysIn.card = ∑ q : Fin 3, if (π'.symm (.inr q)).isRight then 1 else 0 := by
      dsimp only [staysIn]
      rw [Finset.card_filter]
    rw [hsum, Fin.sum_univ_three]
    have h1 : (π'.symm (.inr 1)).isRight = true := by
      cases h : π'.symm (.inr 1) with
      | inl a =>
          have hf : π' (.inl a) = .inr 1 := by rw [← h, Equiv.apply_symm_apply]
          exact absurd hf (hin1 a)
      | inr _ => rfl
    have h0 : (π'.symm (.inr 0)).isRight = true ↔ π' (.inl u) ≠ .inr 0 := by
      cases h : π'.symm (.inr 0) with
      | inl a =>
          have hf : π' (.inl a) = .inr 0 := by rw [← h, Equiv.apply_symm_apply]
          have ha : a = u := hin0 a hf
          subst ha; simp [hf]
      | inr q =>
          simp only [Sum.isRight_inr, ne_eq, true_iff]
          intro hEq
          have hs : π'.symm (.inr 0) = .inl u := (Equiv.symm_apply_eq π').mpr hEq.symm
          rw [h] at hs
          exact Sum.inr_ne_inl hs
    have h2 : (π'.symm (.inr 2)).isRight = true ↔ π' (.inl u') ≠ .inr 2 := by
      cases h : π'.symm (.inr 2) with
      | inl a =>
          have hf : π' (.inl a) = .inr 2 := by rw [← h, Equiv.apply_symm_apply]
          have ha : a = u' := hin2 a hf
          subst ha; simp [hf]
      | inr q =>
          simp only [Sum.isRight_inr, ne_eq, true_iff]
          intro hEq
          have hs : π'.symm (.inr 2) = .inl u' := (Equiv.symm_apply_eq π').mpr hEq.symm
          rw [h] at hs
          exact Sum.inr_ne_inl hs
    rw [h1]
    by_cases hu0 : π' (.inl u) = .inr 0 <;> by_cases hu2 : π' (.inl u') = .inr 2
    · have h0f : (π'.symm (.inr 0)).isRight = false :=
        Bool.eq_false_iff.mpr (fun ht => (h0.mp ht) hu0)
      have h2f : (π'.symm (.inr 2)).isRight = false :=
        Bool.eq_false_iff.mpr (fun ht => (h2.mp ht) hu2)
      simp only [h0f, h2f, hu0, hu2, Bool.false_eq_true, ↓reduceIte]
    · have h0f : (π'.symm (.inr 0)).isRight = false :=
        Bool.eq_false_iff.mpr (fun ht => (h0.mp ht) hu0)
      have h2t : (π'.symm (.inr 2)).isRight = true := h2.mpr hu2
      simp only [h0f, h2t, hu0, hu2, Bool.false_eq_true, ↓reduceIte]
    · have h0t : (π'.symm (.inr 0)).isRight = true := h0.mpr hu0
      have h2f : (π'.symm (.inr 2)).isRight = false :=
        Bool.eq_false_iff.mpr (fun ht => (h2.mp ht) hu2)
      simp only [h0t, h2f, hu0, hu2, Bool.false_eq_true, ↓reduceIte]
    · have h0t : (π'.symm (.inr 0)).isRight = true := h0.mpr hu0
      have h2t : (π'.symm (.inr 2)).isRight = true := h2.mpr hu2
      simp only [h0t, h2t, hu0, hu2, ↓reduceIte]
  omega

/-- Generic fixed-point transposition involution cancellation lemma: cancels any subset `S`
partitioned by `isA` under the involution `σ ↦ σ * swap (.inr q₁) (.inr q₂)` whenever `q₂` is
fixed on `isA`, the external weight `f` is invariant, and the 2-term gadget factor vanishes. -/
private theorem cancel_gadget_pair_sum {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (k : R) (M : Matrix (α ⊕ Fin 3) (α ⊕ Fin 3) R) (f : Equiv.Perm (α ⊕ Fin 3) → R)
    (S : Finset (Equiv.Perm (α ⊕ Fin 3))) (q₁ q₂ : Fin 3) (hqne : q₁ ≠ q₂)
    (isA : Equiv.Perm (α ⊕ Fin 3) → Prop) [DecidablePred isA]
    (hmem : ∀ σ ∈ S, σ * Equiv.swap (.inr q₁) (.inr q₂) ∈ S)
    (hflip : ∀ σ ∈ S, isA (σ * Equiv.swap (.inr q₁) (.inr q₂)) ↔ ¬ isA σ)
    (hfix : ∀ σ ∈ S, isA σ → σ (.inr q₂) = .inr q₂)
    (hf_inv : ∀ σ ∈ S, isA σ → f (σ * Equiv.swap (.inr q₁) (.inr q₂)) = f σ)
    (hvanish : ∀ σ ∈ S, isA σ →
      (-k) * (M (.inr q₁) (σ (.inr q₁)) * M (.inr q₂) (σ (.inr q₂))) +
        M (.inr q₁) (σ (.inr q₂)) * M (.inr q₂) (σ (.inr q₁)) = 0) :
    ∑ σ ∈ S, f σ * (-k) ^ (numCycles σ) * ∏ x : α ⊕ Fin 3, M x (σ x) = 0 := by
  let sw : Equiv.Perm (α ⊕ Fin 3) := Equiv.swap (.inr q₁) (.inr q₂)
  have hsw_sq : sw * sw = 1 := Equiv.swap_mul_self _ _
  have hpart : S = S.filter isA ∪ S.filter (fun σ => ¬ isA σ) := by
    ext σ; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (S.filter isA) (S.filter (fun σ => ¬ isA σ)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  rw [hpart, Finset.sum_union hdisj]
  -- Reindex the `¬ isA` sum by `σ ↦ σ * sw` from `S.filter isA`.
  have hbij : ∑ σ ∈ S.filter (fun σ => ¬ isA σ), f σ * (-k) ^ (numCycles σ) * ∏ x, M x (σ x) =
      ∑ σ ∈ S.filter isA, f (σ * sw) * (-k) ^ (numCycles (σ * sw)) * ∏ x, M x ((σ * sw) x) := by
    symm
    refine Finset.sum_bij (fun σ _ => σ * sw) ?_ ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨hS, hA⟩ := Finset.mem_filter.mp hσ
      exact Finset.mem_filter.mpr ⟨hmem σ hS, fun h => ((hflip σ hS).mp h) hA⟩
    · intro σ₁ _ σ₂ _ hEq
      have := congrArg (· * sw) hEq
      simpa [mul_assoc, hsw_sq] using this
    · intro τ hτ
      obtain ⟨hS, hnA⟩ := Finset.mem_filter.mp hτ
      refine ⟨τ * sw, Finset.mem_filter.mpr ⟨hmem τ hS, ?_⟩, by simp [mul_assoc, hsw_sq]⟩
      by_contra hnot
      have h1 := (hflip (τ * sw) (hmem τ hS)).mpr hnot
      rw [mul_assoc, hsw_sq, mul_one] at h1
      exact hnA h1
    · intro _ _; rfl
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  obtain ⟨hS, hA⟩ := Finset.mem_filter.mp hσ
  have hfix2 : σ (.inr q₂) = .inr q₂ := hfix σ hS hA
  have hnot_sc : ¬ σ.SameCycle (.inr q₁) (.inr q₂) := by
    intro hsc
    have hEq := hsc.eq_of_right hfix2
    exact hqne (Sum.inr.inj hEq)
  have hcyc : numCycles (σ * sw) + 1 = numCycles σ :=
    numCycles_mul_swap_of_not_sameCycle σ hnot_sc
  have hne_inr : (Sum.inr q₁ : α ⊕ Fin 3) ≠ Sum.inr q₂ := fun h => hqne (Sum.inr.inj h)
  -- Split `∏ x, M x (σ x)` and `∏ x, M x ((σ * sw) x)` into `{inr q₁, inr q₂}` and complement.
  let pair : Finset (α ⊕ Fin 3) := {Sum.inr q₁, Sum.inr q₂}
  have hsplit : ∀ τ : Equiv.Perm (α ⊕ Fin 3),
      (∏ x : α ⊕ Fin 3, M x (τ x)) =
        (M (.inr q₁) (τ (.inr q₁)) * M (.inr q₂) (τ (.inr q₂))) *
          ∏ x ∈ pairᶜ, M x (τ x) := by
    intro τ
    rw [← Finset.prod_compl_mul_prod pair, mul_comm]
    congr 1
    rw [Finset.prod_pair hne_inr]
  have hrest : (∏ x ∈ pairᶜ, M x ((σ * sw) x)) = ∏ x ∈ pairᶜ, M x (σ x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have h1 : x ≠ .inr q₁ := fun h => by subst h; simp [pair] at hx
    have h2 : x ≠ .inr q₂ := fun h => by subst h; simp [pair] at hx
    simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hsw1 : (σ * sw) (.inr q₁) = σ (.inr q₂) := by simp [sw]
  have hsw2 : (σ * sw) (.inr q₂) = σ (.inr q₁) := by simp [sw]
  rw [hsplit σ, hsplit (σ * sw), hrest, hsw1, hsw2, hf_inv σ hS hA, ← hcyc, pow_succ]
  have hv := hvanish σ hS hA
  linear_combination (f σ * (-k) ^ (numCycles (σ * sw)) * ∏ x ∈ pairᶜ, M x (σ x)) * hv

/-- Canonical proxy-edge indicator map after inserting an iff-gadget on `(u, v)` and `(u', v')`:
tracks `(u', v')` on its canonical exit edge `(p₁, v') = (inr 2, inl v')` and all other edges on
their original `(inl e.1, inl e.2)` positions. -/
def gadgetProxyInd {α : Type*} [DecidableEq α] (u' v' : α)
    (π' : Equiv.Perm (α ⊕ Fin 3)) (e : α × α) : Bool :=
  if e = (u', v') then decide (π' (.inr 2) = .inl v')
  else decide (π' (.inl e.1) = .inl e.2)

/-- Matching factor of a single iff-gadget on edge pair `(e, e')`: `1` if both used,
`inv2 * (1 - k)` if neither used, and `0` if exactly one is used. -/
def iffMatchFactor {R : Type*} [CommRing R] (k inv2 : R) (b₁ b₂ : Bool) : R :=
  if b₁ = true ∧ b₂ = true then 1
  else if b₁ = false ∧ b₂ = false then inv2 * (1 - k)
  else 0

private theorem inr_ne_inr {α : Type*} {p q : Fin 3} (h : p ≠ q) :
    (Sum.inr p : α ⊕ Fin 3) ≠ Sum.inr q :=
  fun heq => h (Sum.inr.inj heq)

/-- **Master Proxy-Preserving Single-Gadget Collapse Theorem:**
For ANY matrix `A : Matrix α α R`, ANY two distinct directed edges `(u, v) ≠ (u', v')`
(including ALL self-loop and shared-endpoint configurations!), ANY `[CommRing R]` with
`k * invK = 1`, and ANY edge-indicator functional `Φ : (α × α → Bool) → R` that ignores `(u, v)`
(it MAY depend on `(u', v')` via its canonical exit proxy edge `(p₁, v')`!), inserting the
repaired iff-gadget collapses the weighted raw fermionant identically:
`weightedRawFermionant k (iffGadgetMatrix A u v u' v' invK inv2) (Φ ∘ gadgetProxyInd u' v')`
`= weightedRawFermionant k A (fun π => iffMatchFactor k inv2 (decide (π u = v)) (decide (π u' = v')) * Φ ...)`. -/
theorem weightedRawFermionant_iffGadget_proxy {α R : Type*}
    [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) (u v u' v' : α) (hne : (u, v) ≠ (u', v'))
    (k invK inv2 : R) (hk : k * invK = 1)
    (Φ : (α × α → Bool) → R)
    (hΦ : ∀ g₁ g₂ : α × α → Bool, (∀ e, e ≠ (u, v) → g₁ e = g₂ e) → Φ g₁ = Φ g₂) :
    weightedRawFermionant k (iffGadgetMatrix A u v u' v' invK inv2)
      (fun π' => Φ (gadgetProxyInd u' v' π')) =
    weightedRawFermionant k A
      (fun π => iffMatchFactor k inv2 (decide (π u = v)) (decide (π u' = v')) *
        Φ (fun e => decide (π e.1 = e.2))) := by
  classical
  have hne01 : (Sum.inr 0 : α ⊕ Fin 3) ≠ Sum.inr 1 := inr_ne_inr (by decide)
  have hne10 : (Sum.inr 1 : α ⊕ Fin 3) ≠ Sum.inr 0 := inr_ne_inr (by decide)
  have hne02 : (Sum.inr 0 : α ⊕ Fin 3) ≠ Sum.inr 2 := inr_ne_inr (by decide)
  have hne20 : (Sum.inr 2 : α ⊕ Fin 3) ≠ Sum.inr 0 := inr_ne_inr (by decide)
  have hne12 : (Sum.inr 1 : α ⊕ Fin 3) ≠ Sum.inr 2 := inr_ne_inr (by decide)
  have hne21 : (Sum.inr 2 : α ⊕ Fin 3) ≠ Sum.inr 1 := inr_ne_inr (by decide)
  let M := iffGadgetMatrix A u v u' v' invK inv2
  let f : Equiv.Perm (α ⊕ Fin 3) → R := fun π' => Φ (gadgetProxyInd u' v' π')
  let term : Equiv.Perm (α ⊕ Fin 3) → R :=
    fun π' => f π' * (-k) ^ (numCycles π') * ∏ x : α ⊕ Fin 3, M x (π' x)
  -- Restrict sum to `GadgetAdmissible` permutations.
  let Adm : Finset (Equiv.Perm (α ⊕ Fin 3)) := Finset.univ.filter (GadgetAdmissible u v u' v')
  have hrestrict : weightedRawFermionant k M f = ∑ π' ∈ Adm, term π' := by
    unfold weightedRawFermionant
    symm
    refine Finset.sum_subset (Finset.subset_univ Adm) fun π' _ hnot => ?_
    have hna : ¬ GadgetAdmissible u v u' v' π' := by simpa [Adm] using hnot
    dsimp only [term]
    rw [prod_iffGadgetMatrix_eq_zero_of_not_admissible A u v u' v' invK inv2 hna, mul_zero]
  rw [hrestrict]
  -- Partition `Adm` into the 6 boundary-flux classes using `admissible_in_eq_out`.
  let c11 := Adm.filter fun π' =>
    π' (.inl u) = .inr 0 ∧ π' (.inl u') = .inr 2 ∧ π' (.inr 1) = .inl v ∧ π' (.inr 2) = .inl v'
  let c00 := Adm.filter fun π' =>
    π' (.inl u) ≠ .inr 0 ∧ π' (.inl u') ≠ .inr 2 ∧ π' (.inr 1) ≠ .inl v ∧ π' (.inr 2) ≠ .inl v'
  let c10 := Adm.filter fun π' =>
    π' (.inl u) = .inr 0 ∧ π' (.inl u') ≠ .inr 2 ∧ π' (.inr 1) = .inl v ∧ π' (.inr 2) ≠ .inl v'
  let c01 := Adm.filter fun π' =>
    π' (.inl u) ≠ .inr 0 ∧ π' (.inl u') = .inr 2 ∧ π' (.inr 1) ≠ .inl v ∧ π' (.inr 2) = .inl v'
  let cX1 := Adm.filter fun π' =>
    π' (.inl u) = .inr 0 ∧ π' (.inl u') ≠ .inr 2 ∧ π' (.inr 1) ≠ .inl v ∧ π' (.inr 2) = .inl v'
  let cX2 := Adm.filter fun π' =>
    π' (.inl u) ≠ .inr 0 ∧ π' (.inl u') = .inr 2 ∧ π' (.inr 1) = .inl v ∧ π' (.inr 2) ≠ .inl v'
  have hpart : Adm = c11 ∪ (c00 ∪ (c10 ∪ (c01 ∪ (cX1 ∪ cX2)))) := by
    ext π'
    simp only [Finset.mem_union, Finset.mem_filter, c11, c00, c10, c01, cX1, cX2]
    constructor
    · intro hA
      have hadm : GadgetAdmissible u v u' v' π' := (Finset.mem_filter.mp hA).2
      have hbal := admissible_in_eq_out hadm
      by_cases b1 : π' (.inl u) = .inr 0 <;> by_cases b2 : π' (.inl u') = .inr 2 <;>
        by_cases b3 : π' (.inr 1) = .inl v <;> by_cases b4 : π' (.inr 2) = .inl v'
      · exact Or.inl ⟨hA, b1, b2, b3, b4⟩
      · simp only [b1, b2, b3, b4, ↓reduceIte] at hbal; omega
      · simp only [b1, b2, b3, b4, ↓reduceIte] at hbal; omega
      · simp only [b1, b2, b3, b4, ↓reduceIte] at hbal; omega
      · simp only [b1, b2, b3, b4, ↓reduceIte] at hbal; omega
      · exact Or.inr (Or.inr (Or.inl ⟨hA, b1, b2, b3, b4⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, b1, b2, b3, b4⟩))))
      · simp only [b1, b2, b3, b4, ↓reduceIte] at hbal; omega
      · simp only [b1, b2, b3, b4, ↓reduceIte] at hbal; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hA, b1, b2, b3, b4⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, b1, b2, b3, b4⟩)))
      · simp only [b1, b2, b3, b4, ↓reduceIte] at hbal; omega
      · simp only [b1, b2, b3, b4, ↓reduceIte] at hbal; omega
      · simp only [b1, b2, b3, b4, ↓reduceIte] at hbal; omega
      · simp only [b1, b2, b3, b4, ↓reduceIte] at hbal; omega
      · exact Or.inr (Or.inl ⟨hA, b1, b2, b3, b4⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd_helper : ∀ (P Q : Equiv.Perm (α ⊕ Fin 3) → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ π', P π' → ¬ Q π') → Disjoint (Adm.filter P) (Adm.filter Q) := by
    intro P Q _ _ hPQ
    exact Finset.disjoint_filter.mpr (fun π' _ hP hQ => hPQ π' hP hQ)
  have hsplit_sum : ∑ π' ∈ Adm, term π' =
      (∑ π' ∈ c11, term π') + (∑ π' ∈ c00, term π') + (∑ π' ∈ c10, term π') +
        (∑ π' ∈ c01, term π') + (∑ π' ∈ cX1, term π') + (∑ π' ∈ cX2, term π') := by
    rw [hpart]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_union_right, Finset.disjoint_union_right, Finset.disjoint_union_right,
        Finset.disjoint_union_right]
      refine ⟨hd_helper _ _ (fun _ h1 h2 => h2.1 h1.1),
        hd_helper _ _ (fun _ h1 h2 => h2.2.1 h1.2.1),
        hd_helper _ _ (fun _ h1 h2 => h2.1 h1.1),
        hd_helper _ _ (fun _ h1 h2 => h2.2.1 h1.2.1),
        hd_helper _ _ (fun _ h1 h2 => h2.1 h1.1)⟩)]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_union_right, Finset.disjoint_union_right, Finset.disjoint_union_right]
      refine ⟨hd_helper _ _ (fun _ h1 h2 => h1.1 h2.1),
        hd_helper _ _ (fun _ h1 h2 => h1.2.1 h2.2.1),
        hd_helper _ _ (fun _ h1 h2 => h1.1 h2.1),
        hd_helper _ _ (fun _ h1 h2 => h1.2.1 h2.2.1)⟩)]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
      refine ⟨hd_helper _ _ (fun _ h1 h2 => h2.1 h1.1),
        hd_helper _ _ (fun _ h1 h2 => h2.2.2.1 h1.2.2.1),
        hd_helper _ _ (fun _ h1 h2 => h2.1 h1.1)⟩)]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_union_right]
      refine ⟨hd_helper _ _ (fun _ h1 h2 => h1.1 h2.1),
        hd_helper _ _ (fun _ h1 h2 => h2.2.2.2 h1.2.2.2)⟩)]
    rw [Finset.sum_union (hd_helper _ _ (fun _ h1 h2 => h2.1 h1.1))]
    ring
  -- Helper: right-multiplying by `swap (.inr q₁) (.inr q₂)` preserves `GadgetAdmissible` when
  -- neither `q₁` nor `q₂` exits to `inl` (or wait: check admissibility directly per case!).
  have hadm_swap_internal : ∀ (π' : Equiv.Perm (α ⊕ Fin 3)) (q₁ q₂ : Fin 3),
      GadgetAdmissible u v u' v' π' →
      (∀ b : α, π' (.inr q₁) ≠ .inl b) → (∀ b : α, π' (.inr q₂) ≠ .inl b) →
      GadgetAdmissible u v u' v' (π' * Equiv.swap (.inr q₁) (.inr q₂)) := by
    intro π' q₁ q₂ hadm hno1 hno2
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hadm
    let sw : Equiv.Perm (α ⊕ Fin 3) := Equiv.swap (.inr q₁) (.inr q₂)
    change GadgetAdmissible u v u' v' (π' * sw)
    have hinl : ∀ a : α, (π' * sw) (.inl a) = π' (.inl a) := by
      intro a; simp [sw, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
    have hinr_no : ∀ q : Fin 3, (q = q₁ ∨ q = q₂) →
        ∀ b : α, (π' * sw) (.inr q) ≠ Sum.inl b := by
      intro q hq b
      rcases hq with rfl | rfl
      · simpa [sw] using hno2 b
      · simpa [sw] using hno1 b
    have hinr_other : ∀ q : Fin 3, q ≠ q₁ → q ≠ q₂ →
        (π' * sw) (.inr q) = π' (.inr q) := by
      intro q hne1 hne2
      simp [sw, Equiv.swap_apply_of_ne_of_ne (fun h => hne1 (Sum.inr.inj h))
        (fun h => hne2 (Sum.inr.inj h))]
    refine ⟨by simpa [hinl] using h1, by simpa [hinl] using h2,
      fun a => by simpa [hinl] using h3 a, fun a => by simpa [hinl] using h4 a,
      fun a => by simpa [hinl] using h5 a, ?_, ?_, ?_⟩
    · intro b
      by_cases h0 : (0 : Fin 3) = q₁ ∨ (0 : Fin 3) = q₂
      · exact hinr_no 0 h0 b
      · push Not at h0; rw [hinr_other 0 h0.1 h0.2]; exact h6 b
    · intro b
      by_cases h1' : (1 : Fin 3) = q₁ ∨ (1 : Fin 3) = q₂
      · intro hEq; exact absurd hEq (hinr_no 1 h1' b)
      · push Not at h1'; rw [hinr_other 1 h1'.1 h1'.2]; exact h7 b
    · intro b
      by_cases h2' : (2 : Fin 3) = q₁ ∨ (2 : Fin 3) = q₂
      · intro hEq; exact absurd hEq (hinr_no 2 h2' b)
      · push Not at h2'; rw [hinr_other 2 h2'.1 h2'.2]; exact h8 b
  -- Helper: `f (π' * swap (.inr q₁) (.inr q₂)) = f π'` whenever `2` stays internal or untouched!
  have hf_swap_internal : ∀ (π' : Equiv.Perm (α ⊕ Fin 3)) (q₁ q₂ : Fin 3),
      (∀ b : α, π' (.inr q₁) ≠ .inl b) → (∀ b : α, π' (.inr q₂) ≠ .inl b) →
      f (π' * Equiv.swap (.inr q₁) (.inr q₂)) = f π' := by
    intro π' q₁ q₂ hno1 hno2
    let sw : Equiv.Perm (α ⊕ Fin 3) := Equiv.swap (.inr q₁) (.inr q₂)
    change f (π' * sw) = f π'
    apply hΦ
    intro e _
    unfold gadgetProxyInd
    by_cases he : e = (u', v')
    · simp only [he, ↓reduceIte]
      by_cases h2 : (2 : Fin 3) = q₁ ∨ (2 : Fin 3) = q₂
      · have hL : (π' * sw) (.inr 2) ≠ Sum.inl v' := by
          rcases h2 with h21 | h22
          · rw [h21]; simpa [sw] using hno2 v'
          · rw [h22]; simpa [sw] using hno1 v'
        have hR : π' (.inr 2) ≠ .inl v' := by
          rcases h2 with h21 | h22
          · rw [h21]; exact hno1 v'
          · rw [h22]; exact hno2 v'
        simp only [Equiv.Perm.mul_apply] at hL
        simp [hL, hR]
      · push Not at h2
        have hEq : (π' * sw) (.inr 2) = π' (.inr 2) := by
          simp [sw, Equiv.swap_apply_of_ne_of_ne (fun h => h2.1 (Sum.inr.inj h))
            (fun h => h2.2 (Sum.inr.inj h))]
        rw [hEq]
    · simp only [he, ↓reduceIte]
      simp [sw, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
  -- Cancel all 4 non-matching cases (`c10`, `c01`, `cX1`, `cX2`) via `cancel_gadget_pair_sum`!
  -- 1. `c10`: `u -> 0`, `1 -> v`; `0, 2` map into `{1, 2}`; involution `swap (inr 0) (inr 2)`.
  have hsum_c10 : ∑ π' ∈ c10, term π' = 0 := by
    refine cancel_gadget_pair_sum k M f c10 0 2 (by decide) (fun σ => σ (.inr 2) = .inr 2)
      ?_ ?_ (fun _ _ h => h) ?_ ?_
    · intro σ hσ
      obtain ⟨hA, h10⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      have hno0 : ∀ b, σ (.inr 0) ≠ .inl b := hadm.2.2.2.2.2.1
      have hno2 : ∀ b, σ (.inr 2) ≠ .inl b := fun b hb => h10.2.2.2 (hadm.2.2.2.2.2.2.2 b hb ▸ hb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hadm_swap_internal σ 0 2 hadm hno0 hno2⟩, ?_⟩
      refine ⟨by simpa [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr] using h10.1,
        by simpa [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr] using h10.2.1,
        by simpa [Equiv.swap_apply_of_ne_of_ne hne10 hne12] using h10.2.2.1,
        by simpa using hno0 v'⟩
    · intro σ hσ
      obtain ⟨hA, h10⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      have hno0 : ∀ b, σ (.inr 0) ≠ .inl b := hadm.2.2.2.2.2.1
      have hno2 : ∀ b, σ (.inr 2) ≠ .inl b := fun b hb => h10.2.2.2 (hadm.2.2.2.2.2.2.2 b hb ▸ hb)
      have hne0_0 : σ (.inr 0) ≠ .inr 0 := fun h => Sum.inl_ne_inr (σ.injective (h10.1.trans h.symm))
      have hne2_0 : σ (.inr 2) ≠ .inr 0 := fun h => Sum.inl_ne_inr (σ.injective (h10.1.trans h.symm))
      have h0_cases : σ (.inr 0) = .inr 1 ∨ σ (.inr 0) = .inr 2 := by
        cases h0 : σ (.inr 0) with
        | inl b => exact absurd h0 (hno0 b)
        | inr q => fin_cases q; exact absurd h0 hne0_0; left; rfl; right; rfl
      have h2_cases : σ (.inr 2) = .inr 1 ∨ σ (.inr 2) = .inr 2 := by
        cases h2 : σ (.inr 2) with
        | inl b => exact absurd h2 (hno2 b)
        | inr q => fin_cases q; exact absurd h2 hne2_0; left; rfl; right; rfl
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      constructor
      · intro h02 h22
        exact absurd (Sum.inr.inj (σ.injective (h02.trans h22.symm))) (by decide)
      · intro h2ne
        have h21 : σ (.inr 2) = .inr 1 := h2_cases.resolve_right h2ne
        rcases h0_cases with h01 | h02
        · exact absurd (Sum.inr.inj (σ.injective (h01.trans h21.symm))) (by decide)
        · exact h02
    · intro σ hσ _
      obtain ⟨hA, h10⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      exact hf_swap_internal σ 0 2 hadm.2.2.2.2.2.1
        (fun b hb => h10.2.2.2 (hadm.2.2.2.2.2.2.2 b hb ▸ hb))
    · intro σ hσ h22
      obtain ⟨hA, h10⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      have h01 : σ (.inr 0) = .inr 1 := by
        cases h0 : σ (.inr 0) with
        | inl b => exact absurd h0 (hadm.2.2.2.2.2.1 b)
        | inr q =>
            fin_cases q
            · exact absurd (σ.injective (h10.1.trans h0.symm)) Sum.inl_ne_inr
            · rfl
            · exact absurd (Sum.inr.inj (σ.injective (h0.trans h22.symm))) (by decide)
      rw [h01, h22]
      simp only [M, iffGadgetMatrix, iffGadgetInnerMat, Matrix.of_apply]
      linear_combination -inv2 * hk
  -- 2. `c01`: `u' -> 2`, `2 -> v'`; `0, 1` map into `{0, 1}`; involution `swap (inr 0) (inr 1)`.
  have hsum_c01 : ∑ π' ∈ c01, term π' = 0 := by
    refine cancel_gadget_pair_sum k M f c01 0 1 (by decide) (fun σ => σ (.inr 1) = .inr 1)
      ?_ ?_ (fun _ _ h => h) ?_ ?_
    · intro σ hσ
      obtain ⟨hA, h01⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      have hno0 : ∀ b, σ (.inr 0) ≠ .inl b := hadm.2.2.2.2.2.1
      have hno1 : ∀ b, σ (.inr 1) ≠ .inl b := fun b hb => h01.2.2.1 (hadm.2.2.2.2.2.2.1 b hb ▸ hb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hadm_swap_internal σ 0 1 hadm hno0 hno1⟩, ?_⟩
      refine ⟨by simpa [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr] using h01.1,
        by simpa [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr] using h01.2.1,
        by simpa using hno0 v,
        by simpa [Equiv.swap_apply_of_ne_of_ne hne20 hne21] using h01.2.2.2⟩
    · intro σ hσ
      obtain ⟨hA, h01⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      have hno0 : ∀ b, σ (.inr 0) ≠ .inl b := hadm.2.2.2.2.2.1
      have hno1 : ∀ b, σ (.inr 1) ≠ .inl b := fun b hb => h01.2.2.1 (hadm.2.2.2.2.2.2.1 b hb ▸ hb)
      have h0_cases : σ (.inr 0) = .inr 0 ∨ σ (.inr 0) = .inr 1 := by
        cases h0 : σ (.inr 0) with
        | inl b => exact absurd h0 (hno0 b)
        | inr q =>
            fin_cases q
            · left; rfl
            · right; rfl
            · exact absurd (σ.injective (h01.2.1.trans h0.symm)) Sum.inl_ne_inr
      have h1_cases : σ (.inr 1) = .inr 0 ∨ σ (.inr 1) = .inr 1 := by
        cases h1 : σ (.inr 1) with
        | inl b => exact absurd h1 (hno1 b)
        | inr q =>
            fin_cases q
            · left; rfl
            · right; rfl
            · exact absurd (σ.injective (h01.2.1.trans h1.symm)) Sum.inl_ne_inr
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      constructor
      · intro h01' h11
        exact absurd (Sum.inr.inj (σ.injective (h01'.trans h11.symm))) (by decide)
      · intro h1ne
        have h10 : σ (.inr 1) = .inr 0 := h1_cases.resolve_right h1ne
        rcases h0_cases with h00 | h01'
        · exact absurd (Sum.inr.inj (σ.injective (h00.trans h10.symm))) (by decide)
        · exact h01'
    · intro σ hσ _
      obtain ⟨hA, h01⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      exact hf_swap_internal σ 0 1 hadm.2.2.2.2.2.1
        (fun b hb => h01.2.2.1 (hadm.2.2.2.2.2.2.1 b hb ▸ hb))
    · intro σ hσ h11
      obtain ⟨hA, h01⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      have h00 : σ (.inr 0) = .inr 0 := by
        cases h0 : σ (.inr 0) with
        | inl b => exact absurd h0 (hadm.2.2.2.2.2.1 b)
        | inr q =>
            fin_cases q
            · rfl
            · exact absurd (Sum.inr.inj (σ.injective (h0.trans h11.symm))) (by decide)
            · exact absurd (σ.injective (h01.2.1.trans h0.symm)) Sum.inl_ne_inr
      rw [h00, h11]
      simp only [M, iffGadgetMatrix, iffGadgetInnerMat, Matrix.of_apply]
      linear_combination invK * hk
  -- 3. `cX1` (cross-over #1): `u -> 0`, `2 -> v'`; `0, 1` map into `{1, 2}`; involution `swap (inr 0) (inr 1)`.
  have hsum_cX1 : ∑ π' ∈ cX1, term π' = 0 := by
    refine cancel_gadget_pair_sum k M f cX1 0 1 (by decide) (fun σ => σ (.inr 1) = .inr 1)
      ?_ ?_ (fun _ _ h => h) ?_ ?_
    · intro σ hσ
      obtain ⟨hA, hX1⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      have hno0 : ∀ b, σ (.inr 0) ≠ .inl b := hadm.2.2.2.2.2.1
      have hno1 : ∀ b, σ (.inr 1) ≠ .inl b := fun b hb => hX1.2.2.1 (hadm.2.2.2.2.2.2.1 b hb ▸ hb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hadm_swap_internal σ 0 1 hadm hno0 hno1⟩, ?_⟩
      refine ⟨by simpa [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr] using hX1.1,
        by simpa [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr] using hX1.2.1,
        by simpa using hno0 v,
        by simpa [Equiv.swap_apply_of_ne_of_ne hne20 hne21] using hX1.2.2.2⟩
    · intro σ hσ
      obtain ⟨hA, hX1⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      have hno0 : ∀ b, σ (.inr 0) ≠ .inl b := hadm.2.2.2.2.2.1
      have hno1 : ∀ b, σ (.inr 1) ≠ .inl b := fun b hb => hX1.2.2.1 (hadm.2.2.2.2.2.2.1 b hb ▸ hb)
      have h0_cases : σ (.inr 0) = .inr 1 ∨ σ (.inr 0) = .inr 2 := by
        cases h0 : σ (.inr 0) with
        | inl b => exact absurd h0 (hno0 b)
        | inr q =>
            fin_cases q
            · exact absurd (σ.injective (hX1.1.trans h0.symm)) Sum.inl_ne_inr
            · left; rfl
            · right; rfl
      have h1_cases : σ (.inr 1) = .inr 1 ∨ σ (.inr 1) = .inr 2 := by
        cases h1 : σ (.inr 1) with
        | inl b => exact absurd h1 (hno1 b)
        | inr q =>
            fin_cases q
            · exact absurd (σ.injective (hX1.1.trans h1.symm)) Sum.inl_ne_inr
            · left; rfl
            · right; rfl
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      constructor
      · intro h01 h11
        exact absurd (Sum.inr.inj (σ.injective (h01.trans h11.symm))) (by decide)
      · intro h1ne
        have h12 : σ (.inr 1) = .inr 2 := h1_cases.resolve_left h1ne
        rcases h0_cases with h01 | h02
        · exact h01
        · exact absurd (Sum.inr.inj (σ.injective (h02.trans h12.symm))) (by decide)
    · intro σ hσ _
      obtain ⟨hA, hX1⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      exact hf_swap_internal σ 0 1 hadm.2.2.2.2.2.1
        (fun b hb => hX1.2.2.1 (hadm.2.2.2.2.2.2.1 b hb ▸ hb))
    · intro σ hσ h11
      obtain ⟨hA, hX1⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      have h02 : σ (.inr 0) = .inr 2 := by
        cases h0 : σ (.inr 0) with
        | inl b => exact absurd h0 (hadm.2.2.2.2.2.1 b)
        | inr q =>
            fin_cases q
            · exact absurd (σ.injective (hX1.1.trans h0.symm)) Sum.inl_ne_inr
            · exact absurd (Sum.inr.inj (σ.injective (h0.trans h11.symm))) (by decide)
            · rfl
      rw [h02, h11]
      simp only [M, iffGadgetMatrix, iffGadgetInnerMat, Matrix.of_apply]
      linear_combination inv2 * hk
  -- 4. `cX2` (cross-over #2): `u' -> 2`, `1 -> v`; `2, 0` map into `{0, 1}`; involution `swap (inr 2) (inr 0)`.
  have hsum_cX2 : ∑ π' ∈ cX2, term π' = 0 := by
    refine cancel_gadget_pair_sum k M f cX2 2 0 (by decide) (fun σ => σ (.inr 0) = .inr 0)
      ?_ ?_ (fun _ _ h => h) ?_ ?_
    · intro σ hσ
      obtain ⟨hA, hX2⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      have hno0 : ∀ b, σ (.inr 0) ≠ .inl b := hadm.2.2.2.2.2.1
      have hno2 : ∀ b, σ (.inr 2) ≠ .inl b := fun b hb => hX2.2.2.2 (hadm.2.2.2.2.2.2.2 b hb ▸ hb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hadm_swap_internal σ 2 0 hadm hno2 hno0⟩, ?_⟩
      refine ⟨by simpa [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr] using hX2.1,
        by simpa [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr] using hX2.2.1,
        by simpa [Equiv.swap_apply_of_ne_of_ne hne12 hne10] using hX2.2.2.1,
        by simpa using hno0 v'⟩
    · intro σ hσ
      obtain ⟨hA, hX2⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      have hno0 : ∀ b, σ (.inr 0) ≠ .inl b := hadm.2.2.2.2.2.1
      have hno2 : ∀ b, σ (.inr 2) ≠ .inl b := fun b hb => hX2.2.2.2 (hadm.2.2.2.2.2.2.2 b hb ▸ hb)
      have h0_cases : σ (.inr 0) = .inr 0 ∨ σ (.inr 0) = .inr 1 := by
        cases h0 : σ (.inr 0) with
        | inl b => exact absurd h0 (hno0 b)
        | inr q =>
            fin_cases q
            · left; rfl
            · right; rfl
            · exact absurd (σ.injective (hX2.2.1.trans h0.symm)) Sum.inl_ne_inr
      have h2_cases : σ (.inr 2) = .inr 0 ∨ σ (.inr 2) = .inr 1 := by
        cases h2 : σ (.inr 2) with
        | inl b => exact absurd h2 (hno2 b)
        | inr q =>
            fin_cases q
            · left; rfl
            · right; rfl
            · exact absurd (σ.injective (hX2.2.1.trans h2.symm)) Sum.inl_ne_inr
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      constructor
      · intro h20 h00
        exact absurd (Sum.inr.inj (σ.injective (h20.trans h00.symm))) (by decide)
      · intro h0ne
        have h01 : σ (.inr 0) = .inr 1 := h0_cases.resolve_left h0ne
        rcases h2_cases with h20 | h21
        · exact h20
        · exact absurd (Sum.inr.inj (σ.injective (h21.trans h01.symm))) (by decide)
    · intro σ hσ _
      obtain ⟨hA, hX2⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      exact hf_swap_internal σ 2 0 (fun b hb => hX2.2.2.2 (hadm.2.2.2.2.2.2.2 b hb ▸ hb))
        hadm.2.2.2.2.2.1
    · intro σ hσ h00
      obtain ⟨hA, hX2⟩ := Finset.mem_filter.mp hσ
      have hadm := (Finset.mem_filter.mp hA).2
      have h21 : σ (.inr 2) = .inr 1 := by
        cases h2 : σ (.inr 2) with
        | inl b => exact absurd h2 (fun h => hX2.2.2.2 (hadm.2.2.2.2.2.2.2 b h ▸ h))
        | inr q =>
            fin_cases q
            · exact absurd (Sum.inr.inj (σ.injective (h2.trans h00.symm))) (by decide)
            · rfl
            · exact absurd (σ.injective (hX2.2.1.trans h2.symm)) Sum.inl_ne_inr
      rw [h21, h00]
      simp only [M, iffGadgetMatrix, iffGadgetInnerMat, Matrix.of_apply]
      linear_combination -hk
  -- 5. Evaluate `c11` (both `e` and `e'` used).
  let P11 : Finset (Equiv.Perm α) := Finset.univ.filter fun π => π u = v ∧ π u' = v'
  have hsum_c11 : ∑ π' ∈ c11, term π' =
      ∑ π ∈ P11, Φ (fun e => decide (π e.1 = e.2)) * (-k) ^ (numCycles π) * ∏ i : α, A i (π i) := by
    by_cases huv : u = u' ∨ v = v'
    · -- Both `c11` and `P11` are empty!
      have hc11_e : c11 = ∅ := by
        ext π'; simp only [Finset.notMem_empty, iff_false]
        intro hmem
        have h11 := (Finset.mem_filter.mp hmem).2
        rcases huv with rfl | rfl
        · exact absurd (Sum.inr.inj (h11.1.symm.trans h11.2.1)) (by decide)
        · exact absurd (Sum.inr.inj (π'.injective (h11.2.2.1.trans h11.2.2.2.symm))) (by decide)
      have hP11_e : P11 = ∅ := by
        ext π; simp only [Finset.notMem_empty, iff_false]
        intro hmem
        have h11 := (Finset.mem_filter.mp hmem).2
        rcases huv with rfl | rfl
        · exact hne (Prod.ext rfl (h11.1.symm.trans h11.2))
        · exact hne (Prod.ext (π.injective (h11.1.trans h11.2.symm)) rfl)
      simp [hc11_e, hP11_e]
    · push Not at huv
      obtain ⟨hu_ne, hv_ne⟩ := huv
      let lift11 : Equiv.Perm α → Equiv.Perm (α ⊕ Fin 3) := fun π =>
        Equiv.Perm.sumCongr π 1 * Equiv.swap (.inl u) (.inr 0) *
          Equiv.swap (.inr 0) (.inr 1) * Equiv.swap (.inl u') (.inr 2)
      have hlift_apply : ∀ (π : Equiv.Perm α),
          lift11 π (.inl u) = .inr 0 ∧
          lift11 π (.inl u') = .inr 2 ∧
          lift11 π (.inr 0) = .inr 1 ∧
          lift11 π (.inr 1) = .inl (π u) ∧
          lift11 π (.inr 2) = .inl (π u') ∧
          (∀ a : α, a ≠ u → a ≠ u' → lift11 π (.inl a) = .inl (π a)) := by
        intro π
        have hu' : (Sum.inl u' : α ⊕ Fin 3) ≠ .inl u := fun h => hu_ne (Sum.inl.inj h).symm
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [lift11, Equiv.swap_apply_of_ne_of_ne hu'.symm Sum.inl_ne_inr,
            Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
        · simp [lift11, Equiv.swap_apply_of_ne_of_ne hne20 hne21,
            Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne20]
        · simp [lift11, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne02,
            Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne10]
        · simp [lift11, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne12]
        · simp [lift11, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr,
            Equiv.swap_apply_of_ne_of_ne hu' Sum.inl_ne_inr]
        · intro a hau hau'
          have h1 : (Sum.inl a : α ⊕ Fin 3) ≠ .inl u' := fun h => hau' (Sum.inl.inj h)
          have h2 : (Sum.inl a : α ⊕ Fin 3) ≠ .inl u := fun h => hau (Sum.inl.inj h)
          simp [lift11, Equiv.swap_apply_of_ne_of_ne h1 Sum.inl_ne_inr,
            Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr,
            Equiv.swap_apply_of_ne_of_ne h2 Sum.inl_ne_inr]
      have hlift_cyc : ∀ π : Equiv.Perm α, numCycles (lift11 π) = numCycles π := by
        intro π
        let σ₀ : Equiv.Perm (α ⊕ Fin 3) := Equiv.Perm.sumCongr π 1
        let σ₁ : Equiv.Perm (α ⊕ Fin 3) := σ₀ * Equiv.swap (.inl u) (.inr 0)
        let σ₂ : Equiv.Perm (α ⊕ Fin 3) := σ₁ * Equiv.swap (.inr 0) (.inr 1)
        have h0 : numCycles σ₀ = numCycles π + 3 := by
          simp [σ₀, numCycles_sumCongr]
        have h1_not : ¬ σ₀.SameCycle (.inl u) (.inr 0) := by
          intro hsc
          exact Sum.inl_ne_inr (hsc.eq_of_right (show σ₀ (.inr 0) = .inr 0 from rfl))
        have h1 : numCycles σ₁ + 1 = numCycles σ₀ := numCycles_mul_swap_of_not_sameCycle σ₀ h1_not
        have h2_not : ¬ σ₁.SameCycle (.inr 0) (.inr 1) := by
          intro hsc
          have hfix1 : σ₁ (.inr 1) = .inr 1 := by
            simp [σ₁, σ₀, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne10]
          exact absurd (Sum.inr.inj (hsc.eq_of_right hfix1)) (by decide)
        have h2 : numCycles σ₂ + 1 = numCycles σ₁ := numCycles_mul_swap_of_not_sameCycle σ₁ h2_not
        have h3_not : ¬ σ₂.SameCycle (.inl u') (.inr 2) := by
          intro hsc
          have hfix2 : σ₂ (.inr 2) = .inr 2 := by
            simp [σ₂, σ₁, σ₀, Equiv.swap_apply_of_ne_of_ne hne20 hne21,
              Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne20]
          exact Sum.inl_ne_inr (hsc.eq_of_right hfix2)
        have h3 : numCycles (lift11 π) + 1 = numCycles σ₂ :=
          numCycles_mul_swap_of_not_sameCycle σ₂ h3_not
        omega
      symm
      refine Finset.sum_bij (fun π _ => lift11 π) ?_ ?_ ?_ ?_
      · intro π hπ
        obtain ⟨huv1, huv2⟩ := (Finset.mem_filter.mp hπ).2
        obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := hlift_apply π
        rw [huv1] at ha4; rw [huv2] at ha5
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          ha1, ha2, ha4, ha5⟩
        refine ⟨by rw [ha1]; exact Sum.inr_ne_inl, by rw [ha2]; exact Sum.inr_ne_inl,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro a ha
          by_contra hau
          by_cases hau' : a = u'
          · subst hau'; rw [ha2] at ha; exact absurd (Sum.inr.inj ha) (by decide)
          · rw [ha6 a hau hau'] at ha; exact Sum.inl_ne_inr ha
        · intro a ha
          by_cases hau : a = u
          · subst hau; rw [ha1] at ha; exact absurd (Sum.inr.inj ha) (by decide)
          · by_cases hau' : a = u'
            · subst hau'; rw [ha2] at ha; exact absurd (Sum.inr.inj ha) (by decide)
            · rw [ha6 a hau hau'] at ha; exact Sum.inl_ne_inr ha
        · intro a ha
          by_contra hau'
          by_cases hau : a = u
          · subst hau; rw [ha1] at ha; exact absurd (Sum.inr.inj ha) (by decide)
          · rw [ha6 a hau hau'] at ha; exact Sum.inl_ne_inr ha
        · intro b hb; rw [ha3] at hb; exact Sum.inr_ne_inl hb
        · intro b hb; rw [ha4] at hb; exact Sum.inl.inj hb.symm
        · intro b hb; rw [ha5] at hb; exact Sum.inl.inj hb.symm
      · intro π₁ _ π₂ _ hEq
        have h1 : Equiv.Perm.sumCongr π₁ (1 : Equiv.Perm (Fin 3)) =
            Equiv.Perm.sumCongr π₂ (1 : Equiv.Perm (Fin 3)) := by
          dsimp only [lift11] at hEq
          have h2 := mul_right_cancel hEq
          have h3 := mul_right_cancel h2
          exact mul_right_cancel h3
        apply Equiv.ext; intro a
        exact Sum.inl.inj (Equiv.Perm.congr_fun h1 (.inl a))
      · intro π' hπ'
        obtain ⟨hA, h11⟩ := Finset.mem_filter.mp hπ'
        have hadm := (Finset.mem_filter.mp hA).2
        have h01 : π' (.inr 0) = .inr 1 := by
          cases h0 : π' (.inr 0) with
          | inl b => exact absurd h0 (hadm.2.2.2.2.2.1 b)
          | inr q =>
              fin_cases q
              · exact absurd (π'.injective (h11.1.trans h0.symm)) Sum.inl_ne_inr
              · rfl
              · exact absurd (π'.injective (h11.2.1.trans h0.symm)) Sum.inl_ne_inr
        let σ : Equiv.Perm (α ⊕ Fin 3) :=
          π' * Equiv.swap (.inl u') (.inr 2) * Equiv.swap (.inr 0) (.inr 1) *
            Equiv.swap (.inl u) (.inr 0)
        have hσ_inr : ∀ q : Fin 3, σ (.inr q) = .inr q := by
          intro q
          fin_cases q
          · simp [σ, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr,
              Equiv.swap_apply_of_ne_of_ne (fun h => hu_ne (Sum.inl.inj h)) Sum.inl_ne_inr,
              h11.1]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne10,
              Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne02, h01]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne20,
              Equiv.swap_apply_of_ne_of_ne hne20 hne21, h11.2.1]
        have hσ_inl : ∀ a : α, ∃ b : α, σ (.inl a) = .inl b := by
          intro a
          cases ha : σ (.inl a) with
          | inl b => exact ⟨b, rfl⟩
          | inr q =>
              exact absurd (σ.injective (ha.trans (hσ_inr q).symm)) Sum.inl_ne_inr
        let g : α → α := fun a => Classical.choose (hσ_inl a)
        have hg : ∀ a, σ (.inl a) = .inl (g a) := fun a => Classical.choose_spec (hσ_inl a)
        have hg_inj : Function.Injective g := fun a₁ a₂ h =>
          Sum.inl.inj (σ.injective (by rw [hg a₁, hg a₂, h]))
        let π : Equiv.Perm α := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
        have hσ_eq : σ = Equiv.Perm.sumCongr π 1 := by
          apply Equiv.ext; intro x
          cases x with
          | inl a => exact hg a
          | inr q => exact hσ_inr q
        have hπ_u : π u = v := by
          have h1 : σ (.inl u) = .inl v := by
            simp [σ, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne12, h11.2.2.1]
          rw [hσ_eq] at h1
          exact Sum.inl.inj h1
        have hπ_u' : π u' = v' := by
          have h1 : σ (.inl u') = .inl v' := by
            have hu'u : (Sum.inl u' : α ⊕ Fin 3) ≠ .inl u := fun h => hu_ne (Sum.inl.inj h).symm
            simp [σ, Equiv.swap_apply_of_ne_of_ne hu'u Sum.inl_ne_inr,
              Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr, h11.2.2.2]
          rw [hσ_eq] at h1
          exact Sum.inl.inj h1
        refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ π, hπ_u, hπ_u'⟩, ?_⟩
        dsimp only [lift11]
        rw [← hσ_eq]
        simp [σ, mul_assoc]
      · intro π hπ
        obtain ⟨huv1, huv2⟩ := (Finset.mem_filter.mp hπ).2
        obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := hlift_apply π
        rw [huv1] at ha4; rw [huv2] at ha5
        dsimp only [term]
        rw [hlift_cyc π]
        have hf_eq : f (lift11 π) = Φ (fun e => decide (π e.1 = e.2)) := by
          apply hΦ
          intro e he_ne
          unfold gadgetProxyInd
          by_cases he' : e = (u', v')
          · subst he'; simp [ha5, huv2]
          · simp only [he', ↓reduceIte]
            by_cases ha_u : e.1 = u
            · have hb_ne : e.2 ≠ v := fun hb => he_ne (Prod.ext ha_u hb)
              rw [ha_u, ha1, huv1]; simp [hb_ne.symm]
            · by_cases ha_u' : e.1 = u'
              · have hb_ne : e.2 ≠ v' := fun hb => he' (Prod.ext ha_u' hb)
                rw [ha_u', ha2, huv2]; simp [hb_ne.symm]
              · rw [ha6 e.1 ha_u ha_u']; simp
        have hprod_eq : (∏ x : α ⊕ Fin 3, M x (lift11 π x)) = ∏ i : α, A i (π i) := by
          rw [Fintype.prod_sum_type, Fin.prod_univ_three]
          rw [ha3, ha4, ha5]
          have hfin3 : M (.inr 0) (.inr 1) * M (.inr 1) (.inl v) * M (.inr 2) (.inl v') = 1 := by
            simp [M, iffGadgetMatrix, iffGadgetInnerMat]
          rw [hfin3, mul_one]
          refine Finset.prod_congr rfl fun a _ => ?_
          by_cases hau : a = u
          · subst hau; rw [ha1, huv1]; simp [M, iffGadgetMatrix]
          · by_cases hau' : a = u'
            · subst hau'; rw [ha2, huv2]; simp [M, iffGadgetMatrix]
            · rw [ha6 a hau hau']
              have hne1 : (a, π a) ≠ (u, v) := fun h => hau (congrArg Prod.fst h)
              have hne2 : (a, π a) ≠ (u', v') := fun h => hau' (congrArg Prod.fst h)
              simp only [M, iffGadgetMatrix, Matrix.of_apply, hne1, hne2, or_self, ↓reduceIte]
        rw [hf_eq, hprod_eq]
  -- 6. Evaluate `c00` (neither `e` nor `e'` used).
  let P00 : Finset (Equiv.Perm α) := Finset.univ.filter fun π => π u ≠ v ∧ π u' ≠ v'
  have hsum_c00 : ∑ π' ∈ c00, term π' =
      ∑ π ∈ P00, (inv2 * (1 - k)) * Φ (fun e => decide (π e.1 = e.2)) *
        (-k) ^ (numCycles π) * ∏ i : α, A i (π i) := by
    let emb : Equiv.Perm α × Equiv.Perm (Fin 3) → Equiv.Perm (α ⊕ Fin 3) :=
      fun p => Equiv.Perm.sumCongr p.1 p.2
    have hbij : ∑ π' ∈ c00, term π' =
        ∑ p ∈ P00 ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 3))), term (emb p) := by
      symm
      refine Finset.sum_bij (fun p _ => emb p) ?_ ?_ ?_ ?_
      · rintro ⟨π, τ⟩ hp
        obtain ⟨hπ, _⟩ := Finset.mem_product.mp hp
        obtain ⟨huv1, huv2⟩ := (Finset.mem_filter.mp hπ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · refine ⟨fun h => huv1 (Sum.inl.inj h), fun h => huv2 (Sum.inl.inj h),
            fun a h => absurd h Sum.inl_ne_inr, fun a h => Sum.inl_ne_inr h,
            fun a h => absurd h Sum.inl_ne_inr, fun b h => Sum.inr_ne_inl h,
            fun b h => absurd h Sum.inr_ne_inl, fun b h => absurd h Sum.inr_ne_inl⟩
        · exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr, Sum.inr_ne_inl, Sum.inr_ne_inl⟩
      · rintro ⟨π₁, τ₁⟩ _ ⟨π₂, τ₂⟩ _ hEq
        refine Prod.ext (Equiv.ext fun a => Sum.inl.inj (Equiv.Perm.congr_fun hEq (.inl a)))
          (Equiv.ext fun q => Sum.inr.inj (Equiv.Perm.congr_fun hEq (.inr q)))
      · intro π' hπ'
        obtain ⟨hA, h00⟩ := Finset.mem_filter.mp hπ'
        have hadm := (Finset.mem_filter.mp hA).2
        have h_inl : ∀ a : α, ∃ b : α, π' (.inl a) = .inl b := by
          intro a
          cases ha : π' (.inl a) with
          | inl b => exact ⟨b, rfl⟩
          | inr q =>
              fin_cases q
              · have := hadm.2.2.1 a ha; subst this; exact absurd ha h00.1
              · exact absurd ha (hadm.2.2.2.1 a)
              · have := hadm.2.2.2.2.1 a ha; subst this; exact absurd ha h00.2.1
        have h_inr : ∀ q : Fin 3, ∃ r : Fin 3, π' (.inr q) = .inr r := by
          intro q
          cases hq : π' (.inr q) with
          | inr r => exact ⟨r, rfl⟩
          | inl b =>
              fin_cases q
              · exact absurd hq (hadm.2.2.2.2.2.1 b)
              · have := hadm.2.2.2.2.2.2.1 b hq; subst this; exact absurd hq h00.2.2.1
              · have := hadm.2.2.2.2.2.2.2 b hq; subst this; exact absurd hq h00.2.2.2
        let g₁ : α → α := fun a => Classical.choose (h_inl a)
        have hg₁ : ∀ a, π' (.inl a) = .inl (g₁ a) := fun a => Classical.choose_spec (h_inl a)
        let π : Equiv.Perm α := Equiv.ofBijective g₁ (Finite.injective_iff_bijective.mp
          (fun a₁ a₂ h => Sum.inl.inj (π'.injective (by rw [hg₁ a₁, hg₁ a₂, h]))))
        let g₂ : Fin 3 → Fin 3 := fun q => Classical.choose (h_inr q)
        have hg₂ : ∀ q, π' (.inr q) = .inr (g₂ q) := fun q => Classical.choose_spec (h_inr q)
        let τ : Equiv.Perm (Fin 3) := Equiv.ofBijective g₂ (Finite.injective_iff_bijective.mp
          (fun q₁ q₂ h => Sum.inr.inj (π'.injective (by rw [hg₂ q₁, hg₂ q₂, h]))))
        have heq : emb (π, τ) = π' := by
          apply Equiv.ext; intro x
          cases x with
          | inl a => exact (hg₁ a).symm
          | inr q => exact (hg₂ q).symm
        have hπu : π u ≠ v := fun h => hadm.1 (by rw [← heq]; exact congrArg Sum.inl h)
        have hπu' : π u' ≠ v' := fun h => hadm.2.1 (by rw [← heq]; exact congrArg Sum.inl h)
        exact ⟨(π, τ), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ π, hπu, hπu'⟩, Finset.mem_univ τ⟩, heq⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun π hπ => ?_
    obtain ⟨huv1, huv2⟩ := (Finset.mem_filter.mp hπ).2
    have hterm_eq : ∀ τ : Equiv.Perm (Fin 3),
        term (emb (π, τ)) =
          (Φ (fun e => decide (π e.1 = e.2)) * (-k) ^ (numCycles π) * ∏ i : α, A i (π i)) *
            ((-k) ^ (numCycles τ) * ∏ q : Fin 3, iffGadgetInnerMat invK inv2 q (τ q)) := by
      intro τ
      dsimp only [term, emb]
      have hf_eq : f (Equiv.Perm.sumCongr π τ) = Φ (fun e => decide (π e.1 = e.2)) := by
        apply hΦ
        intro e _
        unfold gadgetProxyInd
        by_cases he' : e = (u', v')
        · subst he'; simp [huv2]
        · simp [he']
      have hprod_eq : (∏ x : α ⊕ Fin 3, M x (Equiv.Perm.sumCongr π τ x)) =
          (∏ i : α, A i (π i)) * ∏ q : Fin 3, iffGadgetInnerMat invK inv2 q (τ q) := by
        rw [Fintype.prod_sum_type]
        congr 1
        refine Finset.prod_congr rfl fun a _ => ?_
        have hne1 : (a, π a) ≠ (u, v) := fun h => by
          have ha := congrArg Prod.fst h; have hb := congrArg Prod.snd h
          subst ha; exact huv1 hb
        have hne2 : (a, π a) ≠ (u', v') := fun h => by
          have ha := congrArg Prod.fst h; have hb := congrArg Prod.snd h
          subst ha; exact huv2 hb
        simp only [M, iffGadgetMatrix, Matrix.of_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl,
          hne1, hne2, or_self, ↓reduceIte]
      rw [hf_eq, numCycles_sumCongr, pow_add, hprod_eq]
      ring
    simp_rw [hterm_eq, ← Finset.mul_sum]
    have hinner : (∑ τ : Equiv.Perm (Fin 3),
        (-k) ^ (numCycles τ) * ∏ q : Fin 3, iffGadgetInnerMat invK inv2 q (τ q)) =
        inv2 * (1 - k) := rawFermionant_iffGadgetInnerMat k invK inv2 hk
    rw [hinner]
    ring
  -- Assemble all 6 cases and match `weightedRawFermionant k A ...`!
  rw [hsplit_sum, hsum_c11, hsum_c00, hsum_c10, hsum_c01, hsum_cX1, hsum_cX2]
  simp only [add_zero]
  unfold weightedRawFermionant
  -- Partition `Equiv.Perm α` into `P11`, `P00`, and mismatched permutations (where `iffMatchFactor = 0`).
  have hdisj_P : Disjoint P11 P00 :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.1 h1.1)
  have hsub_P : P11 ∪ P00 ⊆ Finset.univ := Finset.subset_univ _
  symm
  rw [← Finset.sum_subset hsub_P (fun π _ hnot => by
    have h1 : ¬ (π u = v ∧ π u' = v') := fun h =>
      hnot (Finset.mem_union_left P00 (Finset.mem_filter.mpr ⟨Finset.mem_univ π, h⟩))
    have h2 : ¬ (π u ≠ v ∧ π u' ≠ v') := fun h =>
      hnot (Finset.mem_union_right P11 (Finset.mem_filter.mpr ⟨Finset.mem_univ π, h⟩))
    have hf0 : iffMatchFactor k inv2 (decide (π u = v)) (decide (π u' = v')) = 0 := by
      unfold iffMatchFactor
      by_cases ha : π u = v <;> by_cases hb : π u' = v'
      · exact absurd ⟨ha, hb⟩ h1
      · simp only [ha, hb, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
          and_false, false_and, ↓reduceIte]
      · simp only [ha, hb, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
          and_false, false_and, ↓reduceIte]
      · exact absurd ⟨ha, hb⟩ h2
    simp [hf0])]
  rw [Finset.sum_union hdisj_P]
  congr 1
  · refine Finset.sum_congr rfl fun π hπ => ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hπ).2
    simp [iffMatchFactor, h1, h2]
  · refine Finset.sum_congr rfl fun π hπ => ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hπ).2
    simp only [iffMatchFactor, h1, h2, decide_false, Bool.false_eq_true, and_self, ↓reduceIte]

/-- Unweighted single-gadget collapse for `rawFermionant`. -/
theorem rawFermionant_iffGadget {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) (u v u' v' : α) (hne : (u, v) ≠ (u', v'))
    (k invK inv2 : R) (hk : k * invK = 1) :
    rawFermionant k (iffGadgetMatrix A u v u' v' invK inv2) =
      ∑ π : Equiv.Perm α,
        iffMatchFactor k inv2 (decide (π u = v)) (decide (π u' = v')) *
          (-k) ^ (numCycles π) * ∏ i : α, A i (π i) := by
  have h := weightedRawFermionant_iffGadget_proxy A u v u' v' hne k invK inv2 hk
    (fun _ => (1 : R)) (fun _ _ _ => rfl)
  simpa [weightedRawFermionant, rawFermionant] using h

/-- Signed single-gadget collapse for `fermionant`, explicitly tracking the `(-1)^3 = -1` global
vertex-parity flip (`|α ⊕ Fin 3| = |α| + 3`). -/
theorem fermionant_iffGadget {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) (u v u' v' : α) (hne : (u, v) ≠ (u', v'))
    (k invK inv2 : R) (hk : k * invK = 1) :
    fermionant k (iffGadgetMatrix A u v u' v' invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) *
        ∑ π : Equiv.Perm α,
          iffMatchFactor k inv2 (decide (π u = v)) (decide (π u' = v')) *
            (-k) ^ (numCycles π) * ∏ i : α, A i (π i) := by
  unfold fermionant
  rw [Fintype.card_sum, Fintype.card_fin, rawFermionant_iffGadget A u v u' v' hne k invK inv2 hk]

/-! ## Section 3: Explicit Verification of All 7 Degenerate Self-Loop & Shared-Endpoint Cases -/

/-- Degenerate Case 1: two distinct self-loops `(u, u)` and `(u', u')` (`u ≠ u'`). -/
theorem fermionant_iffGadget_two_selfLoops {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) {u u' : α} (hne : u ≠ u') (k invK inv2 : R) (hk : k * invK = 1) :
    fermionant k (iffGadgetMatrix A u u u' u' invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) *
        ∑ π : Equiv.Perm α,
          iffMatchFactor k inv2 (decide (π u = u)) (decide (π u' = u')) *
            (-k) ^ (numCycles π) * ∏ i : α, A i (π i) :=
  fermionant_iffGadget A u u u' u' (fun h => hne (congrArg Prod.fst h)) k invK inv2 hk

/-- Degenerate Case 2: self-loop + shared tail `(u, u)` and `(u, v')` (`u ≠ v'`). -/
theorem fermionant_iffGadget_selfLoop_sharedTail {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) {u v' : α} (hne : u ≠ v') (k invK inv2 : R) (hk : k * invK = 1) :
    fermionant k (iffGadgetMatrix A u u u v' invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) *
        ∑ π : Equiv.Perm α,
          iffMatchFactor k inv2 (decide (π u = u)) (decide (π u = v')) *
            (-k) ^ (numCycles π) * ∏ i : α, A i (π i) :=
  fermionant_iffGadget A u u u v' (fun h => hne (congrArg Prod.snd h)) k invK inv2 hk

/-- Degenerate Case 3: self-loop + shared head `(u, v)` and `(v, v)` (`u ≠ v`). -/
theorem fermionant_iffGadget_selfLoop_sharedHead {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) {u v : α} (hne : u ≠ v) (k invK inv2 : R) (hk : k * invK = 1) :
    fermionant k (iffGadgetMatrix A u v v v invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) *
        ∑ π : Equiv.Perm α,
          iffMatchFactor k inv2 (decide (π u = v)) (decide (π v = v)) *
            (-k) ^ (numCycles π) * ∏ i : α, A i (π i) :=
  fermionant_iffGadget A u v v v (fun h => hne (congrArg Prod.fst h)) k invK inv2 hk

/-- Degenerate Case 4: shared tail `(u, v)` and `(u, v')` (`v ≠ v'`). -/
theorem fermionant_iffGadget_sharedTail {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) (u : α) {v v' : α} (hne : v ≠ v') (k invK inv2 : R) (hk : k * invK = 1) :
    fermionant k (iffGadgetMatrix A u v u v' invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) *
        ∑ π : Equiv.Perm α,
          iffMatchFactor k inv2 (decide (π u = v)) (decide (π u = v')) *
            (-k) ^ (numCycles π) * ∏ i : α, A i (π i) :=
  fermionant_iffGadget A u v u v' (fun h => hne (congrArg Prod.snd h)) k invK inv2 hk

/-- Degenerate Case 5: shared head `(u, v)` and `(u', v)` (`u ≠ u'`). -/
theorem fermionant_iffGadget_sharedHead {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) {u u' : α} (v : α) (hne : u ≠ u') (k invK inv2 : R) (hk : k * invK = 1) :
    fermionant k (iffGadgetMatrix A u v u' v invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) *
        ∑ π : Equiv.Perm α,
          iffMatchFactor k inv2 (decide (π u = v)) (decide (π u' = v)) *
            (-k) ^ (numCycles π) * ∏ i : α, A i (π i) :=
  fermionant_iffGadget A u v u' v (fun h => hne (congrArg Prod.fst h)) k invK inv2 hk

/-- Degenerate Case 6: antiparallel directed pair `(u, v)` and `(v, u)` (`u ≠ v`). -/
theorem fermionant_iffGadget_antiparallel {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) {u v : α} (hne : u ≠ v) (k invK inv2 : R) (hk : k * invK = 1) :
    fermionant k (iffGadgetMatrix A u v v u invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) *
        ∑ π : Equiv.Perm α,
          iffMatchFactor k inv2 (decide (π u = v)) (decide (π v = u)) *
            (-k) ^ (numCycles π) * ∏ i : α, A i (π i) :=
  fermionant_iffGadget A u v v u (fun h => hne (congrArg Prod.fst h)) k invK inv2 hk

/-- Degenerate Case 7: directed 2-path / chain `(u, v)` and `(v, w)` (`u ≠ v`). -/
theorem fermionant_iffGadget_directedChain {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) {u v : α} (w : α) (hne : u ≠ v) (k invK inv2 : R) (hk : k * invK = 1) :
    fermionant k (iffGadgetMatrix A u v v w invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) *
        ∑ π : Equiv.Perm α,
          iffMatchFactor k inv2 (decide (π u = v)) (decide (π v = w)) *
            (-k) ^ (numCycles π) * ∏ i : α, A i (π i) :=
  fermionant_iffGadget A u v v w (fun h => hne (congrArg Prod.fst h)) k invK inv2 hk

/-! ## Section 4: Simultaneous Multi-Gadget Insertion (`Lemma 1` / `Lemma 5`) -/

/-- Vertex type after inserting `m` iff-gadgets sequentially onto base vertex type `α`. -/
abbrev MultiGadgetVert (α : Type*) : ℕ → Type _
  | 0 => α
  | m + 1 => MultiGadgetVert α m ⊕ Fin 3

/-- `Fintype` instance for `MultiGadgetVert α m`. -/
@[instance_reducible]
def fintypeMultiGadgetVert {α : Type*} [h : Fintype α] : (m : ℕ) → Fintype (MultiGadgetVert α m)
  | 0 => h
  | m + 1 => @instFintypeSum _ _ (fintypeMultiGadgetVert m) inferInstance

attribute [local instance] fintypeMultiGadgetVert

/-- `DecidableEq` instance for `MultiGadgetVert α m`. -/
@[instance_reducible]
def decidableEqMultiGadgetVert {α : Type*} [h : DecidableEq α] :
    (m : ℕ) → DecidableEq (MultiGadgetVert α m)
  | 0 => h
  | m + 1 => @instDecidableEqSum _ _ (decidableEqMultiGadgetVert m) inferInstance

attribute [local instance] decidableEqMultiGadgetVert

/-- Cardinality of `MultiGadgetVert α m` equals `Fintype.card α + 3 * m`. -/
theorem card_multiGadgetVert {α : Type*} [Fintype α] :
    ∀ m : ℕ, Fintype.card (MultiGadgetVert α m) = Fintype.card α + 3 * m
  | 0 => by simp
  | m + 1 => by
      change Fintype.card (MultiGadgetVert α m ⊕ Fin 3) = Fintype.card α + 3 * (m + 1)
      rw [Fintype.card_sum, Fintype.card_fin, card_multiGadgetVert m]
      omega

/-- Canonical injection of base vertices `α` into `MultiGadgetVert α m`. -/
def multiGadgetInl {α : Type*} : {m : ℕ} → α → MultiGadgetVert α m
  | 0, a => a
  | _ + 1, a => Sum.inl (multiGadgetInl a)

/-- `multiGadgetInl` is injective. -/
theorem multiGadgetInl_injective {α : Type*} :
    ∀ {m : ℕ}, Function.Injective (multiGadgetInl (α := α) (m := m))
  | 0, _, _, h => h
  | _ + 1, _, _, h => multiGadgetInl_injective (Sum.inl.inj h)

/-- Sequentially insert iff-gadgets on a list `L` of pairs of base edges `((u, v), (u', v'))`. -/
def applyIffGadgets {α R : Type*} [DecidableEq α] [CommRing R]
    (A : Matrix α α R) (invK inv2 : R) :
    (L : List ((α × α) × (α × α))) →
      Matrix (MultiGadgetVert α L.length) (MultiGadgetVert α L.length) R
  | [] => A
  | ((u, v), (u', v')) :: rest =>
      iffGadgetMatrix (applyIffGadgets A invK inv2 rest)
        (multiGadgetInl u) (multiGadgetInl v) (multiGadgetInl u') (multiGadgetInl v') invK inv2

/-- Edge-distinctness invariant for Lemma 1: all `2 * L.length` edges listed in `L` are pairwise
distinct. -/
def PairsEdgesNodup {α : Type*} (L : List ((α × α) × (α × α))) : Prop :=
  (L.flatMap fun p => [p.1, p.2]).Nodup

/-- Multi-gadget collapse for `weightedRawFermionant` (used to prove Lemma 1 by list induction). -/
theorem weightedRawFermionant_applyIffGadgets {α R : Type*}
    [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) (k invK inv2 : R) (hk : k * invK = 1) :
    ∀ (L : List ((α × α) × (α × α))), PairsEdgesNodup L →
      ∀ (Φ : (α × α → Bool) → R),
        (∀ g₁ g₂ : α × α → Bool,
          (∀ e, e ∉ L.flatMap (fun p => [p.1, p.2]) → g₁ e = g₂ e) → Φ g₁ = Φ g₂) →
        weightedRawFermionant k (applyIffGadgets A invK inv2 L)
          (fun π' => Φ (fun e => decide (π' (multiGadgetInl e.1) = multiGadgetInl e.2))) =
        weightedRawFermionant k A
          (fun π =>
            (L.map fun p =>
              iffMatchFactor k inv2 (decide (π p.1.1 = p.1.2)) (decide (π p.2.1 = p.2.2))).prod *
              Φ (fun e => decide (π e.1 = e.2)))
  | [], _, Φ, _ => by
      simp [applyIffGadgets, multiGadgetInl, weightedRawFermionant]
  | ((u, v), (u', v')) :: rest, hnodup, Φ, hΦ => by
      have hnd_cons : ((u, v) :: (u', v') :: rest.flatMap (fun p => [p.1, p.2])).Nodup := by
        simpa [PairsEdgesNodup] using hnodup
      rw [List.nodup_cons] at hnd_cons
      obtain ⟨hnot_u, hnd_tail⟩ := hnd_cons
      rw [List.nodup_cons] at hnd_tail
      obtain ⟨hnot_u', hnd_rest⟩ := hnd_tail
      have huv_ne : (u, v) ≠ (u', v') := fun h => hnot_u (h ▸ List.mem_cons_self)
      let inlR : α → MultiGadgetVert α rest.length := multiGadgetInl (m := rest.length)
      have hne_lifted : (inlR u, inlR v) ≠ (inlR u', inlR v') := fun h =>
        huv_ne (Prod.ext (multiGadgetInl_injective (congrArg Prod.fst h))
          (multiGadgetInl_injective (congrArg Prod.snd h)))
      -- Lift `Φ` to `MultiGadgetVert α rest.length` so `weightedRawFermionant_iffGadget_proxy` applies!
      let Ψ : (MultiGadgetVert α rest.length × MultiGadgetVert α rest.length → Bool) → R :=
        fun g => Φ (fun e => g (inlR e.1, inlR e.2))
      have hΨ_ind : ∀ (π' : Equiv.Perm (MultiGadgetVert α rest.length ⊕ Fin 3)),
          Φ (fun e => decide (π' (multiGadgetInl (m := rest.length + 1) e.1) =
            multiGadgetInl (m := rest.length + 1) e.2)) =
          Ψ (gadgetProxyInd (inlR u') (inlR v') π') := by
        intro π'
        apply hΦ
        intro e he_not
        have hne_e2 : e ≠ (u', v') := fun h => he_not (by simp [h])
        have hne_lift : (inlR e.1, inlR e.2) ≠ (inlR u', inlR v') := fun h =>
          hne_e2 (Prod.ext (multiGadgetInl_injective (congrArg Prod.fst h))
            (multiGadgetInl_injective (congrArg Prod.snd h)))
        simp only [gadgetProxyInd, hne_lift, ↓reduceIte, multiGadgetInl, inlR]
        exact decide_eq_decide.mpr Iff.rfl
      have hΨ_ign : ∀ g₁ g₂,
          (∀ e', e' ≠ (inlR u, inlR v) → g₁ e' = g₂ e') →
          Ψ g₁ = Ψ g₂ := by
        intro g₁ g₂ hg
        apply hΦ
        intro e he_not
        have hne_e1 : e ≠ (u, v) := fun h => he_not (by simp [h])
        apply hg
        intro hEq
        exact hne_e1 (Prod.ext (multiGadgetInl_injective (congrArg Prod.fst hEq))
          (multiGadgetInl_injective (congrArg Prod.snd hEq)))
      change weightedRawFermionant k
          (iffGadgetMatrix (applyIffGadgets A invK inv2 rest)
            (inlR u) (inlR v) (inlR u') (inlR v') invK inv2)
          (fun π' => Φ (fun e => decide (π' (multiGadgetInl (m := rest.length + 1) e.1) =
            multiGadgetInl (m := rest.length + 1) e.2))) = _
      have hrew1 : weightedRawFermionant k
          (iffGadgetMatrix (applyIffGadgets A invK inv2 rest)
            (inlR u) (inlR v) (inlR u') (inlR v') invK inv2)
          (fun π' => Φ (fun e => decide (π' (multiGadgetInl (m := rest.length + 1) e.1) =
            multiGadgetInl (m := rest.length + 1) e.2))) =
          weightedRawFermionant k
          (iffGadgetMatrix (applyIffGadgets A invK inv2 rest)
            (inlR u) (inlR v) (inlR u') (inlR v') invK inv2)
          (fun π' => Ψ (gadgetProxyInd (inlR u') (inlR v') π')) := by
        unfold weightedRawFermionant
        refine Finset.sum_congr rfl fun π' _ => ?_
        congr 2
        exact hΨ_ind π'
      rw [hrew1, weightedRawFermionant_iffGadget_proxy _ _ _ _ _ hne_lifted k invK inv2 hk Ψ hΨ_ign]
      -- Now apply IH on `rest` with `Φ'(g) := iffMatchFactor ... (g (u, v)) (g (u', v')) * Φ g`!
      let Φ' : (α × α → Bool) → R := fun g =>
        iffMatchFactor k inv2 (g (u, v)) (g (u', v')) * Φ g
      have hΦ'_ign : ∀ g₁ g₂ : α × α → Bool,
          (∀ e, e ∉ rest.flatMap (fun p => [p.1, p.2]) → g₁ e = g₂ e) → Φ' g₁ = Φ' g₂ := by
        intro g₁ g₂ hg
        have hu_notin : (u, v) ∉ rest.flatMap (fun p => [p.1, p.2]) :=
          fun h => hnot_u (List.mem_cons_of_mem _ h)
        have hu'_notin : (u', v') ∉ rest.flatMap (fun p => [p.1, p.2]) := hnot_u'
        dsimp only [Φ']
        rw [hg (u, v) hu_notin, hg (u', v') hu'_notin]
        congr 1
        exact hΦ g₁ g₂ (fun e he => hg e (fun hr => he (by simp [hr])))
      have hih := weightedRawFermionant_applyIffGadgets A k invK inv2 hk rest hnd_rest Φ' hΦ'_ign
      calc
        weightedRawFermionant k (applyIffGadgets A invK inv2 rest)
            (fun π => iffMatchFactor k inv2
              (decide (π (multiGadgetInl u) = multiGadgetInl v))
              (decide (π (multiGadgetInl u') = multiGadgetInl v')) *
              Ψ (fun e => decide (π e.1 = e.2)))
            = weightedRawFermionant k (applyIffGadgets A invK inv2 rest)
                (fun π => Φ' (fun e => decide (π (multiGadgetInl e.1) = multiGadgetInl e.2))) := rfl
        _ = weightedRawFermionant k A
              (fun π =>
                (rest.map fun p =>
                  iffMatchFactor k inv2 (decide (π p.1.1 = p.1.2)) (decide (π p.2.1 = p.2.2))).prod *
                  Φ' (fun e => decide (π e.1 = e.2))) := hih
        _ = weightedRawFermionant k A
              (fun π =>
                ((((u, v), (u', v')) :: rest).map fun p =>
                  iffMatchFactor k inv2 (decide (π p.1.1 = p.1.2)) (decide (π p.2.1 = p.2.2))).prod *
                  Φ (fun e => decide (π e.1 = e.2))) := by
            unfold weightedRawFermionant
            refine Finset.sum_congr rfl fun π _ => ?_
            simp only [Φ', List.map_cons, List.prod_cons]
            ring

/-- **Lemma 1 (Multi-Gadget Fermionant Identity):**
Inserting `L.length` iff-gadgets simultaneously on pairwise-distinct edge pairs `L` yields the
exact signed fermionant with global vertex-parity factor `(-1)^{|α| + 3 * L.length}`, where any
permutation splitting a pair contributes `0` and every consistent permutation contributes
`(inv2 * (1 - k))^{d(π)} * (-k)^{numCycles π} * ∏ i, A i (π i)` (`d(π)` = number of pairs
neither edge of which is used by `π`). -/
theorem fermionant_applyIffGadgets {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) (k invK inv2 : R) (hk : k * invK = 1)
    (L : List ((α × α) × (α × α))) (hnodup : PairsEdgesNodup L) :
    fermionant k (applyIffGadgets A invK inv2 L) =
      (-1 : R) ^ (Fintype.card α + 3 * L.length) *
        ∑ π : Equiv.Perm α,
          (L.map fun p =>
            iffMatchFactor k inv2 (decide (π p.1.1 = p.1.2)) (decide (π p.2.1 = p.2.2))).prod *
            (-k) ^ (numCycles π) * ∏ i : α, A i (π i) := by
  unfold fermionant
  rw [card_multiGadgetVert L.length]
  congr 1
  have h := weightedRawFermionant_applyIffGadgets A k invK inv2 hk L hnodup
    (fun _ => (1 : R)) (fun _ _ _ => rfl)
  simpa [weightedRawFermionant, rawFermionant] using h

end PNP.DeRugy13FermionantGadget

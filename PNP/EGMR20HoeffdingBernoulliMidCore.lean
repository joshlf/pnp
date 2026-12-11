/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KP17HypergeometricBoundsCore
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Hoeffding Central Bernoulli Minimization and Concentration Core (`EGMR20` §2 & §5)

This module proves `[Hoe56]` Theorem 3, `Proposition 2` (via `KP17HypergeometricBoundsCore`), and
`Theorem 4` for Christian Engels, Mohit Garg, Kazuhisa Makino, and Anup Rao, *On Expressing
Majority as a Majority of Majorities* (*ECCC TR17-174*,
`https://eccc.weizmann.ac.il/report/2017/174/`; *SIAM J. Discrete Math.* 34(2), 2020,
`https://doi.org/10.1137/18m1223599`), with zero external black boxes:

1. **Finite Bernoulli Product Laws & Bilinear Swap (`Section 1`):**
   - `bernoulliPMF p x`, `bernoulliEventProb p E`, and `bernoulliIntervalProb n a b p` over
     `Assign n := Fin n → Bool`.
   - Exact single-coordinate affine expansion and two-coordinate symmetric bilinear factorization
     `bernoulliIntervalProb_update_bilinear` for `i ≠ j`.
2. **Step A — Compact Extreme-Point Minimization (`Section 2`, `[TR17-174-E6]`):**
   - Minimizes `bernoulliIntervalProb n a b` over the compact simplex slice
     `{p ∈ [0, 1]^n | ∑ p_i = p * n}` while maximizing the boundary-coordinate count
     `|{i | p_i ∈ {0, 1}}|`.
   - Proves all interior coordinates `p_i ∈ (0, 1)` coincide (`reduced_minimizer_interior_eq`),
     yielding `n₁ + Bin(w, q)` (distinguishing this from naive pairwise averaging, which fails
     already at `n = 3`, `k = 2`).
3. **Step B — Single-Step `(1 + 1/u)^u` Monotonicity & `[Hoe56]` Theorem 3 (`Section 3`):**
   - Proves left-tail (`g ≤ 0` on `[0, c]`) and right-tail (`g ≥ 0` on `[c + 1, w]`) monotonicity
     under `w ↦ w + 1` at fixed mean `λ`, using elementary Mean Value Theorem bounds and
     monotone `(1 + 1/u)^u`.
   - Eliminates `0`-coordinates directly and `1`-coordinates by complementation (`Y_i ↦ 1 - Y_i`),
     yielding `hoeffding_theorem3_bernoulli_interval_min`.
4. **Proposition 2 (Stirling) & `[TR17-174-E1]` Repaired Theorem 4 (`Section 4`):**
   - Wraps `KP17HypergeometricBoundsCore.stirling_lower_bound` and `stirling_upper_bound`.
   - Proves `hoeffding_theorem4_central_interval_lb` (`Pr[|μ - ∑ X_i| ≤ 1] ≥ (1 / 5) / √n`),
     handling the `[TR17-174-E1]` `p ∈ {0, 1}` (`0!`) and `p' = 1` (`((2n - 1)/(2n))^n ≥ 1/2`)
     boundary regimes explicitly before invoking Stirling.

## References

- Christian Engels, Mohit Garg, Kazuhisa Makino, and Anup Rao (2017/2020), *On Expressing Majority
  as a Majority of Majorities*, *ECCC TR17-174* / *SIDMA* 34(2)
  (`https://doi.org/10.1137/18m1223599`).
- Wassily Hoeffding (1956), *On the distribution of the number of successes in independent trials*,
  *Annals of Mathematical Statistics* 27(3):713–721.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.EGMR20HoeffdingBernoulliMidCore

open scoped BigOperators
open Finset
open PNP.KP17MajorityFormulaPrelimsCore
open PNP.KP17HypergeometricBoundsCore

/-! ## Section 1: Finite Bernoulli Product Laws and Bilinear Pairwise Factorization -/

section BernoulliProduct

/-- Product probability mass `∏_i (x_i ? p_i : 1 - p_i)` of `x : Assign n` under marginals `p`. -/
def bernoulliPMF {n : Nat} (p : Fin n → ℝ) (x : Assign n) : ℝ :=
  ∏ i : Fin n, if x i then p i else 1 - p i

/-- Probability of an arbitrary decidable event `E : Assign n → Prop` under `bernoulliPMF p`. -/
def bernoulliEventProb {n : Nat} (p : Fin n → ℝ) (E : Assign n → Prop) [DecidablePred E] : ℝ :=
  ∑ x : Assign n, if E x then bernoulliPMF p x else 0

/-- Interval probability `Pr_{x ~ p}[a ≤ hammingWeight x ≤ b]` for integer bounds `a, b`. -/
def bernoulliIntervalProb (n : Nat) (a b : Int) (p : Fin n → ℝ) : ℝ :=
  bernoulliEventProb p fun x => a ≤ (hammingWeight x : Int) ∧ (hammingWeight x : Int) ≤ b

/-- `bernoulliPMF p x ≥ 0` whenever every marginal satisfies `p i ∈ [0, 1]`. -/
theorem bernoulliPMF_nonneg {n : Nat} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (x : Assign n) : 0 ≤ bernoulliPMF p x := by
  unfold bernoulliPMF
  refine Finset.prod_nonneg fun i _ => ?_
  cases x i
  · simp; linarith [(hp i).2]
  · simp; exact (hp i).1

/-- Total mass of `bernoulliPMF p` over all `x : Assign n` is `1`. -/
theorem sum_bernoulliPMF_eq_one {n : Nat} (p : Fin n → ℝ) :
    ∑ x : Assign n, bernoulliPMF p x = 1 := by
  unfold bernoulliPMF
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if b then p i else 1 - p i)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- Every event probability is nonnegative when `p i ∈ [0, 1]`. -/
theorem bernoulliEventProb_nonneg {n : Nat} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (E : Assign n → Prop) [DecidablePred E] : 0 ≤ bernoulliEventProb p E := by
  unfold bernoulliEventProb
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact bernoulliPMF_nonneg hp x
  · exact le_rfl

/-- Every event probability is at most `1` when `p i ∈ [0, 1]`. -/
theorem bernoulliEventProb_le_one {n : Nat} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (E : Assign n → Prop) [DecidablePred E] : bernoulliEventProb p E ≤ 1 := by
  unfold bernoulliEventProb
  calc ∑ x : Assign n, (if E x then bernoulliPMF p x else 0)
      ≤ ∑ x : Assign n, bernoulliPMF p x := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs
        · exact le_rfl
        · exact bernoulliPMF_nonneg hp x
    _ = 1 := sum_bernoulliPMF_eq_one p

/-- Monotonicity of `bernoulliEventProb` under event implication. -/
theorem bernoulliEventProb_mono {n : Nat} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {E₁ E₂ : Assign n → Prop} [DecidablePred E₁] [DecidablePred E₂]
    (h : ∀ x, E₁ x → E₂ x) :
    bernoulliEventProb p E₁ ≤ bernoulliEventProb p E₂ := by
  unfold bernoulliEventProb
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h1 : E₁ x
  · simp [h1, h x h1]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact bernoulliPMF_nonneg hp x
    · exact le_rfl

/-- Complement probability identity `Pr[¬E] = 1 - Pr[E]`. -/
theorem bernoulliEventProb_not {n : Nat} (p : Fin n → ℝ) (E : Assign n → Prop)
    [DecidablePred E] :
    bernoulliEventProb p (fun x => ¬E x) = 1 - bernoulliEventProb p E := by
  unfold bernoulliEventProb
  have hsum : (∑ x : Assign n, if ¬E x then bernoulliPMF p x else 0) +
      (∑ x : Assign n, if E x then bernoulliPMF p x else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ x : Assign n,
          ((if ¬E x then bernoulliPMF p x else 0) + (if E x then bernoulliPMF p x else 0))
        = ∑ x : Assign n, bernoulliPMF p x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : E x <;> simp [hx]
      _ = 1 := sum_bernoulliPMF_eq_one p
  linarith

/-- Finite union bound `Pr[E₁ ∨ E₂] ≤ Pr[E₁] + Pr[E₂]`. -/
theorem bernoulliEventProb_or_le {n : Nat} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (E₁ E₂ : Assign n → Prop) [DecidablePred E₁] [DecidablePred E₂] :
    bernoulliEventProb p (fun x => E₁ x ∨ E₂ x) ≤
      bernoulliEventProb p E₁ + bernoulliEventProb p E₂ := by
  unfold bernoulliEventProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h1 : E₁ x <;> by_cases h2 : E₂ x <;> simp [h1, h2]
  · exact bernoulliPMF_nonneg hp x

/-- `bernoulliIntervalProb n a b` is continuous on `Fin n → ℝ`. -/
theorem continuous_bernoulliIntervalProb (n : Nat) (a b : Int) :
    Continuous (bernoulliIntervalProb n a b) := by
  unfold bernoulliIntervalProb bernoulliEventProb bernoulliPMF
  refine continuous_finsetSum Finset.univ fun x _ => ?_
  by_cases hx : a ≤ (hammingWeight x : Int) ∧ (hammingWeight x : Int) ≤ b
  · simp only [hx, and_self, ↓reduceIte]
    refine continuous_finsetProd Finset.univ fun i _ => ?_
    cases x i
    · exact continuous_const.sub (continuous_apply i)
    · exact continuous_apply i
  · simp [hx, continuous_const]

/-- Updating one coordinate in `bernoulliPMF` expands affinely between `0` and `1`. -/
theorem bernoulliPMF_update_eq {n : Nat} (p : Fin n → ℝ) (i : Fin n) (u : ℝ) (x : Assign n) :
    bernoulliPMF (Function.update p i u) x =
      (1 - u) * bernoulliPMF (Function.update p i 0) x +
        u * bernoulliPMF (Function.update p i 1) x := by
  unfold bernoulliPMF
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∀ c : ℝ,
      (∏ j ∈ Finset.univ.erase i,
        if x j then Function.update p i c j else 1 - Function.update p i c j) =
      ∏ j ∈ Finset.univ.erase i, if x j then p j else 1 - p j := by
    intro c
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [Function.update_of_ne hne]
  rw [hrest u, hrest 0, hrest 1]
  simp only [Function.update_self]
  cases x i <;> simp

/-- Updating one coordinate in `bernoulliIntervalProb` expands affinely between `0` and `1`. -/
theorem bernoulliIntervalProb_update_eq {n : Nat} (a b : Int) (p : Fin n → ℝ) (i : Fin n)
    (u : ℝ) :
    bernoulliIntervalProb n a b (Function.update p i u) =
      (1 - u) * bernoulliIntervalProb n a b (Function.update p i 0) +
        u * bernoulliIntervalProb n a b (Function.update p i 1) := by
  unfold bernoulliIntervalProb bernoulliEventProb
  simp_rw [bernoulliPMF_update_eq p i u]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

/-- Swapping two coordinates `i, j` preserves `hammingWeight`. -/
private theorem hammingWeight_swap {n : Nat} (i j : Fin n) (x : Assign n) :
    hammingWeight (x ∘ Equiv.swap i j) = hammingWeight x := by
  unfold hammingWeight
  refine Finset.card_bij (fun r _ => Equiv.swap i j r)
    (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
    (fun r₁ _ r₂ _ h => (Equiv.swap i j).injective h)
    fun s hs => ⟨(Equiv.swap i j).symm s, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hs).2⟩, by simp⟩

/-- Swapping `0` and `1` at distinct coordinates `i ≠ j` leaves `bernoulliIntervalProb` equal. -/
theorem bernoulliIntervalProb_update_swap_eq {n : Nat} (a b : Int) (p : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    bernoulliIntervalProb n a b (Function.update (Function.update p i 0) j 1) =
      bernoulliIntervalProb n a b (Function.update (Function.update p i 1) j 0) := by
  unfold bernoulliIntervalProb bernoulliEventProb
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  let swapAssign : Assign n ≃ Assign n :=
    { toFun := fun x => x ∘ σ
      invFun := fun x => x ∘ σ
      left_inv := fun x => by funext r; simp [σ]
      right_inv := fun x => by funext r; simp [σ] }
  refine Fintype.sum_equiv swapAssign _ _ fun x => ?_
  have hw : hammingWeight (swapAssign x) = hammingWeight x := hammingWeight_swap i j x
  have hev : (a ≤ (hammingWeight (swapAssign x) : Int) ∧
      (hammingWeight (swapAssign x) : Int) ≤ b) ↔
      (a ≤ (hammingWeight x : Int) ∧ (hammingWeight x : Int) ≤ b) := by
    rw [hw]
  by_cases hx : a ≤ (hammingWeight x : Int) ∧ (hammingWeight x : Int) ≤ b
  · have hx' := hev.mpr hx
    simp only [hx, hx', and_self, ↓reduceIte]
    unfold bernoulliPMF
    refine Fintype.prod_equiv σ _ _ fun r => ?_
    have hpi : swapAssign x (σ r) = x r := by simp [swapAssign, σ]
    rw [hpi]
    by_cases hr_i : r = i
    · subst hr_i
      have hsi : σ r = j := Equiv.swap_apply_left r j
      rw [hsi]
      simp [Function.update, hij]
    · by_cases hr_j : r = j
      · subst hr_j
        have hsj : σ r = i := Equiv.swap_apply_right i r
        rw [hsj]
        simp [Function.update, hij]
      · have hsr : σ r = r := Equiv.swap_apply_of_ne_of_ne hr_i hr_j
        rw [hsr]
        simp [Function.update, hr_i, hr_j]
  · have hx' : ¬(a ≤ (hammingWeight (swapAssign x) : Int) ∧
        (hammingWeight (swapAssign x) : Int) ≤ b) :=
      fun h => hx (hev.mp h)
    simp [hx, hx']

/-- Two-coordinate symmetric bilinear factorization of `bernoulliIntervalProb` for `i ≠ j`. -/
theorem bernoulliIntervalProb_update_bilinear {n : Nat} (a b : Int) (p : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) (u v : ℝ) :
    let q0 := bernoulliIntervalProb n a b (Function.update (Function.update p i 0) j 0)
    let q1 := bernoulliIntervalProb n a b (Function.update (Function.update p i 0) j 1)
    let q2 := bernoulliIntervalProb n a b (Function.update (Function.update p i 1) j 1)
    bernoulliIntervalProb n a b (Function.update (Function.update p i u) j v) =
      q0 + (q1 - q0) * (u + v) + (q2 - 2 * q1 + q0) * (u * v) := by
  intro q0 q1 q2
  rw [bernoulliIntervalProb_update_eq a b (Function.update p i u) j v]
  have h0 : Function.update (Function.update p i u) j 0 =
      Function.update (Function.update p j 0) i u := Function.update_comm hij u 0 p
  have h1 : Function.update (Function.update p i u) j 1 =
      Function.update (Function.update p j 1) i u := Function.update_comm hij u 1 p
  rw [h0, h1, bernoulliIntervalProb_update_eq a b (Function.update p j 0) i u,
      bernoulliIntervalProb_update_eq a b (Function.update p j 1) i u]
  have hc00 : Function.update (Function.update p j 0) i 0 =
      Function.update (Function.update p i 0) j 0 := Function.update_comm hij.symm 0 0 p
  have hc01 : Function.update (Function.update p j 0) i 1 =
      Function.update (Function.update p i 1) j 0 := (Function.update_comm hij 1 0 p).symm
  have hc10 : Function.update (Function.update p j 1) i 0 =
      Function.update (Function.update p i 0) j 1 := (Function.update_comm hij 0 1 p).symm
  have hc11 : Function.update (Function.update p j 1) i 1 =
      Function.update (Function.update p i 1) j 1 := Function.update_comm hij.symm 1 1 p
  rw [hc00, hc01, hc10, hc11, ← bernoulliIntervalProb_update_swap_eq a b p hij]
  change (1 - v) * ((1 - u) * q0 + u * q1) + v * ((1 - u) * q1 + u * q2) =
    q0 + (q1 - q0) * (u + v) + (q2 - 2 * q1 + q0) * (u * v)
  ring

/-- Complementation identity `Pr_p[a ≤ S ≤ b] = Pr_{1-p}[n - b ≤ S ≤ n - a]`. -/
theorem bernoulliIntervalProb_complement (n : Nat) (a b : Int) (p : Fin n → ℝ) :
    bernoulliIntervalProb n a b p =
      bernoulliIntervalProb n ((n : Int) - b) ((n : Int) - a) (fun i => 1 - p i) := by
  unfold bernoulliIntervalProb bernoulliEventProb
  let compEquiv : Assign n ≃ Assign n :=
    { toFun := compAssign
      invFun := compAssign
      left_inv := fun x => by funext i; simp [compAssign]
      right_inv := fun x => by funext i; simp [compAssign] }
  refine Fintype.sum_equiv compEquiv _ _ fun x => ?_
  have hcomp : hammingWeight (compAssign x) + hammingWeight x = n := hammingWeight_compAssign x
  have hiff : (a ≤ (hammingWeight x : Int) ∧ (hammingWeight x : Int) ≤ b) ↔
      ((n : Int) - b ≤ (hammingWeight (compAssign x) : Int) ∧
        (hammingWeight (compAssign x) : Int) ≤ (n : Int) - a) := by
    have hz : (hammingWeight (compAssign x) : Int) + (hammingWeight x : Int) = (n : Int) := by
      exact_mod_cast hcomp
    omega
  have heq_comp : compEquiv x = compAssign x := rfl
  rw [heq_comp]
  by_cases hx : a ≤ (hammingWeight x : Int) ∧ (hammingWeight x : Int) ≤ b
  · have hx' := hiff.mp hx
    rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true hx')]
    unfold bernoulliPMF
    refine Finset.prod_congr rfl fun i _ => ?_
    change (if x i then p i else 1 - p i) =
      if !x i then 1 - p i else 1 - (1 - p i)
    cases x i <;> simp
  · have hx' : ¬((n : Int) - b ≤ (hammingWeight (compAssign x) : Int) ∧
        (hammingWeight (compAssign x) : Int) ≤ (n : Int) - a) := fun h => hx (hiff.mpr h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hx')]

end BernoulliProduct

/-! ## Section 2: Step A — Compact Extreme-Point Minimization (`[TR17-174-E6]`) -/

section StepA

/-- Compact simplex slice `{p : Fin n → ℝ | ∀ i, p i ∈ [0, 1] ∧ ∑ i, p i = P}`. -/
def bernoulliSlice (n : Nat) (P : ℝ) : Set (Fin n → ℝ) :=
  { p | (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : Fin n, p i = P }

/-- `bernoulliSlice n P` is compact. -/
theorem isCompact_bernoulliSlice (n : Nat) (P : ℝ) : IsCompact (bernoulliSlice n P) := by
  have hclosed : IsClosed (bernoulliSlice n P) := by
    have h1 : IsClosed { p : Fin n → ℝ | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 } := by
      have hpi : IsClosed (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
        isClosed_set_pi fun _ _ => isClosed_Icc
      simpa only [Set.pi, Set.mem_univ, forall_true_left] using hpi
    have h2 : IsClosed { p : Fin n → ℝ | ∑ i : Fin n, p i = P } :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hsub : bernoulliSlice n P ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1 := by
    intro p hp i _
    exact hp.1 i
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- `bernoulliSlice n (p * n)` is nonempty whenever `0 ≤ p ∧ p ≤ 1`. -/
theorem nonempty_bernoulliSlice {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliSlice n (p * (n : ℝ))).Nonempty :=
  ⟨fun _ => p, ⟨fun _ => ⟨hp0, hp1⟩, by simp [mul_comm]⟩⟩

/-- Number of boundary coordinates `p i ∈ {0, 1}` in `p : Fin n → ℝ`. -/
noncomputable def boundaryCount {n : Nat} (p : Fin n → ℝ) : Nat :=
  (Finset.univ.filter fun i : Fin n => p i = 0 ∨ p i = 1).card

private theorem boundaryCount_le {n : Nat} (p : Fin n → ℝ) : boundaryCount p ≤ n := by
  unfold boundaryCount
  calc (Finset.univ.filter fun i : Fin n => p i = 0 ∨ p i = 1).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

/-- Among all minimizers of `bernoulliIntervalProb n a b` on `bernoulliSlice n (p * n)`,
there exists one maximizing `boundaryCount`. -/
theorem exists_minimizer_max_boundary (n : Nat) (a b : Int) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ qstar ∈ bernoulliSlice n (p * (n : ℝ)),
      (∀ qv ∈ bernoulliSlice n (p * (n : ℝ)),
        bernoulliIntervalProb n a b qstar ≤ bernoulliIntervalProb n a b qv) ∧
      (∀ qv ∈ bernoulliSlice n (p * (n : ℝ)),
        bernoulliIntervalProb n a b qv = bernoulliIntervalProb n a b qstar →
        boundaryCount qv ≤ boundaryCount qstar) := by
  classical
  have hcomp := isCompact_bernoulliSlice n (p * (n : ℝ))
  have hne := nonempty_bernoulliSlice (n := n) hp0 hp1
  obtain ⟨q0, hq0_mem, hq0_min⟩ :=
    hcomp.exists_isMinOn hne (continuous_bernoulliIntervalProb n a b).continuousOn
  let M : ℝ := bernoulliIntervalProb n a b q0
  let counts : Finset Nat := (Finset.range (n + 1)).filter fun k =>
    ∃ qv ∈ bernoulliSlice n (p * (n : ℝ)),
      bernoulliIntervalProb n a b qv = M ∧ boundaryCount qv = k
  have hcounts_ne : counts.Nonempty := by
    refine ⟨boundaryCount q0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
    · exact Nat.lt_succ_of_le (boundaryCount_le q0)
    · exact ⟨q0, hq0_mem, rfl, rfl⟩
  let kMax := counts.max' hcounts_ne
  have hkMax_mem : kMax ∈ counts := Finset.max'_mem counts hcounts_ne
  obtain ⟨qstar, hqs_mem, hqs_M, hqs_cnt⟩ := (Finset.mem_filter.mp hkMax_mem).2
  refine ⟨qstar, hqs_mem, ?_, ?_⟩
  · intro qv hqv
    rw [hqs_M]
    exact hq0_min hqv
  · intro qv hqv hqeq
    have hqv_cnt : boundaryCount qv ∈ counts := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (boundaryCount_le qv)), ?_⟩
      exact ⟨qv, hqv, hqeq.trans hqs_M, rfl⟩
    rw [hqs_cnt]
    exact Finset.le_max' counts (boundaryCount qv) hqv_cnt

/-- In any minimizer `qstar` maximizing `boundaryCount`, every two interior coordinates
`0 < qstar i < 1` and `0 < qstar j < 1` are equal (`Step A`). -/
theorem reduced_minimizer_interior_eq {n : Nat} {a b : Int} {P : ℝ} {qstar : Fin n → ℝ}
    (hqs_mem : qstar ∈ bernoulliSlice n P)
    (hqs_min : ∀ qv ∈ bernoulliSlice n P,
      bernoulliIntervalProb n a b qstar ≤ bernoulliIntervalProb n a b qv)
    (hqs_max : ∀ qv ∈ bernoulliSlice n P,
      bernoulliIntervalProb n a b qv = bernoulliIntervalProb n a b qstar →
      boundaryCount qv ≤ boundaryCount qstar)
    {i j : Fin n} (hi0 : 0 < qstar i) (hi1 : qstar i < 1)
    (hj0 : 0 < qstar j) (hj1 : qstar j < 1) :
    qstar i = qstar j := by
  by_contra hne_val
  have hij : i ≠ j := fun he => hne_val (congrArg qstar he)
  let s : ℝ := qstar i + qstar j
  let q0 := bernoulliIntervalProb n a b (Function.update (Function.update qstar i 0) j 0)
  let q1 := bernoulliIntervalProb n a b (Function.update (Function.update qstar i 0) j 1)
  let q2 := bernoulliIntervalProb n a b (Function.update (Function.update qstar i 1) j 1)
  let C : ℝ := q2 - 2 * q1 + q0
  have hbilin : ∀ u v : ℝ,
      bernoulliIntervalProb n a b (Function.update (Function.update qstar i u) j v) =
        q0 + (q1 - q0) * (u + v) + C * (u * v) :=
    bernoulliIntervalProb_update_bilinear a b qstar hij
  have hqstar_eq : Function.update (Function.update qstar i (qstar i)) j (qstar j) = qstar := by
    funext r
    by_cases hrj : r = j
    · subst hrj; simp
    · by_cases hri : r = i
      · subst hri; simp [hij]
      · simp [Function.update, hrj, hri]
  have hval_orig : bernoulliIntervalProb n a b qstar =
      q0 + (q1 - q0) * s + C * (qstar i * qstar j) := by
    have h := hbilin (qstar i) (qstar j)
    rwa [hqstar_eq] at h
  have hsum_upd : ∀ u v : ℝ, u + v = s →
      ∑ r : Fin n, Function.update (Function.update qstar i u) j v r = P := by
    intro u v huv
    let q' := Function.update (Function.update qstar i u) j v
    have hsub : ∑ r : Fin n, q' r + (qstar i + qstar j) = ∑ r : Fin n, qstar r + (u + v) := by
      have hi_ne_j : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      rw [← Finset.add_sum_erase Finset.univ q' (Finset.mem_univ j),
          ← Finset.add_sum_erase (Finset.univ.erase j) q' hi_ne_j,
          ← Finset.add_sum_erase Finset.univ qstar (Finset.mem_univ j),
          ← Finset.add_sum_erase (Finset.univ.erase j) qstar hi_ne_j]
      have hrest : ∑ r ∈ (Finset.univ.erase j).erase i, q' r =
          ∑ r ∈ (Finset.univ.erase j).erase i, qstar r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hri : r ≠ i := (Finset.mem_erase.mp hr).1
        have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [q', Function.update, hri, hrj]
      have hqj : q' j = v := by simp [q']
      have hqi : q' i = u := by simp [q', Function.update_of_ne hij]
      rw [hrest, hqj, hqi]
      ring
    linarith [hqs_mem.2]
  by_cases hC : C < 0
  · let u := s / 2
    have hu0 : 0 ≤ u := by dsimp only [u, s]; linarith
    have hu1 : u ≤ 1 := by dsimp only [u, s]; linarith
    let q' := Function.update (Function.update qstar i u) j u
    have hq'_mem : q' ∈ bernoulliSlice n P := by
      refine ⟨fun r => ?_, hsum_upd u u (by dsimp only [u]; ring)⟩
      by_cases hrj : r = j
      · subst hrj; simp [q', hu0, hu1]
      · by_cases hri : r = i
        · subst hri; simp [q', Function.update_of_ne hij, hu0, hu1]
        · simp [q', Function.update, hrj, hri]
          exact hqs_mem.1 r
    have hprod_lt : qstar i * qstar j < u * u := by
      have hsq : 0 < (qstar i - qstar j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne_val)
      dsimp only [u, s]
      linarith [hsq]
    have hval' : bernoulliIntervalProb n a b q' < bernoulliIntervalProb n a b qstar := by
      rw [hbilin u u, show u + u = s by dsimp only [u]; ring, hval_orig]
      nlinarith [hC, hprod_lt]
    linarith [hqs_min q' hq'_mem]
  · have hC_nn : 0 ≤ C := le_of_not_gt hC
    by_cases hs1 : s ≤ 1
    · let q' := Function.update (Function.update qstar i 0) j s
      have hs0 : 0 ≤ s := by dsimp only [s]; linarith
      have hq'_mem : q' ∈ bernoulliSlice n P := by
        refine ⟨fun r => ?_, hsum_upd 0 s (by ring)⟩
        by_cases hrj : r = j
        · subst hrj; simp [q', hs0, hs1]
        · by_cases hri : r = i
          · subst hri; simp [q', Function.update_of_ne hij]
          · simp [q', Function.update, hrj, hri]; exact hqs_mem.1 r
      have hval_le : bernoulliIntervalProb n a b q' ≤ bernoulliIntervalProb n a b qstar := by
        rw [hbilin 0 s, zero_add, hval_orig]
        have hmul : 0 ≤ qstar i * qstar j := mul_nonneg hi0.le hj0.le
        nlinarith [hC_nn, hmul]
      have hval_eq : bernoulliIntervalProb n a b q' = bernoulliIntervalProb n a b qstar :=
        le_antisymm hval_le (hqs_min q' hq'_mem)
      have hbc_lt : boundaryCount qstar < boundaryCount q' := by
        unfold boundaryCount
        have hsub : (Finset.univ.filter fun r : Fin n => qstar r = 0 ∨ qstar r = 1) ⊂
            (Finset.univ.filter fun r : Fin n => q' r = 0 ∨ q' r = 1) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl ?_⟩, ?_⟩
            · simp [q', Function.update_of_ne hij]
            · intro hmem
              rcases (Finset.mem_filter.mp hmem).2 with h0 | h1 <;> linarith
          · intro r hr
            have hr01 := (Finset.mem_filter.mp hr).2
            have hri : r ≠ i := fun h => by subst h; rcases hr01 with h0 | h1 <;> linarith
            have hrj : r ≠ j := fun h => by subst h; rcases hr01 with h0 | h1 <;> linarith
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
            simpa [q', Function.update, hri, hrj] using hr01
        exact Finset.card_lt_card hsub
      linarith [hqs_max q' hq'_mem hval_eq]
    · have hs_gt : 1 < s := lt_of_not_ge hs1
      let v := s - 1
      have hv0 : 0 ≤ v := by dsimp only [v]; linarith
      have hv1 : v ≤ 1 := by dsimp only [v, s]; linarith
      let q' := Function.update (Function.update qstar i 1) j v
      have hq'_mem : q' ∈ bernoulliSlice n P := by
        refine ⟨fun r => ?_, hsum_upd 1 v (by dsimp only [v]; ring)⟩
        by_cases hrj : r = j
        · subst hrj; simp [q', hv0, hv1]
        · by_cases hri : r = i
          · subst hri; simp [q', Function.update_of_ne hij]
          · simp [q', Function.update, hrj, hri]; exact hqs_mem.1 r
      have hprod_le : 1 * v ≤ qstar i * qstar j := by
        have hpos : 0 < (1 - qstar i) * (1 - qstar j) :=
          mul_pos (sub_pos.mpr hi1) (sub_pos.mpr hj1)
        dsimp only [v, s]
        linarith [hpos]
      have hval_le : bernoulliIntervalProb n a b q' ≤ bernoulliIntervalProb n a b qstar := by
        rw [hbilin 1 v, show 1 + v = s by dsimp only [v]; ring, hval_orig]
        nlinarith [hC_nn, hprod_le]
      have hval_eq : bernoulliIntervalProb n a b q' = bernoulliIntervalProb n a b qstar :=
        le_antisymm hval_le (hqs_min q' hq'_mem)
      have hbc_lt : boundaryCount qstar < boundaryCount q' := by
        unfold boundaryCount
        have hsub : (Finset.univ.filter fun r : Fin n => qstar r = 0 ∨ qstar r = 1) ⊂
            (Finset.univ.filter fun r : Fin n => q' r = 0 ∨ q' r = 1) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr ?_⟩, ?_⟩
            · simp [q', Function.update_of_ne hij]
            · intro hmem
              rcases (Finset.mem_filter.mp hmem).2 with h0 | h1 <;> linarith
          · intro r hr
            have hr01 := (Finset.mem_filter.mp hr).2
            have hri : r ≠ i := fun h => by subst h; rcases hr01 with h0 | h1 <;> linarith
            have hrj : r ≠ j := fun h => by subst h; rcases hr01 with h0 | h1 <;> linarith
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
            simpa [q', Function.update, hri, hrj] using hr01
        exact Finset.card_lt_card hsub
      linarith [hqs_max q' hq'_mem hval_eq]

/-- Homogeneous binomial interval probability `Pr[a ≤ Bin(w, q) ≤ b]` for integer bounds `a, b`. -/
def binIntervalProb (w : Nat) (q : ℝ) (a b : Int) : ℝ :=
  ∑ k ∈ Finset.range (w + 1),
    if a ≤ (k : Int) ∧ (k : Int) ≤ b then
      (Nat.choose w k : ℝ) * q ^ k * (1 - q) ^ (w - k)
    else 0

/-- Number of `Assign w` vectors of Hamming weight `k` equals `Nat.choose w k`. -/
private theorem card_assign_hammingWeight (w k : Nat) :
    (Finset.univ.filter fun y : Assign w => hammingWeight y = k).card = Nat.choose w k := by
  classical
  have hbij : (Finset.univ.filter fun y : Assign w => hammingWeight y = k).card =
      ((Finset.univ : Finset (Fin w)).powersetCard k).card := by
    refine Finset.card_bij (fun y _ => Finset.univ.filter fun i : Fin w => y i = true)
      (fun y hy => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩)
      (fun y₁ _ y₂ _ h => by
        funext i
        have hi : (i ∈ Finset.univ.filter fun r : Fin w => y₁ r = true) ↔
            (i ∈ Finset.univ.filter fun r : Fin w => y₂ r = true) := by rw [h]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Bool.eq_iff_iff.mpr hi)
      fun S hS => by
        refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · unfold hammingWeight
          have hf : (Finset.univ.filter fun i : Fin w => decide (i ∈ S) = true) = S := by
            ext i; simp
          rw [hf, (Finset.mem_powersetCard.mp hS).2]
        · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- Homogeneous `bernoulliIntervalProb w a b (fun _ => q)` equals `binIntervalProb w q a b`. -/
theorem bernoulliIntervalProb_const_eq (w : Nat) (a b : Int) (q : ℝ) :
    bernoulliIntervalProb w a b (fun _ => q) = binIntervalProb w q a b := by
  classical
  unfold bernoulliIntervalProb bernoulliEventProb binIntervalProb
  have hpmf : ∀ y : Assign w, bernoulliPMF (fun _ => q) y =
      q ^ hammingWeight y * (1 - q) ^ (w - hammingWeight y) := by
    intro y
    unfold bernoulliPMF hammingWeight
    let S := Finset.univ.filter fun i : Fin w => y i = true
    have hcompl : (Finset.univ \ S).card = w - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
    have hsplit : (∏ i : Fin w, if y i then q else 1 - q) =
        (∏ _i ∈ S, q) * ∏ _i ∈ Finset.univ \ S, (1 - q) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin w => y i = true)]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hy : y i = true := (Finset.mem_filter.mp hi).2
        simp [hy]
      · have hf : (Finset.univ.filter fun i : Fin w => ¬(y i = true)) = Finset.univ \ S := by
          ext i; simp [S]
        rw [hf]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hy : y i = false := Bool.eq_false_iff.mpr (by simpa [S] using (Finset.mem_sdiff.mp hi).2)
        simp [hy]
    rw [hsplit, Finset.prod_const, Finset.prod_const, hcompl]
  rw [Finset.sum_congr rfl fun y _ => by rw [hpmf y]]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := fun y : Assign w => hammingWeight y)
    (t := Finset.range (w + 1)) (fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le y)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : a ≤ (k : Int) ∧ (k : Int) ≤ b
  · split_ifs
    have hcongr : ∑ y ∈ Finset.univ.filter (fun y : Assign w => hammingWeight y = k),
        (if a ≤ (hammingWeight y : Int) ∧ (hammingWeight y : Int) ≤ b then
          q ^ hammingWeight y * (1 - q) ^ (w - hammingWeight y) else 0) =
        ∑ _y ∈ Finset.univ.filter (fun y : Assign w => hammingWeight y = k),
          q ^ k * (1 - q) ^ (w - k) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyk : hammingWeight y = k := (Finset.mem_filter.mp hy).2
      split_ifs with hy_h
      · rw [hyk]
      · exfalso; apply hy_h; rw [hyk]; exact hk
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_assign_hammingWeight, mul_assoc]
  · split_ifs
    refine Finset.sum_eq_zero fun y hy => ?_
    have hyk : hammingWeight y = k := (Finset.mem_filter.mp hy).2
    split_ifs with hy_h
    · exfalso; apply hk; rw [← hyk]; exact hy_h
    · rfl

/-- Decomposition of a reduced Step-A vector `0^{n₀} 1^{n₁} q^w` into `n₁ + Bin(w, q)`. -/
theorem reduced_minimizer_binomial_decomp {n : Nat} (a b : Int) {qstar : Fin n → ℝ} {q : ℝ}
    (hbounds : ∀ i, 0 ≤ qstar i ∧ qstar i ≤ 1)
    (hint : ∀ i, 0 < qstar i → qstar i < 1 → qstar i = q)
    (hq0 : 0 < q) (hq1 : q < 1) :
    let ones := Finset.univ.filter fun i : Fin n => qstar i = 1
    let mid := Finset.univ.filter fun i : Fin n => 0 < qstar i ∧ qstar i < 1
    let zeros := Finset.univ.filter fun i : Fin n => qstar i = 0
    zeros.card + ones.card + mid.card = n ∧
    (∑ i : Fin n, qstar i = (ones.card : ℝ) + (mid.card : ℝ) * q) ∧
    bernoulliIntervalProb n a b qstar =
      binIntervalProb mid.card q (a - ones.card) (b - ones.card) := by
  classical
  intro ones mid zeros
  have hpart : ∀ i : Fin n, (i ∈ zeros) ∨ (i ∈ ones) ∨ (i ∈ mid) := by
    intro i
    rcases (hbounds i).1.eq_or_lt with hi0 | hi0p
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0.symm⟩)
    · rcases (hbounds i).2.eq_or_lt with hi1 | hi1p
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0p, hi1p⟩))
  have hdisj_zo : Disjoint zeros ones := by
    rw [Finset.disjoint_filter]; intro i _ h0 h1; linarith
  have hdisj_zm : Disjoint zeros mid := by
    rw [Finset.disjoint_filter]; intro i _ h0 hm; linarith [hm.1]
  have hdisj_om : Disjoint ones mid := by
    rw [Finset.disjoint_filter]; intro i _ h1 hm; linarith [hm.2]
  have hunion : zeros ∪ ones ∪ mid = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hpart i with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hcard : zeros.card + ones.card + mid.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj_zo,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_zm, hdisj_om⟩),
        hunion, Finset.card_fin]
  have hsum : ∑ i : Fin n, qstar i = (ones.card : ℝ) + (mid.card : ℝ) * q := by
    have hzu := Finset.sum_union hdisj_zo (f := qstar)
    have hzm := Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_zm, hdisj_om⟩) (f := qstar)
    rw [← hunion, hzm, hzu]
    have sz : ∑ i ∈ zeros, qstar i = 0 :=
      Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
    have so : ∑ i ∈ ones, qstar i = ones.card := by
      calc ∑ i ∈ ones, qstar i = ∑ _i ∈ ones, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = ones.card := by simp
    have sm : ∑ i ∈ mid, qstar i = (mid.card : ℝ) * q := by
      calc ∑ i ∈ mid, qstar i = ∑ _i ∈ mid, q := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hm := (Finset.mem_filter.mp hi).2
            exact hint i hm.1 hm.2
        _ = (mid.card : ℝ) * q := by simp
    rw [sz, so, sm, zero_add]
  refine ⟨hcard, hsum, ?_⟩
  let e : Fin mid.card ≃ { i : Fin n // i ∈ mid } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe mid)).symm
  let liftAssign : Assign mid.card → Assign n := fun y i =>
    if hi : i ∈ mid then y (e.symm ⟨i, hi⟩) else decide (i ∈ ones)
  have hlift_inj : Function.Injective liftAssign := by
    intro y₁ y₂ h
    funext j
    have hj := congrFun h (e j).1
    simp only [liftAssign, (e j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at hj
    exact hj
  have hsupp : ∀ x : Assign n, bernoulliPMF qstar x ≠ 0 →
      ∃ y : Assign mid.card, liftAssign y = x := by
    intro x hx
    have hxi : ∀ i : Fin n, (i ∈ zeros → x i = false) ∧ (i ∈ ones → x i = true) := by
      intro i
      constructor
      · intro hiz
        by_contra hxt
        have hxtr : x i = true := Bool.eq_true_of_not_eq_false hxt
        have hfac : (if x i then qstar i else 1 - qstar i) = 0 := by
          simp [hxtr, (Finset.mem_filter.mp hiz).2]
        apply hx
        unfold bernoulliPMF
        exact Finset.prod_eq_zero (Finset.mem_univ i) hfac
      · intro hio
        by_contra hxf
        have hxfa : x i = false := Bool.eq_false_iff.mpr hxf
        have hfac : (if x i then qstar i else 1 - qstar i) = 0 := by
          simp [hxfa, (Finset.mem_filter.mp hio).2]
        apply hx
        unfold bernoulliPMF
        exact Finset.prod_eq_zero (Finset.mem_univ i) hfac
    refine ⟨fun j => x (e j).1, ?_⟩
    funext i
    rcases hpart i with hiz | hio | him
    · have him_not : i ∉ mid := Finset.disjoint_left.mp hdisj_zm hiz
      have hio_not : i ∉ ones := Finset.disjoint_left.mp hdisj_zo hiz
      simp [liftAssign, him_not, hio_not, (hxi i).1 hiz]
    · have him_not : i ∉ mid := Finset.disjoint_left.mp hdisj_om hio
      simp [liftAssign, him_not, hio, (hxi i).2 hio]
    · simp [liftAssign, him]
  have hhw_lift : ∀ y : Assign mid.card,
      hammingWeight (liftAssign y) = ones.card + hammingWeight y := by
    intro y
    unfold hammingWeight
    have hsplit : (Finset.univ.filter fun i : Fin n => liftAssign y i = true) =
        ones ∪ (Finset.univ.filter fun j : Fin mid.card => y j = true).image
          (fun j => (e j).1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hi
        rcases hpart i with hiz | hio | him
        · have him_not : i ∉ mid := Finset.disjoint_left.mp hdisj_zm hiz
          have hio_not : i ∉ ones := Finset.disjoint_left.mp hdisj_zo hiz
          simp [liftAssign, him_not, hio_not] at hi
        · exact Or.inl hio
        · refine Or.inr ⟨e.symm ⟨i, him⟩, ?_, by simp⟩
          simpa [liftAssign, him] using hi
      · rintro (hio | ⟨j, hj, rfl⟩)
        · have him_not : i ∉ mid := Finset.disjoint_left.mp hdisj_om hio
          simp [liftAssign, him_not, hio]
        · simp [liftAssign, (e j).2, hj]
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
    · intro j₁ j₂ h
      exact e.injective (Subtype.ext h)
    · rw [Finset.disjoint_right]
      intro i hi hio
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      exact Finset.disjoint_left.mp hdisj_om hio (e j).2
  have hpmf_lift : ∀ y : Assign mid.card,
      bernoulliPMF qstar (liftAssign y) = bernoulliPMF (fun _ => q) y := by
    intro y
    unfold bernoulliPMF
    rw [← hunion, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_zm, hdisj_om⟩),
        Finset.prod_union hdisj_zo]
    have pz : ∏ i ∈ zeros, (if liftAssign y i then qstar i else 1 - qstar i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have him : i ∉ mid := Finset.disjoint_left.mp hdisj_zm hi
      have hio : i ∉ ones := Finset.disjoint_left.mp hdisj_zo hi
      simp [liftAssign, him, hio, (Finset.mem_filter.mp hi).2]
    have po : ∏ i ∈ ones, (if liftAssign y i then qstar i else 1 - qstar i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have him : i ∉ mid := Finset.disjoint_left.mp hdisj_om hi
      simp [liftAssign, him, hi, (Finset.mem_filter.mp hi).2]
    have pm : ∏ i ∈ mid, (if liftAssign y i then qstar i else 1 - qstar i) =
        ∏ j : Fin mid.card, if y j then q else 1 - q := by
      refine Finset.prod_bij (fun i hi => e.symm ⟨i, hi⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have h1 := congrArg (fun k => (e k).1) h
          simpa using h1)
        (fun j _ => ⟨(e j).1, (e j).2, by simp⟩)
        fun i hi => by
          have hm := (Finset.mem_filter.mp hi).2
          have hq : qstar i = q := hint i hm.1 hm.2
          simp [liftAssign, hi, hq]
    rw [pz, po, pm, one_mul, one_mul]
  rw [← bernoulliIntervalProb_const_eq mid.card (a - ones.card) (b - ones.card) q]
  unfold bernoulliIntervalProb bernoulliEventProb
  have hsum_eq : ∑ x : Assign n, (if a ≤ (hammingWeight x : Int) ∧ (hammingWeight x : Int) ≤ b then
        bernoulliPMF qstar x else 0) =
      ∑ y : Assign mid.card, (if a ≤ (hammingWeight (liftAssign y) : Int) ∧
        (hammingWeight (liftAssign y) : Int) ≤ b then
        bernoulliPMF qstar (liftAssign y) else 0) := by
    let S := (Finset.univ : Finset (Assign mid.card)).image liftAssign
    have hrest_zero : ∀ x ∈ (Finset.univ : Finset (Assign n)) \ S,
        (if a ≤ (hammingWeight x : Int) ∧ (hammingWeight x : Int) ≤ b then
          bernoulliPMF qstar x else 0) = 0 := by
      intro x hx
      have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      have h0 : bernoulliPMF qstar x = 0 := by
        by_contra hnz
        obtain ⟨y, rfl⟩ := hsupp x hnz
        exact hxS (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩)
      simp [h0]
    have hsplit : ∑ x : Assign n, (if a ≤ (hammingWeight x : Int) ∧ (hammingWeight x : Int) ≤ b then
          bernoulliPMF qstar x else 0) =
        ∑ x ∈ S, (if a ≤ (hammingWeight x : Int) ∧ (hammingWeight x : Int) ≤ b then
          bernoulliPMF qstar x else 0) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S), Finset.sum_eq_zero hrest_zero, zero_add]
    rw [hsplit, Finset.sum_image (fun y₁ _ y₂ _ h => hlift_inj h)]
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hhw_lift y, hpmf_lift y]
  have hiff : (a ≤ ((ones.card + hammingWeight y : Nat) : Int) ∧
      ((ones.card + hammingWeight y : Nat) : Int) ≤ b) ↔
      (a - (ones.card : Int) ≤ (hammingWeight y : Int) ∧
        (hammingWeight y : Int) ≤ b - (ones.card : Int)) := by
    push_cast; omega
  by_cases hy : a - (ones.card : Int) ≤ (hammingWeight y : Int) ∧
      (hammingWeight y : Int) ≤ b - (ones.card : Int)
  · have hy_orig := hiff.mpr hy
    rw [ite_eq_left_of_eq_true _ _ (eq_true hy_orig), ite_eq_left_of_eq_true _ _ (eq_true hy)]
  · have hy_orig : ¬(a ≤ ((ones.card + hammingWeight y : Nat) : Int) ∧
        ((ones.card + hammingWeight y : Nat) : Int) ≤ b) := fun h => hy (hiff.mp h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hy_orig),
      ite_eq_right_of_eq_false _ _ (eq_false hy)]

end StepA

/-! ## Section 3: Step B — Single-Step `(1 + 1/u)^u` Monotonicity & `[Hoe56]` Theorem 3 -/

section StepB

/-- Binomial cumulative probability `Pr[Bin(w, q) ≤ c]`. -/
def binLe (w : Nat) (q : ℝ) (c : Nat) : ℝ :=
  ∑ k ∈ Finset.range (c + 1), (Nat.choose w k : ℝ) * q ^ k * (1 - q) ^ (w - k)

/-- `binIntervalProb` expressed in terms of `binLe` (when `0 ≤ a` or `a ≤ 0`). -/
theorem binIntervalProb_eq_binLe_sub (w : Nat) (q : ℝ) (a b : Int) (hab : a ≤ b) :
    binIntervalProb w q a b =
      (if 0 ≤ b then binLe w q b.toNat else 0) -
        (if 1 ≤ a then binLe w q (a - 1).toNat else 0) := by
  classical
  have hsum : ∀ u : Int,
      ∑ k ∈ Finset.range (w + 1),
        (if (k : Int) ≤ u then (Nat.choose w k : ℝ) * q ^ k * (1 - q) ^ (w - k) else 0) =
      if 0 ≤ u then binLe w q u.toNat else 0 := by
    intro u
    by_cases hu : 0 ≤ u
    · simp only [hu, ↓reduceIte]
      unfold binLe
      let m := min w u.toNat
      have hsub1 : Finset.range (m + 1) ⊆ Finset.range (w + 1) :=
        Finset.range_mono (Nat.add_le_add_right (min_le_left _ _) 1)
      have hsub2 : Finset.range (m + 1) ⊆ Finset.range (u.toNat + 1) :=
        Finset.range_mono (Nat.add_le_add_right (min_le_right _ _) 1)
      have h1 : ∑ k ∈ Finset.range (w + 1),
          (if (k : Int) ≤ u then (Nat.choose w k : ℝ) * q ^ k * (1 - q) ^ (w - k) else 0) =
          ∑ k ∈ Finset.range (m + 1), (Nat.choose w k : ℝ) * q ^ k * (1 - q) ^ (w - k) := by
        rw [← Finset.sum_sdiff hsub1]
        have hz1 : ∑ k ∈ Finset.range (w + 1) \ Finset.range (m + 1),
            (if (k : Int) ≤ u then (Nat.choose w k : ℝ) * q ^ k * (1 - q) ^ (w - k) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hmem := Finset.mem_sdiff.mp hk
          have hkw : k ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
          have hkm : ¬(k ≤ m) := fun h => hmem.2 (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
          have hku : ¬((k : Int) ≤ u) := by
            intro hku
            have hkt : k ≤ u.toNat := by omega
            exact hkm (le_min hkw hkt)
          simp [hku]
        have hs1 : ∑ k ∈ Finset.range (m + 1),
            (if (k : Int) ≤ u then (Nat.choose w k : ℝ) * q ^ k * (1 - q) ^ (w - k) else 0) =
            ∑ k ∈ Finset.range (m + 1), (Nat.choose w k : ℝ) * q ^ k * (1 - q) ^ (w - k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hkt : (k : Int) ≤ u := by
            have : k ≤ u.toNat := le_trans hkm (min_le_right _ _)
            omega
          simp [hkt]
        rw [hz1, hs1, zero_add]
      have h2 : ∑ k ∈ Finset.range (u.toNat + 1),
          (Nat.choose w k : ℝ) * q ^ k * (1 - q) ^ (w - k) =
          ∑ k ∈ Finset.range (m + 1), (Nat.choose w k : ℝ) * q ^ k * (1 - q) ^ (w - k) := by
        rw [← Finset.sum_sdiff hsub2]
        have hz2 : ∑ k ∈ Finset.range (u.toNat + 1) \ Finset.range (m + 1),
            (Nat.choose w k : ℝ) * q ^ k * (1 - q) ^ (w - k) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hmem := Finset.mem_sdiff.mp hk
          have hku : k ≤ u.toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
          have hkm : ¬(k ≤ m) := fun h => hmem.2 (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
          have hwk : w < k := by
            by_contra hle; exact hkm (le_min (not_lt.mp hle) hku)
          simp [Nat.choose_eq_zero_of_lt hwk]
        rw [hz2, zero_add]
      rw [h1, h2]
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hku : ¬((k : Int) ≤ u) := by omega
      simp [hku]
  unfold binIntervalProb
  have ha1 : (if 1 ≤ a then binLe w q (a - 1).toNat else 0) =
      if 0 ≤ a - 1 then binLe w q (a - 1).toNat else 0 := by
    congr 1; apply propext; omega
  rw [ha1, ← hsum b, ← hsum (a - 1), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hkb : (k : Int) ≤ b <;> by_cases hka : (k : Int) ≤ a - 1
  · have hfa : ¬(a ≤ (k : Int) ∧ (k : Int) ≤ b) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hfa), ite_eq_left_of_eq_true _ _ (eq_true hkb),
      ite_eq_left_of_eq_true _ _ (eq_true hka), sub_self]
  · have htr : a ≤ (k : Int) ∧ (k : Int) ≤ b := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true htr), ite_eq_left_of_eq_true _ _ (eq_true hkb),
      ite_eq_right_of_eq_false _ _ (eq_false hka), sub_zero]
  · exfalso; omega
  · have hfa : ¬(a ≤ (k : Int) ∧ (k : Int) ≤ b) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hfa), ite_eq_right_of_eq_false _ _ (eq_false hkb),
      ite_eq_right_of_eq_false _ _ (eq_false hka), sub_zero]

/-- Exact value `binLe w 1 c = 0` when `c < w`. -/
theorem binLe_one_of_lt {w c : Nat} (hc : c < w) : binLe w 1 c = 0 := by
  unfold binLe
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkw : w - k ≠ 0 := by
    have hkc : k ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    omega
  simp [hkw]

/-- `binLe w q c = 1` when `w ≤ c`. -/
theorem binLe_eq_one_of_ge {w c : Nat} (q : ℝ) (hc : w ≤ c) : binLe w q c = 1 := by
  unfold binLe
  have hsub : Finset.range (w + 1) ⊆ Finset.range (c + 1) :=
    Finset.range_mono (Nat.add_le_add_right hc 1)
  rw [← Finset.sum_sdiff hsub]
  have hz : ∑ k ∈ Finset.range (c + 1) \ Finset.range (w + 1),
      (Nat.choose w k : ℝ) * q ^ k * (1 - q) ^ (w - k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hmem := Finset.mem_sdiff.mp hk
    have hwk : w < k := by
      have : ¬(k < w + 1) := fun h => hmem.2 (Finset.mem_range.mpr h)
      omega
    simp [Nat.choose_eq_zero_of_lt hwk]
  rw [hz, zero_add]
  have hbin := add_pow q (1 - q) w
  have h1 : (q + (1 - q)) ^ w = (1 : ℝ) := by simp
  rw [h1] at hbin
  refine (Finset.sum_congr rfl fun k _ => ?_).trans hbin.symm
  ring

/-- `0 ≤ binLe w q c` when `0 ≤ q ∧ q ≤ 1`. -/
theorem binLe_nonneg {w c : Nat} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ binLe w q c := by
  unfold binLe
  refine Finset.sum_nonneg fun k _ => ?_
  have h1 : 0 ≤ 1 - q := by linarith
  positivity

/-- Exact Pascal recurrence `binLe (w + 1) q c = binLe w q c - q * C(w, c) * q^c * (1 - q)^(w - c)`
for `c < w`. -/
theorem binLe_succ_eq {w c : Nat} (hc : c < w) (q : ℝ) :
    binLe (w + 1) q c =
      binLe w q c - q * (Nat.choose w c : ℝ) * q ^ c * (1 - q) ^ (w - c) := by
  unfold binLe
  have hchoose : ∀ k ∈ Finset.range (c + 1),
      (Nat.choose (w + 1) k : ℝ) * q ^ k * (1 - q) ^ (w + 1 - k) =
        (1 - q) * ((Nat.choose w k : ℝ) * q ^ k * (1 - q) ^ (w - k)) +
        q * (if k = 0 then 0 else (Nat.choose w (k - 1) : ℝ) * q ^ (k - 1) *
          (1 - q) ^ (w - (k - 1))) := by
    intro k hk
    have hkc : k ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkw : k ≤ w := le_trans hkc hc.le
    rcases k with _ | k'
    · simp [pow_succ]; ring
    · rw [Nat.choose_succ_succ]
      have hw1 : w + 1 - (k' + 1) = w - k' := by omega
      have hw2 : w - k' = (w - (k' + 1)) + 1 := by omega
      rw [hw1]
      push_cast
      rw [pow_succ]
      have hp : (1 - q) ^ (w - k') = (1 - q) ^ (w - (k' + 1)) * (1 - q) := by
        rw [hw2, pow_succ]
      rw [hp]; ring
  rw [Finset.sum_congr rfl hchoose, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hshift :
      (∑ k ∈ Finset.range (c + 1), if k = 0 then 0 else
        (Nat.choose w (k - 1) : ℝ) * q ^ (k - 1) * (1 - q) ^ (w - (k - 1))) =
      (∑ k ∈ Finset.range (c + 1),
        (Nat.choose w k : ℝ) * q ^ k * (1 - q) ^ (w - k)) -
      (Nat.choose w c : ℝ) * q ^ c * (1 - q) ^ (w - c) := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
      add_zero]
    rw [Finset.sum_range_succ]
    ring
  rw [hshift]
  ring

private theorem nat_choose_mul_sub {w k : Nat} (hkw : k ≤ w) :
    Nat.choose w k * (w - k) = w * Nat.choose (w - 1) k := by
  by_cases hw : w = 0
  · subst hw; simp
  · by_cases hlt : k = w
    · subst hlt
      simp [Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega : k - 1 < k)]
    · have hk1 : k ≤ w - 1 := by omega
      have hpos : 0 < Nat.factorial k * Nat.factorial (w - 1 - k) :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      have hsub : w - k = (w - 1 - k) + 1 := by omega
      have hw1 : w = (w - 1) + 1 := by omega
      have hfac_w : Nat.factorial w = w * Nat.factorial (w - 1) := by
        conv_lhs => rw [hw1, Nat.factorial_succ]
        rw [← hw1]
      calc Nat.choose w k * (w - k) * (Nat.factorial k * Nat.factorial (w - 1 - k))
          = Nat.choose w k * Nat.factorial k * ((w - k) * Nat.factorial (w - 1 - k)) := by ring
        _ = Nat.choose w k * Nat.factorial k * Nat.factorial (w - k) := by
            rw [hsub, Nat.factorial_succ]
        _ = Nat.factorial w := Nat.choose_mul_factorial_mul_factorial hkw
        _ = w * Nat.factorial (w - 1) := hfac_w
        _ = w * (Nat.choose (w - 1) k * Nat.factorial k * Nat.factorial (w - 1 - k)) := by
            rw [Nat.choose_mul_factorial_mul_factorial hk1]
        _ = w * Nat.choose (w - 1) k * (Nat.factorial k * Nat.factorial (w - 1 - k)) := by ring

private theorem telescope_sum {c : Nat} (T : Nat → ℝ) :
    (∑ k ∈ Finset.range (c + 1), ((if k = 0 then 0 else T (k - 1)) - T k)) = - T c := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [Finset.sum_range_succ, ih,
        ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero c)), Nat.add_sub_cancel]
      ring

/-- Derivative of `q ↦ binLe w q c` for `c < w` across all `q : ℝ`. -/
theorem binLe_hasDerivAt {w c : Nat} (hc : c < w) (q : ℝ) :
    HasDerivAt (fun t => binLe w t c)
      (-(w : ℝ) * (Nat.choose (w - 1) c : ℝ) * q ^ c * (1 - q) ^ (w - 1 - c)) q := by
  have hw1 : 1 ≤ w := by omega
  let T : Nat → ℝ := fun k =>
    (w : ℝ) * (Nat.choose (w - 1) k : ℝ) * q ^ k * (1 - q) ^ (w - 1 - k)
  have hterm : ∀ k ∈ Finset.range (c + 1),
      HasDerivAt (fun t => (Nat.choose w k : ℝ) * t ^ k * (1 - t) ^ (w - k))
        ((if k = 0 then 0 else T (k - 1)) - T k) q := by
    intro k hk
    have hkc : k ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * q ^ (k - 1)) q := by
      simpa using hasDerivAt_pow k q
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (w - k))
        (((w - k : Nat) : ℝ) * (1 - q) ^ (w - k - 1) * (-1)) q := by
      have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) q := by
        simpa using (hasDerivAt_id q).const_sub (1 : ℝ)
      exact (hasDerivAt_pow (w - k) (1 - q)).comp q hs
    have hmul := (h1.const_mul (Nat.choose w k : ℝ)).mul h2
    have hderiv_eq : ((if k = 0 then 0 else T (k - 1)) - T k) =
        (Nat.choose w k : ℝ) * ((k : ℝ) * q ^ (k - 1)) * (1 - q) ^ (w - k) +
          (Nat.choose w k : ℝ) * q ^ k * (((w - k : Nat) : ℝ) * (1 - q) ^ (w - k - 1) * -1) := by
      have hch2 : (Nat.choose w k : ℝ) * ((w - k : Nat) : ℝ) =
          (w : ℝ) * (Nat.choose (w - 1) k : ℝ) := by
        exact_mod_cast nat_choose_mul_sub (le_trans hkc hc.le)
      have hw_sub : w - k - 1 = w - 1 - k := by omega
      rcases k with _ | k'
      · simp only [↓reduceIte, zero_sub, T, pow_zero, mul_one, Nat.choose_zero_right,
          Nat.cast_one, Nat.cast_zero, zero_mul, Nat.sub_zero, one_mul]
        ring
      · have hch1 : (Nat.choose w (k' + 1) : ℝ) * ((k' + 1 : Nat) : ℝ) =
            (w : ℝ) * (Nat.choose (w - 1) k' : ℝ) := by
          have hw_split : (w - 1) + 1 = w := by omega
          have hnat : Nat.choose w (k' + 1) * (k' + 1) = w * Nat.choose (w - 1) k' := by
            rw [← hw_split]
            exact (Nat.add_one_mul_choose_eq (w - 1) k').symm
          exact_mod_cast hnat
        have hsub' : w - (k' + 1) = w - 1 - k' := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero k')), Nat.add_sub_cancel]
        dsimp only [T]
        rw [hw_sub]
        calc (w : ℝ) * (Nat.choose (w - 1) k' : ℝ) * q ^ k' * (1 - q) ^ (w - 1 - k') -
              (w : ℝ) * (Nat.choose (w - 1) (k' + 1) : ℝ) * q ^ (k' + 1) *
                (1 - q) ^ (w - 1 - (k' + 1))
            = ((Nat.choose w (k' + 1) : ℝ) * ((k' + 1 : Nat) : ℝ)) * q ^ k' *
                (1 - q) ^ (w - (k' + 1)) -
              ((Nat.choose w (k' + 1) : ℝ) * ((w - (k' + 1) : Nat) : ℝ)) * q ^ (k' + 1) *
                (1 - q) ^ (w - 1 - (k' + 1)) := by
              rw [hch1, hch2, hsub']
          _ = (Nat.choose w (k' + 1) : ℝ) * (((k' + 1 : Nat) : ℝ) * q ^ k') *
                (1 - q) ^ (w - (k' + 1)) +
              (Nat.choose w (k' + 1) : ℝ) * q ^ (k' + 1) *
                (((w - (k' + 1) : Nat) : ℝ) * (1 - q) ^ (w - 1 - (k' + 1)) * -1) := by ring
    have hfn_eq : (fun t : ℝ => (Nat.choose w k : ℝ) * t ^ k * (1 - t) ^ (w - k)) =
        ((fun y : ℝ => (Nat.choose w k : ℝ) * y ^ k) * fun t : ℝ => (1 - t) ^ (w - k)) := by
      funext t; change _ = ((Nat.choose w k : ℝ) * t ^ k) * (1 - t) ^ (w - k); ring
    rw [hfn_eq, hderiv_eq]
    exact hmul
  have hsum := HasDerivAt.sum hterm
  have hfn : (fun t => binLe w t c) = ∑ i ∈ Finset.range (c + 1),
      fun t => (Nat.choose w i : ℝ) * t ^ i * (1 - t) ^ (w - i) := by
    funext t; simp [binLe]
  rw [hfn]
  convert hsum using 1
  rw [telescope_sum T]
  dsimp only [T]
  ring

/-- Monotonicity of `u ↦ (1 + 1 / u)^u` for `1 ≤ u` via Bernoulli's inequality. -/
theorem one_add_inv_pow_mono_step {u : Nat} (hu : 1 ≤ u) :
    (1 + 1 / (u : ℝ)) ^ u ≤ (1 + 1 / ((u + 1 : Nat) : ℝ)) ^ (u + 1) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hu1_pos : (0 : ℝ) < (u : ℝ) + 1 := by positivity
  let x : ℝ := 1 / ((u : ℝ) + 1) ^ 2
  have hx_ge : -2 ≤ -x := by
    dsimp only [x]
    have h1 : (1 : ℝ) ≤ ((u : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : 1 / ((u : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  have hbern := one_add_mul_le_pow hx_ge (u + 1)
  have hlhs : 1 + ((u + 1 : Nat) : ℝ) * (-x) = 1 / (1 + 1 / (u : ℝ)) := by
    dsimp only [x]
    push_cast
    field_simp [hu_pos.ne', hu1_pos.ne']
    ring
  have hrhs : 1 + -x = (1 + 1 / ((u + 1 : Nat) : ℝ)) / (1 + 1 / (u : ℝ)) := by
    dsimp only [x]
    push_cast
    field_simp [hu_pos.ne', hu1_pos.ne']
    ring
  rw [hlhs, hrhs, div_pow] at hbern
  have hbase_pos : 0 < (1 + 1 / (u : ℝ)) := by positivity
  have hpow_pos : 0 < (1 + 1 / (u : ℝ)) ^ (u + 1) := pow_pos hbase_pos _
  have hmul := mul_le_mul_of_nonneg_right hbern hpow_pos.le
  rw [div_mul_cancel₀ _ hpow_pos.ne'] at hmul
  have hmul_lhs : (1 / (1 + 1 / (u : ℝ))) * (1 + 1 / (u : ℝ)) ^ (u + 1) =
      (1 + 1 / (u : ℝ)) ^ u := by
    rw [pow_succ, one_div, inv_mul_eq_iff_eq_mul₀ hbase_pos.ne']
    ring
  linarith [hmul_lhs, hmul]

/-- Monotonicity `u ≤ w → (1 + 1 / u)^u ≤ (1 + 1 / w)^w` for `1 ≤ u`. -/
theorem one_add_inv_pow_mono {u w : Nat} (hu : 1 ≤ u) (huw : u ≤ w) :
    (1 + 1 / (u : ℝ)) ^ u ≤ (1 + 1 / (w : ℝ)) ^ w := by
  induction w with
  | zero => omega
  | succ k ih =>
      by_cases huk : u = k + 1
      · subst huk; exact le_rfl
      · have hle : u ≤ k := by omega
        exact le_trans (ih hle) (one_add_inv_pow_mono_step (le_trans hu hle))

/-- Elementary bound `exp t - 1 ≤ t / (1 - t / 2)` for `0 ≤ t ≤ 1`. -/
theorem exp_sub_one_le_div_one_sub_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ t / (1 - t / 2) := by
  let h : ℝ → ℝ := fun y => (1 + y / 2) - (1 - y / 2) * Real.exp y
  let dh : ℝ → ℝ := fun y => 1 / 2 - (1 / 2 - y / 2) * Real.exp y
  have h_deriv : ∀ y : ℝ, HasDerivAt h (dh y) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => 1 + z / 2) (1 / 2) y := by
      have hid := (hasDerivAt_id y).div_const (2 : ℝ)
      simpa using hid.const_add (1 : ℝ)
    have h2 : HasDerivAt (fun z : ℝ => 1 - z / 2) (-1 / 2) y := by
      have hid := (hasDerivAt_id y).div_const (2 : ℝ)
      simpa [neg_div] using (hid.const_sub (1 : ℝ))
    have h3 : HasDerivAt Real.exp (Real.exp y) y := Real.hasDerivAt_exp y
    convert h1.sub (h2.mul h3) using 1
    dsimp only [dh]; ring
  have dh_deriv : ∀ y : ℝ, HasDerivAt dh ((y / 2) * Real.exp y) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => 1 / 2 - z / 2) (-1 / 2) y := by
      have hid := (hasDerivAt_id y).div_const (2 : ℝ)
      simpa [neg_div] using (hid.const_sub (1 / 2 : ℝ))
    have h2 : HasDerivAt Real.exp (Real.exp y) y := Real.hasDerivAt_exp y
    have hmul := (h1.mul h2).const_sub (1 / 2 : ℝ)
    convert hmul using 1
    ring
  have dh_mono : MonotoneOn dh (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro y _; exact (dh_deriv y).continuousAt.continuousWithinAt
    · intro y _; exact (dh_deriv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(dh_deriv y).deriv]
      have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
      positivity
  have h_mono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro y _; exact (h_deriv y).continuousAt.continuousWithinAt
    · intro y _; exact (h_deriv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(h_deriv y).deriv]
      have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
      have h0 := dh_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) (by simp [hy0]) hy0
      have hdh0 : dh 0 = 0 := by simp [dh]
      linarith [h0, hdh0]
  have hh0 : h 0 = 0 := by simp [h]
  have hht := h_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) (by simp [ht0]) ht0
  rw [hh0] at hht
  have hden : 0 < 1 - t / 2 := by linarith
  rw [le_div_iff₀ hden]
  dsimp only [h] at hht
  linarith

/-- Right-endpoint inequality `g w c c ≤ 0` (`binLe (w+1) (c/(w+1)) c ≤ binLe w (c/w) c`)
for `1 ≤ c < w`. -/
theorem g_c_at_c_nonpos {w c : Nat} (hc1 : 1 ≤ c) (hcw : c < w) :
    binLe (w + 1) ((c : ℝ) / ((w : ℝ) + 1)) c - binLe w ((c : ℝ) / (w : ℝ)) c ≤ 0 := by
  let d := w - 1 - c
  let q' : ℝ := (c : ℝ) / ((w : ℝ) + 1)
  let q : ℝ := (c : ℝ) / (w : ℝ)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hw1_pos : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hwc_pos : (0 : ℝ) < (w : ℝ) - (c : ℝ) := by
    have : (c : ℝ) < (w : ℝ) := by exact_mod_cast hcw
    linarith
  have hqp_pos : 0 < q' := by
    dsimp only [q']
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
    positivity
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    rw [div_lt_one hw_pos]
    exact_mod_cast hcw
  have hqp_lt_q : q' < q := by
    dsimp only [q', q]
    rw [div_lt_div_iff₀ hw1_pos hw_pos]
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
    nlinarith
  have h1qp_pos : 0 < 1 - q' := by linarith
  have h1q_pos : 0 < 1 - q := by linarith
  let a1 : ℝ := 2 * ((w : ℝ) + 1) / ((w : ℝ) + 1 - (c : ℝ))
  have ha1_pos : 0 < a1 := by
    dsimp only [a1]
    have hden : 0 < (w : ℝ) + 1 - (c : ℝ) := by linarith
    positivity
  have ha1_eq : a1 = (c : ℝ) / q' - (d : ℝ) / (1 - q') := by
    dsimp only [a1, q', d]
    rw [Nat.cast_sub (by omega : c ≤ w - 1), Nat.cast_sub (by omega : 1 ≤ w)]
    have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    have hden1 : (w : ℝ) + 1 - (c : ℝ) ≠ 0 := by linarith
    field_simp [hw1_pos.ne', hc_ne, hden1]
    ring
  have hlog_bound : ∀ t ∈ Set.Icc q' q,
      t ^ c * (1 - t) ^ d ≤ q' ^ c * (1 - q') ^ d * Real.exp (a1 * (t - q')) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hqp_pos ht.1
    have h1t_pos : 0 < 1 - t := by linarith [ht.2, hq_lt1]
    have hl1 : Real.log t - Real.log q' ≤ (t - q') / q' := by
      rw [← Real.log_div ht_pos.ne' hqp_pos.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos ht_pos hqp_pos)
      calc Real.log (t / q') ≤ t / q' - 1 := h
        _ = (t - q') / q' := by field_simp [hqp_pos.ne']
    have hl2 : Real.log (1 - t) - Real.log (1 - q') ≤ -(t - q') / (1 - q') := by
      rw [← Real.log_div h1t_pos.ne' h1qp_pos.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos h1t_pos h1qp_pos)
      calc Real.log ((1 - t) / (1 - q')) ≤ (1 - t) / (1 - q') - 1 := h
        _ = -(t - q') / (1 - q') := by field_simp [h1qp_pos.ne']; ring
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := by positivity
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have hcomb : (c : ℝ) * Real.log t + (d : ℝ) * Real.log (1 - t) ≤
        ((c : ℝ) * Real.log q' + (d : ℝ) * Real.log (1 - q')) + a1 * (t - q') := by
      have hm1 := mul_le_mul_of_nonneg_left hl1 hc_nn
      have hm2 := mul_le_mul_of_nonneg_left hl2 hd_nn
      have halg : (c : ℝ) * ((t - q') / q') + (d : ℝ) * (-(t - q') / (1 - q')) = a1 * (t - q') := by
        rw [ha1_eq]; ring
      linarith
    have hexp := Real.exp_le_exp.mpr hcomb
    have hL : Real.exp ((c : ℝ) * Real.log t + (d : ℝ) * Real.log (1 - t)) =
        t ^ c * (1 - t) ^ d := by
      rw [Real.exp_add, mul_comm (c : ℝ), mul_comm (d : ℝ), ← Real.rpow_def_of_pos ht_pos,
          ← Real.rpow_def_of_pos h1t_pos, Real.rpow_natCast, Real.rpow_natCast]
    have hR : Real.exp (((c : ℝ) * Real.log q' + (d : ℝ) * Real.log (1 - q')) + a1 * (t - q')) =
        q' ^ c * (1 - q') ^ d * Real.exp (a1 * (t - q')) := by
      rw [Real.exp_add, Real.exp_add, mul_comm (c : ℝ), mul_comm (d : ℝ),
          ← Real.rpow_def_of_pos hqp_pos, ← Real.rpow_def_of_pos h1qp_pos,
          Real.rpow_natCast, Real.rpow_natCast]
    linarith [hexp, hL, hR]
  let coeff : ℝ := (w : ℝ) * (Nat.choose (w - 1) c : ℝ)
  have hcoeff_nn : 0 ≤ coeff := by dsimp only [coeff]; positivity
  let Ψ : ℝ → ℝ := fun t =>
    -binLe w t c - coeff * (q' ^ c * (1 - q') ^ d) * (Real.exp (a1 * (t - q')) - 1) / a1
  have hΨ_deriv : ∀ t : ℝ, HasDerivAt Ψ
      (coeff * (t ^ c * (1 - t) ^ d - q' ^ c * (1 - q') ^ d * Real.exp (a1 * (t - q')))) t := by
    intro t
    have h1 := (binLe_hasDerivAt hcw t).neg
    have hlin : HasDerivAt (fun z : ℝ => a1 * (z - q')) a1 t := by
      have hsub := (hasDerivAt_id t).sub_const q'
      simpa using hsub.const_mul a1
    have hexp₀ : HasDerivAt (fun z : ℝ => Real.exp (a1 * (z - q')) - 1)
        (Real.exp (a1 * (t - q')) * a1) t := by
      have hc := (Real.hasDerivAt_exp (a1 * (t - q'))).comp t hlin
      convert hc.sub_const 1 using 1
      rfl
    have h2 := (hexp₀.const_mul (coeff * (q' ^ c * (1 - q') ^ d))).div_const a1
    have hsubd := h1.sub h2
    convert hsubd using 1
    dsimp only [coeff, d]
    field_simp [ha1_pos.ne']
  have hΨ_anti : AntitoneOn Ψ (Set.Icc q' q) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc q' q) ?_ ?_ ?_
    · intro t _; exact (hΨ_deriv t).continuousAt.continuousWithinAt
    · intro t _; exact (hΨ_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hΨ_deriv t).deriv]
      have htb := hlog_bound t (interior_subset ht)
      exact mul_nonpos_of_nonneg_of_nonpos hcoeff_nn (by linarith)
  have hΨ_le := hΨ_anti ⟨le_rfl, hqp_lt_q.le⟩ ⟨hqp_lt_q.le, le_rfl⟩ hqp_lt_q.le
  have hint_le : binLe w q' c - binLe w q c ≤
      coeff * (q' ^ c * (1 - q') ^ d) * (Real.exp (a1 * (q - q')) - 1) / a1 := by
    dsimp only [Ψ] at hΨ_le
    simp only [sub_self, mul_zero, Real.exp_zero, zero_div, sub_zero] at hΨ_le
    linarith
  have hsucc := binLe_succ_eq hcw q'
  have hch_rel : (w : ℝ) * (Nat.choose (w - 1) c : ℝ) =
      (Nat.choose w c : ℝ) * ((w : ℝ) - (c : ℝ)) := by
    rw [← Nat.cast_sub hcw.le]
    exact_mod_cast (nat_choose_mul_sub hcw.le).symm
  have hrhs_rew : q' * (Nat.choose w c : ℝ) * q' ^ c * (1 - q') ^ (w - c) =
      coeff * (q' ^ c * (1 - q') ^ d) * (q' * (1 - q') / ((w : ℝ) - (c : ℝ))) := by
    dsimp only [coeff, d]
    rw [hch_rel, show w - c = (w - 1 - c) + 1 by omega, pow_succ]
    field_simp [hwc_pos.ne']
  let t0 : ℝ := a1 * (q - q')
  have ht0_eq : t0 = 2 * (c : ℝ) / ((w : ℝ) * ((w : ℝ) + 1 - (c : ℝ))) := by
    dsimp only [t0, a1, q, q']
    have hden : (w : ℝ) + 1 - (c : ℝ) ≠ 0 := by linarith
    field_simp [hw_pos.ne', hw1_pos.ne', hden]
    ring
  have ht0_nn : 0 ≤ t0 := by dsimp only [t0]; positivity
  have ht0_le1 : t0 ≤ 1 := by
    have hden_pos : 0 < (w : ℝ) + 1 - (c : ℝ) := by linarith
    rw [ht0_eq, div_le_one (mul_pos hw_pos hden_pos)]
    have hcw_r : (c : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hcw
    nlinarith
  have hexp_t0 := exp_sub_one_le_div_one_sub_half ht0_nn ht0_le1
  have hdiv_eq : t0 / (1 - t0 / 2) = a1 * (q' * (1 - q') / ((w : ℝ) - (c : ℝ))) := by
    rw [ht0_eq]
    dsimp only [a1, q']
    have hden1 : (w : ℝ) + 1 - (c : ℝ) ≠ 0 := by linarith
    have hden2 : (w : ℝ) * ((w : ℝ) + 1 - (c : ℝ)) - (c : ℝ) ≠ 0 := by
      have hcw_r : (c : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hcw
      nlinarith
    field_simp [hw_pos.ne', hw1_pos.ne', hden1, hwc_pos.ne', hden2]
    ring
  have hexp_div : (Real.exp (a1 * (q - q')) - 1) / a1 ≤ q' * (1 - q') / ((w : ℝ) - (c : ℝ)) := by
    rw [div_le_iff₀ ha1_pos, mul_comm _ a1, ← hdiv_eq]
    exact hexp_t0
  have hcomb : binLe w q' c - binLe w q c ≤
      q' * (Nat.choose w c : ℝ) * q' ^ c * (1 - q') ^ (w - c) := by
    rw [hrhs_rew]
    refine le_trans hint_le ?_
    have hpow_nn : 0 ≤ coeff * (q' ^ c * (1 - q') ^ d) := by
      have : 0 ≤ q' ^ c * (1 - q') ^ d := by positivity
      exact mul_nonneg hcoeff_nn this
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hexp_div hpow_nn
  change binLe (w + 1) q' c - binLe w q c ≤ 0
  linarith [hsucc, hcomb]

/-- Left-endpoint inequality `g w c (c + 1) ≥ 0`
(`binLe (w+1) ((c+1)/(w+1)) c ≥ binLe w ((c+1)/w) c`) for `0 ≤ c < w`. -/
theorem g_c_at_c_succ_nonneg {w c : Nat} (hcw : c < w) :
    0 ≤ binLe (w + 1) (((c : ℝ) + 1) / ((w : ℝ) + 1)) c -
      binLe w (((c : ℝ) + 1) / (w : ℝ)) c := by
  by_cases hcw_top : c + 1 = w
  · have hq1 : ((c : ℝ) + 1) / (w : ℝ) = 1 := by
      have hw : (w : ℝ) = (c : ℝ) + 1 := by exact_mod_cast hcw_top.symm
      rw [hw, div_self (by positivity)]
    rw [hq1, binLe_one_of_lt hcw, sub_zero]
    refine binLe_nonneg (by positivity) ?_
    rw [div_le_one (by positivity)]
    have : (c : ℝ) + 1 ≤ (w : ℝ) + 1 := by linarith [show (c : ℝ) ≤ (w : ℝ) by exact_mod_cast hcw.le]
    exact this
  · have hc2 : c + 2 ≤ w := by omega
    let d := w - 1 - c
    have hd1 : 1 ≤ d := by omega
    let q' : ℝ := ((c : ℝ) + 1) / ((w : ℝ) + 1)
    let q : ℝ := ((c : ℝ) + 1) / (w : ℝ)
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hw1_pos : (0 : ℝ) < (w : ℝ) + 1 := by positivity
    have hwc_pos : (0 : ℝ) < (w : ℝ) - (c : ℝ) := by
      have : (c : ℝ) < (w : ℝ) := by exact_mod_cast hcw
      linarith
    have hqp_pos : 0 < q' := by dsimp only [q']; positivity
    have hq_lt1 : q < 1 := by
      dsimp only [q]
      rw [div_lt_one hw_pos]
      exact_mod_cast (by omega : c + 1 < w)
    have hqp_lt_q : q' < q := by
      dsimp only [q', q]
      rw [div_lt_div_iff₀ hw1_pos hw_pos]
      nlinarith [show (0 : ℝ) < (c : ℝ) + 1 by positivity]
    have h1qp_pos : 0 < 1 - q' := by linarith
    have h1q_pos : 0 < 1 - q := by linarith
    let M_lo : ℝ := min (q' ^ c * (1 - q') ^ d) (q ^ c * (1 - q) ^ d)
    have hM_le : ∀ t ∈ Set.Icc q' q, M_lo ≤ t ^ c * (1 - t) ^ d := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hqp_pos ht.1
      have h1t_pos : 0 < 1 - t := by linarith [ht.2, hq_lt1]
      rcases eq_or_lt_of_le (Nat.zero_le c) with rfl | hc_pos_nat
      · have h1_anti : 1 - q ≤ 1 - t := by linarith [ht.2]
        have hpow : (1 - q) ^ (w - 1) ≤ (1 - t) ^ (w - 1) :=
          pow_le_pow_left₀ h1q_pos.le h1_anti (w - 1)
        have hm_eq : q ^ 0 * (1 - q) ^ d = (1 - q) ^ (w - 1) := by simp [d]
        have ht_eq : t ^ 0 * (1 - t) ^ d = (1 - t) ^ (w - 1) := by simp [d]
        rw [ht_eq]
        exact le_trans (min_le_right _ _) (by rw [hm_eq]; exact hpow)
      · let φ : ℝ → ℝ := fun y => (c : ℝ) * Real.log y + (d : ℝ) * Real.log (1 - y)
        let dφ : ℝ → ℝ := fun y => (c : ℝ) / y - (d : ℝ) / (1 - y)
        have hφ_deriv : ∀ y ∈ Set.Ioo 0 1, HasDerivAt φ (dφ y) y := by
          intro y hy
          have h1 : HasDerivAt (fun z : ℝ => (c : ℝ) * Real.log z) ((c : ℝ) / y) y := by
            convert (Real.hasDerivAt_log hy.1.ne').const_mul (c : ℝ) using 1
            ring
          have h2 : HasDerivAt (fun z : ℝ => (d : ℝ) * Real.log (1 - z)) (-(d : ℝ) / (1 - y)) y := by
            have hs : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by
              simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
            have h1y : 1 - y ≠ 0 := by linarith [hy.2]
            have hl := (Real.hasDerivAt_log h1y).comp y hs
            convert hl.const_mul (d : ℝ) using 1
            · funext z; simp
            · ring
          convert h1.add h2 using 1
          dsimp only [dφ]; ring
        have hdφ_anti : ∀ y₁ y₂ : ℝ, 0 < y₁ → y₁ ≤ y₂ → y₂ < 1 → dφ y₂ ≤ dφ y₁ := by
          intro y₁ y₂ hy1 hy12 hy2
          dsimp only [dφ]
          have h1 : (c : ℝ) / y₂ ≤ (c : ℝ) / y₁ :=
            div_le_div_of_nonneg_left (by positivity) hy1 hy12
          have h2 : (d : ℝ) / (1 - y₁) ≤ (d : ℝ) / (1 - y₂) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
          linarith
        have hφ_mono_on : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
            (∀ y ∈ Set.Ioo a b, 0 ≤ dφ y) → φ a ≤ φ b := by
          intro a b ha hab hb hd0
          rcases hab.eq_or_lt with rfl | hlt
          · exact le_rfl
          · have hmono : MonotoneOn φ (Set.Icc a b) := by
              refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
              · intro y hy
                have hy' : y ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le ha hy.1, lt_of_le_of_lt hy.2 hb⟩
                exact (hφ_deriv y hy').continuousAt.continuousWithinAt
              · intro y hy
                rw [interior_Icc] at hy
                have hy' : y ∈ Set.Ioo 0 1 := ⟨lt_trans ha hy.1, lt_trans hy.2 hb⟩
                exact (hφ_deriv y hy').differentiableAt.differentiableWithinAt
              · intro y hy
                rw [interior_Icc] at hy
                have hy' : y ∈ Set.Ioo 0 1 := ⟨lt_trans ha hy.1, lt_trans hy.2 hb⟩
                rw [(hφ_deriv y hy').deriv]
                exact hd0 y hy
            exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
        have hφ_anti_on : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
            (∀ y ∈ Set.Ioo a b, dφ y ≤ 0) → φ b ≤ φ a := by
          intro a b ha hab hb hd0
          rcases hab.eq_or_lt with rfl | hlt
          · exact le_rfl
          · have hanti : AntitoneOn φ (Set.Icc a b) := by
              refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
              · intro y hy
                have hy' : y ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le ha hy.1, lt_of_le_of_lt hy.2 hb⟩
                exact (hφ_deriv y hy').continuousAt.continuousWithinAt
              · intro y hy
                rw [interior_Icc] at hy
                have hy' : y ∈ Set.Ioo 0 1 := ⟨lt_trans ha hy.1, lt_trans hy.2 hb⟩
                exact (hφ_deriv y hy').differentiableAt.differentiableWithinAt
              · intro y hy
                rw [interior_Icc] at hy
                have hy' : y ∈ Set.Ioo 0 1 := ⟨lt_trans ha hy.1, lt_trans hy.2 hb⟩
                rw [(hφ_deriv y hy').deriv]
                exact hd0 y hy
            exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
        have hmin_φ : min (φ q') (φ q) ≤ φ t := by
          by_cases hq_nonneg : 0 ≤ dφ q
          · have hlo : φ q' ≤ φ t := hφ_mono_on q' t hqp_pos ht.1 (lt_of_le_of_lt ht.2 hq_lt1)
              fun y hy => le_trans hq_nonneg (hdφ_anti y q (lt_trans hqp_pos hy.1)
                (le_trans hy.2.le ht.2) hq_lt1)
            exact le_trans (min_le_left _ _) hlo
          · by_cases hqp_nonpos : dφ q' ≤ 0
            · have hlo : φ q ≤ φ t := hφ_anti_on t q ht_pos ht.2 hq_lt1 fun y hy =>
                le_trans (hdφ_anti q' y hqp_pos (le_trans ht.1 hy.1.le)
                  (lt_trans hy.2 hq_lt1)) hqp_nonpos
              exact le_trans (min_le_right _ _) hlo
            · have hq_neg : dφ q < 0 := lt_of_not_ge hq_nonneg
              have hqp_pos_d : 0 < dφ q' := lt_of_not_ge hqp_nonpos
              let tm : ℝ := (c : ℝ) / ((c : ℝ) + (d : ℝ))
              have hcd_pos : (0 : ℝ) < (c : ℝ) + (d : ℝ) := by
                have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos_nat
                positivity
              have htm_d : dφ tm = 0 := by
                dsimp only [dφ, tm]
                have h1tm : 1 - (c : ℝ) / ((c : ℝ) + (d : ℝ)) = (d : ℝ) / ((c : ℝ) + (d : ℝ)) := by
                  field_simp [hcd_pos.ne']; ring
                have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
                have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
                rw [h1tm]
                field_simp [hcd_pos.ne', hc_ne, hd_ne]
                ring
              have htm_gt : q' < tm := by
                dsimp only [dφ] at hqp_pos_d
                have : (c : ℝ) * (1 - q') > (d : ℝ) * q' := by
                  rw [sub_pos, div_lt_div_iff₀ h1qp_pos hqp_pos] at hqp_pos_d
                  linarith
                dsimp only [tm]
                rw [lt_div_iff₀ hcd_pos]
                linarith
              have htm_lt : tm < q := by
                have hq_pos' : 0 < q := lt_trans hqp_pos hqp_lt_q
                dsimp only [dφ] at hq_neg
                have : (c : ℝ) * (1 - q) < (d : ℝ) * q := by
                  rw [sub_neg, div_lt_div_iff₀ hq_pos' h1q_pos] at hq_neg
                  linarith
                dsimp only [tm]
                rw [div_lt_iff₀ hcd_pos]
                linarith
              rcases le_total t tm with hle_m | hge_m
              · have hlo : φ q' ≤ φ t := hφ_mono_on q' t hqp_pos ht.1
                    (lt_trans (lt_of_le_of_lt hle_m htm_lt) hq_lt1) fun y hy => by
                  rw [← htm_d]
                  exact hdφ_anti y tm (lt_trans hqp_pos hy.1) (le_trans hy.2.le hle_m)
                    (lt_trans htm_lt hq_lt1)
                exact le_trans (min_le_left _ _) hlo
              · have hlo : φ q ≤ φ t := hφ_anti_on t q ht_pos ht.2 hq_lt1 fun y hy => by
                  rw [← htm_d]
                  exact hdφ_anti tm y (lt_trans hqp_pos htm_gt) (le_trans hge_m hy.1.le)
                    (lt_trans hy.2 hq_lt1)
                exact le_trans (min_le_right _ _) hlo
        have hexp := Real.exp_le_exp.mpr hmin_φ
        have hEq : ∀ y : ℝ, 0 < y → y < 1 →
            Real.exp (φ y) = y ^ c * (1 - y) ^ d := by
          intro y hy0 hy1
          dsimp only [φ]
          rw [Real.exp_add, mul_comm (c : ℝ), mul_comm (d : ℝ), ← Real.rpow_def_of_pos hy0,
              ← Real.rpow_def_of_pos (sub_pos.mpr hy1), Real.rpow_natCast, Real.rpow_natCast]
        rw [hEq t ht_pos (by linarith [ht.2, hq_lt1])] at hexp
        rcases min_cases (φ q') (φ q) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin, hEq q' hqp_pos (by linarith)] at hexp
          exact le_trans (min_le_left _ _) hexp
        · rw [hmin, hEq q (by linarith [hqp_pos, hqp_lt_q]) hq_lt1] at hexp
          exact le_trans (min_le_right _ _) hexp
    let coeff : ℝ := (w : ℝ) * (Nat.choose (w - 1) c : ℝ)
    have hcoeff_nn : 0 ≤ coeff := by dsimp only [coeff]; positivity
    let Φ : ℝ → ℝ := fun t => -binLe w t c - coeff * M_lo * t
    have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (coeff * (t ^ c * (1 - t) ^ d - M_lo)) t := by
      intro t
      have h1 := (binLe_hasDerivAt hcw t).neg
      have h2 := ((hasDerivAt_id t).const_mul (coeff * M_lo))
      convert h1.sub h2 using 1
      · rfl
      · dsimp only [coeff, d]; ring
    have hΦ_mono : MonotoneOn Φ (Set.Icc q' q) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc q' q) ?_ ?_ ?_
      · intro t _; exact (hΦ_deriv t).continuousAt.continuousWithinAt
      · intro t _; exact (hΦ_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hΦ_deriv t).deriv]
        have hm := hM_le t (interior_subset ht)
        exact mul_nonneg hcoeff_nn (by linarith)
    have hΦ_le := hΦ_mono ⟨le_rfl, hqp_lt_q.le⟩ ⟨hqp_lt_q.le, le_rfl⟩ hqp_lt_q.le
    have hint_ge : coeff * M_lo * (q - q') ≤ binLe w q' c - binLe w q c := by
      dsimp only [Φ] at hΦ_le; linarith
    have hsucc := binLe_succ_eq hcw q'
    have hch_rel : (w : ℝ) * (Nat.choose (w - 1) c : ℝ) =
        (Nat.choose w c : ℝ) * ((w : ℝ) - (c : ℝ)) := by
      rw [← Nat.cast_sub hcw.le]
      exact_mod_cast (nat_choose_mul_sub hcw.le).symm
    have hrhs_rew : q' * (Nat.choose w c : ℝ) * q' ^ c * (1 - q') ^ (w - c) =
        coeff * (q' ^ c * (1 - q') ^ d) * (q' * (1 - q') / ((w : ℝ) - (c : ℝ))) := by
      dsimp only [coeff, d]
      rw [hch_rel, show w - c = (w - 1 - c) + 1 by omega, pow_succ]
      field_simp [hwc_pos.ne']
    have hlen_ge : q' * (1 - q') / ((w : ℝ) - (c : ℝ)) ≤ q - q' := by
      dsimp only [q', q]
      have h1 : q' * (1 - q') / ((w : ℝ) - (c : ℝ)) = ((c : ℝ) + 1) / ((w : ℝ) + 1) ^ 2 := by
        dsimp only [q']
        field_simp [hw1_pos.ne', hwc_pos.ne']
        ring
      have h2 : q - q' = ((c : ℝ) + 1) / ((w : ℝ) * ((w : ℝ) + 1)) := by
        dsimp only [q', q]
        field_simp [hw_pos.ne', hw1_pos.ne']
        ring
      rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) < (c : ℝ) + 1 by positivity]
    have hbranch : (q' ^ c * (1 - q') ^ d) * (q' * (1 - q') / ((w : ℝ) - (c : ℝ))) ≤
        M_lo * (q - q') := by
      rcases min_cases (q' ^ c * (1 - q') ^ d) (q ^ c * (1 - q) ^ d) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · have hm : M_lo = q' ^ c * (1 - q') ^ d := hmin
        rw [hm]
        exact mul_le_mul_of_nonneg_left hlen_ge (by positivity)
      · have hm : M_lo = q ^ c * (1 - q) ^ d := hmin
        rw [hm]
        have hpow_mono := one_add_inv_pow_mono hd1 (by omega : d ≤ w)
        have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
        have hratio : ((q' ^ c * (1 - q') ^ d) * (q' * (1 - q') / ((w : ℝ) - (c : ℝ)))) ≤
            (q ^ c * (1 - q) ^ d) * (q - q') := by
          have h1d_eq : (1 + 1 / (d : ℝ)) ^ d =
              ((w : ℝ) - (c : ℝ)) ^ d / ((w : ℝ) - (c : ℝ) - 1) ^ d := by
            have hdw : (d : ℝ) = (w : ℝ) - 1 - (c : ℝ) := by
              dsimp only [d]
              rw [Nat.cast_sub (by omega : c ≤ w - 1), Nat.cast_sub (by omega : 1 ≤ w),
                Nat.cast_one]
            rw [hdw, ← div_pow]
            congr 1
            have hden : (w : ℝ) - 1 - (c : ℝ) ≠ 0 := by
              have : (c : ℝ) + 2 ≤ (w : ℝ) := by exact_mod_cast hc2
              linarith
            have hden1 : (w : ℝ) - (c : ℝ) - 1 ≠ 0 := by
              have : (c : ℝ) + 2 ≤ (w : ℝ) := by exact_mod_cast hc2
              linarith
            field_simp [hden, hden1]
            ring
          have h1w_eq : (1 + 1 / (w : ℝ)) ^ w = ((w : ℝ) + 1) ^ w / (w : ℝ) ^ w := by
            rw [← div_pow]; congr 1; field_simp [hw_pos.ne']
          have h1wc_pos : 0 < (w : ℝ) - (c : ℝ) - 1 := by
            have : (c : ℝ) + 2 ≤ (w : ℝ) := by exact_mod_cast hc2
            linarith
          rw [h1d_eq, h1w_eq, div_le_div_iff₀ (pow_pos h1wc_pos _) (pow_pos hw_pos _)] at hpow_mono
          have hnum : (q' ^ c * (1 - q') ^ d) * (q' * (1 - q') / ((w : ℝ) - (c : ℝ))) =
              ((c : ℝ) + 1) ^ (c + 1) * ((w : ℝ) - (c : ℝ)) ^ d / ((w : ℝ) + 1) ^ (w + 1) := by
            dsimp only [q']
            have h1 : 1 - ((c : ℝ) + 1) / ((w : ℝ) + 1) = ((w : ℝ) - (c : ℝ)) / ((w : ℝ) + 1) := by
              field_simp [hw1_pos.ne']; ring
            rw [h1, div_pow, div_pow]
            have hpow_w : ((w : ℝ) + 1) ^ c * ((w : ℝ) + 1) ^ d * ((w : ℝ) + 1) ^ 2 =
                ((w : ℝ) + 1) ^ (w + 1) := by
              have hw_pow2 : c + d + 2 = w + 1 := by omega
              rw [← hw_pow2]; ring
            have hden1 : (w : ℝ) + 1 ≠ 0 := hw1_pos.ne'
            have hpow_c : ((c : ℝ) + 1) ^ c * ((c : ℝ) + 1) = ((c : ℝ) + 1) ^ (c + 1) := by ring
            have hpow_d : ((w : ℝ) - (c : ℝ)) ^ d * ((w : ℝ) - (c : ℝ)) / ((w : ℝ) - (c : ℝ)) =
                ((w : ℝ) - (c : ℝ)) ^ d := by
              field_simp [hwc_pos.ne']
            calc ((((c : ℝ) + 1) ^ c / ((w : ℝ) + 1) ^ c) *
                    (((w : ℝ) - (c : ℝ)) ^ d / ((w : ℝ) + 1) ^ d)) *
                    (((c : ℝ) + 1) / ((w : ℝ) + 1) * (((w : ℝ) - (c : ℝ)) / ((w : ℝ) + 1)) /
                      ((w : ℝ) - (c : ℝ)))
                = (((c : ℝ) + 1) ^ c * ((c : ℝ) + 1)) *
                    (((w : ℝ) - (c : ℝ)) ^ d * ((w : ℝ) - (c : ℝ)) / ((w : ℝ) - (c : ℝ))) /
                    (((w : ℝ) + 1) ^ c * ((w : ℝ) + 1) ^ d * ((w : ℝ) + 1) ^ 2) := by
                  field_simp [hden1, hwc_pos.ne']
              _ = ((c : ℝ) + 1) ^ (c + 1) * ((w : ℝ) - (c : ℝ)) ^ d /
                    ((w : ℝ) + 1) ^ (w + 1) := by rw [hpow_c, hpow_d, hpow_w]
          have hden_rhs : (q ^ c * (1 - q) ^ d) * (q - q') =
              ((c : ℝ) + 1) ^ (c + 1) * ((w : ℝ) - (c : ℝ) - 1) ^ d /
                ((w : ℝ) ^ w * ((w : ℝ) + 1)) := by
            dsimp only [q, q']
            have h1 : 1 - ((c : ℝ) + 1) / (w : ℝ) = ((w : ℝ) - (c : ℝ) - 1) / (w : ℝ) := by
              field_simp [hw_pos.ne']; ring
            have hq_diff : ((c : ℝ) + 1) / (w : ℝ) - ((c : ℝ) + 1) / ((w : ℝ) + 1) =
                ((c : ℝ) + 1) / ((w : ℝ) * ((w : ℝ) + 1)) := by
              field_simp [hw_pos.ne', hw1_pos.ne']; ring
            rw [h1, hq_diff, div_pow, div_pow]
            have hpow_w : (w : ℝ) ^ c * (w : ℝ) ^ d * ((w : ℝ) * ((w : ℝ) + 1)) =
                (w : ℝ) ^ w * ((w : ℝ) + 1) := by
              have hw_pow : c + d + 1 = w := by omega
              calc (w : ℝ) ^ c * (w : ℝ) ^ d * ((w : ℝ) * ((w : ℝ) + 1))
                  = (w : ℝ) ^ (c + d + 1) * ((w : ℝ) + 1) := by ring
                _ = (w : ℝ) ^ w * ((w : ℝ) + 1) := by rw [hw_pow]
            have hpow_c : ((c : ℝ) + 1) ^ c * ((c : ℝ) + 1) = ((c : ℝ) + 1) ^ (c + 1) := by ring
            calc ((((c : ℝ) + 1) ^ c / (w : ℝ) ^ c) *
                    (((w : ℝ) - (c : ℝ) - 1) ^ d / (w : ℝ) ^ d)) *
                    (((c : ℝ) + 1) / ((w : ℝ) * ((w : ℝ) + 1)))
                = (((c : ℝ) + 1) ^ c * ((c : ℝ) + 1)) * ((w : ℝ) - (c : ℝ) - 1) ^ d /
                    ((w : ℝ) ^ c * (w : ℝ) ^ d * ((w : ℝ) * ((w : ℝ) + 1))) := by
                  field_simp [hw_pos.ne', hw1_pos.ne']
              _ = ((c : ℝ) + 1) ^ (c + 1) * ((w : ℝ) - (c : ℝ) - 1) ^ d /
                    ((w : ℝ) ^ w * ((w : ℝ) + 1)) := by rw [hpow_c, hpow_w]
          rw [hnum, hden_rhs, div_le_div_iff₀ (pow_pos hw1_pos _)
            (mul_pos (pow_pos hw_pos _) hw1_pos)]
          calc ((c : ℝ) + 1) ^ (c + 1) * ((w : ℝ) - (c : ℝ)) ^ d * ((w : ℝ) ^ w * ((w : ℝ) + 1))
              = ((c : ℝ) + 1) ^ (c + 1) * ((w : ℝ) + 1) * (((w : ℝ) - (c : ℝ)) ^ d * (w : ℝ) ^ w) := by
                ring
            _ ≤ ((c : ℝ) + 1) ^ (c + 1) * ((w : ℝ) + 1) *
                  (((w : ℝ) + 1) ^ w * ((w : ℝ) - (c : ℝ) - 1) ^ d) := by
                refine mul_le_mul_of_nonneg_left hpow_mono ?_
                positivity
            _ = ((c : ℝ) + 1) ^ (c + 1) * ((w : ℝ) - (c : ℝ) - 1) ^ d *
                  ((w : ℝ) + 1) ^ (w + 1) := by
                rw [pow_succ ((w : ℝ) + 1) w]; ring
        exact hratio
    have hcomb : coeff * (q' ^ c * (1 - q') ^ d) * (q' * (1 - q') / ((w : ℝ) - (c : ℝ))) ≤
        binLe w q' c - binLe w q c := by
      calc coeff * (q' ^ c * (1 - q') ^ d) * (q' * (1 - q') / ((w : ℝ) - (c : ℝ)))
          = coeff * ((q' ^ c * (1 - q') ^ d) * (q' * (1 - q') / ((w : ℝ) - (c : ℝ)))) := by ring
        _ ≤ coeff * (M_lo * (q - q')) := mul_le_mul_of_nonneg_left hbranch hcoeff_nn
        _ = coeff * M_lo * (q - q') := by ring
        _ ≤ binLe w q' c - binLe w q c := hint_ge
    rw [hrhs_rew] at hsucc
    change 0 ≤ binLe (w + 1) q' c - binLe w q c
    linarith [hsucc, hcomb]

private theorem g_hasDerivAt {w c : Nat} (hcw : c < w) (lam : ℝ) :
    HasDerivAt (fun t => binLe (w + 1) (t / ((w : ℝ) + 1)) c - binLe w (t / (w : ℝ)) c)
      ((Nat.choose (w - 1) c : ℝ) * (lam / (w : ℝ)) ^ c * (1 - lam / (w : ℝ)) ^ (w - 1 - c) -
        (Nat.choose w c : ℝ) * (lam / ((w : ℝ) + 1)) ^ c *
          (1 - lam / ((w : ℝ) + 1)) ^ (w - c)) lam := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hw1_pos : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hd1 : HasDerivAt (fun t => binLe (w + 1) (t / ((w : ℝ) + 1)) c)
      (-((w : ℝ) + 1) * (Nat.choose w c : ℝ) * (lam / ((w : ℝ) + 1)) ^ c *
        (1 - lam / ((w : ℝ) + 1)) ^ (w - c) * (1 / ((w : ℝ) + 1))) lam := by
    have hcomp := (binLe_hasDerivAt (w := w + 1) (c := c) (by omega)
      (lam / ((w : ℝ) + 1))).comp lam ((hasDerivAt_id lam).div_const ((w : ℝ) + 1))
    convert hcomp using 1
    · funext t; simp
    · simp [Nat.add_sub_cancel]
  have hd2 : HasDerivAt (fun t => binLe w (t / (w : ℝ)) c)
      (-(w : ℝ) * (Nat.choose (w - 1) c : ℝ) * (lam / (w : ℝ)) ^ c *
        (1 - lam / (w : ℝ)) ^ (w - 1 - c) * (1 / (w : ℝ))) lam := by
    have hcomp := (binLe_hasDerivAt hcw (lam / (w : ℝ))).comp lam
      ((hasDerivAt_id lam).div_const (w : ℝ))
    convert hcomp using 1
    · funext t; simp
  convert hd1.sub hd2 using 1
  field_simp [hw_pos.ne', hw1_pos.ne']
  ring

private theorem log_ratio_deriv_antitone {w c : Nat} (hcw : c < w) :
    let ψ : ℝ → ℝ := fun t =>
      Real.log ((w : ℝ) / ((w : ℝ) - (c : ℝ))) +
        (c : ℝ) * Real.log ((w : ℝ) / ((w : ℝ) + 1)) +
        ((w : ℝ) - (c : ℝ)) * Real.log (((w : ℝ) + 1 - t) / ((w : ℝ) + 1)) -
        ((w - 1 - c : Nat) : ℝ) * Real.log (((w : ℝ) - t) / (w : ℝ))
    (∀ t ∈ Set.Ico (0 : ℝ) (w : ℝ),
      HasDerivAt ψ ((t - ((c : ℝ) + 1)) / (((w : ℝ) + 1 - t) * ((w : ℝ) - t))) t) ∧
    (∀ t, 0 < t → t < (w : ℝ) →
      (Nat.choose w c : ℝ) * (t / ((w : ℝ) + 1)) ^ c * (1 - t / ((w : ℝ) + 1)) ^ (w - c) =
        ((Nat.choose (w - 1) c : ℝ) * (t / (w : ℝ)) ^ c * (1 - t / (w : ℝ)) ^ (w - 1 - c)) *
          Real.exp (ψ t)) := by
  intro ψ
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hw1_pos : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hwc_pos : (0 : ℝ) < (w : ℝ) - (c : ℝ) := by
    have : (c : ℝ) < (w : ℝ) := by exact_mod_cast hcw
    linarith
  have hd_cast : ((w - 1 - c : Nat) : ℝ) = (w : ℝ) - 1 - (c : ℝ) := by
    rw [Nat.cast_sub (by omega : c ≤ w - 1), Nat.cast_sub (by omega : 1 ≤ w)]
    ring
  constructor
  · intro t ht
    have hwt_pos : 0 < (w : ℝ) - t := by linarith [ht.2]
    have hw1t_pos : 0 < (w : ℝ) + 1 - t := by linarith [ht.2]
    have ha1 : HasDerivAt (fun z : ℝ => ((w : ℝ) + 1 - z) / ((w : ℝ) + 1))
        (-1 / ((w : ℝ) + 1)) t := by
      have hsub : HasDerivAt (fun z : ℝ => (w : ℝ) + 1 - z) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub ((w : ℝ) + 1)
      simpa using hsub.div_const ((w : ℝ) + 1)
    have hl1 := (Real.hasDerivAt_log (div_pos hw1t_pos hw1_pos).ne').comp t ha1
    have hterm1 : HasDerivAt (fun z : ℝ => ((w : ℝ) - (c : ℝ)) *
          Real.log (((w : ℝ) + 1 - z) / ((w : ℝ) + 1)))
        (-((w : ℝ) - (c : ℝ)) / ((w : ℝ) + 1 - t)) t := by
      convert hl1.const_mul ((w : ℝ) - (c : ℝ)) using 1
      · funext z; simp
      · field_simp [hw1t_pos.ne', hw1_pos.ne']
    have ha2 : HasDerivAt (fun z : ℝ => ((w : ℝ) - z) / (w : ℝ)) (-1 / (w : ℝ)) t := by
      have hsub : HasDerivAt (fun z : ℝ => (w : ℝ) - z) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (w : ℝ)
      simpa using hsub.div_const (w : ℝ)
    have hl2 := (Real.hasDerivAt_log (div_pos hwt_pos hw_pos).ne').comp t ha2
    have hterm2 : HasDerivAt (fun z : ℝ => ((w - 1 - c : Nat) : ℝ) *
          Real.log (((w : ℝ) - z) / (w : ℝ)))
        (-((w - 1 - c : Nat) : ℝ) / ((w : ℝ) - t)) t := by
      convert hl2.const_mul ((w - 1 - c : Nat) : ℝ) using 1
      · funext z; simp
      · field_simp [hwt_pos.ne', hw_pos.ne']
    have hfull := (hterm1.const_add (Real.log ((w : ℝ) / ((w : ℝ) - (c : ℝ))) +
      (c : ℝ) * Real.log ((w : ℝ) / ((w : ℝ) + 1)))).sub hterm2
    convert hfull using 1
    rw [hd_cast]
    field_simp [hw1t_pos.ne', hwt_pos.ne']
    ring
  · intro t ht0 htw
    have hwt_pos : 0 < (w : ℝ) - t := by linarith
    have hw1t_pos : 0 < (w : ℝ) + 1 - t := by linarith
    have hch_rel : (Nat.choose w c : ℝ) =
        ((w : ℝ) / ((w : ℝ) - (c : ℝ))) * (Nat.choose (w - 1) c : ℝ) := by
      have hnat : Nat.choose w c * (w - c) = w * Nat.choose (w - 1) c := nat_choose_mul_sub hcw.le
      have hr : (Nat.choose w c : ℝ) * ((w : ℝ) - (c : ℝ)) =
          (w : ℝ) * (Nat.choose (w - 1) c : ℝ) := by
        rw [← Nat.cast_sub hcw.le]
        exact_mod_cast hnat
      rw [div_mul_eq_mul_div, eq_div_iff hwc_pos.ne']
      linarith
    have hexp : Real.exp (ψ t) = ((w : ℝ) / ((w : ℝ) - (c : ℝ))) *
        ((w : ℝ) / ((w : ℝ) + 1)) ^ c *
        (((w : ℝ) + 1 - t) / ((w : ℝ) + 1)) ^ (w - c) /
        (((w : ℝ) - t) / (w : ℝ)) ^ (w - 1 - c) := by
      dsimp only [ψ]
      have hwc_cast : ((w : ℝ) - (c : ℝ)) = ((w - c : Nat) : ℝ) := by
        rw [Nat.cast_sub hcw.le]
      rw [Real.exp_sub, Real.exp_add, Real.exp_add,
          Real.exp_log (div_pos hw_pos hwc_pos),
          mul_comm (c : ℝ), mul_comm ((w : ℝ) - (c : ℝ)), mul_comm ((w - 1 - c : Nat) : ℝ),
          ← Real.rpow_def_of_pos (div_pos hw_pos hw1_pos),
          ← Real.rpow_def_of_pos (div_pos hw1t_pos hw1_pos),
          ← Real.rpow_def_of_pos (div_pos hwt_pos hw_pos),
          hwc_cast,
          Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    rw [hexp, hch_rel]
    have h1 : 1 - t / ((w : ℝ) + 1) = ((w : ℝ) + 1 - t) / ((w : ℝ) + 1) := by
      field_simp [hw1_pos.ne']
    have h2 : 1 - t / (w : ℝ) = ((w : ℝ) - t) / (w : ℝ) := by
      field_simp [hw_pos.ne']
    rw [h1, h2]
    have hpow_c : (t / ((w : ℝ) + 1)) ^ c =
        (t / (w : ℝ)) ^ c * ((w : ℝ) / ((w : ℝ) + 1)) ^ c := by
      rw [← mul_pow]; congr 1; field_simp [hw_pos.ne', hw1_pos.ne']
    rw [hpow_c]
    have hden_pos : 0 < (((w : ℝ) - t) / (w : ℝ)) ^ (w - 1 - c) :=
      pow_pos (div_pos hwt_pos hw_pos) _
    field_simp [hden_pos.ne', hwc_pos.ne']

private theorem binLe_zero (w c : Nat) : binLe w 0 c = 1 := by
  unfold binLe
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos c)) h0

/-- Left-tail monotonicity (`0 ≤ λ ≤ c`): `binLe (w+1) (λ/(w+1)) c ≤ binLe w (λ/w) c`. -/
theorem g_c_nonpos_on_Icc {w c : Nat} (hc1 : 1 ≤ c) (hcw : c < w) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlamc : lam ≤ (c : ℝ)) :
    binLe (w + 1) (lam / ((w : ℝ) + 1)) c - binLe w (lam / (w : ℝ)) c ≤ 0 := by
  let g : ℝ → ℝ := fun t => binLe (w + 1) (t / ((w : ℝ) + 1)) c - binLe w (t / (w : ℝ)) c
  have hg0 : g 0 = 0 := by simp [g, zero_div, binLe_zero]
  have hgc : g (c : ℝ) ≤ 0 := g_c_at_c_nonpos hc1 hcw
  rcases hlam0.eq_or_lt with rfl | hlam_pos
  · linarith [hg0]
  rcases hlamc.eq_or_lt with rfl | hlam_lt
  · exact hgc
  by_contra hgt
  have hlam_gt : 0 < g lam := lt_of_not_ge hgt
  obtain ⟨ξ1, hξ1_mem, hξ1_slope⟩ := exists_hasDerivAt_eq_slope g (fun t => _)
    hlam_pos (fun t _ => (g_hasDerivAt hcw t).continuousAt.continuousWithinAt)
    (fun t _ => g_hasDerivAt hcw t)
  obtain ⟨ξ2, hξ2_mem, hξ2_slope⟩ := exists_hasDerivAt_eq_slope g (fun t => _)
    hlam_lt (fun t _ => (g_hasDerivAt hcw t).continuousAt.continuousWithinAt)
    (fun t _ => g_hasDerivAt hcw t)
  have hd_pos : 0 < (g lam - g 0) / (lam - 0) := by rw [hg0]; positivity
  have hd_neg : (g (c : ℝ) - g lam) / ((c : ℝ) - lam) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [← hξ1_slope] at hd_pos
  rw [← hξ2_slope] at hd_neg
  obtain ⟨hψ_deriv, hψ_rel⟩ := log_ratio_deriv_antitone hcw
  set ψ : ℝ → ℝ := fun t =>
    Real.log ((w : ℝ) / ((w : ℝ) - (c : ℝ))) +
      (c : ℝ) * Real.log ((w : ℝ) / ((w : ℝ) + 1)) +
      ((w : ℝ) - (c : ℝ)) * Real.log (((w : ℝ) + 1 - t) / ((w : ℝ) + 1)) -
      ((w - 1 - c : Nat) : ℝ) * Real.log (((w : ℝ) - t) / (w : ℝ))
  have hcw_r : (c : ℝ) ≤ (w : ℝ) := by exact_mod_cast hcw.le
  have hξ1_w : ξ1 < (w : ℝ) := lt_of_lt_of_le hξ1_mem.2 (le_trans hlamc hcw_r)
  have hξ2_w : ξ2 < (w : ℝ) := lt_of_lt_of_le hξ2_mem.2 hcw_r
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hDw_pos : ∀ t : ℝ, 0 < t → t < (w : ℝ) →
      0 < (Nat.choose (w - 1) c : ℝ) * (t / (w : ℝ)) ^ c * (1 - t / (w : ℝ)) ^ (w - 1 - c) := by
    intro t ht0 htw
    have hch : 0 < (Nat.choose (w - 1) c : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h1t : 0 < 1 - t / (w : ℝ) := by rw [sub_pos, div_lt_one hw_pos]; exact htw
    positivity
  have hψ1 : ψ ξ1 < 0 := by
    have h1 := hψ_rel ξ1 hξ1_mem.1 hξ1_w
    have hDw := hDw_pos ξ1 hξ1_mem.1 hξ1_w
    rw [h1] at hd_pos
    have hexp_lt : Real.exp (ψ ξ1) < 1 := by nlinarith [hDw]
    exact Real.exp_lt_one_iff.mp hexp_lt
  have hψ2 : 0 < ψ ξ2 := by
    have h2 := hψ_rel ξ2 (lt_trans hlam_pos hξ2_mem.1) hξ2_w
    have hDw := hDw_pos ξ2 (lt_trans hlam_pos hξ2_mem.1) hξ2_w
    rw [h2] at hd_neg
    have hexp_gt : 1 < Real.exp (ψ ξ2) := by nlinarith [hDw]
    exact Real.one_lt_exp_iff.mp hexp_gt
  have hψ_anti : AntitoneOn ψ (Set.Icc 0 (c : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (c : ℝ)) ?_ ?_ ?_
    · intro t ht
      have htw : t < (w : ℝ) := lt_of_le_of_lt ht.2 (by exact_mod_cast hcw)
      exact (hψ_deriv t ⟨ht.1, htw⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htw : t < (w : ℝ) := lt_trans ht.2 (by exact_mod_cast hcw)
      exact (hψ_deriv t ⟨ht.1.le, htw⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htw : t < (w : ℝ) := lt_trans ht.2 (by exact_mod_cast hcw)
      rw [(hψ_deriv t ⟨ht.1.le, htw⟩).deriv]
      have hden_pos : 0 < ((w : ℝ) + 1 - t) * ((w : ℝ) - t) :=
        mul_pos (by linarith) (by linarith)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hden_pos.le
  have hξ_le : ξ1 ≤ ξ2 := le_trans hξ1_mem.2.le hξ2_mem.1.le
  have hξ1_Icc : ξ1 ∈ Set.Icc (0 : ℝ) (c : ℝ) :=
    ⟨hξ1_mem.1.le, le_trans hξ1_mem.2.le hlamc⟩
  have hξ2_Icc : ξ2 ∈ Set.Icc (0 : ℝ) (c : ℝ) :=
    ⟨(lt_trans hlam_pos hξ2_mem.1).le, hξ2_mem.2.le⟩
  linarith [hψ_anti hξ1_Icc hξ2_Icc hξ_le, hψ1, hψ2]

/-- Right-tail monotonicity (`c + 1 ≤ λ ≤ w`): `binLe (w+1) (λ/(w+1)) c ≥ binLe w (λ/w) c`. -/
theorem g_c_nonneg_on_Icc {w c : Nat} (hcw : c < w) {lam : ℝ}
    (hlam_lo : (c : ℝ) + 1 ≤ lam) (hlam_hi : lam ≤ (w : ℝ)) :
    0 ≤ binLe (w + 1) (lam / ((w : ℝ) + 1)) c - binLe w (lam / (w : ℝ)) c := by
  let g : ℝ → ℝ := fun t => binLe (w + 1) (t / ((w : ℝ) + 1)) c - binLe w (t / (w : ℝ)) c
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hgc1 : 0 ≤ g ((c : ℝ) + 1) := g_c_at_c_succ_nonneg hcw
  have hgw_pos : 0 < g (w : ℝ) := by
    dsimp only [g]
    rw [div_self hw_pos.ne', binLe_one_of_lt hcw, sub_zero]
    unfold binLe
    have h0_pos : 0 < (Nat.choose (w + 1) 0 : ℝ) * ((w : ℝ) / ((w : ℝ) + 1)) ^ 0 *
        (1 - (w : ℝ) / ((w : ℝ) + 1)) ^ (w + 1 - 0) := by
      have hw1_pos : (0 : ℝ) < (w : ℝ) + 1 := by positivity
      have h1_pos : 0 < 1 - (w : ℝ) / ((w : ℝ) + 1) := by
        rw [sub_pos, div_lt_one hw1_pos]; linarith
      rw [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, one_mul]
      exact pow_pos h1_pos _
    refine lt_of_lt_of_le h0_pos (Finset.single_le_sum (f := fun k =>
      (Nat.choose (w + 1) k : ℝ) * ((w : ℝ) / ((w : ℝ) + 1)) ^ k *
        (1 - (w : ℝ) / ((w : ℝ) + 1)) ^ (w + 1 - k)) ?_ (Finset.mem_range.mpr (Nat.succ_pos c)))
    intro k _
    have hw1_pos : (0 : ℝ) < (w : ℝ) + 1 := by positivity
    have h1_nn : 0 ≤ 1 - (w : ℝ) / ((w : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hw1_pos]; linarith
    positivity
  rcases hlam_lo.eq_or_lt with rfl | hlam_gt
  · exact hgc1
  rcases hlam_hi.eq_or_lt with rfl | hlam_lt
  · exact hgw_pos.le
  by_contra hlt
  have hlam_neg : g lam < 0 := lt_of_not_ge hlt
  obtain ⟨ξ1, hξ1_mem, hξ1_slope⟩ := exists_hasDerivAt_eq_slope g (fun t => _)
    hlam_gt (fun t _ => (g_hasDerivAt hcw t).continuousAt.continuousWithinAt)
    (fun t _ => g_hasDerivAt hcw t)
  obtain ⟨ξ2, hξ2_mem, hξ2_slope⟩ := exists_hasDerivAt_eq_slope g (fun t => _)
    hlam_lt (fun t _ => (g_hasDerivAt hcw t).continuousAt.continuousWithinAt)
    (fun t _ => g_hasDerivAt hcw t)
  have hd_neg : (g lam - g ((c : ℝ) + 1)) / (lam - ((c : ℝ) + 1)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hd_pos : 0 < (g (w : ℝ) - g lam) / ((w : ℝ) - lam) :=
    div_pos (by linarith) (by linarith)
  rw [← hξ1_slope] at hd_neg
  rw [← hξ2_slope] at hd_pos
  obtain ⟨hψ_deriv, hψ_rel⟩ := log_ratio_deriv_antitone hcw
  set ψ : ℝ → ℝ := fun t =>
    Real.log ((w : ℝ) / ((w : ℝ) - (c : ℝ))) +
      (c : ℝ) * Real.log ((w : ℝ) / ((w : ℝ) + 1)) +
      ((w : ℝ) - (c : ℝ)) * Real.log (((w : ℝ) + 1 - t) / ((w : ℝ) + 1)) -
      ((w - 1 - c : Nat) : ℝ) * Real.log (((w : ℝ) - t) / (w : ℝ))
  have hξ1_pos : 0 < ξ1 := lt_of_lt_of_le (by positivity) hξ1_mem.1.le
  have hξ1_w : ξ1 < (w : ℝ) := lt_of_le_of_lt hξ1_mem.2.le hlam_lt
  have hξ2_pos : 0 < ξ2 := lt_trans (lt_trans (by positivity) hlam_gt) hξ2_mem.1
  have hDw_pos : ∀ t : ℝ, 0 < t → t < (w : ℝ) →
      0 < (Nat.choose (w - 1) c : ℝ) * (t / (w : ℝ)) ^ c * (1 - t / (w : ℝ)) ^ (w - 1 - c) := by
    intro t ht0 htw
    have hch : 0 < (Nat.choose (w - 1) c : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h1t : 0 < 1 - t / (w : ℝ) := by rw [sub_pos, div_lt_one hw_pos]; exact htw
    positivity
  have hψ1 : 0 < ψ ξ1 := by
    have h1 := hψ_rel ξ1 hξ1_pos hξ1_w
    have hDw := hDw_pos ξ1 hξ1_pos hξ1_w
    rw [h1] at hd_neg
    have hexp_gt : 1 < Real.exp (ψ ξ1) := by nlinarith [hDw]
    exact Real.one_lt_exp_iff.mp hexp_gt
  have hψ2 : ψ ξ2 < 0 := by
    have h2 := hψ_rel ξ2 hξ2_pos hξ2_mem.2
    have hDw := hDw_pos ξ2 hξ2_pos hξ2_mem.2
    rw [h2] at hd_pos
    have hexp_lt : Real.exp (ψ ξ2) < 1 := by nlinarith [hDw]
    exact Real.exp_lt_one_iff.mp hexp_lt
  have hψ_mono : MonotoneOn ψ (Set.Ico ((c : ℝ) + 1) (w : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico ((c : ℝ) + 1) (w : ℝ)) ?_ ?_ ?_
    · intro t ht
      exact (hψ_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (hψ_deriv t ⟨by linarith [ht.1], ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(hψ_deriv t ⟨by linarith [ht.1], ht.2⟩).deriv]
      have hden_pos : 0 < ((w : ℝ) + 1 - t) * ((w : ℝ) - t) :=
        mul_pos (by linarith [ht.2]) (by linarith [ht.2])
      exact div_nonneg (by linarith [ht.1]) hden_pos.le
  have hξ_le : ξ1 ≤ ξ2 := le_trans hξ1_mem.2.le hξ2_mem.1.le
  have hξ1_Ico : ξ1 ∈ Set.Ico ((c : ℝ) + 1) (w : ℝ) := ⟨hξ1_mem.1.le, hξ1_w⟩
  have hξ2_Ico : ξ2 ∈ Set.Ico ((c : ℝ) + 1) (w : ℝ) :=
    ⟨(lt_trans hlam_gt hξ2_mem.1).le, hξ2_mem.2⟩
  linarith [hψ_mono hξ1_Ico hξ2_Ico hξ_le, hψ1, hψ2]

/-- Single-step interval monotonicity under `w ↦ w + 1` at fixed mean `λ ∈ (0, w)`. -/
theorem binIntervalProb_step_mono {w : Nat} (hw : 1 ≤ w) {lam : ℝ}
    (hlam0 : 0 < lam) (hlamw : lam < (w : ℝ)) {a' b' : Int}
    (ha' : (a' : ℝ) ≤ lam) (hb' : lam ≤ (b' : ℝ)) :
    binIntervalProb (w + 1) (lam / ((w : ℝ) + 1)) a' b' ≤
      binIntervalProb w (lam / (w : ℝ)) a' b' := by
  have hab : a' ≤ b' := by
    have : (a' : ℝ) ≤ (b' : ℝ) := le_trans ha' hb'
    exact_mod_cast this
  rw [binIntervalProb_eq_binLe_sub (w + 1) _ a' b' hab,
      binIntervalProb_eq_binLe_sub w _ a' b' hab]
  have h_right : (if 0 ≤ b' then binLe (w + 1) (lam / ((w : ℝ) + 1)) b'.toNat else 0) ≤
      (if 0 ≤ b' then binLe w (lam / (w : ℝ)) b'.toNat else 0) := by
    have hb_pos : 0 < b' := by
      have : (0 : ℝ) < (b' : ℝ) := lt_of_lt_of_le hlam0 hb'
      exact_mod_cast this
    simp only [hb_pos.le, ↓reduceIte]
    by_cases hbw : w ≤ b'.toNat
    · rw [binLe_eq_one_of_ge _ hbw]
      by_cases hbw1 : w + 1 ≤ b'.toNat
      · rw [binLe_eq_one_of_ge _ hbw1]
      · have hb_eq : b'.toNat = w := by omega
        rw [hb_eq]
        have h1 := binLe_eq_one_of_ge (w := w + 1) (c := w + 1) (lam / ((w : ℝ) + 1)) le_rfl
        have hbin_eq : binLe (w + 1) (lam / ((w : ℝ) + 1)) (w + 1) =
            binLe (w + 1) (lam / ((w : ℝ) + 1)) w +
              (Nat.choose (w + 1) (w + 1) : ℝ) * (lam / ((w : ℝ) + 1)) ^ (w + 1) *
                (1 - lam / ((w : ℝ) + 1)) ^ (w + 1 - (w + 1)) := by
          unfold binLe; rw [Finset.sum_range_succ]
        have h1q : 0 ≤ 1 - lam / ((w : ℝ) + 1) := by
          rw [sub_nonneg, div_le_one (by positivity)]; linarith
        have hlast : 0 ≤ (Nat.choose (w + 1) (w + 1) : ℝ) * (lam / ((w : ℝ) + 1)) ^ (w + 1) *
            (1 - lam / ((w : ℝ) + 1)) ^ (w + 1 - (w + 1)) := by
          positivity
        linarith [h1, hbin_eq, hlast]
    · have hlt : b'.toNat < w := Nat.lt_of_not_le hbw
      have hc1 : 1 ≤ b'.toNat := by omega
      have hlam_c : lam ≤ (b'.toNat : ℝ) := by
        have : (b' : ℝ) = (b'.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hb_pos.le).symm
        linarith [hb']
      linarith [g_c_nonpos_on_Icc hc1 hlt hlam0.le hlam_c]
  have h_left : (if 1 ≤ a' then binLe w (lam / (w : ℝ)) (a' - 1).toNat else 0) ≤
      (if 1 ≤ a' then binLe (w + 1) (lam / ((w : ℝ) + 1)) (a' - 1).toNat else 0) := by
    by_cases ha1 : 1 ≤ a'
    · simp only [ha1, ↓reduceIte]
      let c := (a' - 1).toNat
      have hc_eq : (c : Int) + 1 = a' := by dsimp only [c]; omega
      have hc_lt : c < w := by
        have ha_lt : (a' : ℝ) < (w : ℝ) := lt_of_le_of_lt ha' hlamw
        have ha_nat : a' < (w : Int) := by exact_mod_cast ha_lt
        omega
      have hlam_lo : (c : ℝ) + 1 ≤ lam := by
        have : (c : ℝ) + 1 = (a' : ℝ) := by exact_mod_cast hc_eq
        linarith
      linarith [g_c_nonneg_on_Icc hc_lt hlam_lo hlamw.le]
    · simp [ha1]
  linarith

/-- Multi-step reduction `binIntervalProb (w + k) (lam / (w + k)) a' b' ≤ binIntervalProb w (lam / w) a' b'`
for `k` extra `0`-coordinates. -/
theorem binIntervalProb_add_zeros_le {w : Nat} (hw : 1 ≤ w) {lam : ℝ}
    (hlam0 : 0 < lam) (hlamw : lam < (w : ℝ)) {a' b' : Int}
    (ha' : (a' : ℝ) ≤ lam) (hb' : lam ≤ (b' : ℝ)) :
    ∀ k : Nat, binIntervalProb (w + k) (lam / ((w : ℝ) + (k : ℝ))) a' b' ≤
      binIntervalProb w (lam / (w : ℝ)) a' b'
  | 0 => by simp
  | k + 1 => by
      have hk_hw : 1 ≤ w + k := by omega
      have hk_lam : lam < ((w + k : Nat) : ℝ) := by
        push_cast; linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
      have hstep := binIntervalProb_step_mono hk_hw hlam0 hk_lam ha' hb'
      have ih := binIntervalProb_add_zeros_le hw hlam0 hlamw ha' hb' k
      have hcast1 : ((w + k : Nat) : ℝ) = (w : ℝ) + (k : ℝ) := by push_cast; ring
      have hcast2 : ((w + k : Nat) : ℝ) + 1 = (w : ℝ) + ((k + 1 : Nat) : ℝ) := by
        push_cast; ring
      rw [show w + (k + 1) = (w + k) + 1 by omega, ← hcast2]
      refine le_trans hstep ?_
      rw [hcast1]
      exact ih

/-- **`[Hoe56]` Theorem 3 (`hoeffding_theorem3_bernoulli_interval_min`):**
For every `1 ≤ n`, `p ∈ [0, 1]`, integer bounds `a ≤ p * n ≤ b`, and independent Bernoulli
marginals `pv : Fin n → ℝ` with `pv i ∈ [0, 1]` and `∑ i, pv i = p * n`, the interval
probability `Pr[a ≤ ∑ Y_i ≤ b]` is minimized when all `Y_i` are identically distributed with
parameter `p`. -/
theorem hoeffding_theorem3_bernoulli_interval_min {n : Nat} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a b : Int} (ha : (a : ℝ) ≤ p * (n : ℝ))
    (hb : p * (n : ℝ) ≤ (b : ℝ)) (pv : Fin n → ℝ)
    (hpv : ∀ i, 0 ≤ pv i ∧ pv i ≤ 1) (hsum : ∑ i : Fin n, pv i = p * (n : ℝ)) :
    bernoulliIntervalProb n a b (fun _ => p) ≤ bernoulliIntervalProb n a b pv := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases hp0.eq_or_lt with rfl | hp_pos
  · have hall0 : ∀ i, pv i = 0 := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ pv i := fun i _ => (hpv i).1
      have h0 : ∑ i : Fin n, pv i = 0 := by simpa using hsum
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 i (Finset.mem_univ i)
    have hfun : pv = fun _ => (0 : ℝ) := funext hall0
    rw [hfun]
  rcases hp1.eq_or_lt with rfl | hp_lt1
  · have hall1 : ∀ i, pv i = 1 := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ 1 - pv i := fun i _ => by
        linarith [(hpv i).2]
      have h0 : ∑ i : Fin n, (1 - pv i) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, hsum]
        ring
      intro i
      linarith [(Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 i (Finset.mem_univ i)]
    have hfun : pv = fun _ => (1 : ℝ) := funext hall1
    rw [hfun]
  obtain ⟨qstar, hqs_mem, hqs_min, hqs_max⟩ :=
    exists_minimizer_max_boundary n a b hp_pos.le hp_lt1.le
  have hpv_mem : pv ∈ bernoulliSlice n (p * (n : ℝ)) :=
    ⟨fun i => ⟨(hpv i).1, (hpv i).2⟩, hsum⟩
  refine le_trans ?_ (hqs_min pv hpv_mem)
  let mid := Finset.univ.filter fun i : Fin n => 0 < qstar i ∧ qstar i < 1
  by_cases hmid : mid.Nonempty
  · obtain ⟨i0, hi0_mem⟩ := hmid
    let q := qstar i0
    have hi0_b : 0 < qstar i0 ∧ qstar i0 < 1 := (Finset.mem_filter.mp hi0_mem).2
    have hint : ∀ i, 0 < qstar i → qstar i < 1 → qstar i = q := by
      intro i hi0 hi1
      exact reduced_minimizer_interior_eq hqs_mem hqs_min hqs_max hi0 hi1 hi0_b.1 hi0_b.2
    have hdecomp := reduced_minimizer_binomial_decomp a b
      (fun i => ⟨(hqs_mem.1 i).1, (hqs_mem.1 i).2⟩) hint hi0_b.1 hi0_b.2
    dsimp only at hdecomp
    rcases hdecomp with ⟨hcard, hsum_qs, hprob_qs⟩
    let ones := Finset.univ.filter fun i : Fin n => qstar i = 1
    let zeros := Finset.univ.filter fun i : Fin n => qstar i = 0
    change zeros.card + ones.card + mid.card = n at hcard
    change ∑ i : Fin n, qstar i = (ones.card : ℝ) + (mid.card : ℝ) * q at hsum_qs
    change bernoulliIntervalProb n a b qstar =
      binIntervalProb mid.card q (a - (ones.card : Int)) (b - (ones.card : Int)) at hprob_qs
    have hmid_pos : 1 ≤ mid.card := Finset.card_pos.mpr ⟨i0, hi0_mem⟩
    have hmid_pos_r : (0 : ℝ) < (mid.card : ℝ) := Nat.cast_pos.mpr hmid_pos
    let lam : ℝ := (mid.card : ℝ) * q
    have hlam0 : 0 < lam := mul_pos hmid_pos_r hi0_b.1
    have hlamw : lam < (mid.card : ℝ) := mul_lt_of_lt_one_right hmid_pos_r hi0_b.2
    have hsum_pn : (ones.card : ℝ) + lam = p * (n : ℝ) := by
      dsimp only [lam]; linarith [hqs_mem.2, hsum_qs]
    have ha' : ((a - (ones.card : Int) : Int) : ℝ) ≤ lam := by
      push_cast; linarith
    have hb' : lam ≤ ((b - (ones.card : Int) : Int) : ℝ) := by
      push_cast; linarith
    have hstep1 : binIntervalProb (mid.card + zeros.card)
        (lam / ((mid.card : ℝ) + (zeros.card : ℝ))) (a - ones.card) (b - ones.card) ≤
        binIntervalProb mid.card q (a - ones.card) (b - ones.card) := by
      have hred := binIntervalProb_add_zeros_le hmid_pos hlam0 hlamw ha' hb' zeros.card
      have hq_eq : lam / (mid.card : ℝ) = q := by
        dsimp only [lam]
        exact mul_div_cancel_left₀ q hmid_pos_r.ne'
      rwa [hq_eq] at hred
    let m1 : Nat := mid.card + zeros.card
    have hm1_pos : 1 ≤ m1 := by omega
    have hm1_pos_r : (0 : ℝ) < (m1 : ℝ) := Nat.cast_pos.mpr hm1_pos
    have hm1_add : m1 + ones.card = n := by omega
    let q1 : ℝ := lam / (m1 : ℝ)
    have hq1_0 : 0 < q1 := div_pos hlam0 hm1_pos_r
    have hq1_1 : q1 < 1 := by
      dsimp only [q1, m1]
      rw [div_lt_one hm1_pos_r]
      have hlam_lt : lam < ((mid.card + zeros.card : Nat) : ℝ) := by
        push_cast
        linarith [hlamw, show (0 : ℝ) ≤ (zeros.card : ℝ) by positivity]
      exact hlam_lt
    let p1 : ℝ := 1 - q1
    let lam1 : ℝ := (m1 : ℝ) * p1
    have h1q1_pos : 0 < p1 := sub_pos.mpr hq1_1
    have hlam1_0 : 0 < lam1 := mul_pos hm1_pos_r h1q1_pos
    have hlam1_w : lam1 < (m1 : ℝ) :=
      mul_lt_of_lt_one_right hm1_pos_r (sub_lt_self 1 hq1_0)
    have hlam1_eq : lam1 = (m1 : ℝ) - lam := by
      dsimp only [lam1, p1, q1]
      rw [mul_sub, mul_one, mul_div_cancel₀ lam hm1_pos_r.ne']
    have ha1' : (((m1 : Int) - (b - (ones.card : Int)) : Int) : ℝ) ≤ lam1 := by
      push_cast; linarith
    have hb1' : lam1 ≤ (((m1 : Int) - (a - (ones.card : Int)) : Int) : ℝ) := by
      push_cast; linarith
    have hstep2 := binIntervalProb_add_zeros_le hm1_pos hlam1_0 hlam1_w ha1' hb1' ones.card
    have hp1_eq : lam1 / (m1 : ℝ) = p1 := mul_div_cancel_left₀ p1 hm1_pos_r.ne'
    rw [hp1_eq] at hstep2
    have hm1_n_eq : lam1 / ((m1 : ℝ) + (ones.card : ℝ)) = 1 - p := by
      rw [hlam1_eq]
      have hm1_r : (m1 : ℝ) + (ones.card : ℝ) = (n : ℝ) := by exact_mod_cast hm1_add
      have hm1_sub : (m1 : ℝ) = (n : ℝ) - (ones.card : ℝ) := by linarith
      rw [hm1_r, hm1_sub]
      have hlam_p : lam = p * (n : ℝ) - (ones.card : ℝ) := by linarith
      rw [hlam_p]
      field_simp [hn_pos.ne']
      ring
    rw [show m1 + ones.card = n by omega, hm1_n_eq] at hstep2
    have hcomp_lhs : bernoulliIntervalProb n a b (fun _ => p) =
        binIntervalProb n (1 - p) ((n : Int) - b) ((n : Int) - a) := by
      rw [bernoulliIntervalProb_complement n a b (fun _ => p), bernoulliIntervalProb_const_eq]
    have hcomp_mid : binIntervalProb m1 q1 (a - ones.card) (b - ones.card) =
        binIntervalProb m1 p1 ((m1 : Int) - (b - ones.card)) ((m1 : Int) - (a - ones.card)) := by
      rw [← bernoulliIntervalProb_const_eq m1 (a - ones.card) (b - ones.card) q1,
          bernoulliIntervalProb_complement m1 (a - ones.card) (b - ones.card) (fun _ => q1),
          bernoulliIntervalProb_const_eq]
    have h_a_rew : (n : Int) - b = (m1 : Int) - (b - (ones.card : Int)) := by omega
    have h_b_rew : (n : Int) - a = (m1 : Int) - (a - (ones.card : Int)) := by omega
    rw [hcomp_lhs, h_a_rew, h_b_rew]
    have hq1_cast : lam / ((mid.card : ℝ) + (zeros.card : ℝ)) = q1 := by
      dsimp only [q1, m1]; push_cast; rfl
    rw [hprob_qs]
    calc binIntervalProb n (1 - p) ((m1 : Int) - (b - ones.card)) ((m1 : Int) - (a - ones.card))
        ≤ binIntervalProb m1 p1 ((m1 : Int) - (b - ones.card)) ((m1 : Int) - (a - ones.card)) := hstep2
      _ = binIntervalProb m1 q1 (a - ones.card) (b - ones.card) := hcomp_mid.symm
      _ = binIntervalProb (mid.card + zeros.card) (lam / ((mid.card : ℝ) + (zeros.card : ℝ)))
            (a - ones.card) (b - ones.card) := by rw [hq1_cast]
      _ ≤ binIntervalProb mid.card q (a - ones.card) (b - ones.card) := hstep1
  · have hbound : ∀ i : Fin n, qstar i = 0 ∨ qstar i = 1 := by
      intro i
      by_contra hnot
      push Not at hnot
      have hi0 : 0 < qstar i := lt_of_le_of_ne (hqs_mem.1 i).1 (Ne.symm hnot.1)
      have hi1 : qstar i < 1 := lt_of_le_of_ne (hqs_mem.1 i).2 hnot.2
      exact hmid ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0, hi1⟩⟩
    let x0 : Assign n := fun i => decide (qstar i = 1)
    have hpmf_x0 : bernoulliPMF qstar x0 = 1 := by
      unfold bernoulliPMF x0
      refine Finset.prod_eq_one fun i _ => ?_
      rcases hbound i with hi0 | hi1
      · simp [hi0]
      · simp [hi1]
    have hhw_x0 : (hammingWeight x0 : ℝ) = p * (n : ℝ) := by
      unfold hammingWeight x0
      have hsum_ind : ∑ i : Fin n, (if qstar i = 1 then (1 : ℝ) else 0) = ∑ i : Fin n, qstar i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases hbound i with hi | hi <;> simp [hi]
      have hcard_eq : ((Finset.univ.filter fun i : Fin n => decide (qstar i = 1) = true).card : ℝ) =
          ∑ i : Fin n, (if qstar i = 1 then (1 : ℝ) else 0) := by
        simp [Finset.sum_boole]
      linarith [hcard_eq, hsum_ind, hqs_mem.2]
    have h_ab : a ≤ (hammingWeight x0 : Int) ∧ (hammingWeight x0 : Int) ≤ b := by
      have ha_r : (a : ℝ) ≤ (hammingWeight x0 : ℝ) := by linarith
      have hb_r : (hammingWeight x0 : ℝ) ≤ (b : ℝ) := by linarith
      exact ⟨by exact_mod_cast ha_r, by exact_mod_cast hb_r⟩
    have hqs_one : bernoulliIntervalProb n a b qstar = 1 := by
      have hge1 : 1 ≤ bernoulliIntervalProb n a b qstar := by
        unfold bernoulliIntervalProb bernoulliEventProb
        have hle := Finset.single_le_sum (f := fun x : Assign n =>
          if a ≤ (hammingWeight x : Int) ∧ (hammingWeight x : Int) ≤ b then
            bernoulliPMF qstar x else 0)
          (fun x _ => by
            split_ifs
            · exact bernoulliPMF_nonneg (fun i => ⟨(hqs_mem.1 i).1, (hqs_mem.1 i).2⟩) x
            · exact le_rfl)
          (Finset.mem_univ x0)
        simpa [h_ab, hpmf_x0] using hle
      exact le_antisymm (bernoulliEventProb_le_one (fun i => ⟨(hqs_mem.1 i).1, (hqs_mem.1 i).2⟩) _) hge1
    rw [hqs_one]
    exact bernoulliEventProb_le_one (fun _ => ⟨hp_pos.le, hp_lt1.le⟩) _

end StepB

/-! ## Section 4: `Proposition 2` (Stirling) & `[TR17-174-E1]` Repaired `Theorem 4` -/

section Theorem4

/-- **Proposition 2 (Stirling's Approximation via `KP17HypergeometricBoundsCore`):**
For every `n ≥ 1`, `exp(5/6) * (n / e)^n * √n ≤ n! ≤ e * (n / e)^n * √n`. -/
theorem proposition2_stirling_bounds {n : Nat} (hn : 1 ≤ n) :
    Real.exp (5 / 6) * ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (n : ℝ) ≤
      (Nat.factorial n : ℝ) ∧
    (Nat.factorial n : ℝ) ≤
      Real.exp 1 * ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (n : ℝ) :=
  ⟨stirling_lower_bound hn, stirling_upper_bound hn⟩

/-- Explicit rational constant `c₀ = 1 / 5` for `Theorem 4`. -/
noncomputable def hoeffdingConst0 : ℝ := 1 / 5

/-- `hoeffdingConst0 > 0`. -/
theorem hoeffdingConst0_pos : 0 < hoeffdingConst0 := by
  dsimp only [hoeffdingConst0]; norm_num

/-- Signed `{+1, -1}` sum `∑_i (if x_i then +1 else -1)` of `x : Assign n`. -/
def signedSum {n : Nat} (x : Assign n) : Int :=
  2 * (hammingWeight x : Int) - (n : Int)

/-- `signedSum x = ∑ i : Fin n, (if x i then (1 : Int) else -1)`. -/
theorem signedSum_eq_sum {n : Nat} (x : Assign n) :
    signedSum x = ∑ i : Fin n, if x i then (1 : Int) else -1 := by
  unfold signedSum hammingWeight
  have h1 : ∑ i : Fin n, (if x i then (1 : Int) else -1) =
      ∑ i : Fin n, (2 * (if x i then (1 : Int) else 0) - 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> simp
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hcnt : ∑ i : Fin n, (if x i then (1 : Int) else 0) =
      ((Finset.univ.filter fun i : Fin n => x i = true).card : Int) := by
    simp [Finset.sum_boole]
  rw [hcnt]

private theorem bernoulli_exp_const_bound :
    (1 / 5 : ℝ) ≤ 2 * Real.exp (5 / 6) / (Real.exp 1) ^ 3 := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 6 by norm_num) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
  have hexp56 : (157 / 72 : ℝ) ≤ Real.exp (5 / 6) := hsum
  have he_lt : Real.exp 1 < (272 / 100 : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he3_lt : (Real.exp 1) ^ 3 < (272 / 100 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ he_lt he_pos.le (by norm_num)
  rw [le_div_iff₀ (pow_pos he_pos 3)]
  nlinarith

private theorem stirling_central_binom_term_ge {n k : Nat} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    2 * Real.exp (5 / 6) / (Real.exp 1) ^ 2 / Real.sqrt (n : ℝ) ≤
      (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnk1 : 1 ≤ n - k := by omega
  have hfac_n := stirling_lower_bound hn
  have hfac_k := stirling_upper_bound hk1
  have hfac_nk := stirling_upper_bound hnk1
  have hch_eq : (Nat.choose n k : ℝ) =
      (Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) := by
    have hnat : Nat.choose n k * (Nat.factorial k * Nat.factorial (n - k)) = Nat.factorial n := by
      rw [← Nat.mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (by omega)
    have hr : (Nat.choose n k : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) =
        (Nat.factorial n : ℝ) := by
      exact_mod_cast hnat
    have hden_pos : 0 < (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    exact eq_div_of_mul_eq hden_pos.ne' hr
  rw [hch_eq]
  have hfac_prod_le : (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) ≤
      (Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k * Real.sqrt (k : ℝ)) *
      (Real.exp 1 * (((n - k : Nat) : ℝ) / Real.exp 1) ^ (n - k) *
        Real.sqrt ((n - k : Nat) : ℝ)) :=
    mul_le_mul hfac_k hfac_nk (Nat.cast_nonneg _) (by positivity)
  have hfac_prod_pos : 0 < (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hdiv_ge : (Real.exp (5 / 6) * ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (n : ℝ)) /
      ((Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k * Real.sqrt (k : ℝ)) *
        (Real.exp 1 * (((n - k : Nat) : ℝ) / Real.exp 1) ^ (n - k) *
          Real.sqrt ((n - k : Nat) : ℝ))) ≤
      (Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) :=
    div_le_div₀ (by positivity) hfac_n hfac_prod_pos hfac_prod_le
  have h1p : 1 - p = ((n - k : Nat) : ℝ) / (n : ℝ) := by
    dsimp only [p]; rw [Nat.cast_sub (by omega : k ≤ n)]; field_simp [hn_pos.ne']
  have hpow_cancel : (((n : ℝ) / Real.exp 1) ^ n /
      (((k : ℝ) / Real.exp 1) ^ k * (((n - k : Nat) : ℝ) / Real.exp 1) ^ (n - k))) *
      (p ^ k * (1 - p) ^ (n - k)) = 1 := by
    dsimp only [p]
    rw [h1p, div_pow, div_pow, div_pow, div_pow, div_pow]
    have hexp_pow : (Real.exp 1) ^ k * (Real.exp 1) ^ (n - k) = (Real.exp 1) ^ n := by
      rw [← pow_add, show k + (n - k) = n by omega]
    have hn_pow : (n : ℝ) ^ k * (n : ℝ) ^ (n - k) = (n : ℝ) ^ n := by
      rw [← pow_add, show k + (n - k) = n by omega]
    have hexp_ne : (Real.exp 1) ^ n ≠ 0 := by positivity
    have hk_pow_ne : (k : ℝ) ^ k ≠ 0 := by positivity
    have hnk_pow_ne : ((n - k : Nat) : ℝ) ^ (n - k) ≠ 0 := by positivity
    have hn_pow_ne : (n : ℝ) ^ n ≠ 0 := by positivity
    calc (((n : ℝ) ^ n / (Real.exp 1) ^ n) /
          (((k : ℝ) ^ k / (Real.exp 1) ^ k) * (((n - k : Nat) : ℝ) ^ (n - k) /
            (Real.exp 1) ^ (n - k)))) *
          (((k : ℝ) ^ k / (n : ℝ) ^ k) * (((n - k : Nat) : ℝ) ^ (n - k) / (n : ℝ) ^ (n - k)))
        = ((n : ℝ) ^ n * ((Real.exp 1) ^ k * (Real.exp 1) ^ (n - k))) /
            ((Real.exp 1) ^ n * ((k : ℝ) ^ k * ((n - k : Nat) : ℝ) ^ (n - k))) *
          (((k : ℝ) ^ k * ((n - k : Nat) : ℝ) ^ (n - k)) / ((n : ℝ) ^ k * (n : ℝ) ^ (n - k))) := by
          field_simp [hexp_ne, hk_pow_ne, hnk_pow_ne, hn_pow_ne]
      _ = ((n : ℝ) ^ n * (Real.exp 1) ^ n) /
            ((Real.exp 1) ^ n * ((k : ℝ) ^ k * ((n - k : Nat) : ℝ) ^ (n - k))) *
          (((k : ℝ) ^ k * ((n - k : Nat) : ℝ) ^ (n - k)) / (n : ℝ) ^ n) := by
          rw [hexp_pow, hn_pow]
      _ = 1 := by field_simp [hexp_ne, hk_pow_ne, hnk_pow_ne, hn_pow_ne]
  have hsqrt_prod_le : Real.sqrt (k : ℝ) * Real.sqrt ((n - k : Nat) : ℝ) ≤ (n : ℝ) / 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hprod_le : (k : ℝ) * ((n - k : Nat) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
      have hsum_nk : (k : ℝ) + ((n - k : Nat) : ℝ) = (n : ℝ) := by
        rw [Nat.cast_sub (by omega : k ≤ n)]; ring
      nlinarith [sq_nonneg ((k : ℝ) - ((n - k : Nat) : ℝ))]
    calc Real.sqrt ((k : ℝ) * ((n - k : Nat) : ℝ))
        ≤ Real.sqrt ((n : ℝ) ^ 2 / 4) := Real.sqrt_le_sqrt hprod_le
      _ = (n : ℝ) / 2 := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le,
              show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_div : 2 / Real.sqrt (n : ℝ) ≤
      Real.sqrt (n : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt ((n - k : Nat) : ℝ)) := by
    have hsq_pos : 0 < Real.sqrt (k : ℝ) * Real.sqrt ((n - k : Nat) : ℝ) := by positivity
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) hsq_pos]
    rw [Real.mul_self_sqrt hn_pos.le]
    linarith
  have hmul_div :
      (Real.exp (5 / 6) * ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (n : ℝ)) /
        ((Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k * Real.sqrt (k : ℝ)) *
          (Real.exp 1 * (((n - k : Nat) : ℝ) / Real.exp 1) ^ (n - k) *
            Real.sqrt ((n - k : Nat) : ℝ))) *
      (p ^ k * (1 - p) ^ (n - k)) =
      (Real.exp (5 / 6) / (Real.exp 1) ^ 2) *
        (Real.sqrt (n : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt ((n - k : Nat) : ℝ))) := by
    have ha_ne : ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
    have hb_ne : (((n - k : Nat) : ℝ) / Real.exp 1) ^ (n - k) ≠ 0 := by positivity
    have hc_ne : Real.sqrt (k : ℝ) * Real.sqrt ((n - k : Nat) : ℝ) ≠ 0 := by positivity
    have he_ne : Real.exp 1 ≠ 0 := by positivity
    calc (Real.exp (5 / 6) * ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (n : ℝ)) /
          ((Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k * Real.sqrt (k : ℝ)) *
            (Real.exp 1 * (((n - k : Nat) : ℝ) / Real.exp 1) ^ (n - k) *
              Real.sqrt ((n - k : Nat) : ℝ))) *
          (p ^ k * (1 - p) ^ (n - k))
        = (Real.exp (5 / 6) / (Real.exp 1) ^ 2) *
            (Real.sqrt (n : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt ((n - k : Nat) : ℝ))) *
            ((((n : ℝ) / Real.exp 1) ^ n /
              (((k : ℝ) / Real.exp 1) ^ k * (((n - k : Nat) : ℝ) / Real.exp 1) ^ (n - k))) *
              (p ^ k * (1 - p) ^ (n - k))) := by
          field_simp [ha_ne, hb_ne, hc_ne, he_ne]
      _ = (Real.exp (5 / 6) / (Real.exp 1) ^ 2) *
            (Real.sqrt (n : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt ((n - k : Nat) : ℝ))) := by
          rw [hpow_cancel, mul_one]
  have hpp_nn : 0 ≤ p ^ k * (1 - p) ^ (n - k) := by
    rw [h1p]; positivity
  calc 2 * Real.exp (5 / 6) / (Real.exp 1) ^ 2 / Real.sqrt (n : ℝ)
      = (Real.exp (5 / 6) / (Real.exp 1) ^ 2) * (2 / Real.sqrt (n : ℝ)) := by ring
    _ ≤ (Real.exp (5 / 6) / (Real.exp 1) ^ 2) *
          (Real.sqrt (n : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt ((n - k : Nat) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left hsqrt_div (by positivity)
    _ = (Real.exp (5 / 6) * ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (n : ℝ)) /
          ((Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k * Real.sqrt (k : ℝ)) *
            (Real.exp 1 * (((n - k : Nat) : ℝ) / Real.exp 1) ^ (n - k) *
              Real.sqrt ((n - k : Nat) : ℝ))) *
          (p ^ k * (1 - p) ^ (n - k)) := hmul_div.symm
    _ ≤ (Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) *
          (p ^ k * (1 - p) ^ (n - k)) := mul_le_mul_of_nonneg_right hdiv_ge hpp_nn
    _ = (Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) *
          p ^ k * (1 - p) ^ (n - k) := by ring

/-- **`TR17-174` Theorem 4 (`hoeffding_theorem4_central_interval_lb`, `[TR17-174-E1]` Repaired):**
For any `1 ≤ n` and independent Bernoulli bits `pv : Fin n → ℝ` (`0 ≤ pv i ≤ 1`) whose
`{+1, -1}` signed expectation is an integer `μ`, `Pr[|μ - ∑ X_i| ≤ 1] ≥ (1 / 5) / √n`.
Explicitly guards `p ∈ {0, 1}` (`0!`) and `p' = 1` (`μ + n = 2n - 1`) without invoking Stirling on `0!`. -/
theorem hoeffding_theorem4_central_interval_lb {n : Nat} (hn : 1 ≤ n) (pv : Fin n → ℝ)
    (hpv : ∀ i, 0 ≤ pv i ∧ pv i ≤ 1) (μ : Int)
    (hμ : ∑ i : Fin n, (2 * pv i - 1) = (μ : ℝ)) :
    hoeffdingConst0 / Real.sqrt (n : ℝ) ≤
      bernoulliEventProb pv (fun x => |μ - signedSum x| ≤ 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_pv : ∑ i : Fin n, pv i = ((μ : ℝ) + (n : ℝ)) / 2 := by
    have hlin : ∑ i : Fin n, (2 * pv i - 1) = 2 * ∑ i : Fin n, pv i - (n : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  have hbounds_sum : 0 ≤ ∑ i : Fin n, pv i ∧ ∑ i : Fin n, pv i ≤ (n : ℝ) := by
    constructor
    · exact Finset.sum_nonneg fun i _ => (hpv i).1
    · calc ∑ i : Fin n, pv i ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hpv i).2
        _ = (n : ℝ) := by simp
  have hμn_bounds : 0 ≤ μ + (n : Int) ∧ μ + (n : Int) ≤ 2 * (n : Int) := by
    have h0 : (0 : ℝ) ≤ ((μ + (n : Int) : Int) : ℝ) := by push_cast; linarith
    have h1 : ((μ + (n : Int) : Int) : ℝ) ≤ ((2 * (n : Int) : Int) : ℝ) := by push_cast; linarith
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  let S_nat : Nat := (μ + (n : Int)).toNat
  have hS_eq : (S_nat : Int) = μ + (n : Int) := Int.toNat_of_nonneg hμn_bounds.1
  have hS_le : S_nat ≤ 2 * n := by omega
  let p : ℝ := (S_nat : ℝ) / (2 * (n : ℝ))
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity)]
    exact_mod_cast hS_le
  have hsum_eq_pn : ∑ i : Fin n, pv i = p * (n : ℝ) := by
    dsimp only [p]
    have hr : (S_nat : ℝ) = (μ : ℝ) + (n : ℝ) := by exact_mod_cast hS_eq
    rw [hsum_pv, hr]
    field_simp [hn_pos.ne']
  have hconst_le : hoeffdingConst0 / Real.sqrt (n : ℝ) ≤
      (2 * Real.exp (5 / 6) / (Real.exp 1) ^ 3) / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_right bernoulli_exp_const_bound (Real.sqrt_nonneg _)
  have hconst_le2 : hoeffdingConst0 / Real.sqrt (n : ℝ) ≤
      (2 * Real.exp (5 / 6) / (Real.exp 1) ^ 2) / Real.sqrt (n : ℝ) := by
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have he2_le3 : (Real.exp 1) ^ 2 ≤ (Real.exp 1) ^ 3 := by
      have : (Real.exp 1) ^ 3 = (Real.exp 1) ^ 2 * Real.exp 1 := by ring
      nlinarith [Real.exp_pos 1]
    have hdiv : 2 * Real.exp (5 / 6) / (Real.exp 1) ^ 3 ≤
        2 * Real.exp (5 / 6) / (Real.exp 1) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) he2_le3
    exact le_trans hconst_le (div_le_div_of_nonneg_right hdiv (Real.sqrt_nonneg _))
  have hconst_half : hoeffdingConst0 / Real.sqrt (n : ℝ) ≤ 1 / 2 := by
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hdiv : (1 / 5 : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 5 := div_le_self (by norm_num) hsqrt1
    dsimp only [hoeffdingConst0]
    linarith
  have hconst_one : hoeffdingConst0 / Real.sqrt (n : ℝ) ≤ 1 := by linarith
  rcases Nat.even_or_odd S_nat with ⟨k, hk_eq⟩ | ⟨k, hk_eq⟩
  · have hk_eq' : S_nat = 2 * k := by omega
    have hk_le : k ≤ n := by omega
    have hpk : p * (n : ℝ) = ((k : Int) : ℝ) := by
      dsimp only [p]; rw [hk_eq']; push_cast; field_simp [hn_pos.ne']
    have ha : ((k : Int) : ℝ) ≤ p * (n : ℝ) := hpk.ge
    have hb : p * (n : ℝ) ≤ ((k : Int) : ℝ) := hpk.le
    have hev_iff : ∀ x : Assign n, ((k : Int) ≤ (hammingWeight x : Int) ∧
        (hammingWeight x : Int) ≤ (k : Int)) → |μ - signedSum x| ≤ 1 := by
      intro x hx
      unfold signedSum
      have hw : (hammingWeight x : Int) = k := by omega
      have hμ_eq : μ = 2 * (k : Int) - (n : Int) := by omega
      rw [hw, hμ_eq]
      simp
    have hmono := bernoulliEventProb_mono (fun i => ⟨(hpv i).1, (hpv i).2⟩) hev_iff
    have hthm3 := hoeffding_theorem3_bernoulli_interval_min hn hp0 hp1 ha hb pv hpv hsum_eq_pn
    change bernoulliIntervalProb n k k (fun _ => p) ≤ bernoulliIntervalProb n k k pv at hthm3
    rw [bernoulliIntervalProb_const_eq] at hthm3
    by_cases hk0 : k = 0
    · have hp0_eq : p = 0 := by dsimp only [p]; rw [hk_eq', hk0]; simp
      have hbin : binIntervalProb n 0 0 0 = 1 := by
        unfold binIntervalProb
        rw [Finset.sum_eq_single 0]
        · simp
        · intro m _ hm; simp [hm]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
      rw [hp0_eq, hk0] at hthm3
      rw [hk0] at hmono
      change binIntervalProb n 0 0 0 ≤ bernoulliIntervalProb n 0 0 pv at hthm3
      rw [hbin] at hthm3
      exact le_trans hconst_one (le_trans hthm3 hmono)
    · by_cases hkn : k = n
      · have hp1_eq : p = 1 := by
          dsimp only [p]; rw [hk_eq', hkn]; push_cast; field_simp [hn_pos.ne']
        have hbin : binIntervalProb n 1 n n = 1 := by
          unfold binIntervalProb
          rw [Finset.sum_eq_single n]
          · simp
          · intro m _ hm
            split_ifs with hmn
            · exfalso; omega
            · rfl
          · intro hn0; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn0
        rw [hp1_eq, hkn] at hthm3
        rw [hkn] at hmono
        change binIntervalProb n 1 n n ≤ bernoulliIntervalProb n n n pv at hthm3
        rw [hbin] at hthm3
        exact le_trans hconst_one (le_trans hthm3 hmono)
      · have hk1 : 1 ≤ k := by omega
        have hkn_sub : k ≤ n - 1 := by omega
        have hterm : (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤
            binIntervalProb n p k k := by
          unfold binIntervalProb
          have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          have hle := Finset.single_le_sum (f := fun m : Nat =>
            if (k : Int) ≤ (m : Int) ∧ (m : Int) ≤ (k : Int) then
              (Nat.choose n m : ℝ) * p ^ m * (1 - p) ^ (n - m) else 0)
            (fun m _ => by
              split_ifs
              · have h1p : 0 ≤ 1 - p := by linarith
                positivity
              · exact le_rfl) hmem
          simpa using hle
        have hp_kn : p = (k : ℝ) / (n : ℝ) := by
          dsimp only [p]; rw [hk_eq']; push_cast; field_simp [hn_pos.ne']
        have hst := stirling_central_binom_term_ge hn hk1 hkn_sub
        rw [← hp_kn] at hst
        exact le_trans hconst_le2 (le_trans hst (le_trans hterm (le_trans hthm3 hmono)))
  · have hk_eq' : S_nat = 2 * k + 1 := by omega
    have hk_lt : k < n := by omega
    have ha : ((k : Int) : ℝ) ≤ p * (n : ℝ) := by
      dsimp only [p]; rw [hk_eq']; push_cast; field_simp [hn_pos.ne']; linarith
    have hb : p * (n : ℝ) ≤ ((k + 1 : Int) : ℝ) := by
      dsimp only [p]; rw [hk_eq']; push_cast; field_simp [hn_pos.ne']; linarith
    have hev_iff : ∀ x : Assign n, ((k : Int) ≤ (hammingWeight x : Int) ∧
        (hammingWeight x : Int) ≤ (k + 1 : Int)) → |μ - signedSum x| ≤ 1 := by
      intro x hx
      unfold signedSum
      have hμ_eq : μ = 2 * (k : Int) + 1 - (n : Int) := by omega
      have hdiff : μ - (2 * (hammingWeight x : Int) - (n : Int)) =
          2 * ((k : Int) - (hammingWeight x : Int)) + 1 := by
        rw [hμ_eq]; omega
      rw [hdiff, abs_le]
      omega
    have hmono := bernoulliEventProb_mono (fun i => ⟨(hpv i).1, (hpv i).2⟩) hev_iff
    have hthm3 := hoeffding_theorem3_bernoulli_interval_min hn hp0 hp1 ha hb pv hpv hsum_eq_pn
    change bernoulliIntervalProb n k (k + 1) (fun _ => p) ≤
      bernoulliIntervalProb n k (k + 1) pv at hthm3
    rw [bernoulliIntervalProb_const_eq] at hthm3
    have hterm_k1 : (Nat.choose n (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) ≤
        binIntervalProb n p k (k + 1) := by
      unfold binIntervalProb
      have hmem : k + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun m : Nat =>
        if (k : Int) ≤ (m : Int) ∧ (m : Int) ≤ (k + 1 : Int) then
          (Nat.choose n m : ℝ) * p ^ m * (1 - p) ^ (n - m) else 0)
        (fun m _ => by
          split_ifs
          · have h1p : 0 ≤ 1 - p := by linarith
            positivity
          · exact le_rfl) hmem
      have hcond : (k : Int) ≤ ((k + 1 : Nat) : Int) ∧ ((k + 1 : Nat) : Int) ≤ (k + 1 : Int) := by
        omega
      simpa [hcond] using hle
    by_cases htop : k = n - 1
    · have hp_eq : p = 1 - 1 / (2 * (n : ℝ)) := by
        dsimp only [p]
        rw [hk_eq', htop]
        push_cast [Nat.cast_sub hn]
        field_simp [hn_pos.ne']
        ring
      have hterm_eq : (Nat.choose n (k + 1) : ℝ) * p ^ (k + 1) *
          (1 - p) ^ (n - (k + 1)) = (1 - 1 / (2 * (n : ℝ))) ^ n := by
        have hnk : k + 1 = n := by omega
        rw [hnk, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, mul_one, hp_eq]
      have hbern : 1 / 2 ≤ (1 - 1 / (2 * (n : ℝ))) ^ n := by
        have hx_ge : -2 ≤ -(1 / (2 * (n : ℝ))) := by
          have : 1 / (2 * (n : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
          linarith
        have hb_pow := one_add_mul_le_pow hx_ge n
        have hlhs : 1 + (n : ℝ) * -(1 / (2 * (n : ℝ))) = 1 / 2 := by
          field_simp [hn_pos.ne']; ring
        have hrhs : 1 + -(1 / (2 * (n : ℝ))) = 1 - 1 / (2 * (n : ℝ)) := by ring
        rw [hlhs, hrhs] at hb_pow
        exact hb_pow
      rw [hterm_eq] at hterm_k1
      exact le_trans hconst_half (le_trans hbern (le_trans hterm_k1 (le_trans hthm3 hmono)))
    · have hk1_le : k + 1 ≤ n - 1 := by omega
      let p' : ℝ := ((k + 1 : Nat) : ℝ) / (n : ℝ)
      have hp'_pos : 0 < p' := by dsimp only [p']; positivity
      have hp_pos : 0 < p := by
        dsimp only [p]; rw [hk_eq']; positivity
      have h1p'_pos : 0 < 1 - p' := by
        dsimp only [p']; rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast (by omega : k + 1 < n)
      have h1p_ge : 1 ≤ (1 - p) / (1 - p') := by
        have hp_lt : p < p' := by
          dsimp only [p, p']; rw [hk_eq', div_lt_div_iff₀ (by positivity) hn_pos]; push_cast; linarith
        rw [one_le_div h1p'_pos]; linarith
      have hratio_p : Real.exp (-1) ≤ (p / p') ^ (k + 1) := by
        have hinv : p' / p ≤ Real.exp (1 / ((k + 1 : Nat) : ℝ)) := by
          have h1 : p' / p = 1 + 1 / (2 * (k : ℝ) + 1) := by
            dsimp only [p, p']; rw [hk_eq']; push_cast
            have h2k1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hn_pos.ne', h2k1]; ring
          have h2 : 1 / (2 * (k : ℝ) + 1) ≤ 1 / ((k + 1 : Nat) : ℝ) := by
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            push_cast; linarith
          rw [h1]
          exact le_trans (by linarith) (Real.add_one_le_exp (1 / ((k + 1 : Nat) : ℝ)))
        have hpow_ub : (p' / p) ^ (k + 1) ≤ Real.exp 1 := by
          calc (p' / p) ^ (k + 1)
              ≤ (Real.exp (1 / ((k + 1 : Nat) : ℝ))) ^ (k + 1) :=
                pow_le_pow_left₀ (div_pos hp'_pos hp_pos).le hinv (k + 1)
            _ = Real.exp (((k + 1 : Nat) : ℝ) * (1 / ((k + 1 : Nat) : ℝ))) := by
                rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by
                congr 1
                have hk1_ne : ((k + 1 : Nat) : ℝ) ≠ 0 := by positivity
                field_simp [hk1_ne]
        have hpow_inv : (p / p') ^ (k + 1) = ((p' / p) ^ (k + 1))⁻¹ := by
          rw [← inv_pow, inv_div]
        rw [Real.exp_neg, hpow_inv]
        exact inv_anti₀ (pow_pos (div_pos hp'_pos hp_pos) _) hpow_ub
      have hcomp_term : Real.exp (-1) * ((Nat.choose n (k + 1) : ℝ) * p' ^ (k + 1) *
            (1 - p') ^ (n - (k + 1))) ≤
          (Nat.choose n (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) := by
        have h1_pow : 1 ≤ ((1 - p) / (1 - p')) ^ (n - (k + 1)) := one_le_pow₀ h1p_ge
        have hmul_pow : Real.exp (-1) * (p' ^ (k + 1) * (1 - p') ^ (n - (k + 1))) ≤
            p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) := by
          have hp_eq : p ^ (k + 1) = (p / p') ^ (k + 1) * p' ^ (k + 1) := by
            calc p ^ (k + 1) = (p / p' * p') ^ (k + 1) := by rw [div_mul_cancel₀ _ hp'_pos.ne']
              _ = (p / p') ^ (k + 1) * p' ^ (k + 1) := mul_pow _ _ _
          have h1p_eq : (1 - p) ^ (n - (k + 1)) =
              ((1 - p) / (1 - p')) ^ (n - (k + 1)) * (1 - p') ^ (n - (k + 1)) := by
            calc (1 - p) ^ (n - (k + 1))
                = ((1 - p) / (1 - p') * (1 - p')) ^ (n - (k + 1)) := by
                  rw [div_mul_cancel₀ _ h1p'_pos.ne']
              _ = ((1 - p) / (1 - p')) ^ (n - (k + 1)) * (1 - p') ^ (n - (k + 1)) := mul_pow _ _ _
          rw [hp_eq, h1p_eq]
          have hprod_le : Real.exp (-1) * 1 ≤
              (p / p') ^ (k + 1) * ((1 - p) / (1 - p')) ^ (n - (k + 1)) :=
            mul_le_mul hratio_p h1_pow (by norm_num) (by positivity)
          calc Real.exp (-1) * (p' ^ (k + 1) * (1 - p') ^ (n - (k + 1)))
              = (Real.exp (-1) * 1) * (p' ^ (k + 1) * (1 - p') ^ (n - (k + 1))) := by ring
            _ ≤ ((p / p') ^ (k + 1) * ((1 - p) / (1 - p')) ^ (n - (k + 1))) *
                  (p' ^ (k + 1) * (1 - p') ^ (n - (k + 1))) :=
                mul_le_mul_of_nonneg_right hprod_le (by positivity)
            _ = (p / p') ^ (k + 1) * p' ^ (k + 1) *
                  (((1 - p) / (1 - p')) ^ (n - (k + 1)) * (1 - p') ^ (n - (k + 1))) := by ring
        calc Real.exp (-1) * ((Nat.choose n (k + 1) : ℝ) * p' ^ (k + 1) *
                (1 - p') ^ (n - (k + 1)))
            = (Nat.choose n (k + 1) : ℝ) *
                (Real.exp (-1) * (p' ^ (k + 1) * (1 - p') ^ (n - (k + 1)))) := by ring
          _ ≤ (Nat.choose n (k + 1) : ℝ) * (p ^ (k + 1) * (1 - p) ^ (n - (k + 1))) :=
              mul_le_mul_of_nonneg_left hmul_pow (Nat.cast_nonneg _)
          _ = (Nat.choose n (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) := by ring
      have hst := stirling_central_binom_term_ge hn (by omega : 1 ≤ k + 1) hk1_le
      change 2 * Real.exp (5 / 6) / (Real.exp 1) ^ 2 / Real.sqrt (n : ℝ) ≤
        (Nat.choose n (k + 1) : ℝ) * p' ^ (k + 1) * (1 - p') ^ (n - (k + 1)) at hst
      have hst_e3 : (2 * Real.exp (5 / 6) / (Real.exp 1) ^ 3) / Real.sqrt (n : ℝ) ≤
          Real.exp (-1) * ((Nat.choose n (k + 1) : ℝ) * p' ^ (k + 1) *
            (1 - p') ^ (n - (k + 1))) := by
        have heq : (2 * Real.exp (5 / 6) / (Real.exp 1) ^ 3) / Real.sqrt (n : ℝ) =
            Real.exp (-1) * (2 * Real.exp (5 / 6) / (Real.exp 1) ^ 2 / Real.sqrt (n : ℝ)) := by
          rw [Real.exp_neg]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hst (Real.exp_pos (-1)).le
      exact le_trans hconst_le (le_trans hst_e3 (le_trans hcomp_term
        (le_trans hterm_k1 (le_trans hthm3 hmono))))

/-- Subset-indexed wrapper of `hoeffding_theorem4_central_interval_lb` on any nonempty
`T : Finset (Fin n)`: if `p : Fin n → ℝ` has `p i ∈ [0, 1]` and `∑_{j ∈ T} (2 * p j - 1) = μ`,
then `Pr_{z ~ p}[|μ - ∑_{j ∈ T} z_j| ≤ 1] ≥ (1 / 5) / √|T|`. -/
theorem bernoulliProb_signedSubsetSum_near_mean_ge {n : Nat} (T : Finset (Fin n)) (hT : T.Nonempty)
    (pv : Fin n → ℝ) (hpv : ∀ i, 0 ≤ pv i ∧ pv i ≤ 1) (μ : Int)
    (hμ : ∑ j ∈ T, (2 * pv j - 1) = (μ : ℝ)) :
    hoeffdingConst0 / Real.sqrt (T.card : ℝ) ≤
      bernoulliEventProb pv (fun z =>
        |μ - ∑ j ∈ T, (if z j then (1 : Int) else -1)| ≤ 1) := by
  classical
  let m := T.card
  have hm1 : 1 ≤ m := Finset.card_pos.mpr hT
  let e : Fin m ≃ { j : Fin n // j ∈ T } := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let pvT : Fin m → ℝ := fun k => pv (e k).1
  have hpvT : ∀ k, 0 ≤ pvT k ∧ pvT k ≤ 1 := fun k => hpv (e k).1
  have hμT : ∑ k : Fin m, (2 * pvT k - 1) = (μ : ℝ) := by
    rw [← hμ]
    calc ∑ k : Fin m, (2 * pv (e k).1 - 1)
        = ∑ j : { j : Fin n // j ∈ T }, (2 * pv j.1 - 1) :=
          Fintype.sum_equiv e _ (fun j : { j : Fin n // j ∈ T } => 2 * pv j.1 - 1) (fun _ => rfl)
      _ = ∑ j ∈ T, (2 * pv j - 1) := Finset.sum_coe_sort T (fun j => 2 * pv j - 1)
  have hthm := hoeffding_theorem4_central_interval_lb hm1 pvT hpvT μ hμT
  let compType := { j : Fin n // j ∉ T }
  let eAssign : Assign n ≃ Assign m × (compType → Bool) :=
    { toFun := fun z => (fun k => z (e k).1, fun j => z j.1)
      invFun := fun yr i =>
        if hi : i ∈ T then yr.1 (e.symm ⟨i, hi⟩) else yr.2 ⟨i, hi⟩
      left_inv := fun z => by
        funext i
        by_cases hi : i ∈ T <;> simp [hi]
      right_inv := fun yr => by
        ext k
        · simp [(e k).2]
        · simp [k.2] }
  have hsum_z : ∀ (y : Assign m) (r : compType → Bool),
      (∑ j ∈ T, if eAssign.symm (y, r) j then (1 : Int) else -1) = signedSum y := by
    intro y r
    rw [signedSum_eq_sum]
    calc ∑ j ∈ T, (if eAssign.symm (y, r) j then (1 : Int) else -1)
        = ∑ j : { j : Fin n // j ∈ T },
            (if eAssign.symm (y, r) j.1 then (1 : Int) else -1) := (Finset.sum_coe_sort T _).symm
      _ = ∑ k : Fin m, (if eAssign.symm (y, r) (e k).1 then (1 : Int) else -1) :=
          (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      _ = ∑ k : Fin m, (if y k then (1 : Int) else -1) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [eAssign, (e k).2]
  have hpmf_z : ∀ (y : Assign m) (r : compType → Bool),
      bernoulliPMF pv (eAssign.symm (y, r)) =
        bernoulliPMF pvT y * ∏ j : compType, (if r j then pv j.1 else 1 - pv j.1) := by
    intro y r
    unfold bernoulliPMF
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ T)]
    have hflt1 : (Finset.univ.filter fun i : Fin n => i ∈ T) = T := by ext i; simp
    have hflt2 : (Finset.univ.filter fun i : Fin n => i ∉ T) = Tᶜ := by ext i; simp
    rw [hflt1, hflt2]
    congr 1
    · calc ∏ i ∈ T, (if eAssign.symm (y, r) i then pv i else 1 - pv i)
          = ∏ i : { i : Fin n // i ∈ T },
              (if eAssign.symm (y, r) i.1 then pv i.1 else 1 - pv i.1) :=
            (Finset.prod_coe_sort T _).symm
        _ = ∏ k : Fin m, (if eAssign.symm (y, r) (e k).1 then pv (e k).1 else 1 - pv (e k).1) :=
            (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
        _ = ∏ k : Fin m, (if y k then pvT k else 1 - pvT k) := by
            refine Finset.prod_congr rfl fun k _ => ?_
            simp [eAssign, (e k).2, pvT]
    · calc ∏ i ∈ Tᶜ, (if eAssign.symm (y, r) i then pv i else 1 - pv i)
          = ∏ i : { i : Fin n // i ∈ Tᶜ },
              (if eAssign.symm (y, r) i.1 then pv i.1 else 1 - pv i.1) :=
            (Finset.prod_coe_sort Tᶜ _).symm
        _ = ∏ j : compType, (if eAssign.symm (y, r) j.1 then pv j.1 else 1 - pv j.1) :=
            Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => by simp) _ _ (fun _ => rfl)
        _ = ∏ j : compType, (if r j then pv j.1 else 1 - pv j.1) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            simp [eAssign, j.2]
  have hprob_eq :
      bernoulliEventProb pv (fun z =>
        |μ - ∑ j ∈ T, (if z j then (1 : Int) else -1)| ≤ 1) =
      bernoulliEventProb pvT (fun y => |μ - signedSum y| ≤ 1) := by
    unfold bernoulliEventProb
    rw [Fintype.sum_equiv eAssign _ (fun yr : Assign m × (compType → Bool) =>
      if |μ - ∑ j ∈ T, if eAssign.symm yr j = true then 1 else -1| ≤ 1 then
        bernoulliPMF pv (eAssign.symm yr) else 0) (fun z => by simp)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hfac : ∀ r : compType → Bool,
        (if |μ - ∑ j ∈ T, (if eAssign.symm (y, r) j then (1 : Int) else -1)| ≤ 1 then
          bernoulliPMF pv (eAssign.symm (y, r)) else 0) =
        (if |μ - signedSum y| ≤ 1 then bernoulliPMF pvT y else 0) *
          ∏ j : compType, (if r j then pv j.1 else 1 - pv j.1) := by
      intro r
      rw [hsum_z y r, hpmf_z y r]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun r _ => hfac r, ← Finset.mul_sum]
    have hr1 : ∑ r : compType → Bool, ∏ j : compType, (if r j then pv j.1 else 1 - pv j.1) = 1 := by
      rw [← Fintype.prod_sum (fun (j : compType) (b : Bool) => if b then pv j.1 else 1 - pv j.1)]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [Fintype.sum_bool]
      simp
    rw [hr1, mul_one]
  rw [hprob_eq]
  exact hthm

end Theorem4

end PNP.EGMR20HoeffdingBernoulliMidCore



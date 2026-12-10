/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CSS16LTFRegularAntiConcCore
import PNP.KOS04HalfspaceLearningAndPTFTheorem

/-!
# CSS '16 Appendix B: Inline `ABFR94` PTF-Parity Bound and Near-Optimal Depth-2 `n^{3/2 - γ}` Wire LB

This module formalizes Appendix B (`Theorem B.1`, `Theorem B.2`, and repaired `Claim B.3` under
`[CSS16-P2-E3]`) of Ruiwen Chen, Rahul Santhanam, and Srikanth Srinivasan, *Average-Case Lower
Bounds and Satisfiability Algorithms for Small Threshold Circuits* (*CCC 2016*, LIPIcs Vol. 50,
pp. 1:1–1:35, `https://doi.org/10.4230/LIPIcs.CCC.2016.1`; ECCC `TR15-191`), with zero external
black-boxes and zero `Spec` wrappers.

## Main Results and Verified Repairs

1. **Inline `ABFR94` Degree-`t` PTF Parity Correlation Bound (`Section 1`, `Theorem B.2`):**
   - Proves a self-contained finite homogeneous linear-system kernel theorem
     (`exists_nonzero_kernel_vec`) by `Finset` induction with zero external rank/dimension imports.
   - Proves the exact pure-`ℕ` central binomial bound `(m.choose (m / 2))^2 * (m + 1) ≤ 4^m`
     (`central_binom_sq_mul_le`) and weak-to-strict PTF perturbation (`hasPTFDegree_of_decide_le`).
   - Discharges **`Theorem B.2` (`css16_theorem_b_2_abfr`, Aspnes–Beigel–Furst–Rudich 1994)**:
     for every `f : Cube m → Bool` with `HasPTFDegree f t`,
     `boolCorr f parityBool ≤ ((t + 1) * m.choose (m / 2)) / 2^m ≤ (t + 1) / √(m + 1)`.
2. **Depth-1 PTF Degree and Depth-2 Junta-Bottom PTF Representation (`Section 2`):**
   - Proves every `D`-junta Boolean function has `sgn ∘ g ∈ polyDegLE m D` (`sgn_junta_mem_polyDegLE`),
     every depth-`1` `ThresholdCircuit m 1` has `HasPTFDegree C.eval 1` (`depth1_hasPTFDegree_one`),
     and every depth-`2` `ThresholdCircuit m 2` whose bottom `LTFGate`s have `fanIn ≤ D` satisfies
     `HasPTFDegree C.eval (max 1 D)` (`depth2_bounded_bottom_hasPTFDegree`).
3. **Multiplicative Bernoulli Chernoff Bounds and `[CSS16-P2-E3]` Repair (`Section 3`):**
   - Proves upper-tail (`setWeight_card_inter_ge_two_mul_le`) and lower-tail
     (`setWeight_card_le_half_le`) Chernoff bounds over `setWeight p` directly from `sum_finset_prod`,
     plus the elementary polynomial-vs-exponential bound `exp_neg_le_pow_div`.
   - Documents `[CSS16-P2-E3]` via `css16_claim_b_3_exponent_audit`: the printed `α_old = γ / 3`
     yields negative surviving fan-in exponent `β - (1 - α_old) = -γ / 6 < 0`, whereas `α = 2γ / 3`
     and `β = 1 - γ / 2` together with surviving-variable event `E_0 : |I| ≥ (1 / 2) n^α` close all
     four exponent constraints with `±γ / 6` margin.
4. **Repaired `Claim B.3` and Near-Optimal Depth-2 `Theorem B.1` (`Section 4`):**
   - Proves **`Claim B.3` (`css16_claim_b_3_repaired`)** and **`Theorem B.1`
     (`css16_theorem_b_1_closed_form`, `css16_theorem_b_1_depth2_wire_parity`)**: for every
     `0 < γ ≤ 1` (`ε = 1 / 2 - γ < 1 / 2`), there is an explicit `N_0` such that for all `n ≥ N_0`,
     every `C : ThresholdCircuit n 2` with `(C.wireCount : ℝ) ≤ n^{3/2 - γ}` satisfies
     `boolCorr C.eval parityBool ≤ 9 · n^{-γ / 12}`.

## References

- Ruiwen Chen, Rahul Santhanam, and Srikanth Srinivasan (2016), *Average-Case Lower Bounds and
  Satisfiability Algorithms for Small Threshold Circuits*, *CCC 2016*, LIPIcs Vol. 50, pp. 1:1–1:35
  (`https://doi.org/10.4230/LIPIcs.CCC.2016.1`).
- James Aspnes, Richard Beigel, Merrick Furst, and Steven Rudich (1994), *The expressive power of
  voting polynomials*, *Combinatorica* 14(2):135–148 (`https://doi.org/10.1007/BF01215346`).
-/

set_option autoImplicit false

namespace PNP.CSS16Depth2AndABFRCore

open scoped BigOperators
open Classical
open Finset
open PNP.KOS04PeresHalfspaceNoiseCore
open PNP.CSS16ThresholdNoiseCore
open PNP.CSS16LTFRegularAntiConcCore
open PNP.KOS04HalfspaceLearningAndPTFTheorem
  (numLowDegree numLowDegree_eq_sum_choose polyDegLE chi_mem_polyDegLE polyDegLE_mono
    const_mem_polyDegLE coord_mem_polyDegLE mul_mem_polyDegLE fourierCoeff_eq_zero_of_mem_polyDegLE
    HasPTFDegree)

/-! ## Section 1: Finite Kernel Lemma, Central Binomial Bound, and Inline `ABFR94` (`Theorem B.2`) -/

/-- **Finite Homogeneous Linear-System Kernel Lemma (`exists_nonzero_kernel_vec`):**
For any matrix `M : α → β → ℝ` and finite index sets `s : Finset α`, `t : Finset β` with
`s.card < t.card`, there exists `c : β → ℝ` supported on `t` with `(∃ b ∈ t, c b ≠ 0)` and
`∀ a ∈ s, ∑ b ∈ t, c b * M a b = 0`. -/
theorem exists_nonzero_kernel_vec {α β : Type} (M : α → β → ℝ) :
    ∀ (s : Finset α) (t : Finset β), s.card < t.card →
      ∃ c : β → ℝ, (∃ b ∈ t, c b ≠ 0) ∧ (∀ b, b ∉ t → c b = 0) ∧
        (∀ a ∈ s, ∑ b ∈ t, c b * M a b = 0) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro t ht
      have hne : t.Nonempty := Finset.card_pos.mp (by simpa using ht)
      obtain ⟨b0, hb0⟩ := hne
      refine ⟨fun b => if b = b0 then 1 else 0, ⟨b0, hb0, by simp⟩, ?_, by simp⟩
      intro b hnot
      have hne0 : b ≠ b0 := fun hEq => hnot (hEq ▸ hb0)
      exact ite_false_of hne0
  | @insert a0 s ha0 ih =>
      intro t ht
      rw [Finset.card_insert_of_notMem ha0] at ht
      have ht_pos : 0 < t.card := by omega
      obtain ⟨b0, hb0⟩ := Finset.card_pos.mp ht_pos
      have hcard0 : s.card < (t.erase b0).card := by
        rw [Finset.card_erase_of_mem hb0]
        omega
      obtain ⟨c1, ⟨b1, hb1_er, hc1_ne⟩, hc1_supp, hc1_zero⟩ := ih (t.erase b0) hcard0
      have hb1_t : b1 ∈ t := Finset.mem_of_mem_erase hb1_er
      have hc1_b0 : c1 b0 = 0 := hc1_supp b0 (Finset.notMem_erase b0 t)
      have hc1_sum : ∀ a ∈ s, ∑ b ∈ t, c1 b * M a b = 0 := by
        intro a ha
        rw [← Finset.add_sum_erase t _ hb0, hc1_b0, zero_mul, zero_add]
        exact hc1_zero a ha
      have hcard1 : s.card < (t.erase b1).card := by
        rw [Finset.card_erase_of_mem hb1_t]
        omega
      obtain ⟨c2, ⟨b2, hb2_er, hc2_ne⟩, hc2_supp, hc2_zero⟩ := ih (t.erase b1) hcard1
      have hb2_t : b2 ∈ t := Finset.mem_of_mem_erase hb2_er
      have hc2_b1 : c2 b1 = 0 := hc2_supp b1 (Finset.notMem_erase b1 t)
      have hc2_sum : ∀ a ∈ s, ∑ b ∈ t, c2 b * M a b = 0 := by
        intro a ha
        rw [← Finset.add_sum_erase t _ hb1_t, hc2_b1, zero_mul, zero_add]
        exact hc2_zero a ha
      let v1 : ℝ := ∑ b ∈ t, c1 b * M a0 b
      let v2 : ℝ := ∑ b ∈ t, c2 b * M a0 b
      by_cases hv2 : v2 = 0
      · refine ⟨c2, ⟨b2, hb2_t, hc2_ne⟩, ?_, ?_⟩
        · intro b hb
          exact hc2_supp b (fun hmem => hb (Finset.mem_of_mem_erase hmem))
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | has
          · exact hv2
          · exact hc2_sum a has
      · refine ⟨fun b => v2 * c1 b - v1 * c2 b, ⟨b1, hb1_t, ?_⟩, ?_, ?_⟩
        · dsimp only
          rw [hc2_b1, mul_zero, sub_zero]
          exact mul_ne_zero hv2 hc1_ne
        · intro b hb
          dsimp only
          have h1 : c1 b = 0 := hc1_supp b (fun hmem => hb (Finset.mem_of_mem_erase hmem))
          have h2 : c2 b = 0 := hc2_supp b (fun hmem => hb (Finset.mem_of_mem_erase hmem))
          rw [h1, h2]
          ring
        · intro a ha
          have hlin : ∑ b ∈ t, (v2 * c1 b - v1 * c2 b) * M a b =
              v2 * (∑ b ∈ t, c1 b * M a b) - v1 * (∑ b ∈ t, c2 b * M a b) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun _ _ => by ring)
          rw [hlin]
          rcases Finset.mem_insert.mp ha with rfl | has
          · change v2 * v1 - v1 * v2 = 0
            ring
          · rw [hc1_sum a has, hc2_sum a has]
            ring

/-- Finite sums of elements of `polyDegLE m d` remain in `polyDegLE m d`. -/
theorem sum_mem_polyDegLE {m d : ℕ} {ι : Type} (s : Finset ι) (f : ι → Cube m → ℝ)
    (hf : ∀ i ∈ s, f i ∈ polyDegLE m d) :
    (fun x => ∑ i ∈ s, f i x) ∈ polyDegLE m d := by
  have heq : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by
    funext x
    simp
  rw [heq]
  exact Submodule.sum_mem (polyDegLE m d) hf

/-- If `A.card < numLowDegree m d`, there exists a nonzero polynomial `R ∈ polyDegLE m d` vanishing
at every point of `A`. -/
theorem exists_nonzero_polyDegLE_vanishing {m d : ℕ} (A : Finset (Cube m))
    (hcard : A.card < numLowDegree m d) :
    ∃ R ∈ polyDegLE m d, (∃ x0 : Cube m, R x0 ≠ 0) ∧ (∀ x ∈ A, R x = 0) := by
  let B : Finset (Finset (Fin m)) := Finset.univ.filter (fun T => T.card ≤ d)
  have hAB : A.card < B.card := hcard
  obtain ⟨c, ⟨T0, hT0B, hcT0⟩, _, hvan⟩ :=
    exists_nonzero_kernel_vec (fun (x : Cube m) (T : Finset (Fin m)) => chi T x) A B hAB
  let R : Cube m → ℝ := fun x => ∑ T ∈ B, c T * chi T x
  have hR_mem : R ∈ polyDegLE m d := by
    refine sum_mem_polyDegLE B (fun T x => c T * chi T x) (fun T hTB => ?_)
    have hT_le : T.card ≤ d := (Finset.mem_filter.mp hTB).2
    have hsmul : (fun x => c T * chi T x) = c T • chi T := rfl
    rw [hsmul]
    exact Submodule.smul_mem _ (c T) (chi_mem_polyDegLE hT_le)
  have hR_ne : ∃ x0 : Cube m, R x0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hfc0 : fourierCoeff R T0 = 0 := by
      unfold fourierCoeff
      simp [hall]
    have hfc_eq : fourierCoeff R T0 = c T0 := by
      unfold fourierCoeff R
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_div]
      have hterm : ∀ T ∈ B, (∑ x : Cube m, c T * chi T x * chi T0 x) / 2 ^ m =
          if T = T0 then c T0 else 0 := by
        intro T _
        have h1 : (∑ x : Cube m, c T * chi T x * chi T0 x) / 2 ^ m =
            c T * fourierCoeff (chi T) T0 := by
          unfold fourierCoeff
          rw [← mul_div_assoc, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h1, fourierCoeff_chi]
        by_cases hTT0 : T = T0
        · subst hTT0
          simp
        · have hne' : T0 ≠ T := Ne.symm hTT0
          simp [hTT0, hne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' B T0 (fun _ => c T0),
        ite_true_of hT0B]
    exact hcT0 (hfc_eq.symm.trans hfc0)
  exact ⟨R, hR_mem, hR_ne, hvan⟩

/-- Symmetric binomial tail inequality: for `t < m` and `d = (m - 1 - t) / 2`,
`2^m ≤ 2 · numLowDegree m d + (t + 1) · m.choose (m / 2)`. -/
theorem two_pow_le_two_mul_numLowDegree_add {m t : ℕ} (htm : t < m) :
    2 ^ m ≤ 2 * numLowDegree m ((m - 1 - t) / 2) + (t + 1) * m.choose (m / 2) := by
  set d : ℕ := (m - 1 - t) / 2
  rw [numLowDegree_eq_sum_choose, ← Nat.sum_range_choose m]
  have hd_lt : 2 * d < m := by omega
  have h1 : d + 1 ≤ m - d := by omega
  have h2 : m - d ≤ m + 1 := by omega
  -- Split `range (m + 1) = Ico 0 (d + 1) ∪ Ico (d + 1) (m - d) ∪ Ico (m - d) (m + 1)`.
  have hIco0 : ∀ k : ℕ, Finset.Ico 0 k = Finset.range k := fun k => by ext x; simp
  have hsplit1 : ∑ j ∈ Finset.range (m + 1), m.choose j =
      (∑ j ∈ Finset.Ico 0 (m - d), m.choose j) +
        (∑ j ∈ Finset.Ico (m - d) (m + 1), m.choose j) := by
    rw [← hIco0 (m + 1)]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) h2).symm
  have hsplit2 : ∑ j ∈ Finset.Ico 0 (m - d), m.choose j =
      (∑ j ∈ Finset.range (d + 1), m.choose j) +
        (∑ j ∈ Finset.Ico (d + 1) (m - d), m.choose j) := by
    rw [← hIco0 (d + 1)]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) h1).symm
  have hupper_symm : ∑ j ∈ Finset.Ico (m - d) (m + 1), m.choose j =
      ∑ k ∈ Finset.range (d + 1), m.choose k := by
    refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      omega
    · intro j1 hj1 j2 hj2 hEq
      rw [Finset.mem_Ico] at hj1 hj2
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨m - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact (Nat.choose_symm (by omega : j ≤ m)).symm
  have hmid_le : ∑ j ∈ Finset.Ico (d + 1) (m - d), m.choose j ≤ (t + 1) * m.choose (m / 2) := by
    calc ∑ j ∈ Finset.Ico (d + 1) (m - d), m.choose j
        ≤ ∑ _j ∈ Finset.Ico (d + 1) (m - d), m.choose (m / 2) :=
          Finset.sum_le_sum (fun j _ => Nat.choose_le_middle j m)
      _ = ((m - d) - (d + 1)) * m.choose (m / 2) := by
          simp [Nat.card_Ico]
      _ ≤ (t + 1) * m.choose (m / 2) := by
          refine Nat.mul_le_mul_right _ ?_
          omega
  rw [hsplit1, hsplit2, hupper_symm]
  omega

/-- Elementary absorption identity `(n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)`. -/
theorem succ_mul_choose_eq :
    ∀ (n k : ℕ), (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)
  | 0, 0 => by simp
  | 0, k + 1 => by simp [Nat.choose_succ_succ]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
      have ih1 := succ_mul_choose_eq n k
      have ih2 := succ_mul_choose_eq n (k + 1)
      have hp1 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
        Nat.choose_succ_succ n k
      have hp2 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      calc (n + 2) * (n + 1).choose (k + 1)
          = (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by
            conv_lhs => enter [1, 2]; rw [hp1]
        _ = (n + 1) * n.choose k + (n + 1).choose (k + 1) + (n + 1) * n.choose (k + 1) := by ring
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 1) +
              (n + 1).choose (k + 2) * (k + 2) := by rw [ih1, ih2]
        _ = ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) * (k + 2) := by ring
        _ = (n + 2).choose (k + 2) * (k + 2) := by rw [← hp2]

/-- Pure-`ℕ` central binomial bound for even dimensions:
`((2 r).choose r)^2 * (2 r + 1) ≤ 4^{2 r}`. -/
theorem central_binom_even_sq_mul_le :
    ∀ r : ℕ, ((2 * r).choose r) ^ 2 * (2 * r + 1) ≤ 4 ^ (2 * r)
  | 0 => by simp
  | r + 1 => by
      have ih := central_binom_even_sq_mul_le r
      -- Establish `((2r + 2).choose (r + 1)) * (r + 1) = 2 * (2r + 1) * (2r).choose r`.
      have h1 : (2 * r + 2) * (2 * r + 1).choose r =
          (2 * r + 2).choose (r + 1) * (r + 1) :=
        succ_mul_choose_eq (2 * r + 1) r
      have hsymm : (2 * r + 1).choose r = (2 * r + 1).choose (r + 1) :=
        Nat.choose_symm_of_eq_add (by omega)
      have h2 : (2 * r + 1) * (2 * r).choose r =
          (2 * r + 1).choose (r + 1) * (r + 1) :=
        succ_mul_choose_eq (2 * r) r
      have hrec : (2 * r + 2).choose (r + 1) * (r + 1) =
          2 * (2 * r + 1) * (2 * r).choose r := by
        have hmul : (2 * r + 2) * ((2 * r + 1).choose (r + 1) * (r + 1)) =
            ((2 * r + 2).choose (r + 1) * (r + 1)) * (r + 1) := by
          calc (2 * r + 2) * ((2 * r + 1).choose (r + 1) * (r + 1))
              = ((2 * r + 2) * (2 * r + 1).choose r) * (r + 1) := by rw [← hsymm]; ring
            _ = ((2 * r + 2).choose (r + 1) * (r + 1)) * (r + 1) := by rw [h1]
        rw [← h2] at hmul
        have hrew : (2 * r + 2) * ((2 * r + 1) * (2 * r).choose r) =
            (2 * (2 * r + 1) * (2 * r).choose r) * (r + 1) := by ring
        rw [hrew] at hmul
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r) hmul.symm
      have hquad : (2 * r + 1) * (2 * r + 3) ≤ 4 * (r + 1) ^ 2 := by nlinarith
      have hmain : (((2 * (r + 1)).choose (r + 1)) ^ 2 * (2 * (r + 1) + 1)) * (r + 1) ^ 2 ≤
          4 ^ (2 * (r + 1)) * (r + 1) ^ 2 := by
        have heq_idx : 2 * (r + 1) = 2 * r + 2 := by ring
        have heq_odd : 2 * r + 2 + 1 = 2 * r + 3 := by ring
        rw [heq_idx, heq_odd]
        calc ((2 * r + 2).choose (r + 1)) ^ 2 * (2 * r + 3) * (r + 1) ^ 2
            = ((2 * r + 2).choose (r + 1) * (r + 1)) ^ 2 * (2 * r + 3) := by ring
          _ = (2 * (2 * r + 1) * (2 * r).choose r) ^ 2 * (2 * r + 3) := by rw [hrec]
          _ = 4 * ((2 * r + 1) * (2 * r + 3)) * (((2 * r).choose r) ^ 2 * (2 * r + 1)) := by ring
          _ ≤ 4 * (4 * (r + 1) ^ 2) * 4 ^ (2 * r) := by
              refine Nat.mul_le_mul (Nat.mul_le_mul_left 4 hquad) ih
          _ = 4 ^ (2 * r + 2) * (r + 1) ^ 2 := by rw [pow_add]; ring
      exact Nat.le_of_mul_le_mul_right hmain (by positivity : 0 < (r + 1) ^ 2)

/-- **Elementary All-`m` Central Binomial Bound (`central_binom_sq_mul_le`):**
For every `m : ℕ`, `(m.choose (m / 2))^2 * (m + 1) ≤ 4^m`. -/
theorem central_binom_sq_mul_le (m : ℕ) :
    (m.choose (m / 2)) ^ 2 * (m + 1) ≤ 4 ^ m := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · have hdiv : (2 * r) / 2 = r := by omega
    rw [hdiv]
    exact central_binom_even_sq_mul_le r
  · have hdiv : (2 * r + 1) / 2 = r := by omega
    rw [hdiv]
    have hdouble : (2 * r + 2).choose (r + 1) = 2 * (2 * r + 1).choose r := by
      have hpascal : (2 * r + 2).choose (r + 1) =
          (2 * r + 1).choose r + (2 * r + 1).choose (r + 1) :=
        Nat.choose_succ_succ (2 * r + 1) r
      have hsymm : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r :=
        Nat.choose_symm_of_eq_add (by omega)
      omega
    have heven := central_binom_even_sq_mul_le (r + 1)
    have hidx : 2 * (r + 1) = 2 * r + 2 := by ring
    rw [hidx, hdouble] at heven
    have hle : 4 * (((2 * r + 1).choose r) ^ 2 * (2 * r + 2)) ≤ 4 * 4 ^ (2 * r + 1) := by
      calc 4 * (((2 * r + 1).choose r) ^ 2 * (2 * r + 2))
          ≤ (2 * (2 * r + 1).choose r) ^ 2 * (2 * r + 2 + 1) := by nlinarith
        _ ≤ 4 ^ (2 * r + 2) := heven
        _ = 4 * 4 ^ (2 * r + 1) := by rw [pow_succ']
    exact Nat.le_of_mul_le_mul_left hle (by omega)

/-- Real square-root corollary of `central_binom_sq_mul_le`:
`(m.choose (m / 2) : ℝ) / 2^m ≤ 1 / √(m + 1)`. -/
theorem central_binom_div_two_pow_le (m : ℕ) :
    (m.choose (m / 2) : ℝ) / 2 ^ m ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr hm_pos
  have h2_pos : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_le_div_iff₀ h2_pos hsqrt_pos, one_mul]
  have hnat : ((m.choose (m / 2) : ℝ)) ^ 2 * ((m : ℝ) + 1) ≤ (4 : ℝ) ^ m := by
    exact_mod_cast central_binom_sq_mul_le m
  have hsq : ((m.choose (m / 2) : ℝ) * Real.sqrt ((m : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hm_pos.le]
    have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm]
      norm_num [pow_mul]
    linarith
  exact le_of_sq_le_sq hsq h2_pos.le

/-- Weak sign representation `∀ x, f x = decide (0 ≤ P x)` (`P ∈ polyDegLE m t`) implies strict
`HasPTFDegree f t` via finite margin perturbation on `Cube m`. -/
theorem hasPTFDegree_of_decide_nonneg {m t : ℕ} {f : Cube m → Bool} {P : Cube m → ℝ}
    (hP : P ∈ polyDegLE m t) (hf : ∀ x : Cube m, f x = decide (0 ≤ P x)) :
    HasPTFDegree f t := by
  let Sneg : Finset (Cube m) := Finset.univ.filter (fun x : Cube m => P x < 0)
  by_cases hne : Sneg.Nonempty
  · let μ : ℝ := Sneg.inf' hne (fun x => - P x)
    have hμ_pos : 0 < μ := by
      rw [Finset.lt_inf'_iff]
      intro x hx
      have hlt : P x < 0 := (Finset.mem_filter.mp hx).2
      linarith
    refine ⟨fun x => P x + μ / 2, ?_, fun x => ⟨?_, ?_⟩⟩
    · exact Submodule.add_mem _ hP (const_mem_polyDegLE (μ / 2) t)
    · intro htrue
      rw [hf x, decide_eq_true_eq] at htrue
      linarith
    · intro hfalse
      rw [hf x, decide_eq_false_iff_not] at hfalse
      have hlt : P x < 0 := not_le.mp hfalse
      have hx_mem : x ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩
      have hle_inf : μ ≤ - P x := Finset.inf'_le (fun y => - P y) hx_mem
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun x => P x + 1, Submodule.add_mem _ hP (const_mem_polyDegLE 1 t), fun x => ⟨?_, ?_⟩⟩
    · intro htrue
      rw [hf x, decide_eq_true_eq] at htrue
      linarith
    · intro hfalse
      rw [hf x, decide_eq_false_iff_not] at hfalse
      have hlt : P x < 0 := not_le.mp hfalse
      have hx_mem : x ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩
      rw [hne] at hx_mem
      exact absurd hx_mem (Finset.notMem_empty x)

/-- Negating a Boolean function preserves `HasPTFDegree f t`. -/
theorem hasPTFDegree_not {m t : ℕ} {f : Cube m → Bool} (hf : HasPTFDegree f t) :
    HasPTFDegree (fun x => !(f x)) t := by
  obtain ⟨q, hq, hsign⟩ := hf
  refine ⟨-q, Submodule.neg_mem _ hq, fun x => ⟨?_, ?_⟩⟩
  · intro htrue
    have hfalse : f x = false := by simpa using htrue
    have hlt := (hsign x).2 hfalse
    simp only [Pi.neg_apply]
    linarith
  · intro hfalse
    have htrue : f x = true := by simpa using hfalse
    have hgt := (hsign x).1 htrue
    simp only [Pi.neg_apply]
    linarith

/-- **One-Sided `ABFR94` Disagreement Bound (`abfr_disagreement_card_ge`):**
If `t < m` and `HasPTFDegree f t`, then `f` disagrees with `parityBool` on at least
`numLowDegree m ((m - 1 - t) / 2)` points of `Cube m`. -/
theorem abfr_disagreement_card_ge {m t : ℕ} (htm : t < m) {f : Cube m → Bool}
    (hf : HasPTFDegree f t) :
    numLowDegree m ((m - 1 - t) / 2) ≤
      (Finset.univ.filter (fun x : Cube m => f x ≠ parityBool x)).card := by
  set d : ℕ := (m - 1 - t) / 2
  let A : Finset (Cube m) := Finset.univ.filter (fun x : Cube m => f x ≠ parityBool x)
  by_contra hlt_not
  have hlt : A.card < numLowDegree m d := not_le.mp hlt_not
  obtain ⟨q, hq, hsign⟩ := hf
  -- Set `P = -q` so that `sgn (f x) * P x > 0` for every `x : Cube m`.
  let P : Cube m → ℝ := -q
  have hP_mem : P ∈ polyDegLE m t := Submodule.neg_mem _ hq
  have hP_pos : ∀ x : Cube m, 0 < sgn (f x) * P x := by
    intro x
    dsimp [P]
    cases hfx : f x
    · have hlt_q := (hsign x).2 hfx
      simp only [sgn_false, one_mul, neg_pos]
      exact hlt_q
    · have hgt_q := (hsign x).1 hfx
      simp only [sgn_true]
      linarith
  obtain ⟨R, hR_mem, ⟨x0, hx0⟩, hR_van⟩ := exists_nonzero_polyDegLE_vanishing A hlt
  have hPR2_mem : P * (R * R) ∈ polyDegLE m (t + (d + d)) :=
    mul_mem_polyDegLE hP_mem (mul_mem_polyDegLE hR_mem hR_mem)
  have hdeg_lt : t + (d + d) < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hfc_zero := fourierCoeff_eq_zero_of_mem_polyDegLE hPR2_mem hdeg_lt
  unfold fourierCoeff at hfc_zero
  have h2_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hsum_zero : ∑ x : Cube m, (P * (R * R)) x * chi Finset.univ x = 0 :=
    (div_eq_zero_iff.mp hfc_zero).resolve_right h2_ne
  -- Rewrite every term as `0` on `A` and `(sgn (f x) * P x) * (R x)^2 ≥ 0` outside `A`.
  have hterm_nn : ∀ x : Cube m, 0 ≤ (P * (R * R)) x * chi Finset.univ x := by
    intro x
    rw [ ← sgn_parityBool]
    change 0 ≤ P x * (R x * R x) * sgn (parityBool x)
    by_cases hxA : x ∈ A
    · rw [hR_van x hxA]
      ring_nf
      exact le_refl 0
    · have heq_f : f x = parityBool x := by
        by_contra hne
        exact hxA (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
      rw [← heq_f]
      have hrew : P x * (R x * R x) * sgn (f x) = (sgn (f x) * P x) * (R x ^ 2) := by ring
      rw [hrew]
      exact mul_nonneg (hP_pos x).le (sq_nonneg (R x))
  have hx0_notA : x0 ∉ A := fun hmem => hx0 (hR_van x0 hmem)
  have hx0_eq : f x0 = parityBool x0 := by
    by_contra hne
    exact hx0_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ x0, hne⟩)
  have hterm_pos : 0 < (P * (R * R)) x0 * chi Finset.univ x0 := by
    rw [← sgn_parityBool]
    change 0 < P x0 * (R x0 * R x0) * sgn (parityBool x0)
    rw [← hx0_eq]
    have hrew : P x0 * (R x0 * R x0) * sgn (f x0) = (sgn (f x0) * P x0) * (R x0 ^ 2) := by ring
    rw [hrew]
    exact mul_pos (hP_pos x0) (sq_pos_of_ne_zero hx0)
  have hsum_pos : 0 < ∑ x : Cube m, (P * (R * R)) x * chi Finset.univ x :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun x _ => hterm_nn x) (Finset.mem_univ x0))
  linarith

/-- **CSS '16 `Theorem B.2` (`css16_theorem_b_2_abfr`, Aspnes–Beigel–Furst–Rudich 1994):**
Every degree-`t` polynomial threshold function `f : Cube m → Bool` (`HasPTFDegree f t`) satisfies:
1. `boolCorr f parityBool ≤ ((t + 1) · m.choose (m / 2)) / 2^m`, and
2. `boolCorr f parityBool ≤ (t + 1) / √(m + 1)`. -/
theorem css16_theorem_b_2_abfr {m t : ℕ} {f : Cube m → Bool} (hf : HasPTFDegree f t) :
    boolCorr f parityBool ≤ (((t : ℝ) + 1) * (m.choose (m / 2) : ℝ)) / 2 ^ m ∧
      boolCorr f parityBool ≤ ((t : ℝ) + 1) / Real.sqrt ((m : ℝ) + 1) := by
  have hbinom_bound : boolCorr f parityBool ≤
      (((t : ℝ) + 1) * (m.choose (m / 2) : ℝ)) / 2 ^ m := by
    by_cases htm : t < m
    · -- Signed correlation upper bound from `abfr_disagreement_card_ge`.
      have hsigned : ∀ g : Cube m → Bool, HasPTFDegree g t →
          (∑ x : Cube m, sgn (g x) * sgn (parityBool x)) / 2 ^ m ≤
            (((t : ℝ) + 1) * (m.choose (m / 2) : ℝ)) / 2 ^ m := by
        intro g hg
        let A : Finset (Cube m) := Finset.univ.filter (fun x : Cube m => g x ≠ parityBool x)
        have hdis := abfr_disagreement_card_ge htm hg
        have htail := two_pow_le_two_mul_numLowDegree_add htm
        have h2_pos : (0 : ℝ) < 2 ^ m := by positivity
        have hsum_eq : ∑ x : Cube m, sgn (g x) * sgn (parityBool x) =
            (2 : ℝ) ^ m - 2 * (A.card : ℝ) := by
          have hpt : ∀ x : Cube m, sgn (g x) * sgn (parityBool x) =
              1 - 2 * (if g x ≠ parityBool x then (1 : ℝ) else 0) := by
            intro x
            cases g x <;> cases parityBool x <;> norm_num
          simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, mul_one]
          rw [card_cube, ← Finset.sum_filter]
          simp [A]
        rw [hsum_eq]
        refine div_le_div_of_nonneg_right ?_ h2_pos.le
        have hnat : 2 ^ m ≤ 2 * A.card + (t + 1) * m.choose (m / 2) :=
          htail.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hdis) _)
        have hreal : (2 : ℝ) ^ m ≤
            2 * (A.card : ℝ) + ((t : ℝ) + 1) * (m.choose (m / 2) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hpos := hsigned f hf
      have hneg := hsigned (fun x => !(f x)) (hasPTFDegree_not hf)
      have hneg_eq : (∑ x : Cube m, sgn (!(f x)) * sgn (parityBool x)) / 2 ^ m =
          - ((∑ x : Cube m, sgn (f x) * sgn (parityBool x)) / 2 ^ m) := by
        have hpt : ∀ x : Cube m, sgn (!(f x)) * sgn (parityBool x) =
            - (sgn (f x) * sgn (parityBool x)) := by
          intro x
          cases f x <;> norm_num
        simp only [hpt, Finset.sum_neg_distrib, neg_div]
      rw [hneg_eq] at hneg
      unfold boolCorr
      rw [abs_le]
      exact ⟨by linarith, hpos⟩
    · -- Trivial regime `m ≤ t`: `(t + 1) * C(m, m / 2) ≥ (m + 1) * C(m, m / 2) ≥ 2^m`.
      have hmt : m ≤ t := not_lt.mp htm
      have h2m_le : 2 ^ m ≤ (t + 1) * m.choose (m / 2) := by
        calc 2 ^ m
            = ∑ j ∈ Finset.range (m + 1), m.choose j := (Nat.sum_range_choose m).symm
          _ ≤ ∑ _j ∈ Finset.range (m + 1), m.choose (m / 2) :=
              Finset.sum_le_sum (fun j _ => Nat.choose_le_middle j m)
          _ = (m + 1) * m.choose (m / 2) := by simp
          _ ≤ (t + 1) * m.choose (m / 2) := Nat.mul_le_mul_right _ (by omega)
      have h2_pos : (0 : ℝ) < 2 ^ m := by positivity
      have h1_le : (1 : ℝ) ≤ (((t : ℝ) + 1) * (m.choose (m / 2) : ℝ)) / 2 ^ m := by
        rw [one_le_div h2_pos]
        exact_mod_cast h2m_le
      exact (boolCorr_mem_Icc f parityBool).2.trans h1_le
  refine ⟨hbinom_bound, ?_⟩
  calc boolCorr f parityBool
      ≤ ((t : ℝ) + 1) * ((m.choose (m / 2) : ℝ) / 2 ^ m) := by
        simpa [mul_div_assoc] using hbinom_bound
    _ ≤ ((t : ℝ) + 1) * (1 / Real.sqrt ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (central_binom_div_two_pow_le m) (by positivity)
    _ = ((t : ℝ) + 1) / Real.sqrt ((m : ℝ) + 1) := by ring

/-! ## Section 2: `D`-Junta Degree, Depth-1 PTFs, and Depth-2 Bounded-Bottom PTFs -/

/-- Flipping coordinate `i0 : Fin m` of `x : Cube m`. -/
def flipCoord {m : ℕ} (i0 : Fin m) (x : Cube m) : Cube m :=
  fun i => if i = i0 then !(x i) else x i

/-- `flipCoord i0` is an involution on `Cube m`. -/
theorem flipCoord_involutive {m : ℕ} (i0 : Fin m) :
    Function.Involutive (flipCoord i0) := by
  intro x
  funext i
  by_cases h : i = i0 <;> simp [flipCoord, h]

/-- Evaluating `chi T` on `flipCoord i0 x` negates `chi T x` whenever `i0 ∈ T`. -/
theorem chi_flipCoord_of_mem {m : ℕ} {T : Finset (Fin m)} {i0 : Fin m} (hi0 : i0 ∈ T)
    (x : Cube m) :
    chi T (flipCoord i0 x) = - chi T x := by
  unfold chi
  rw [← Finset.mul_prod_erase T _ hi0]
  conv_rhs => rw [← Finset.mul_prod_erase T _ hi0]
  have hhead : sgn (flipCoord i0 x i0) = - sgn (x i0) := by
    simp only [flipCoord, ite_true]
    cases x i0 <;> norm_num
  have hrest : ∏ j ∈ T.erase i0, sgn (flipCoord i0 x j) =
      ∏ j ∈ T.erase i0, sgn (x j) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hne : j ≠ i0 := Finset.ne_of_mem_erase hj
    simp [flipCoord, hne]
  rw [hhead, hrest]
  ring

/-- **Exact Degree of a `D`-Junta (`sgn_junta_mem_polyDegLE`):**
If `g : Cube m → Bool` depends only on coordinates in `S : Finset (Fin m)` with `S.card ≤ D`, then
`(fun x => sgn (g x)) ∈ polyDegLE m D`. -/
theorem sgn_junta_mem_polyDegLE {m D : ℕ} {g : Cube m → Bool} {S : Finset (Fin m)}
    (hS : S.card ≤ D)
    (hjunta : ∀ x y : Cube m, (∀ i ∈ S, x i = y i) → g x = g y) :
    (fun x : Cube m => sgn (g x)) ∈ polyDegLE m D := by
  have hzero_outside : ∀ T : Finset (Fin m), ¬ (T ⊆ S) →
      fourierCoeff (fun x => sgn (g x)) T = 0 := by
    intro T hnot
    rw [Finset.not_subset] at hnot
    obtain ⟨i0, hi0T, hi0S⟩ := hnot
    let e : Cube m ≃ Cube m := (flipCoord_involutive i0).toPerm
    have hsum : ∑ x : Cube m, sgn (g x) * chi T x =
        - ∑ x : Cube m, sgn (g x) * chi T x := by
      conv_lhs =>
        rw [← Equiv.sum_comp e (fun x => sgn (g x) * chi T x)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      change sgn (g (flipCoord i0 x)) * chi T (flipCoord i0 x) = - (sgn (g x) * chi T x)
      have hg_eq : g (flipCoord i0 x) = g x :=
        hjunta (flipCoord i0 x) x (fun i hi => by
          have hne : i ≠ i0 := fun hEq => hi0S (hEq ▸ hi)
          simp [flipCoord, hne])
      rw [hg_eq, chi_flipCoord_of_mem hi0T x]
      ring
    have hsum0 : ∑ x : Cube m, sgn (g x) * chi T x = 0 := by linarith
    unfold fourierCoeff
    rw [hsum0, zero_div]
  have hinv : (fun x : Cube m => sgn (g x)) =
      fun x : Cube m =>
        ∑ T ∈ S.powerset, fourierCoeff (fun y => sgn (g y)) T * chi T x := by
    funext x
    have hfi := fourier_inversion (fun y : Cube m => sgn (g y)) x
    rw [hfi]
    symm
    refine Finset.sum_subset (Finset.subset_univ S.powerset) (fun T _ hnot => ?_)
    rw [Finset.mem_powerset] at hnot
    rw [hzero_outside T hnot, zero_mul]
  rw [hinv]
  refine sum_mem_polyDegLE S.powerset
    (fun T x => fourierCoeff (fun y => sgn (g y)) T * chi T x) (fun T hT => ?_)
  have hT_le : T.card ≤ D := (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hS
  change fourierCoeff (fun y => sgn (g y)) T • chi T ∈ polyDegLE m D
  exact Submodule.smul_mem _ _ (chi_mem_polyDegLE hT_le)

/-- Every `LTFGate m` with `φ.fanIn ≤ D` has `(fun x => sgn (φ.eval x)) ∈ polyDegLE m D`. -/
theorem sgn_ltfGate_mem_polyDegLE {m D : ℕ} (φ : LTFGate m) (hfan : φ.fanIn ≤ D) :
    (fun x : Cube m => sgn (φ.eval x)) ∈ polyDegLE m D := by
  refine sgn_junta_mem_polyDegLE hfan (fun x y hxy => ?_)
  unfold LTFGate.eval ltf
  congr 1
  have hlin : linForm φ.w x = linForm φ.w y := by
    unfold linForm
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hw : φ.w i = 0
    · simp [hw]
    · have hi : i ∈ φ.supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hw⟩
      rw [hxy i hi]
  rw [hlin]

/-- Every `InputLit m` has `(fun x => sgn (lit.eval x)) ∈ polyDegLE m 1`. -/
theorem sgn_inputLit_mem_polyDegLE_one {m : ℕ} (lit : InputLit m) :
    (fun x : Cube m => sgn (lit.eval x)) ∈ polyDegLE m 1 := by
  cases lit with
  | const b => exact const_mem_polyDegLE (sgn b) 1
  | pos i => exact coord_mem_polyDegLE i
  | neg i =>
      have h : (fun x : Cube m => sgn (!(x i))) = - (fun x : Cube m => sgn (x i)) := by
        funext x
        simp only [Pi.neg_apply]
        cases x i <;> norm_num
      change (fun x : Cube m => sgn (!(x i))) ∈ polyDegLE m 1
      rw [h]
      exact Submodule.neg_mem _ (coord_mem_polyDegLE i)

/-- Every single `LTFGate m` has `HasPTFDegree φ.eval 1`. -/
theorem ltfGate_hasPTFDegree_one {m : ℕ} (φ : LTFGate m) :
    HasPTFDegree φ.eval 1 := by
  let P : Cube m → ℝ := fun x => (∑ i : Fin m, φ.w i * sgn (x i)) - φ.θ
  have hP_mem : P ∈ polyDegLE m 1 := by
    refine Submodule.sub_mem _ ?_ (const_mem_polyDegLE φ.θ 1)
    refine sum_mem_polyDegLE Finset.univ (fun i x => φ.w i * sgn (x i)) (fun i _ => ?_)
    change φ.w i • (fun x : Cube m => sgn (x i)) ∈ polyDegLE m 1
    exact Submodule.smul_mem _ (φ.w i) (coord_mem_polyDegLE i)
  refine hasPTFDegree_of_decide_nonneg hP_mem (fun x => ?_)
  unfold LTFGate.eval ltf linForm P
  simp [sub_nonneg]

/-- Every depth-`0` `ThresholdCircuit m 0` has `HasPTFDegree C.eval 1`. -/
theorem depth0_hasPTFDegree_one {m : ℕ} (C : ThresholdCircuit m 0) :
    HasPTFDegree C.eval 1 := by
  cases C with
  | base lit =>
      refine ⟨fun x => - sgn (lit.eval x),
        Submodule.neg_mem _ (sgn_inputLit_mem_polyDegLE_one lit), fun x => ⟨?_, ?_⟩⟩
      · intro ht
        dsimp only
        change lit.eval x = true at ht
        rw [ht, sgn_true]
        norm_num
      · intro hf
        dsimp only
        change lit.eval x = false at hf
        rw [hf, sgn_false]
        norm_num

/-- Every depth-`1` `ThresholdCircuit m 1` (regardless of bottom gate count) computes either a
literal or a single `LTFGate m` (up to negation), hence satisfies `HasPTFDegree C.eval 1`. -/
theorem depth1_hasPTFDegree_one {m : ℕ} (C : ThresholdCircuit m 1) :
    HasPTFDegree C.eval 1 := by
  rcases C with _| ⟨bot, top⟩
  rcases top with ⟨lit⟩
  -- `bot : Fin k → LTFGate m` and `lit : InputLit (m + k)`.
  cases lit with
  | const b =>
      refine ⟨fun _ => - sgn b, const_mem_polyDegLE (- sgn b) 1, fun x => ?_⟩
      simp only [ThresholdCircuit.eval, InputLit.eval]
      cases b <;> norm_num [sgn]
  | pos w =>
      refine Fin.addCases (fun i => ?_) (fun j => ?_) w
      · have h : ThresholdCircuit.eval (.layer bot (.base (.pos (Fin.castAdd _ i)))) =
            (InputLit.pos i).eval := by
          funext x
          simp [ThresholdCircuit.eval, InputLit.eval]
        rw [h]
        exact depth0_hasPTFDegree_one (.base (.pos i))
      · have h : ThresholdCircuit.eval (.layer bot (.base (.pos (Fin.natAdd m j)))) =
            (bot j).eval := by
          funext x
          simp [ThresholdCircuit.eval, InputLit.eval]
        rw [h]
        exact ltfGate_hasPTFDegree_one (bot j)
  | neg w =>
      refine Fin.addCases (fun i => ?_) (fun j => ?_) w
      · have h : ThresholdCircuit.eval (.layer bot (.base (.neg (Fin.castAdd _ i)))) =
            (InputLit.neg i).eval := by
          funext x
          simp [ThresholdCircuit.eval, InputLit.eval]
        rw [h]
        exact depth0_hasPTFDegree_one (.base (.neg i))
      · have h : ThresholdCircuit.eval (.layer bot (.base (.neg (Fin.natAdd m j)))) =
            fun x => !((bot j).eval x) := by
          funext x
          simp [ThresholdCircuit.eval, InputLit.eval]
        rw [h]
        exact hasPTFDegree_not (ltfGate_hasPTFDegree_one (bot j))

/-- **PTF Degree of a Depth-2 Circuit with Low-Arity Bottom Gates
(`depth2_bounded_bottom_hasPTFDegree`):**
If `bot : Fin k → LTFGate m` satisfies `(bot j).fanIn ≤ D` for every `j : Fin k`, and
`top : ThresholdCircuit (m + k) 1` is any depth-`1` top circuit, then
`(.layer bot top : ThresholdCircuit m 2)` satisfies `HasPTFDegree (.layer bot top).eval (max 1 D)`.
-/
theorem depth2_bounded_bottom_hasPTFDegree {m k D : ℕ} (bot : Fin k → LTFGate m)
    (hbot : ∀ j : Fin k, (bot j).fanIn ≤ D) (top : ThresholdCircuit (m + k) 1) :
    HasPTFDegree (ThresholdCircuit.layer bot top).eval (max 1 D) := by
  have h1_le : 1 ≤ max 1 D := le_max_left 1 D
  have hD_le : D ≤ max 1 D := le_max_right 1 D
  -- Every wire `w : Fin (m + k)` feeding `top` has `sgn` in `polyDegLE m (max 1 D)`.
  let feed : Cube m → Cube (m + k) := fun x => Fin.addCases x (fun j => (bot j).eval x)
  have hfeed_deg : ∀ w : Fin (m + k),
      (fun x : Cube m => sgn (feed x w)) ∈ polyDegLE m (max 1 D) := by
    intro w
    refine Fin.addCases (fun i => ?_) (fun j => ?_) w
    · have h : (fun x : Cube m => sgn (feed x (Fin.castAdd k i))) =
          fun x : Cube m => sgn (x i) := by
        funext x
        simp [feed]
      rw [h]
      exact polyDegLE_mono h1_le (coord_mem_polyDegLE i)
    · have h : (fun x : Cube m => sgn (feed x (Fin.natAdd m j))) =
          fun x : Cube m => sgn ((bot j).eval x) := by
        funext x
        simp [feed]
      rw [h]
      exact polyDegLE_mono hD_le (sgn_ltfGate_mem_polyDegLE (bot j) (hbot j))
  -- Any single `LTFGate (m + k)` composed with `feed` has `HasPTFDegree _ (max 1 D)`.
  have htop_gate : ∀ ψ : LTFGate (m + k),
      HasPTFDegree (fun x : Cube m => ψ.eval (feed x)) (max 1 D) := by
    intro ψ
    let P : Cube m → ℝ := fun x => (∑ w : Fin (m + k), ψ.w w * sgn (feed x w)) - ψ.θ
    have hP_mem : P ∈ polyDegLE m (max 1 D) := by
      refine Submodule.sub_mem _ ?_ (const_mem_polyDegLE ψ.θ (max 1 D))
      refine sum_mem_polyDegLE Finset.univ (fun w x => ψ.w w * sgn (feed x w)) (fun w _ => ?_)
      change ψ.w w • (fun x : Cube m => sgn (feed x w)) ∈ polyDegLE m (max 1 D)
      exact Submodule.smul_mem _ (ψ.w w) (hfeed_deg w)
    refine hasPTFDegree_of_decide_nonneg hP_mem (fun x => ?_)
    unfold LTFGate.eval ltf linForm P
    simp [sub_nonneg]
  -- Unroll `top : ThresholdCircuit (m + k) 1`.
  rcases top with _| ⟨bot2, top2⟩
  rcases top2 with ⟨lit2⟩
  cases lit2 with
  | const b =>
      refine ⟨fun _ => - sgn b, const_mem_polyDegLE (- sgn b) (max 1 D), fun x => ?_⟩
      simp only [ThresholdCircuit.eval, InputLit.eval]
      cases b <;> norm_num [sgn]
  | pos u =>
      refine Fin.addCases (fun w => ?_) (fun j2 => ?_) u
      · refine ⟨fun x => - sgn (feed x w), Submodule.neg_mem _ (hfeed_deg w), fun x => ?_⟩
        have hev : (ThresholdCircuit.layer bot
            (.layer bot2 (.base (.pos (Fin.castAdd _ w))))).eval x = feed x w := by
          simp [ThresholdCircuit.eval, InputLit.eval, feed]
        rw [hev]
        cases hfw : feed x w <;> norm_num [hfw, sgn]
      · have hev : (ThresholdCircuit.layer bot
            (.layer bot2 (.base (.pos (Fin.natAdd (m + k) j2))))).eval =
            fun x => (bot2 j2).eval (feed x) := by
          funext x
          simp [ThresholdCircuit.eval, InputLit.eval, feed]
        rw [hev]
        exact htop_gate (bot2 j2)
  | neg u =>
      refine Fin.addCases (fun w => ?_) (fun j2 => ?_) u
      · refine ⟨fun x => sgn (feed x w), hfeed_deg w, fun x => ?_⟩
        have hev : (ThresholdCircuit.layer bot
            (.layer bot2 (.base (.neg (Fin.castAdd _ w))))).eval x = !(feed x w) := by
          simp [ThresholdCircuit.eval, InputLit.eval, feed]
        rw [hev]
        cases hfw : feed x w <;> norm_num [hfw, sgn]
      · have hev : (ThresholdCircuit.layer bot
            (.layer bot2 (.base (.neg (Fin.natAdd (m + k) j2))))).eval =
            fun x => !((bot2 j2).eval (feed x)) := by
          funext x
          simp [ThresholdCircuit.eval, InputLit.eval, feed]
        rw [hev]
        exact hasPTFDegree_not (htop_gate (bot2 j2))

/-! ## Section 3: Multiplicative Bernoulli Chernoff Bounds and `[CSS16-P2-E3]` Exponent Audit -/

/-- Exact surviving fan-in identity: `(φ.restrict I z).fanIn = (I ∩ φ.supp).card`. -/
theorem restrict_fanIn_eq_card_inter {n : ℕ} (φ : LTFGate n) (I : Finset (Fin n)) (z : Cube n) :
    (φ.restrict I z).fanIn = (I ∩ φ.supp).card := by
  unfold LTFGate.fanIn LTFGate.supp
  have hw := (restrict_w_and_θ φ I z).1
  refine Finset.card_bij (fun (r : Fin I.card) _ => I.orderEmbOfFin rfl r) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr
    rw [hw r] at hr
    exact Finset.mem_inter.mpr
      ⟨(I.orderIsoOfFin rfl r).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩⟩
  · intro r1 _ r2 _ hEq
    exact (I.orderEmbOfFin rfl).injective hEq
  · intro i hi
    obtain ⟨hiI, hiSupp⟩ := Finset.mem_inter.mp hi
    have hne : φ.w i ≠ 0 := (Finset.mem_filter.mp hiSupp).2
    let r : Fin I.card := (I.orderIsoOfFin rfl).symm ⟨i, hiI⟩
    have hr_eq : I.orderEmbOfFin rfl r = i := by
      change ((I.orderIsoOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨i, hiI⟩) : ↥I) : Fin n) = i
      simp
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩, hr_eq⟩
    rw [hw r, hr_eq]
    exact hne

/-- Elementary bound `exp(5 / 8) ≤ 2` derived from `(27 / 32)^4 > 1 / 2` and `1 - x ≤ exp(-x)`. -/
theorem exp_five_eighths_le_two : Real.exp (5 / 8 : ℝ) ≤ 2 := by
  have h1 : (27 / 32 : ℝ) ≤ Real.exp (- 5 / 32) := by
    have h := Real.add_one_le_exp (- 5 / 32 : ℝ)
    linarith
  have hpow : (1 / 2 : ℝ) ≤ Real.exp (- 5 / 8) := by
    calc (1 / 2 : ℝ)
        ≤ (27 / 32 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp (- 5 / 32)) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      _ = Real.exp ((4 : ℕ) * (- 5 / 32 : ℝ)) := (Real.exp_nat_mul _ 4).symm
      _ = Real.exp (- 5 / 8) := by push_cast; ring_nf
  have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2 * Real.exp (5 / 8))
  have hcanc : (2 * Real.exp (5 / 8)) * Real.exp (- 5 / 8) = 2 := by
    rw [mul_assoc, ← Real.exp_add]
    norm_num
  linarith

/-- **Upper-Tail Multiplicative Bernoulli Chernoff Bound (`setWeight_card_inter_ge_two_mul_le`):**
For `0 ≤ p ≤ 1`, `S : Finset (Fin n)`, and `0 ≤ M` with `p · |S| ≤ M`,
`Pr_{I ∼ Ber(p)^n}[|I ∩ S| ≥ 2 M] ≤ exp(- M / 4)`. -/
theorem setWeight_card_inter_ge_two_mul_le {n : ℕ} {p M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) (hM : p * (S.card : ℝ) ≤ M) :
    ∑ I : Finset (Fin n),
        setWeight p I * (if 2 * M ≤ ((I ∩ S).card : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (- M / 4) := by
  have hM_nn : 0 ≤ M := (mul_nonneg hp0 (Nat.cast_nonneg _)).trans hM
  -- Step 1: Exact MGF `∑_I setWeight p I * 2^{|I ∩ S|} = (1 + p)^{|S|} ≤ exp(M)`.
  have hmgf : ∑ I : Finset (Fin n), setWeight p I * (2 : ℝ) ^ (I ∩ S).card ≤ Real.exp M := by
    have hpt : ∀ I : Finset (Fin n),
        setWeight p I * (2 : ℝ) ^ (I ∩ S).card =
          ∏ i : Fin n, (if i ∈ I then p * (if i ∈ S then 2 else 1) else 1 - p) := by
      intro I
      have h2pow : (2 : ℝ) ^ (I ∩ S).card =
          ∏ i : Fin n, (if i ∈ I then (if i ∈ S then (2 : ℝ) else 1) else 1) := by
        have hsub : I ∩ S = Finset.univ.filter (fun i : Fin n => i ∈ I ∧ i ∈ S) := by
          ext i
          simp
        rw [hsub, ← Finset.prod_const (b := (2 : ℝ))
          (s := Finset.univ.filter (fun i : Fin n => i ∈ I ∧ i ∈ S)), Finset.prod_filter]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        by_cases hI : i ∈ I <;> by_cases hS : i ∈ S <;> simp [hI, hS]
      unfold setWeight
      rw [h2pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases hI : i ∈ I <;> simp [hI]
    simp only [hpt]
    have hfin := sum_finset_prod (n := n) (fun i b =>
      if b = true then p * (if i ∈ S then 2 else 1) else 1 - p)
    have hfac : ∏ i : Fin n,
        ((if (true : Bool) = true then p * (if i ∈ S then 2 else 1) else 1 - p) +
          (if (false : Bool) = true then p * (if i ∈ S then 2 else 1) else 1 - p)) =
        (1 + p) ^ S.card := by
      have h1 : ∀ i : Fin n,
          ((if (true : Bool) = true then p * (if i ∈ S then 2 else 1) else 1 - p) +
            (if (false : Bool) = true then p * (if i ∈ S then 2 else 1) else 1 - p)) =
          if i ∈ S then 1 + p else 1 := by
        intro i
        by_cases hS : i ∈ S
        · simp [hS]; ring
        · simp [hS]
      rw [Finset.prod_congr rfl (fun i _ => h1 i)]
      simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.prod_const]
    have hfin' : (∑ I : Finset (Fin n),
        ∏ i : Fin n, (if i ∈ I then p * (if i ∈ S then 2 else 1) else 1 - p)) =
        (1 + p) ^ S.card := by
      simpa using hfin.trans hfac
    rw [hfin']
    have h1p : 1 + p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
    calc (1 + p) ^ S.card
        ≤ (Real.exp p) ^ S.card := pow_le_pow_left₀ (by linarith) h1p S.card
      _ = Real.exp ((S.card : ℝ) * p) := (Real.exp_nat_mul p S.card).symm
      _ ≤ Real.exp M := Real.exp_le_exp.mpr (by linarith)
  -- Step 2: Exponential Markov with `exp(5 / 8) ≤ 2`.
  have hmarkov : ∀ I : Finset (Fin n),
      Real.exp (5 * M / 4) *
        (setWeight p I * (if 2 * M ≤ ((I ∩ S).card : ℝ) then (1 : ℝ) else 0)) ≤
      setWeight p I * (2 : ℝ) ^ (I ∩ S).card := by
    intro I
    have hsw := setWeight_nonneg hp0 hp1 I
    by_cases hge : 2 * M ≤ ((I ∩ S).card : ℝ)
    · rw [ite_true_of hge, mul_one, mul_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ hsw
      calc Real.exp (5 * M / 4)
          ≤ Real.exp ((5 / 8 : ℝ) * ((I ∩ S).card : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (5 / 8 : ℝ)) ^ (I ∩ S).card := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
        _ ≤ (2 : ℝ) ^ (I ∩ S).card :=
            pow_le_pow_left₀ (Real.exp_pos _).le exp_five_eighths_le_two _
    · rw [ite_false_of hge, mul_zero, mul_zero]
      exact mul_nonneg hsw (by positivity)
  have hsum_le : Real.exp (5 * M / 4) *
      (∑ I : Finset (Fin n),
        setWeight p I * (if 2 * M ≤ ((I ∩ S).card : ℝ) then (1 : ℝ) else 0)) ≤
      Real.exp M := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun I _ => hmarkov I)).trans hmgf
  have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (- 5 * M / 4)).le
  have h1 : Real.exp (- 5 * M / 4) * (Real.exp (5 * M / 4) *
      (∑ I : Finset (Fin n),
        setWeight p I * (if 2 * M ≤ ((I ∩ S).card : ℝ) then (1 : ℝ) else 0))) =
      ∑ I : Finset (Fin n),
        setWeight p I * (if 2 * M ≤ ((I ∩ S).card : ℝ) then (1 : ℝ) else 0) := by
    rw [← mul_assoc, ← Real.exp_add]
    have hz : - 5 * M / 4 + 5 * M / 4 = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]
  have h2 : Real.exp (- 5 * M / 4) * Real.exp M = Real.exp (- M / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rwa [h1, h2] at hmul

/-- **Lower-Tail Multiplicative Bernoulli Chernoff Bound (`setWeight_card_le_half_le`):**
For `0 ≤ p ≤ 1` and `M ≤ p · n`,
`Pr_{I ∼ Ber(p)^n}[|I| < M / 2] ≤ exp(- M / 12)`. -/
theorem setWeight_card_lt_half_le {n : ℕ} {p M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hM : M ≤ p * (n : ℝ)) :
    ∑ I : Finset (Fin n),
        setWeight p I * (if (I.card : ℝ) < M / 2 then (1 : ℝ) else 0) ≤
      Real.exp (- M / 12) := by
  -- Step 1: Exact MGF `∑_I setWeight p I * (2 / 3)^{|I|} = (1 - p / 3)^n ≤ exp(- M / 3)`.
  have hmgf : ∑ I : Finset (Fin n), setWeight p I * (2 / 3 : ℝ) ^ I.card ≤
      Real.exp (- M / 3) := by
    have hpt : ∀ I : Finset (Fin n),
        setWeight p I * (2 / 3 : ℝ) ^ I.card =
          ∏ i : Fin n, (if i ∈ I then p * (2 / 3 : ℝ) else 1 - p) := by
      intro I
      rw [setWeight_eq_pow_mul_pow]
      have hprod : ∏ i : Fin n, (if i ∈ I then p * (2 / 3 : ℝ) else 1 - p) =
          (p * (2 / 3 : ℝ)) ^ I.card * (1 - p) ^ (n - I.card) := by
        rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const,
          Finset.prod_const]
        have hcompl : (Finset.univ.filter (fun i : Fin n => i ∉ I)).card = n - I.card := by
          have hc := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => i ∈ I)
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
            Fintype.card_fin] at hc
          omega
        rw [hcompl]
      rw [hprod, mul_pow]
      ring
    simp only [hpt]
    have hfin := sum_finset_prod (n := n)
      (fun _ b => if b = true then p * (2 / 3 : ℝ) else 1 - p)
    have hfac : ∏ _i : Fin n,
        ((if (true : Bool) = true then p * (2 / 3 : ℝ) else 1 - p) +
          (if (false : Bool) = true then p * (2 / 3 : ℝ) else 1 - p)) =
        (1 - p / 3) ^ n := by
      have hterm : p * (2 / 3 : ℝ) + (1 - p) = 1 - p / 3 := by ring
      simp only [ite_true, Bool.false_eq_true, ite_false, hterm, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hfin' : (∑ I : Finset (Fin n),
        ∏ _i : Fin n, (if _i ∈ I then p * (2 / 3 : ℝ) else 1 - p)) =
        (1 - p / 3) ^ n := by
      simpa using hfin.trans hfac
    rw [hfin']
    have h1p : 1 - p / 3 ≤ Real.exp (- p / 3) := by
      have h := Real.add_one_le_exp (- p / 3)
      linarith
    calc (1 - p / 3) ^ n
        ≤ (Real.exp (- p / 3)) ^ n := pow_le_pow_left₀ (by linarith) h1p n
      _ = Real.exp ((n : ℝ) * (- p / 3)) := (Real.exp_nat_mul _ n).symm
      _ ≤ Real.exp (- M / 3) := Real.exp_le_exp.mpr (by linarith)
  -- Step 2: `exp(- 1 / 2) ≤ 2 / 3` from `3 / 2 = 1 + 1 / 2 ≤ exp(1 / 2)`.
  have hexp_half : Real.exp (- (1 / 2 : ℝ)) ≤ 2 / 3 := by
    have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have h := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    have hmul := mul_le_mul_of_nonneg_left h32
      (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) * Real.exp (- (1 / 2 : ℝ)))
    have hcanc : ((2 / 3 : ℝ) * Real.exp (- (1 / 2 : ℝ))) * Real.exp (1 / 2) = 2 / 3 := by
      rw [mul_assoc, ← Real.exp_add]
      norm_num
    linarith
  have hmarkov : ∀ I : Finset (Fin n),
      Real.exp (- M / 4) *
        (setWeight p I * (if (I.card : ℝ) < M / 2 then (1 : ℝ) else 0)) ≤
      setWeight p I * (2 / 3 : ℝ) ^ I.card := by
    intro I
    have hsw := setWeight_nonneg hp0 hp1 I
    by_cases hlt : (I.card : ℝ) < M / 2
    · rw [ite_true_of hlt, mul_one, mul_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ hsw
      calc Real.exp (- M / 4)
          ≤ Real.exp (- (1 / 2 : ℝ) * (I.card : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (- (1 / 2 : ℝ))) ^ I.card := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
        _ ≤ (2 / 3 : ℝ) ^ I.card :=
            pow_le_pow_left₀ (Real.exp_pos _).le hexp_half I.card
    · rw [ite_false_of hlt, mul_zero, mul_zero]
      exact mul_nonneg hsw (by positivity)
  have hsum_le : Real.exp (- M / 4) *
      (∑ I : Finset (Fin n),
        setWeight p I * (if (I.card : ℝ) < M / 2 then (1 : ℝ) else 0)) ≤
      Real.exp (- M / 3) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun I _ => hmarkov I)).trans hmgf
  have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (M / 4)).le
  have h1 : Real.exp (M / 4) * (Real.exp (- M / 4) *
      (∑ I : Finset (Fin n),
        setWeight p I * (if (I.card : ℝ) < M / 2 then (1 : ℝ) else 0))) =
      ∑ I : Finset (Fin n),
        setWeight p I * (if (I.card : ℝ) < M / 2 then (1 : ℝ) else 0) := by
    rw [← mul_assoc, ← Real.exp_add]
    have hz : M / 4 + (- M / 4) = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]
  have h2 : Real.exp (M / 4) * Real.exp (- M / 3) = Real.exp (- M / 12) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rwa [h1, h2] at hmul

/-- **Elementary Polynomial-vs-Exponential Decay (`exp_neg_le_pow_div`):**
For every `u > 0` and integer degree `m ≥ 1`, `exp(-u) ≤ (m / u)^m = m^m / u^m`, proved directly
from `(u / m)^m ≤ (1 + u / m)^m ≤ exp(u)` with zero integrals or factorials. -/
theorem exp_neg_le_pow_div {u : ℝ} (hu : 0 < u) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (- u) ≤ (m : ℝ) ^ m / u ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hdiv_pos : 0 < u / (m : ℝ) := div_pos hu hm_pos
  have hstep : (u / (m : ℝ)) ^ m ≤ Real.exp u := by
    calc (u / (m : ℝ)) ^ m
        ≤ (1 + u / (m : ℝ)) ^ m := pow_le_pow_left₀ hdiv_pos.le (by linarith) m
      _ ≤ (Real.exp (u / (m : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (u / (m : ℝ))]) m
      _ = Real.exp ((m : ℝ) * (u / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp u := by
          congr 1
          exact mul_div_cancel₀ u hm_pos.ne'
  rw [div_pow] at hstep
  have hum_pos : 0 < u ^ m := pow_pos hu m
  have hmm_pos : (0 : ℝ) < (m : ℝ) ^ m := pow_pos hm_pos m
  have hmul := mul_le_mul_of_nonneg_left hstep
    (by positivity : 0 ≤ Real.exp (- u) * ((m : ℝ) ^ m / u ^ m))
  have hlhs : (Real.exp (- u) * ((m : ℝ) ^ m / u ^ m)) * (u ^ m / (m : ℝ) ^ m) =
      Real.exp (- u) := by
    field_simp
  have hrhs : (Real.exp (- u) * ((m : ℝ) ^ m / u ^ m)) * Real.exp u =
      (m : ℝ) ^ m / u ^ m := by
    have hcomm : (Real.exp (- u) * ((m : ℝ) ^ m / u ^ m)) * Real.exp u =
        (Real.exp (- u) * Real.exp u) * ((m : ℝ) ^ m / u ^ m) := by ring
    rw [hcomm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rwa [hlhs, hrhs] at hmul

/-- **Exponent Audit for `[CSS16-P2-E3]` (`css16_claim_b_3_exponent_audit`):**
For every `γ > 0` (`ε = 1 / 2 - γ`):
1. The printed choice `α_old = γ / 3`, `β = 1 - γ / 2` gives a *negative* expected surviving
   fan-in exponent `β - (1 - α_old) = -γ / 6 < 0`, so multiplicative Chernoff (`2 · μ`) does not
   yield exponentially small failure probability on `[1, n^β]`.
2. The `[CSS16-P2-E3]` repair `α = 2γ / 3`, `β = 1 - γ / 2` simultaneously satisfies:
   - `β - (1 - α) = γ / 6 > 0` (diverging low-fan-in Chernoff threshold `2 n^{γ/6}`),
   - `(γ / 6) - α / 2 = -γ / 6 < 0` (`ABFR94` degree-to-`√|I|` ratio `O(n^{-γ/6})`),
   - `(3 / 2 - γ - β) - (1 - α) / 2 = -γ / 6 < 0` (high-fan-in Peres variance sum `O(n^{-γ/6})`),
   - `α = 2γ / 3 > 0` (surviving-variable expectation `n^α` for `E_0 : |I| ≥ (1 / 2) n^α`). -/
theorem css16_claim_b_3_exponent_audit {γ : ℝ} (hγ : 0 < γ) :
    let α_old : ℝ := γ / 3
    let α : ℝ := 2 * γ / 3
    let β : ℝ := 1 - γ / 2
    (β - (1 - α_old) = - γ / 6 ∧ β - (1 - α_old) < 0) ∧
      (β - (1 - α) = γ / 6 ∧ 0 < β - (1 - α)) ∧
      ((γ / 6) - α / 2 = - γ / 6) ∧
      ((3 / 2 - γ - β) - (1 - α) / 2 = - γ / 6) ∧
      0 < α := by
  dsimp only
  refine ⟨⟨by ring, by linarith⟩, ⟨by ring, by linarith⟩, by ring, by ring, by linarith⟩

/-! ## Section 4: Repaired `Claim B.3` (`[CSS16-P2-E3]`) and Near-Optimal Depth-2 `Theorem B.1` -/

/-- A zero-wire constant `LTFGate m` evaluating identically to `b : Bool` (`fanIn = 0`). -/
def constLTFGate (m : ℕ) (b : Bool) : LTFGate m where
  w := fun _ => 0
  θ := if b then -1 else 1

/-- `constLTFGate m b` evaluates identically to `b`. -/
@[simp] theorem constLTFGate_eval {m : ℕ} (b : Bool) (x : Cube m) :
    (constLTFGate m b).eval x = b := by
  unfold constLTFGate LTFGate.eval ltf linForm
  cases b <;> simp

/-- `constLTFGate m b` has empty support and `fanIn = 0`. -/
@[simp] theorem constLTFGate_fanIn (m : ℕ) (b : Bool) :
    (constLTFGate m b).fanIn = 0 := by
  simp [constLTFGate, LTFGate.fanIn, LTFGate.supp]

/-- Expected restricted variance of any `LTFGate n` under `R_p^n` (`0 ≤ p ≤ 1`) is bounded by
`2 √p` via `Proposition 2.5(1)` and Peres's Halfspace Theorem. -/
theorem expectRestrict_boolVar_ltfGate_le {n : ℕ} (φ : LTFGate n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectRestrict p (fun I z => boolVar (φ.restrict I z).eval) ≤ 2 * Real.sqrt p := by
  have hp_eq : p = 2 * (p / 2) := by ring
  have hprop := css16_prop_2_5_part1 (p / 2) φ.eval
  rw [← hp_eq] at hprop
  have hexp_eq : expectRestrict p (fun I z => boolVar (φ.restrict I z).eval) =
      2 * noiseSens (p / 2) φ.eval := by
    simp only [LTFGate.restrict_eval]
    linarith
  rw [hexp_eq]
  have hperes := φ.noiseSens_le_sqrt_two_mul false (q := p / 2) (by linarith) (by linarith)
  simp only [Bool.xor_false] at hperes
  have h2p : 2 * (p / 2) = p := by ring
  rw [h2p] at hperes
  linarith

/-- **Repaired CSS '16 `Claim B.3` (`[CSS16-P2-E3]`, `css16_claim_b_3_repaired`):**
Fix `0 < γ ≤ 1`, `n ≥ 2`, `α = 2γ / 3`, `β = 1 - γ / 2`, and `p = n^{-(1 - α)}`. Let
`C : ThresholdCircuit n 2` satisfy `(C.wireCount : ℝ) ≤ n^{3/2 - γ}`. Under `(I, z) ∼ R_p^n`,
there exists an event `Good I z : Prop` (namely `E_0 ∧ E_1 ∧ E_2`) such that:
1. **Failure probability (`Pr[¬ Good]`):**
   `expectRestrict p (fun I z => if Good I z then 0 else 1) ≤`
   `2 · n^{-γ / 12} + exp(- n^{2γ / 3} / 12) + n^{3/2 - γ} · exp(- n^{γ / 6} / 4)`, and
2. **Good-restriction PTF approximation:** whenever `Good I z` holds, `(1 / 2) n^α ≤ |I|` and there
   exists `g : Cube I.card → Bool` with `HasPTFDegree g (max 1 ⌊2 n^{γ / 6}⌋₊)` and
   `fracDist (C.restrict I z).eval g ≤ (1 / 2) · n^{-γ / 12}`. -/
theorem css16_claim_b_3_repaired {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (_hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (C : ThresholdCircuit n 2) (hwires : (C.wireCount : ℝ) ≤ (n : ℝ) ^ ((3 / 2 : ℝ) - γ)) :
    let α : ℝ := 2 * γ / 3
    let p : ℝ := (n : ℝ) ^ (- (1 - α))
    ∃ Good : Finset (Fin n) → Cube n → Prop,
      expectRestrict p (fun I z => if Good I z then (0 : ℝ) else 1) ≤
        2 * (n : ℝ) ^ (- γ / 12) +
          Real.exp (- (n : ℝ) ^ (2 * γ / 3) / 12) +
          (n : ℝ) ^ ((3 / 2 : ℝ) - γ) * Real.exp (- (n : ℝ) ^ (γ / 6) / 4) ∧
      (∀ (I : Finset (Fin n)) (z : Cube n), Good I z →
        (1 / 2 : ℝ) * (n : ℝ) ^ α ≤ (I.card : ℝ) ∧
          ∃ g : Cube I.card → Bool,
            HasPTFDegree g (max 1 (Nat.floor (2 * (n : ℝ) ^ (γ / 6)))) ∧
            fracDist (C.restrict I z).eval g ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (- γ / 12)) := by
  set α : ℝ := 2 * γ / 3
  set β : ℝ := 1 - γ / 2
  set p : ℝ := (n : ℝ) ^ (- (1 - α))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hn_pos _
  have hp_le1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by dsimp [α]; linarith)
  -- Unpack `C : ThresholdCircuit n 2` as `.layer (m := k) bot top`.
  rcases C with _| ⟨bot, top⟩
  rename_i k
  have hbot_wires : (∑ j : Fin k, ((bot j).fanIn : ℝ)) ≤ (n : ℝ) ^ ((3 / 2 : ℝ) - γ) := by
    have hle : ∑ j : Fin k, (bot j).fanIn ≤ (ThresholdCircuit.layer bot top).wireCount :=
      Nat.le_add_right _ _
    exact (show (∑ j : Fin k, ((bot j).fanIn : ℝ)) ≤
      ((ThresholdCircuit.layer bot top).wireCount : ℝ) by exact_mod_cast hle).trans hwires
  -- Partition `Fin k` into low-fan-in (`≤ n^β`) and high-fan-in (`> n^β`).
  let highSet : Finset (Fin k) :=
    Finset.univ.filter (fun j : Fin k => (n : ℝ) ^ β < ((bot j).fanIn : ℝ))
  let lowActive : Finset (Fin k) :=
    Finset.univ.filter (fun j : Fin k => 1 ≤ (bot j).fanIn ∧ ((bot j).fanIn : ℝ) ≤ (n : ℝ) ^ β)
  -- Define `E_0`, `E_1`, `E_2`, and `Good = E_0 ∧ E_1 ∧ E_2`.
  let E0 : Finset (Fin n) → Prop := fun I => (1 / 2 : ℝ) * (n : ℝ) ^ α ≤ (I.card : ℝ)
  let E1 : Finset (Fin n) → Prop := fun I =>
    ∀ j : Fin k, ((bot j).fanIn : ℝ) ≤ (n : ℝ) ^ β →
      ((I ∩ (bot j).supp).card : ℝ) ≤ 2 * (n : ℝ) ^ (γ / 6)
  let E2 : Finset (Fin n) → Cube n → Prop := fun I z =>
    ∑ j ∈ highSet, boolVar ((bot j).restrict I z).eval ≤ (n : ℝ) ^ (- γ / 12)
  refine ⟨fun I z => E0 I ∧ E1 I ∧ E2 I z, ?_, ?_⟩
  · -- Bound `Pr[¬ Good] ≤ Pr[¬ E0] + Pr[¬ E1] + Pr[¬ E2]`.
    -- 1. `Pr[¬ E0] ≤ exp(- n^{2γ/3} / 12)`.
    have hnp_eq : (n : ℝ) ^ α ≤ p * (n : ℝ) := by
      have heq : p * (n : ℝ) = (n : ℝ) ^ α := by
        calc p * (n : ℝ)
            = (n : ℝ) ^ (- (1 - α)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (- (1 - α) + 1) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ α := by ring_nf
      exact heq.symm.le
    have hE0_bad : ∑ I : Finset (Fin n), setWeight p I * (if ¬ E0 I then (1 : ℝ) else 0) ≤
        Real.exp (- (n : ℝ) ^ (2 * γ / 3) / 12) := by
      have hch := setWeight_card_lt_half_le hp_pos.le hp_le1 hnp_eq
      have hcongr : (∑ I : Finset (Fin n), setWeight p I * (if ¬ E0 I then (1 : ℝ) else 0)) =
          ∑ I : Finset (Fin n),
            setWeight p I * (if (I.card : ℝ) < (n : ℝ) ^ α / 2 then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl (fun I _ => ?_)
        congr 1
        have hiff : (¬ E0 I) ↔ ((I.card : ℝ) < (n : ℝ) ^ α / 2) := by
          dsimp [E0]
          constructor <;> (intro h; linarith)
        by_cases h : ¬ E0 I
        · rw [ite_true_of h, ite_true_of (hiff.mp h)]
        · rw [ite_false_of h, ite_false_of (mt hiff.mpr h)]
      rw [hcongr]
      exact hch
    -- 2. `Pr[¬ E1] ≤ n^{3/2 - γ} * exp(- n^{γ/6} / 4)`.
    have hlowActive_card : (lowActive.card : ℝ) ≤ (n : ℝ) ^ ((3 / 2 : ℝ) - γ) := by
      have h1 : (lowActive.card : ℝ) ≤ ∑ j ∈ lowActive, ((bot j).fanIn : ℝ) := by
        have hnat : lowActive.card ≤ ∑ j ∈ lowActive, (bot j).fanIn := by
          calc lowActive.card
              = ∑ _j ∈ lowActive, 1 := by simp
            _ ≤ ∑ j ∈ lowActive, (bot j).fanIn :=
                Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2.1)
        exact_mod_cast hnat
      have h2 : ∑ j ∈ lowActive, ((bot j).fanIn : ℝ) ≤ ∑ j : Fin k, ((bot j).fanIn : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
      exact (h1.trans h2).trans hbot_wires
    have hE1_bad : ∑ I : Finset (Fin n), setWeight p I * (if ¬ E1 I then (1 : ℝ) else 0) ≤
        (n : ℝ) ^ ((3 / 2 : ℝ) - γ) * Real.exp (- (n : ℝ) ^ (γ / 6) / 4) := by
      have hpt_I : ∀ I : Finset (Fin n),
          setWeight p I * (if ¬ E1 I then (1 : ℝ) else 0) ≤
            ∑ j ∈ lowActive,
              setWeight p I *
                (if 2 * (n : ℝ) ^ (γ / 6) ≤ ((I ∩ (bot j).supp).card : ℝ) then (1 : ℝ) else 0) := by
        intro I
        have hsw := setWeight_nonneg hp_pos.le hp_le1 I
        by_cases hnot : ¬ E1 I
        · rw [ite_true_of hnot, mul_one]
          dsimp [E1] at hnot
          push Not at hnot
          obtain ⟨j0, hj0_le, hj0_gt⟩ := hnot
          have hj0_pos : 1 ≤ (bot j0).fanIn := by
            by_contra h0
            have hfan0 : (bot j0).fanIn = 0 := by omega
            have hsupp0 : (bot j0).supp = ∅ := Finset.card_eq_zero.mp hfan0
            rw [hsupp0, Finset.inter_empty, Finset.card_empty, Nat.cast_zero] at hj0_gt
            have hnn : 0 ≤ 2 * (n : ℝ) ^ (γ / 6) := by positivity
            linarith
          have hj0_mem : j0 ∈ lowActive :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0_pos, hj0_le⟩
          calc setWeight p I
              = setWeight p I *
                  (if 2 * (n : ℝ) ^ (γ / 6) ≤ ((I ∩ (bot j0).supp).card : ℝ)
                    then (1 : ℝ) else 0) := by
                rw [ite_true_of hj0_gt.le, mul_one]
            _ ≤ ∑ j ∈ lowActive,
                  setWeight p I *
                    (if 2 * (n : ℝ) ^ (γ / 6) ≤ ((I ∩ (bot j).supp).card : ℝ)
                      then (1 : ℝ) else 0) :=
                Finset.single_le_sum
                  (f := fun j : Fin k => setWeight p I *
                    (if 2 * (n : ℝ) ^ (γ / 6) ≤ ((I ∩ (bot j).supp).card : ℝ)
                      then (1 : ℝ) else 0))
                  (fun _ _ => mul_nonneg hsw (by split_ifs <;> norm_num)) hj0_mem
        · rw [ite_false_of hnot, mul_zero]
          exact Finset.sum_nonneg (fun _ _ => mul_nonneg hsw (by split_ifs <;> norm_num))
      calc ∑ I : Finset (Fin n), setWeight p I * (if ¬ E1 I then (1 : ℝ) else 0)
          ≤ ∑ I : Finset (Fin n), ∑ j ∈ lowActive,
              setWeight p I *
                (if 2 * (n : ℝ) ^ (γ / 6) ≤ ((I ∩ (bot j).supp).card : ℝ) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum (fun I _ => hpt_I I)
        _ = ∑ j ∈ lowActive, ∑ I : Finset (Fin n),
              setWeight p I *
                (if 2 * (n : ℝ) ^ (γ / 6) ≤ ((I ∩ (bot j).supp).card : ℝ) then (1 : ℝ) else 0) :=
            Finset.sum_comm
        _ ≤ ∑ _j ∈ lowActive, Real.exp (- (n : ℝ) ^ (γ / 6) / 4) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hj_le : ((bot j).supp.card : ℝ) ≤ (n : ℝ) ^ β :=
              (Finset.mem_filter.mp hj).2.2
            have hpS : p * ((bot j).supp.card : ℝ) ≤ (n : ℝ) ^ (γ / 6) := by
              calc p * ((bot j).supp.card : ℝ)
                  ≤ (n : ℝ) ^ (- (1 - α)) * (n : ℝ) ^ β :=
                    mul_le_mul_of_nonneg_left hj_le hp_pos.le
                _ = (n : ℝ) ^ (- (1 - α) + β) := (Real.rpow_add hn_pos _ _).symm
                _ = (n : ℝ) ^ (γ / 6) := by
                    congr 1
                    dsimp [α, β]
                    ring
            exact setWeight_card_inter_ge_two_mul_le hp_pos.le hp_le1 (bot j).supp hpS
        _ = (lowActive.card : ℝ) * Real.exp (- (n : ℝ) ^ (γ / 6) / 4) := by
            simp [nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ ((3 / 2 : ℝ) - γ) * Real.exp (- (n : ℝ) ^ (γ / 6) / 4) :=
            mul_le_mul_of_nonneg_right hlowActive_card (Real.exp_pos _).le
    -- 3. `Pr[¬ E2] ≤ 2 * n^{-γ / 12}` via Peres + Markov.
    have hhigh_card : (highSet.card : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - γ / 2) := by
      have hmul : (highSet.card : ℝ) * (n : ℝ) ^ β ≤ (n : ℝ) ^ ((3 / 2 : ℝ) - γ) := by
        calc (highSet.card : ℝ) * (n : ℝ) ^ β
            = ∑ _j ∈ highSet, (n : ℝ) ^ β := by simp [nsmul_eq_mul]
          _ ≤ ∑ j ∈ highSet, ((bot j).fanIn : ℝ) :=
              Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2.le)
          _ ≤ ∑ j : Fin k, ((bot j).fanIn : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
          _ ≤ (n : ℝ) ^ ((3 / 2 : ℝ) - γ) := hbot_wires
      have hinv := mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos hn_pos (- β)).le
      have hlhs : ((highSet.card : ℝ) * (n : ℝ) ^ β) * (n : ℝ) ^ (- β) = (highSet.card : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      have hrhs : (n : ℝ) ^ ((3 / 2 : ℝ) - γ) * (n : ℝ) ^ (- β) =
          (n : ℝ) ^ ((1 / 2 : ℝ) - γ / 2) := by
        rw [← Real.rpow_add hn_pos]
        congr 1
        dsimp [β]
        ring
      rwa [hlhs, hrhs] at hinv
    have hexp_var : expectRestrict p
        (fun I z => ∑ j ∈ highSet, boolVar ((bot j).restrict I z).eval) ≤
        2 * (n : ℝ) ^ (- γ / 6) := by
      rw [expectRestrict_finset_sum]
      calc ∑ j ∈ highSet, expectRestrict p (fun I z => boolVar ((bot j).restrict I z).eval)
          ≤ ∑ _j ∈ highSet, (2 * Real.sqrt p) :=
            Finset.sum_le_sum (fun j _ =>
              expectRestrict_boolVar_ltfGate_le (bot j) hp_pos.le hp_le1)
        _ = (highSet.card : ℝ) * (2 * Real.sqrt p) := by simp [nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - γ / 2) * (2 * Real.sqrt p) :=
            mul_le_mul_of_nonneg_right hhigh_card (by positivity)
        _ = 2 * ((n : ℝ) ^ ((1 / 2 : ℝ) - γ / 2) * (n : ℝ) ^ (- (1 - α) / 2)) := by
            have hsp : Real.sqrt p = (n : ℝ) ^ (- (1 - α) / 2) := by
              rw [Real.sqrt_eq_rpow]
              dsimp [p]
              rw [← Real.rpow_mul hn_pos.le]
              ring_nf
            rw [hsp]
            ring
        _ = 2 * (n : ℝ) ^ (- γ / 6) := by
            rw [← Real.rpow_add hn_pos]
            congr 2
            dsimp [α]
            ring
    have hE2_bad : expectRestrict p (fun I z => if ¬ E2 I z then (1 : ℝ) else 0) ≤
        2 * (n : ℝ) ^ (- γ / 12) := by
      set thr : ℝ := (n : ℝ) ^ (- γ / 12)
      have hthr_pos : 0 < thr := Real.rpow_pos_of_pos hn_pos _
      have hpt : ∀ (I : Finset (Fin n)) (z : Cube n),
          thr * (if ¬ E2 I z then (1 : ℝ) else 0) ≤
            ∑ j ∈ highSet, boolVar ((bot j).restrict I z).eval := by
        intro I z
        by_cases hnot : ¬ E2 I z
        · rw [ite_true_of hnot, mul_one]
          exact (not_le.mp hnot).le
        · rw [ite_false_of hnot, mul_zero]
          exact Finset.sum_nonneg (fun j _ => (boolVar_mem_Icc _).1)
      have hmono : thr * expectRestrict p (fun I z => if ¬ E2 I z then (1 : ℝ) else 0) ≤
          2 * (n : ℝ) ^ (- γ / 6) := by
        have hlin : thr * expectRestrict p (fun I z => if ¬ E2 I z then (1 : ℝ) else 0) =
            expectRestrict p (fun I z => thr * (if ¬ E2 I z then (1 : ℝ) else 0)) := by
          unfold expectRestrict
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun I _ => ?_)
          rw [← mul_assoc, mul_comm thr, mul_assoc, ← mul_div_assoc, Finset.mul_sum]
        rw [hlin]
        exact (expectRestrict_mono hp_pos.le hp_le1 hpt).trans hexp_var
      have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos hn_pos (γ / 12)).le
      have hlhs : (n : ℝ) ^ (γ / 12) *
          (thr * expectRestrict p (fun I z => if ¬ E2 I z then (1 : ℝ) else 0)) =
          expectRestrict p (fun I z => if ¬ E2 I z then (1 : ℝ) else 0) := by
        dsimp [thr]
        rw [← mul_assoc, ← Real.rpow_add hn_pos]
        have hz : γ / 12 + (- γ / 12) = 0 := by ring
        rw [hz, Real.rpow_zero, one_mul]
      have hrhs : (n : ℝ) ^ (γ / 12) * (2 * (n : ℝ) ^ (- γ / 6)) =
          2 * (n : ℝ) ^ (- γ / 12) := by
        have hcomm : (n : ℝ) ^ (γ / 12) * (2 * (n : ℝ) ^ (- γ / 6)) =
            2 * ((n : ℝ) ^ (γ / 12) * (n : ℝ) ^ (- γ / 6)) := by ring
        rw [hcomm, ← Real.rpow_add hn_pos]
        congr 2
        ring
      rwa [hlhs, hrhs] at hmul
    -- Combine `E_0`, `E_1`, `E_2` via union bound inside `expectRestrict p`.
    have hpt_union : ∀ (I : Finset (Fin n)) (z : Cube n),
        (if E0 I ∧ E1 I ∧ E2 I z then (0 : ℝ) else 1) ≤
          ((if ¬ E0 I then (1 : ℝ) else 0) + (if ¬ E1 I then (1 : ℝ) else 0)) +
            (if ¬ E2 I z then (1 : ℝ) else 0) := by
      intro I z
      by_cases h0 : E0 I <;> by_cases h1 : E1 I <;> by_cases h2 : E2 I z <;>
        simp [h0, h1, h2]
    have hconst_z : ∀ g : Finset (Fin n) → ℝ,
        expectRestrict p (fun I _z => g I) =
          ∑ I : Finset (Fin n), setWeight p I * g I := by
      intro g
      unfold expectRestrict
      refine Finset.sum_congr rfl (fun I _ => ?_)
      congr 1
      have h2_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [card_cube, mul_div_cancel_left₀ _ h2_ne]
    have hcongr_good :
        expectRestrict p
            (fun I z => @ite ℝ ((fun I z => E0 I ∧ E1 I ∧ E2 I z) I z)
              (Classical.propDecidable _) (0 : ℝ) 1) =
          expectRestrict p (fun I z => if E0 I ∧ E1 I ∧ E2 I z then (0 : ℝ) else 1) := by
      unfold expectRestrict
      refine Finset.sum_congr rfl (fun I _ => ?_)
      congr 2
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases h : E0 I ∧ E1 I ∧ E2 I z <;> simp [h]
    change expectRestrict p _ ≤ _
    rw [hcongr_good]
    calc expectRestrict p (fun I z => if E0 I ∧ E1 I ∧ E2 I z then (0 : ℝ) else 1)
        ≤ expectRestrict p (fun I z =>
            ((if ¬ E0 I then (1 : ℝ) else 0) + (if ¬ E1 I then (1 : ℝ) else 0)) +
              (if ¬ E2 I z then (1 : ℝ) else 0)) :=
          expectRestrict_mono hp_pos.le hp_le1 hpt_union
      _ = expectRestrict p (fun I _ => if ¬ E0 I then (1 : ℝ) else 0) +
            expectRestrict p (fun I _ => if ¬ E1 I then (1 : ℝ) else 0) +
            expectRestrict p (fun I z => if ¬ E2 I z then (1 : ℝ) else 0) := by
          rw [expectRestrict_add, expectRestrict_add]
      _ ≤ 2 * (n : ℝ) ^ (- γ / 12) +
            Real.exp (- (n : ℝ) ^ (2 * γ / 3) / 12) +
            (n : ℝ) ^ ((3 / 2 : ℝ) - γ) * Real.exp (- (n : ℝ) ^ (γ / 6) / 4) := by
          rw [hconst_z (fun I => if ¬ E0 I then (1 : ℝ) else 0),
            hconst_z (fun I => if ¬ E1 I then (1 : ℝ) else 0)]
          linarith
  · -- Construct `C̃_{I, z}` when `Good I z = E0 I ∧ E1 I ∧ E2 I z` holds.
    rintro I z ⟨hE0, hE1, hE2⟩
    refine ⟨hE0, ?_⟩
    set D : ℕ := Nat.floor (2 * (n : ℝ) ^ (γ / 6))
    let botTilde : Fin k → LTFGate I.card := fun j =>
      if j ∈ highSet then constLTFGate I.card (majBit ((bot j).restrict I z).eval)
      else (bot j).restrict I z
    let topRestr : ThresholdCircuit (I.card + k) 1 := top.subst (liftSubst (subcubeSubst I z) k)
    let CTilde : ThresholdCircuit I.card 2 := .layer botTilde topRestr
    have hbotTilde_fan : ∀ j : Fin k, (botTilde j).fanIn ≤ D := by
      intro j
      change (if j ∈ highSet then constLTFGate I.card (majBit ((bot j).restrict I z).eval)
        else (bot j).restrict I z).fanIn ≤ D
      split_ifs with hj
      · rw [constLTFGate_fanIn]
        exact Nat.zero_le D
      · have hle_β : ((bot j).fanIn : ℝ) ≤ (n : ℝ) ^ β := by
          have hnot : ¬ ((n : ℝ) ^ β < ((bot j).fanIn : ℝ)) :=
            fun hgt => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)
          exact not_lt.mp hnot
        have hsurv := hE1 j hle_β
        rw [← restrict_fanIn_eq_card_inter (bot j) I z] at hsurv
        exact Nat.le_floor hsurv
    have hptf : HasPTFDegree CTilde.eval (max 1 D) :=
      depth2_bounded_bottom_hasPTFDegree botTilde hbotTilde_fan topRestr
    -- Bound `fracDist ((.layer bot top).restrict I z).eval CTilde.eval`.
    have hdist : fracDist ((ThresholdCircuit.layer bot top).restrict I z).eval CTilde.eval ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (- γ / 12) := by
      have hpt_u : ∀ u : Cube I.card,
          (if ((ThresholdCircuit.layer bot top).restrict I z).eval u = CTilde.eval u
            then (0 : ℝ) else 1) ≤
          ∑ j ∈ highSet,
            (if ((bot j).restrict I z).eval u = majBit ((bot j).restrict I z).eval
              then (0 : ℝ) else 1) := by
        intro u
        by_cases heq_u : ((ThresholdCircuit.layer bot top).restrict I z).eval u = CTilde.eval u
        · rw [ite_true_of heq_u]
          exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
        · rw [ite_false_of heq_u]
          have hex : ∃ j ∈ highSet,
              ((bot j).restrict I z).eval u ≠ majBit ((bot j).restrict I z).eval := by
            by_contra hall
            push Not at hall
            apply heq_u
            change topRestr.eval (Fin.addCases u (fun j => ((bot j).restrict I z).eval u)) =
              topRestr.eval (Fin.addCases u (fun j => (botTilde j).eval u))
            congr 1
            funext w
            refine Fin.addCases (fun _ => by simp [Fin.addCases_left]) (fun j => ?_) w
            simp only [Fin.addCases_right]
            dsimp [botTilde]
            by_cases hj : j ∈ highSet
            · rw [ite_true_of hj, constLTFGate_eval]
              exact hall j hj
            · rw [ite_false_of hj]
          obtain ⟨j0, hj0, hne0⟩ := hex
          calc (1 : ℝ)
              = (if ((bot j0).restrict I z).eval u = majBit ((bot j0).restrict I z).eval
                  then (0 : ℝ) else 1) := (ite_false_of hne0).symm
            _ ≤ ∑ j ∈ highSet,
                  (if ((bot j).restrict I z).eval u = majBit ((bot j).restrict I z).eval
                    then (0 : ℝ) else 1) :=
                Finset.single_le_sum
                  (f := fun j : Fin k =>
                    if ((bot j).restrict I z).eval u = majBit ((bot j).restrict I z).eval
                      then (0 : ℝ) else 1)
                  (fun _ _ => by split_ifs <;> norm_num) hj0
      have h2I_pos : (0 : ℝ) < 2 ^ I.card := by positivity
      calc fracDist ((ThresholdCircuit.layer bot top).restrict I z).eval CTilde.eval
          ≤ (∑ u : Cube I.card, ∑ j ∈ highSet,
              (if ((bot j).restrict I z).eval u = majBit ((bot j).restrict I z).eval
                then (0 : ℝ) else 1)) / 2 ^ I.card :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum (fun u _ => hpt_u u)) h2I_pos.le
        _ = ∑ j ∈ highSet,
              fracDist ((bot j).restrict I z).eval
                (fun _ => majBit ((bot j).restrict I z).eval) := by
            rw [Finset.sum_comm, Finset.sum_div]
            rfl
        _ ≤ ∑ j ∈ highSet, (boolVar ((bot j).restrict I z).eval / 2) :=
            Finset.sum_le_sum (fun j _ =>
              (fracDist_majBit_le_half_boolVar ((bot j).restrict I z).eval).1)
        _ = (1 / 2 : ℝ) * ∑ j ∈ highSet, boolVar ((bot j).restrict I z).eval := by
            rw [← Finset.sum_div]
            ring
        _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (- γ / 12) :=
            mul_le_mul_of_nonneg_left hE2 (by norm_num)
    exact ⟨CTilde.eval, hptf, hdist⟩

/-- **CSS '16 `Theorem B.1` (All-`n` Closed-Form Bound, `css16_theorem_b_1_closed_form`):**
For every `0 < γ ≤ 1`, `n ≥ 2`, and `C : ThresholdCircuit n 2` with
`(C.wireCount : ℝ) ≤ n^{3/2 - γ}`,
`boolCorr C.eval parityBool ≤ 8 · n^{-γ / 12} + exp(- n^{2γ / 3} / 12) +`
`n^{3/2 - γ} · exp(- n^{γ / 6} / 4)`. -/
theorem css16_theorem_b_1_closed_form {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (C : ThresholdCircuit n 2) (hwires : (C.wireCount : ℝ) ≤ (n : ℝ) ^ ((3 / 2 : ℝ) - γ)) :
    boolCorr C.eval parityBool ≤
      8 * (n : ℝ) ^ (- γ / 12) +
        Real.exp (- (n : ℝ) ^ (2 * γ / 3) / 12) +
        (n : ℝ) ^ ((3 / 2 : ℝ) - γ) * Real.exp (- (n : ℝ) ^ (γ / 6) / 4) := by
  set α : ℝ := 2 * γ / 3
  set p : ℝ := (n : ℝ) ^ (- (1 - α))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hn_pos _
  have hp_le1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by dsimp [α]; linarith)
  obtain ⟨Good, hbad_prob, hgood_approx⟩ := css16_claim_b_3_repaired hn hγ0 hγ1 C hwires
  -- Average `boolCorr_parity_le_avg_restrictSubcube` over `I ∼ Ber(p)^n`.
  have hcorr_le_exp : boolCorr C.eval parityBool ≤
      expectRestrict p (fun I z => boolCorr (C.restrict I z).eval parityBool) := by
    calc boolCorr C.eval parityBool
        = (∑ I : Finset (Fin n), setWeight p I) * boolCorr C.eval parityBool := by
          rw [sum_setWeight, one_mul]
      _ = ∑ I : Finset (Fin n), setWeight p I * boolCorr C.eval parityBool :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ I : Finset (Fin n), setWeight p I *
            ((∑ z : Cube n, boolCorr (restrictSubcube C.eval I z) parityBool) / 2 ^ n) := by
          refine Finset.sum_le_sum (fun I _ => ?_)
          exact mul_le_mul_of_nonneg_left (boolCorr_parity_le_avg_restrictSubcube C.eval I)
            (setWeight_nonneg hp_pos.le hp_le1 I)
      _ = expectRestrict p (fun I z => boolCorr (C.restrict I z).eval parityBool) := by
          unfold expectRestrict
          simp only [ThresholdCircuit.restrict_eval]
  -- On `Good I z`, combine `Theorem B.2` (`ABFR94`) with `boolCorr_triangle_dist`.
  have hgood_corr : ∀ (I : Finset (Fin n)) (z : Cube n), Good I z →
      boolCorr (C.restrict I z).eval parityBool ≤ 6 * (n : ℝ) ^ (- γ / 12) := by
    intro I z hG
    obtain ⟨hI_ge, g, hptf, hdist⟩ := hgood_approx I z hG
    set D : ℕ := Nat.floor (2 * (n : ℝ) ^ (γ / 6))
    have habfr := (css16_theorem_b_2_abfr hptf).2
    have h1_le_nγ6 : (1 : ℝ) ≤ (n : ℝ) ^ (γ / 6) :=
      Real.one_le_rpow hn_ge1 (by positivity)
    have h2_le_D : 2 ≤ D := Nat.le_floor (by exact_mod_cast (by linarith : (2 : ℝ) ≤ 2 * (n : ℝ) ^ (γ / 6)))
    have hmax_eq : max 1 D = D := max_eq_right (by omega)
    have hD_le : (D : ℝ) ≤ 2 * (n : ℝ) ^ (γ / 6) := Nat.floor_le (by positivity)
    have hnum_le : ((max 1 D : ℕ) : ℝ) + 1 ≤ 3 * (n : ℝ) ^ (γ / 6) := by
      rw [hmax_eq]
      linarith
    have hden_ge : (n : ℝ) ^ (γ / 3) / Real.sqrt 2 ≤ Real.sqrt ((I.card : ℝ) + 1) := by
      have h1 : (1 / 2 : ℝ) * (n : ℝ) ^ α ≤ (I.card : ℝ) + 1 := by linarith
      calc (n : ℝ) ^ (γ / 3) / Real.sqrt 2
          = Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) ^ α) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
            have hrp : Real.sqrt ((n : ℝ) ^ α) = (n : ℝ) ^ (γ / 3) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
              congr 1
              dsimp [α]
              ring
            rw [hrp]
            ring
        _ ≤ Real.sqrt ((I.card : ℝ) + 1) := Real.sqrt_le_sqrt h1
    have hden_pos : 0 < (n : ℝ) ^ (γ / 3) / Real.sqrt 2 := by positivity
    have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    have hg_corr : boolCorr g parityBool ≤ 5 * (n : ℝ) ^ (- γ / 12) := by
      calc boolCorr g parityBool
          ≤ (3 * (n : ℝ) ^ (γ / 6)) / ((n : ℝ) ^ (γ / 3) / Real.sqrt 2) :=
            habfr.trans (div_le_div₀ (by positivity) hnum_le hden_pos hden_ge)
        _ = (3 * Real.sqrt 2) * ((n : ℝ) ^ (γ / 6) * ((n : ℝ) ^ (γ / 3))⁻¹) := by
            field_simp
        _ = (3 * Real.sqrt 2) * (n : ℝ) ^ (- γ / 6) := by
            rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
            congr 2
            ring
        _ ≤ 5 * (n : ℝ) ^ (- γ / 6) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_pos.le _)
        _ ≤ 5 * (n : ℝ) ^ (- γ / 12) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (by norm_num)
    have hg_corr' : boolCorr parityBool g ≤ 5 * (n : ℝ) ^ (- γ / 12) := by
      rw [boolCorr_symm]
      exact hg_corr
    have hdist_symm : fracDist g (C.restrict I z).eval ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (- γ / 12) := by
      rw [fracDist_symm]
      exact hdist
    have htri := boolCorr_triangle_dist hg_corr' hdist_symm
    rw [boolCorr_symm] at htri
    linarith
  -- Pointwise bound across `Good I z` and `¬ Good I z`.
  have hpt_all : ∀ (I : Finset (Fin n)) (z : Cube n),
      boolCorr (C.restrict I z).eval parityBool ≤
        6 * (n : ℝ) ^ (- γ / 12) + (if Good I z then (0 : ℝ) else 1) := by
    intro I z
    by_cases hG : Good I z
    · rw [ite_true_of hG, add_zero]
      exact hgood_corr I z hG
    · rw [ite_false_of hG]
      have h1 := (boolCorr_mem_Icc (C.restrict I z).eval parityBool).2
      have hnn : 0 ≤ 6 * (n : ℝ) ^ (- γ / 12) := by positivity
      linarith
  calc boolCorr C.eval parityBool
      ≤ expectRestrict p (fun I z =>
          6 * (n : ℝ) ^ (- γ / 12) + (if Good I z then (0 : ℝ) else 1)) :=
        hcorr_le_exp.trans (expectRestrict_mono hp_pos.le hp_le1 hpt_all)
    _ = 6 * (n : ℝ) ^ (- γ / 12) +
          expectRestrict p (fun I z => if Good I z then (0 : ℝ) else 1) := by
        rw [expectRestrict_add, expectRestrict_const]
    _ ≤ 8 * (n : ℝ) ^ (- γ / 12) +
          Real.exp (- (n : ℝ) ^ (2 * γ / 3) / 12) +
          (n : ℝ) ^ ((3 / 2 : ℝ) - γ) * Real.exp (- (n : ℝ) ^ (γ / 6) / 4) := by
        linarith

/-- **CSS '16 `Theorem B.1` (Main Near-Optimal Depth-2 Wire-Complexity Parity Bound,
`css16_theorem_b_1_depth2_wire_parity`):**
For every `0 < γ ≤ 1` (`ε = 1 / 2 - γ < 1 / 2`), there exists an explicit threshold `N_0 : ℕ` such
that for all `n ≥ N_0` and every depth-`2` threshold circuit `C : ThresholdCircuit n 2` with at
most `n^{3/2 - γ}` (`= n^{1 + ε}`) wires,
`boolCorr C.eval parityBool ≤ 9 · n^{-γ / 12}`. -/
theorem css16_theorem_b_1_depth2_wire_parity {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ n ≥ N0, ∀ C : ThresholdCircuit n 2,
      (C.wireCount : ℝ) ≤ (n : ℝ) ^ ((3 / 2 : ℝ) - γ) →
        boolCorr C.eval parityBool ≤ 9 * (n : ℝ) ^ (- γ / 12) := by
  let m1 : ℕ := Nat.ceil (3 / γ) + 1
  let m2 : ℕ := Nat.ceil (15 / γ) + 1
  let N0 : ℕ := max 2 (max (2 * (12 * m1) ^ m1) (2 * (4 * m2) ^ m2))
  refine ⟨N0, le_max_left 2 _, fun n hn C hwires => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hcf := css16_theorem_b_1_closed_form hn2 hγ0 hγ1 C hwires
  -- Bound `exp(- n^{2γ/3} / 12) ≤ (1 / 2) * n^{-γ / 12}` via `exp_neg_le_pow_div` at `m1`.
  have htail1 : Real.exp (- (n : ℝ) ^ (2 * γ / 3) / 12) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (- γ / 12) := by
    have hm1_ge1 : 1 ≤ m1 := by dsimp [m1]; omega
    have hu1_pos : 0 < (n : ℝ) ^ (2 * γ / 3) / 12 := by positivity
    have hexp1 : Real.exp (- (n : ℝ) ^ (2 * γ / 3) / 12) ≤
        (12 * (m1 : ℝ)) ^ m1 * (n : ℝ) ^ (- (m1 : ℝ) * (2 * γ / 3)) := by
      have h1 := exp_neg_le_pow_div hu1_pos hm1_ge1
      have hneg : - ((n : ℝ) ^ (2 * γ / 3) / 12) = - (n : ℝ) ^ (2 * γ / 3) / 12 := by ring
      rw [hneg] at h1
      refine h1.trans (le_of_eq ?_)
      rw [div_pow, div_div_eq_mul_div, ← mul_pow, mul_comm (m1 : ℝ) 12, div_eq_mul_inv,
        ← Real.rpow_natCast ((n : ℝ) ^ (2 * γ / 3)) m1, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_neg hn_pos.le]
      congr 2
      ring
    have hm1_exp : - (m1 : ℝ) * (2 * γ / 3) ≤ - 1 - γ / 12 := by
      have hceil : 3 / γ ≤ (m1 : ℝ) := by
        calc 3 / γ ≤ (Nat.ceil (3 / γ) : ℝ) := Nat.le_ceil _
          _ ≤ (m1 : ℝ) := by dsimp [m1]; push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤ 2 * γ / 3)
      have h3 : (3 / γ) * (2 * γ / 3) = 2 := by field_simp
      rw [h3] at hmul
      linarith
    have hrpow1 : (n : ℝ) ^ (- (m1 : ℝ) * (2 * γ / 3)) ≤
        (n : ℝ)⁻¹ * (n : ℝ) ^ (- γ / 12) := by
      calc (n : ℝ) ^ (- (m1 : ℝ) * (2 * γ / 3))
          ≤ (n : ℝ) ^ (- 1 + (- γ / 12)) := by
            have heq : - 1 - γ / 12 = - 1 + (- γ / 12) := by ring
            rw [heq] at hm1_exp
            exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hm1_exp
        _ = (n : ℝ) ^ (- 1 : ℝ) * (n : ℝ) ^ (- γ / 12) := Real.rpow_add hn_pos _ _
        _ = (n : ℝ)⁻¹ * (n : ℝ) ^ (- γ / 12) := by rw [Real.rpow_neg_one]
    have hn_m1 : (2 * (12 * (m1 : ℝ)) ^ m1) ≤ (n : ℝ) := by
      have hnat : 2 * (12 * m1) ^ m1 ≤ n :=
        ((le_max_left _ _).trans (le_max_right 2 _)).trans hn
      exact_mod_cast hnat
    have hcoeff1 : (12 * (m1 : ℝ)) ^ m1 * (n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ hn_pos]
      linarith
    calc Real.exp (- (n : ℝ) ^ (2 * γ / 3) / 12)
        ≤ (12 * (m1 : ℝ)) ^ m1 * ((n : ℝ)⁻¹ * (n : ℝ) ^ (- γ / 12)) :=
          hexp1.trans (mul_le_mul_of_nonneg_left hrpow1 (by positivity))
      _ = ((12 * (m1 : ℝ)) ^ m1 * (n : ℝ)⁻¹) * (n : ℝ) ^ (- γ / 12) := by ring
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (- γ / 12) :=
          mul_le_mul_of_nonneg_right hcoeff1 (Real.rpow_nonneg hn_pos.le _)
  -- Bound `n^{3/2 - γ} * exp(- n^{γ/6} / 4) ≤ (1 / 2) * n^{-γ / 12}` via `exp_neg_le_pow_div` at `m2`.
  have htail2 : (n : ℝ) ^ ((3 / 2 : ℝ) - γ) * Real.exp (- (n : ℝ) ^ (γ / 6) / 4) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (- γ / 12) := by
    have hm2_ge1 : 1 ≤ m2 := by dsimp [m2]; omega
    have hu2_pos : 0 < (n : ℝ) ^ (γ / 6) / 4 := by positivity
    have hexp2 : Real.exp (- (n : ℝ) ^ (γ / 6) / 4) ≤
        (4 * (m2 : ℝ)) ^ m2 * (n : ℝ) ^ (- (m2 : ℝ) * (γ / 6)) := by
      have h1 := exp_neg_le_pow_div hu2_pos hm2_ge1
      have hneg : - ((n : ℝ) ^ (γ / 6) / 4) = - (n : ℝ) ^ (γ / 6) / 4 := by ring
      rw [hneg] at h1
      refine h1.trans (le_of_eq ?_)
      rw [div_pow, div_div_eq_mul_div, ← mul_pow, mul_comm (m2 : ℝ) 4, div_eq_mul_inv,
        ← Real.rpow_natCast ((n : ℝ) ^ (γ / 6)) m2, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_neg hn_pos.le]
      congr 2
      ring
    have hm2_exp : ((3 / 2 : ℝ) - γ) + (- (m2 : ℝ) * (γ / 6)) ≤ - 1 + (- γ / 12) := by
      have hceil : 15 / γ ≤ (m2 : ℝ) := by
        calc 15 / γ ≤ (Nat.ceil (15 / γ) : ℝ) := Nat.le_ceil _
          _ ≤ (m2 : ℝ) := by dsimp [m2]; push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤ γ / 6)
      have h15 : (15 / γ) * (γ / 6) = 5 / 2 := by field_simp; norm_num
      rw [h15] at hmul
      linarith
    have hrpow2 : (n : ℝ) ^ ((3 / 2 : ℝ) - γ) * (n : ℝ) ^ (- (m2 : ℝ) * (γ / 6)) ≤
        (n : ℝ)⁻¹ * (n : ℝ) ^ (- γ / 12) := by
      calc (n : ℝ) ^ ((3 / 2 : ℝ) - γ) * (n : ℝ) ^ (- (m2 : ℝ) * (γ / 6))
          = (n : ℝ) ^ (((3 / 2 : ℝ) - γ) + (- (m2 : ℝ) * (γ / 6))) :=
            (Real.rpow_add hn_pos _ _).symm
        _ ≤ (n : ℝ) ^ (- 1 + (- γ / 12)) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 hm2_exp
        _ = (n : ℝ) ^ (- 1 : ℝ) * (n : ℝ) ^ (- γ / 12) := Real.rpow_add hn_pos _ _
        _ = (n : ℝ)⁻¹ * (n : ℝ) ^ (- γ / 12) := by rw [Real.rpow_neg_one]
    have hn_m2 : (2 * (4 * (m2 : ℝ)) ^ m2) ≤ (n : ℝ) := by
      have hnat : 2 * (4 * m2) ^ m2 ≤ n :=
        ((le_max_right _ _).trans (le_max_right 2 _)).trans hn
      exact_mod_cast hnat
    have hcoeff2 : (4 * (m2 : ℝ)) ^ m2 * (n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ hn_pos]
      linarith
    calc (n : ℝ) ^ ((3 / 2 : ℝ) - γ) * Real.exp (- (n : ℝ) ^ (γ / 6) / 4)
        ≤ (n : ℝ) ^ ((3 / 2 : ℝ) - γ) *
            ((4 * (m2 : ℝ)) ^ m2 * (n : ℝ) ^ (- (m2 : ℝ) * (γ / 6))) :=
          mul_le_mul_of_nonneg_left hexp2 (Real.rpow_nonneg hn_pos.le _)
      _ = (4 * (m2 : ℝ)) ^ m2 *
            ((n : ℝ) ^ ((3 / 2 : ℝ) - γ) * (n : ℝ) ^ (- (m2 : ℝ) * (γ / 6))) := by ring
      _ ≤ (4 * (m2 : ℝ)) ^ m2 * ((n : ℝ)⁻¹ * (n : ℝ) ^ (- γ / 12)) :=
          mul_le_mul_of_nonneg_left hrpow2 (by positivity)
      _ = ((4 * (m2 : ℝ)) ^ m2 * (n : ℝ)⁻¹) * (n : ℝ) ^ (- γ / 12) := by ring
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (- γ / 12) :=
          mul_le_mul_of_nonneg_right hcoeff2 (Real.rpow_nonneg hn_pos.le _)
  linarith

end PNP.CSS16Depth2AndABFRCore

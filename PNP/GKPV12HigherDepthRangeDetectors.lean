/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GKPV12ArbitraryGateCodeMatroid
import PNP.GKPV12Depth2And3CodeWireBounds
import PNP.GKPV12XORCircuitAndChernoffCore

/-!
# Bounded-Depth XOR Range Detectors and Tight Code Wire Upper Bounds

This module formalizes the bounded-depth XOR range-detector upper bounds (Section 4: Lemmas 18–26,
Theorem 20, and Corollaries 19, 22, 24) of:
- Anna Gál, Kristoffer Arnsfelt Hansen, Michal Koucký, Pavel Pudlák, and Emanuele Viola,
  *Tight bounds on computing error-correcting codes by bounded-depth circuits with arbitrary gates*,
  STOC 2012 (`https://doi.org/10.1145/2213977.2214023`) and IEEE Trans. Inf. Theory 59(10):6611–6627,
  2013 (`https://doi.org/10.1109/tit.2013.2270275`).

## Contents

1. **Multi-Block Parallel Composition, Lossless Expanders (`Lem 18–19`), & Depth-2 (`Thm 20`):**
   `parFamily_exists`, `choose_le_exp_pow`, **Lemma 18** (`lemma18_lossless_expander`),
   **Corollary 19** (`corollary19_lossless_range_detector`), and **Theorem 20**
   (`theorem20_depth2_xor_good_code`: depth-`2` `(1/32, 1/8)`-good linear code with
   `O(m (lg m / lg lg m)^2)` wires and top fan-in `O(lg^{1 + κ} m)`).
2. **Depth-1 Linear Detectors (`Lem 21`), Amplification (`Cor 22`, `Lem 23`, `Cor 24`), & Recursion:**
   **Lemma 21** (`lemma21_depth1_linear_detector`, `≤ 9 m` wires), **Corollary 22**
   (`corollary22_depth2_small_weight`), **Lemma 23** (`lemma23_depth_preserving_amp`,
   `lemma23_depth1_linear_k`), **Corollary 24** (`corollary24_depth2_medium_weight`),
   **Lemma 25** (`lemma25_depth_recursion`), and **Lemma 26** (`lemma26_depth2_base_log_sq`).
-/

namespace PNP.GKPV12HigherDepthRangeDetectors

open scoped BigOperators
open PNP.GKPV12ArbitraryGateCodeMatroid
open PNP.GKPV12Depth2And3CodeWireBounds
open PNP.GKPV12XORCircuitAndChernoffCore

/-! ## Section 1: Multi-Block Parallel Composition, Lossless Expanders (`Lem 18–19`), & `Thm 20` -/

/-- Elementary finite geometric tail bound: for `0 ≤ r < 1` and any `k : Nat`,
`∑ ℓ ∈ Finset.Icc 1 k, r ^ ℓ ≤ r / (1 - r)`. -/
theorem sum_Icc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ k : Nat, ∑ ℓ ∈ Finset.Icc 1 k, r ^ ℓ ≤ r / (1 - r) := by
  intro k
  induction k with
  | zero =>
      simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
      exact div_nonneg hr0 (by linarith)
  | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert 1 ((Finset.Icc 1 k).image (· + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hx1 : x = 1
          · exact Or.inl hx1
          · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨y, ⟨hy1, hy2⟩, rfl⟩) <;> omega
      have hnot : 1 ∉ (Finset.Icc 1 k).image (· + 1) := by
        simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]; intro y hy; omega
      rw [hsplit, Finset.sum_insert hnot, pow_one,
        Finset.sum_image (fun a _ b _ h => by omega)]
      have hfactor : ∑ y ∈ Finset.Icc 1 k, r ^ (y + 1) = r * ∑ y ∈ Finset.Icc 1 k, r ^ y := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; rw [pow_succ']
      rw [hfactor]
      have h1r : 0 < 1 - r := by linarith
      have hmul := mul_le_mul_of_nonneg_left ih hr0
      have hsum_eq : r + r * (r / (1 - r)) = r / (1 - r) := by
        have hne : 1 - r ≠ 0 := ne_of_gt h1r; field_simp; ring
      linarith

/-- Elementary binomial upper bound: for all `1 ≤ ℓ ≤ m`,
`(Nat.choose m ℓ : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (ℓ : ℝ)) ^ ℓ`. -/
theorem choose_le_exp_pow {m ℓ : Nat} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) :
    (Nat.choose m ℓ : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (ℓ : ℝ)) ^ ℓ := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast le_trans hℓ hℓm
  -- From `(1 + ℓ / m)^m = ∑_{j=0}^m C(m, j) (ℓ / m)^j ≥ C(m, ℓ) (ℓ / m)^ℓ` and `(1 + ℓ/m)^m ≤ e^ℓ`.
  have hterm_le : (Nat.choose m ℓ : ℝ) * ((ℓ : ℝ) / (m : ℝ)) ^ ℓ ≤ (1 + (ℓ : ℝ) / (m : ℝ)) ^ m := by
    rw [add_pow]
    have hsingle := Finset.single_le_sum
      (f := fun j : Nat => (1 : ℝ) ^ j * ((ℓ : ℝ) / (m : ℝ)) ^ (m - j) * (Nat.choose m j : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (by omega : m - ℓ < m + 1))
    rw [one_pow, one_mul, Nat.sub_sub_self hℓm, Nat.choose_symm hℓm] at hsingle; linarith
  have hexp_ge : (1 + (ℓ : ℝ) / (m : ℝ)) ^ m ≤ Real.exp (ℓ : ℝ) := by
    calc (1 + (ℓ : ℝ) / (m : ℝ)) ^ m
        ≤ (Real.exp ((ℓ : ℝ) / (m : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((ℓ : ℝ) / (m : ℝ))]) m
      _ = Real.exp ((m : ℝ) * ((ℓ : ℝ) / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (ℓ : ℝ) := by congr 1; field_simp
  have hprod : (Nat.choose m ℓ : ℝ) * ((ℓ : ℝ) / (m : ℝ)) ^ ℓ ≤ (Real.exp 1) ^ ℓ :=
    (hterm_le.trans hexp_ge).trans_eq (by rw [← Real.exp_nat_mul, mul_one])
  rw [show (Real.exp 1 * (m : ℝ) / (ℓ : ℝ)) ^ ℓ = (Real.exp 1) ^ ℓ * ((m : ℝ) / (ℓ : ℝ)) ^ ℓ by
    rw [mul_div_assoc, mul_pow]]
  have hmul := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ ((m : ℝ) / (ℓ : ℝ)) ^ ℓ)
  have hcancel : ((ℓ : ℝ) / (m : ℝ)) ^ ℓ * ((m : ℝ) / (ℓ : ℝ)) ^ ℓ = 1 := by
    rw [← mul_pow, show ((ℓ : ℝ) / (m : ℝ)) * ((m : ℝ) / (ℓ : ℝ)) = 1 by field_simp, one_pow]
  calc (Nat.choose m ℓ : ℝ)
      = (Nat.choose m ℓ : ℝ) * (((ℓ : ℝ) / (m : ℝ)) ^ ℓ * ((m : ℝ) / (ℓ : ℝ)) ^ ℓ) := by rw [hcancel, mul_one]
    _ = (Nat.choose m ℓ : ℝ) * ((ℓ : ℝ) / (m : ℝ)) ^ ℓ * ((m : ℝ) / (ℓ : ℝ)) ^ ℓ := by ring
    _ ≤ (Real.exp 1) ^ ℓ * ((m : ℝ) / (ℓ : ℝ)) ^ ℓ := hmul

/-- Bundled `XORCircuit` family member with existentially packaged vertex count `N`. -/
structure BundledXOR (m n : Nat) where
  -- Total number of vertices in the circuit.
  verts : Nat
  -- Underlying parity-only circuit.
  circ : XORCircuit m n verts

/-- Re-index the output count of a `BundledXOR` along an equality `n₁ = n₂`. -/
def BundledXOR.castOut {m n₁ n₂ : Nat} (h : n₁ = n₂) (B : BundledXOR m n₁) : BundledXOR m n₂ := h ▸ B

/-- `BundledXOR.castOut` preserves depth. -/
theorem BundledXOR.castOut_hasDepth {m n₁ n₂ d : Nat} (h : n₁ = n₂) (B : BundledXOR m n₁)
    (hd : B.circ.HasDepth d) : (B.castOut h).circ.HasDepth d := by subst h; exact hd

/-- `BundledXOR.castOut` preserves wire count exactly. -/
theorem BundledXOR.castOut_wireCount {m n₁ n₂ : Nat} (h : n₁ = n₂) (B : BundledXOR m n₁) :
    (B.castOut h).circ.wireCount = B.circ.wireCount := by subst h; rfl

/-- `BundledXOR.castOut` preserves output Hamming weight exactly. -/
theorem BundledXOR.castOut_eval_weight {m n₁ n₂ : Nat} (h : n₁ = n₂) (B : BundledXOR m n₁)
    (x : Fin m → Bool) :
    hammingWeight ((B.castOut h).circ.eval x) = hammingWeight (B.circ.eval x) := by subst h; rfl

/-- Output-width function appending two extra block widths `nS, nB` to `nW : Fin t → Nat`. -/
def nPlusTwo {t : Nat} (nW : Fin t → Nat) (nS nB : Nat) : Fin (t + 2) → Nat :=
  Fin.lastCases nB (Fin.lastCases nS nW)

/-- `nPlusTwo` on a prefix index `i.castSucc.castSucc`. -/
theorem nPlusTwo_cast {t : Nat} (nW : Fin t → Nat) (nS nB : Nat) (i : Fin t) :
    nPlusTwo nW nS nB i.castSucc.castSucc = nW i := by
  unfold nPlusTwo; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]

/-- `nPlusTwo` on `(Fin.last t).castSucc`. -/
theorem nPlusTwo_penult {t : Nat} (nW : Fin t → Nat) (nS nB : Nat) :
    nPlusTwo nW nS nB (Fin.last t).castSucc = nS := by
  unfold nPlusTwo; rw [Fin.lastCases_castSucc, Fin.lastCases_last]

/-- `nPlusTwo` on `Fin.last (t + 1)`. -/
theorem nPlusTwo_last {t : Nat} (nW : Fin t → Nat) (nS nB : Nat) :
    nPlusTwo nW nS nB (Fin.last (t + 1)) = nB := by
  unfold nPlusTwo; rw [Fin.lastCases_last]

/-- Positivity of `nPlusTwo` across all `t + 2` indices. -/
theorem nPlusTwo_pos {t nS nB : Nat} (nW : Fin t → Nat)
    (hW : ∀ i : Fin t, 0 < nW i) (hS : 0 < nS) (hB : 0 < nB) :
    ∀ idx : Fin (t + 2), 0 < nPlusTwo nW nS nB idx :=
  Fin.lastCases (by rw [nPlusTwo_last]; exact hB)
    (Fin.lastCases (by rw [nPlusTwo_penult]; exact hS)
      (fun i => by rw [nPlusTwo_cast]; exact hW i))

/-- Append two extra `BundledXOR` blocks `WS, WB` to a `Fin t`-indexed family `W`. -/
def bundlePlusTwo {m t nS nB : Nat} (nW : Fin t → Nat) (W : ∀ i : Fin t, BundledXOR m (nW i))
    (WS : BundledXOR m nS) (WB : BundledXOR m nB) :
    ∀ idx : Fin (t + 2), BundledXOR m (nPlusTwo nW nS nB idx) :=
  Fin.lastCases (BundledXOR.castOut (nPlusTwo_last nW nS nB).symm WB)
    (Fin.lastCases (BundledXOR.castOut (nPlusTwo_penult nW nS nB).symm WS)
      (fun i => BundledXOR.castOut (nPlusTwo_cast nW nS nB i).symm (W i)))

/-- Every block of `bundlePlusTwo` has depth `≤ d` when all components do. -/
theorem bundlePlusTwo_hasDepth {m t nS nB d : Nat} (nW : Fin t → Nat)
    (W : ∀ i : Fin t, BundledXOR m (nW i)) (WS : BundledXOR m nS) (WB : BundledXOR m nB)
    (hW : ∀ i : Fin t, (W i).circ.HasDepth d) (hS : WS.circ.HasDepth d)
    (hB : WB.circ.HasDepth d) :
    ∀ idx : Fin (t + 2), (bundlePlusTwo nW W WS WB idx).circ.HasDepth d :=
  Fin.lastCases (by unfold bundlePlusTwo; rw [Fin.lastCases_last]; exact BundledXOR.castOut_hasDepth _ _ hB)
    (Fin.lastCases
      (by unfold bundlePlusTwo; rw [Fin.lastCases_castSucc, Fin.lastCases_last]
          exact BundledXOR.castOut_hasDepth _ _ hS)
      (fun i => by unfold bundlePlusTwo; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
                   exact BundledXOR.castOut_hasDepth _ _ (hW i)))

/-- Total wire sum across `bundlePlusTwo nW W WS WB`. -/
theorem bundlePlusTwo_sum_wireCount {m t nS nB : Nat} (nW : Fin t → Nat)
    (W : ∀ i : Fin t, BundledXOR m (nW i)) (WS : BundledXOR m nS) (WB : BundledXOR m nB) :
    (∑ idx : Fin (t + 2), (bundlePlusTwo nW W WS WB idx).circ.wireCount) =
      (∑ i : Fin t, (W i).circ.wireCount) + WS.circ.wireCount + WB.circ.wireCount := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : (bundlePlusTwo nW W WS WB (Fin.last (t + 1))).circ.wireCount = WB.circ.wireCount := by
    unfold bundlePlusTwo; rw [Fin.lastCases_last]; exact BundledXOR.castOut_wireCount _ _
  have h2 : (bundlePlusTwo nW W WS WB (Fin.last t).castSucc).circ.wireCount = WS.circ.wireCount := by
    unfold bundlePlusTwo; rw [Fin.lastCases_castSucc, Fin.lastCases_last]
    exact BundledXOR.castOut_wireCount _ _
  have h3 : ∀ i : Fin t, (bundlePlusTwo nW W WS WB i.castSucc.castSucc).circ.wireCount =
      (W i).circ.wireCount := fun i => by
    unfold bundlePlusTwo; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    exact BundledXOR.castOut_wireCount _ _
  rw [h1, h2, Finset.sum_congr rfl (fun i _ => h3 i)]

/-- Output Hamming weight of a prefix block `i.castSucc.castSucc` in `bundlePlusTwo`. -/
theorem bundlePlusTwo_eval_weight_cast {m t nS nB : Nat} (nW : Fin t → Nat)
    (W : ∀ i : Fin t, BundledXOR m (nW i)) (WS : BundledXOR m nS) (WB : BundledXOR m nB)
    (i : Fin t) (x : Fin m → Bool) :
    hammingWeight ((bundlePlusTwo nW W WS WB i.castSucc.castSucc).circ.eval x) =
      hammingWeight ((W i).circ.eval x) := by
  unfold bundlePlusTwo; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  exact BundledXOR.castOut_eval_weight _ _ x

/-- Output Hamming weight of the `(Fin.last t).castSucc` block in `bundlePlusTwo`. -/
theorem bundlePlusTwo_eval_weight_penult {m t nS nB : Nat} (nW : Fin t → Nat)
    (W : ∀ i : Fin t, BundledXOR m (nW i)) (WS : BundledXOR m nS) (WB : BundledXOR m nB)
    (x : Fin m → Bool) :
    hammingWeight ((bundlePlusTwo nW W WS WB (Fin.last t).castSucc).circ.eval x) =
      hammingWeight (WS.circ.eval x) := by
  unfold bundlePlusTwo; rw [Fin.lastCases_castSucc, Fin.lastCases_last]
  exact BundledXOR.castOut_eval_weight _ _ x

/-- Output Hamming weight of the `Fin.last (t + 1)` block in `bundlePlusTwo`. -/
theorem bundlePlusTwo_eval_weight_last {m t nS nB : Nat} (nW : Fin t → Nat)
    (W : ∀ i : Fin t, BundledXOR m (nW i)) (WS : BundledXOR m nS) (WB : BundledXOR m nB)
    (x : Fin m → Bool) :
    hammingWeight ((bundlePlusTwo nW W WS WB (Fin.last (t + 1))).circ.eval x) =
      hammingWeight (WB.circ.eval x) := by
  unfold bundlePlusTwo; rw [Fin.lastCases_last]
  exact BundledXOR.castOut_eval_weight _ _ x

/-- Indexed parallel union of a list of `BundledXOR m (ns i)` circuits, returning a single
`XORCircuit` of depth `≤ d` (when every component has depth `≤ d`), exact wire sum, and disjoint
output blocks `B i` whose active counts match each component's Hamming weight! -/
theorem parFamily_exists {m t d : Nat} (hd : 1 ≤ d) (ns : Fin t → Nat)
    (Cs : ∀ r : Fin t, BundledXOR m (ns r))
    (hdepth : ∀ r : Fin t, (Cs r).circ.HasDepth d) :
    ∃ (nTot N : Nat) (C : XORCircuit m nTot N) (B : Fin t → Finset (Fin nTot)),
      C.HasDepth d ∧
      C.wireCount = ∑ r : Fin t, (Cs r).circ.wireCount ∧
      (∀ r : Fin t, (B r).card = ns r) ∧
      (∀ (x : Fin m → Bool) (r : Fin t),
        ((B r).filter (fun j => C.eval x j = true)).card = hammingWeight ((Cs r).circ.eval x)) := by
  induction t with
  | zero =>
      let C0 : XORCircuit m 0 (m + 0) := XORCircuit.ofBipartite (fun j _ => Fin.elim0 j)
      refine ⟨0, m + 0, C0, fun r => Fin.elim0 r, ?_, ?_, fun r => Fin.elim0 r,
        fun _ r => Fin.elim0 r⟩
      · rcases XORCircuit.ofBipartite_hasDepth (fun (j : Fin 0) (_ : Fin m) => Fin.elim0 j) with
          ⟨L, hs, hl⟩
        exact ⟨L, hs, fun v => le_trans (hl v) hd⟩
      · rw [XORCircuit.ofBipartite_wireCount]; simp
  | succ t ih =>
      obtain ⟨nPrev, NPrev, CPrev, BPrev, hdepPrev, hwirePrev, hcardPrev, hevalPrev⟩ :=
        ih (fun r => ns r.castSucc) (fun r => Cs r.castSucc) (fun r => hdepth r.castSucc)
      let Clast := (Cs (Fin.last t)).circ
      let Ccomb := CPrev.par Clast
      let Bcomb (r : Fin (t + 1)) : Finset (Fin (nPrev + ns (Fin.last t))) :=
        Fin.lastCases
          ((Finset.univ : Finset (Fin (ns (Fin.last t)))).map (Fin.natAddEmb nPrev))
          (fun r' => (BPrev r').map (Fin.castAddEmb (ns (Fin.last t)))) r
      refine ⟨nPrev + ns (Fin.last t), NPrev + (Cs (Fin.last t)).verts, Ccomb, Bcomb, ?_, ?_, ?_, ?_⟩
      · have hm := XORCircuit.par_hasDepth CPrev Clast hdepPrev (hdepth (Fin.last t))
        simpa [max_self] using hm
      · rw [XORCircuit.par_wireCount, hwirePrev, Fin.sum_univ_castSucc]
      · intro r
        refine Fin.lastCases ?_ (fun r' => ?_) r
        · simp [Bcomb]
        · simp [Bcomb, hcardPrev r']
      · intro x r
        have hev := XORCircuit.par_eval CPrev Clast x
        refine Fin.lastCases ?_ (fun r' => ?_) r
        · simp only [Bcomb, Fin.lastCases_last, hammingWeight]
          refine Finset.card_bij (fun j hj => ⟨j.val - nPrev, by
              rcases Finset.mem_map.mp (Finset.mem_filter.mp hj).1 with ⟨k, _, rfl⟩
              simp⟩) ?_ ?_ ?_
          · intro j hj
            rcases Finset.mem_map.mp (Finset.mem_filter.mp hj).1 with ⟨k, _, rfl⟩
            have htrue := (Finset.mem_filter.mp hj).2
            simp only [Fin.natAddEmb_apply] at htrue
            rw [hev.2 k] at htrue
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert htrue using 2; ext; simp
          · intro j₁ hj₁ j₂ hj₂ heq
            rcases Finset.mem_map.mp (Finset.mem_filter.mp hj₁).1 with ⟨k₁, _, rfl⟩
            rcases Finset.mem_map.mp (Finset.mem_filter.mp hj₂).1 with ⟨k₂, _, rfl⟩
            have hv := congrArg Fin.val heq; simp at hv; exact Fin.ext (by simp [hv])
          · intro k hk
            refine ⟨Fin.natAdd nPrev k, ?_, by ext; simp⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩, ?_⟩
            rw [hev.2 k]; exact (Finset.mem_filter.mp hk).2
        · simp only [Bcomb, Fin.lastCases_castSucc, ← hevalPrev x r']
          refine Finset.card_bij (fun j hj => ⟨j.val, by
              rcases Finset.mem_map.mp (Finset.mem_filter.mp hj).1 with ⟨k, _, hk⟩
              have := congrArg Fin.val hk; simp at this; omega⟩) ?_ ?_ ?_
          · intro j hj
            rcases Finset.mem_map.mp (Finset.mem_filter.mp hj).1 with ⟨k, hkB, rfl⟩
            have htrue := (Finset.mem_filter.mp hj).2
            simp only [Fin.castAddEmb_apply] at htrue
            rw [hev.1 k] at htrue
            refine Finset.mem_filter.mpr
              ⟨by convert hkB using 1; ext; simp, by convert htrue using 2; ext; simp⟩
          · intro j₁ hj₁ j₂ hj₂ heq
            exact Fin.ext (show j₁.val = j₂.val from congrArg (Fin.val : Fin nPrev → Nat) heq)
          · intro k hk
            refine ⟨Fin.castAdd (ns (Fin.last t)) k, ?_, by ext; simp⟩
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_map.mpr ⟨k, (Finset.mem_filter.mp hk).1, rfl⟩, ?_⟩
            rw [hev.1 k]; exact (Finset.mem_filter.mp hk).2

/-- Bipartite adjacency matrix generated from a left-side neighbor list `adj : Fin m → Fin d → Fin n`:
`(j, i)` is connected iff `j` appears among `adj i 0, ..., adj i (d - 1)`. -/
def bipartiteFromAdj {m n d : Nat} (adj : Fin m → Fin d → Fin n) : Fin n → Fin m → Bool :=
  fun j i => decide (∃ s : Fin d, adj i s = j)

/-- Wire count of `ofBipartite (bipartiteFromAdj adj)` is at most `m * d`. -/
theorem bipartiteFromAdj_wireCount_le {m n d : Nat} (adj : Fin m → Fin d → Fin n) :
    (XORCircuit.ofBipartite (bipartiteFromAdj adj)).wireCount ≤ m * d := by
  rw [XORCircuit.ofBipartite_wireCount, Finset.sum_comm]
  calc ∑ i : Fin m, ∑ j : Fin n, (if bipartiteFromAdj adj j i = true then 1 else 0)
      = ∑ i : Fin m, (Finset.univ.filter (fun j : Fin n => ∃ s : Fin d, adj i s = j)).card := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl; intro j _; simp [bipartiteFromAdj]
    _ ≤ ∑ _i : Fin m, d := by
        apply Finset.sum_le_sum; intro i _
        have hsub : Finset.univ.filter (fun j : Fin n => ∃ s : Fin d, adj i s = j) ⊆
            Finset.univ.image (adj i) := by
          intro j hj; rcases (Finset.mem_filter.mp hj).2 with ⟨s, hs⟩
          exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    _ = m * d := by simp [Finset.sum_const, smul_eq_mul]

/-- Output neighborhood size upper bound: on input `x` of weight `w`, `ofBipartite (bipartiteFromAdj adj)`
outputs Hamming weight at most `w * d`. -/
theorem bipartiteFromAdj_eval_weight_le {m n d : Nat} (adj : Fin m → Fin d → Fin n)
    (x : Fin m → Bool) :
    hammingWeight ((XORCircuit.ofBipartite (bipartiteFromAdj adj)).eval x) ≤
      hammingWeight x * d := by
  let S := Finset.univ.filter (fun i : Fin m => x i = true)
  let N_S := S.biUnion (fun i => Finset.univ.image (adj i))
  have hsub : Finset.univ.filter (fun j : Fin n =>
      (XORCircuit.ofBipartite (bipartiteFromAdj adj)).eval x j = true) ⊆ N_S := by
    intro j hj
    have hodd := (Finset.mem_filter.mp hj).2
    rw [XORCircuit.ofBipartite_eval, decide_eq_true_eq] at hodd
    have hpos : 0 < (Finset.univ.filter (fun i : Fin m =>
        bipartiteFromAdj adj j i = true ∧ x i = true)).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hi' := Finset.mem_filter.mp hi
    rcases decide_eq_true_eq.mp hi'.2.1 with ⟨s, hs⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2.2⟩,
      Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩⟩
  calc hammingWeight ((XORCircuit.ofBipartite (bipartiteFromAdj adj)).eval x)
      ≤ N_S.card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ S, (Finset.univ.image (adj i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, d := Finset.sum_le_sum (fun i _ => Finset.card_image_le.trans (by simp))
    _ = hammingWeight x * d := by simp [Finset.sum_const, smul_eq_mul, S, hammingWeight]

/-- For a left subset `S` of size `ℓ` enumerated via `enum : Fin ℓ ↪ Fin m`, let
`flat (p : Fin (ℓ * d)) := adj (enum (p / d)) (p % d)`. Then:
1. `|Γ(S)| = ℓ * d - collisionCount flat`, and
2. On the indicator vector `x_S`, `hammingWeight (eval x_S) ≥ ℓ * d - 2 * collisionCount flat`. -/
theorem bipartiteFromAdj_collision_bounds {m n d ℓ : Nat} (hd : 0 < d)
    (adj : Fin m → Fin d → Fin n) (S : Finset (Fin m)) (e : Fin ℓ ≃ S) :
    let flat : Fin (ℓ * d) → Fin n := fun p =>
      adj (e ⟨p.val / d, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩).val
        ⟨p.val % d, Nat.mod_lt p.val hd⟩
    (Finset.univ.filter (fun j : Fin n => ∃ i ∈ S, bipartiteFromAdj adj j i = true)).card +
        collisionCount flat = ℓ * d ∧
    ℓ * d ≤ hammingWeight ((XORCircuit.ofBipartite (bipartiteFromAdj adj)).eval (fun i => decide (i ∈ S))) +
        2 * collisionCount flat := by
  intro flat
  -- First, `Γ(S) = Finset.univ.image flat`.
  have himg_eq : Finset.univ.filter (fun j : Fin n => ∃ i ∈ S, bipartiteFromAdj adj j i = true) =
      Finset.univ.image flat := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, bipartiteFromAdj,
      decide_eq_true_eq]
    constructor
    · rintro ⟨i, hiS, s, hs⟩
      let idx := e.symm ⟨i, hiS⟩
      have hlt : idx.val * d + s.val < ℓ * d := by
        have h1 : (idx.val + 1) * d ≤ ℓ * d := Nat.mul_le_mul_right d idx.isLt
        have h2 := s.isLt
        nlinarith
      refine ⟨⟨idx.val * d + s.val, hlt⟩, ?_⟩
      simp only [flat]
      have hdiv : (idx.val * d + s.val) / d = idx.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt s.isLt, add_zero]
      have hmod : (idx.val * d + s.val) % d = s.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
      have he_eq : (e ⟨(idx.val * d + s.val) / d,
          Nat.div_lt_of_lt_mul (by linarith [hlt])⟩).val = i := by
        have : (⟨(idx.val * d + s.val) / d, Nat.div_lt_of_lt_mul (by linarith [hlt])⟩ : Fin ℓ) = idx :=
          Fin.ext hdiv
        rw [this]; exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hiS⟩)
      have hs_eq : (⟨(idx.val * d + s.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = s := Fin.ext hmod
      rw [he_eq, hs_eq, hs]
    · rintro ⟨p, rfl⟩
      exact ⟨(e ⟨p.val / d, _⟩).val, (e ⟨p.val / d, _⟩).property,
        ⟨p.val % d, Nat.mod_lt p.val hd⟩, rfl⟩
  refine ⟨by rw [himg_eq]; exact card_image_add_collisionCount flat, ?_⟩
  -- Every `j` occurring uniquely in `flat` has a UNIQUE neighbor in `S` (hence odd parity = 1!).
  have huniq_sub : Finset.univ.filter (fun j : Fin n =>
      (Finset.univ.filter (fun p : Fin (ℓ * d) => flat p = j)).card = 1) ⊆
      Finset.univ.filter (fun j : Fin n =>
        (XORCircuit.ofBipartite (bipartiteFromAdj adj)).eval (fun i => decide (i ∈ S)) j = true) := by
    intro j hj
    have hcard1 := (Finset.mem_filter.mp hj).2
    obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hcard1
    have hp₀_eq : flat p₀ = j := by
      have : p₀ ∈ Finset.univ.filter (fun p : Fin (ℓ * d) => flat p = j) := by rw [hp₀]; simp
      exact (Finset.mem_filter.mp this).2
    let i₀ : Fin m := (e ⟨p₀.val / d, Nat.div_lt_of_lt_mul (by linarith [p₀.isLt])⟩).val
    have hi₀S : i₀ ∈ S := (e ⟨p₀.val / d, _⟩).property
    have hnbrs_eq : Finset.univ.filter (fun i : Fin m =>
        bipartiteFromAdj adj j i = true ∧ decide (i ∈ S) = true) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        bipartiteFromAdj, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨s, hs⟩, hiS⟩
        let idx := e.symm ⟨i, hiS⟩
        have hlt : idx.val * d + s.val < ℓ * d := by
          have h1 : (idx.val + 1) * d ≤ ℓ * d := Nat.mul_le_mul_right d idx.isLt
          have h2 := s.isLt; nlinarith
        let p : Fin (ℓ * d) := ⟨idx.val * d + s.val, hlt⟩
        have hp_eq : flat p = j := by
          simp only [flat, p]
          have hdiv : (idx.val * d + s.val) / d = idx.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt s.isLt, add_zero]
          have hmod : (idx.val * d + s.val) % d = s.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
          have he_eq : (e ⟨(idx.val * d + s.val) / d,
              Nat.div_lt_of_lt_mul (by linarith [hlt])⟩).val = i := by
            have : (⟨(idx.val * d + s.val) / d,
                Nat.div_lt_of_lt_mul (by linarith [hlt])⟩ : Fin ℓ) = idx := Fin.ext hdiv
            rw [this]; exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hiS⟩)
          have hs_eq : (⟨(idx.val * d + s.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = s := Fin.ext hmod
          rw [he_eq, hs_eq, hs]
        have hp_mem : p ∈ Finset.univ.filter (fun q : Fin (ℓ * d) => flat q = j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_eq⟩
        rw [hp₀, Finset.mem_singleton] at hp_mem
        have hval : p.val / d = p₀.val / d := congrArg (fun q : Fin (ℓ * d) => q.val / d) hp_mem
        have hdiv : p.val / d = idx.val := by
          simp only [p]; rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt s.isLt, add_zero]
        have hidx_eq : idx = ⟨p₀.val / d, Nat.div_lt_of_lt_mul (by linarith [p₀.isLt])⟩ :=
          Fin.ext (hdiv.symm.trans hval)
        calc i = (e idx).val := (congrArg Subtype.val (e.apply_symm_apply ⟨i, hiS⟩)).symm
          _ = i₀ := by simp only [i₀, hidx_eq]
      · rintro rfl
        exact ⟨⟨⟨p₀.val % d, Nat.mod_lt p₀.val hd⟩, hp₀_eq⟩, hi₀S⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [XORCircuit.ofBipartite_eval, hnbrs_eq, Finset.card_singleton]; decide
  have hle := Finset.card_le_card huniq_sub
  have huniq := card_unique_occurrences_ge flat
  unfold hammingWeight at *
  omega

/-- Uniform random left-regular adjacency distribution `adj : Fin m → Fin d → Fin n` (`0 < n`),
together with exact marginalization onto any `ℓ`-subset `S ⊆ Fin m` as `uniformTupleDist (ℓ * d) n`. -/
theorem exists_adj_avoiding_collisions {m n d k : Nat} (hn : 0 < n) (hd : 0 < d) (_hkm : k ≤ m)
    (thr : Nat → ℝ)
    (hsum_lt : ∑ ℓ ∈ Finset.Icc 1 k, (Nat.choose m ℓ : ℝ) *
      (uniformTupleDist (ℓ * d) n hn).prob (fun y => thr ℓ ≤ (collisionCount y : ℝ)) < 1) :
    ∃ adj : Fin m → Fin d → Fin n,
      ∀ (ℓ : Nat), 1 ≤ ℓ → ℓ ≤ k → ∀ (S : Finset (Fin m)) (e : Fin ℓ ≃ S),
        let flat : Fin (ℓ * d) → Fin n := fun p =>
          adj (e ⟨p.val / d, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩).val ⟨p.val % d, Nat.mod_lt p.val hd⟩
        (collisionCount flat : ℝ) < thr ℓ := by
  classical
  let Ω := Fin m → Fin d → Fin n
  let dist : FinDist Ω :=
    { wt := fun _ => 1 / (n : ℝ) ^ (m * d)
      nonneg := fun _ => by positivity
      sum_one := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm d m,
          nsmul_eq_mul, Nat.cast_pow]
        field_simp }
  -- For any fixed subset `S : Finset (Fin m)` of size `ℓ` and enumeration `e : Fin ℓ ≃ S`,
  -- the pushforward of `dist` under `adj ↦ flat adj` equals `uniformTupleDist (ℓ * d) n hn`.
  have hmarg : ∀ (ℓ : Nat) (S : Finset (Fin m)) (e : Fin ℓ ≃ S),
      dist.prob (fun adj => thr ℓ ≤ (collisionCount (fun p : Fin (ℓ * d) =>
        adj (e ⟨p.val / d, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩).val
          ⟨p.val % d, Nat.mod_lt p.val hd⟩) : ℝ)) =
      (uniformTupleDist (ℓ * d) n hn).prob (fun y => thr ℓ ≤ (collisionCount y : ℝ)) := by
    intro ℓ S e
    have hS_card : S.card = ℓ := by
      have := Fintype.card_congr e; simpa using this.symm
    let Rest := {i : Fin m // i ∉ S} → Fin d → Fin n
    let idxPair : Fin (ℓ * d) ≃ S × Fin d :=
      { toFun := fun p => (e ⟨p.val / d, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩,
          ⟨p.val % d, Nat.mod_lt p.val hd⟩)
        invFun := fun q => ⟨(e.symm q.1).val * d + q.2.val, by
          have h1 : ((e.symm q.1).val + 1) * d ≤ ℓ * d := Nat.mul_le_mul_right d (e.symm q.1).isLt
          have h2 := q.2.isLt; nlinarith⟩
        left_inv := fun p => by
          ext; dsimp
          have h1 : (e.symm (e ⟨p.val / d,
              Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩)).val = p.val / d := by
            rw [e.symm_apply_apply]
          rw [h1, mul_comm, Nat.div_add_mod]
        right_inv := fun ⟨u, s⟩ => by
          ext
          · dsimp
            have hlt_us : (e.symm u).val * d + s.val < ℓ * d := by
              have h1 : ((e.symm u).val + 1) * d ≤ ℓ * d :=
                Nat.mul_le_mul_right d (e.symm u).isLt
              have h2 := s.isLt; nlinarith
            have hdiv : ((e.symm u).val * d + s.val) / d = (e.symm u).val := by
              rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt s.isLt, add_zero]
            have : (⟨((e.symm u).val * d + s.val) / d,
                Nat.div_lt_of_lt_mul (by linarith [hlt_us])⟩ : Fin ℓ) = e.symm u := Fin.ext hdiv
            rw [this, e.apply_symm_apply]
          · dsimp
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt] }
    let eqv : Ω ≃ (Fin (ℓ * d) → Fin n) × Rest :=
      { toFun := fun adj => (fun p => adj (idxPair p).1.val (idxPair p).2,
          fun i s => adj i.val s)
        invFun := fun ⟨y, R⟩ i s =>
          if hi : i ∈ S then y (idxPair.symm (⟨i, hi⟩, s)) else R ⟨i, hi⟩ s
        left_inv := fun adj => by
          funext i s; by_cases hi : i ∈ S
          · simp only [hi, ↓reduceDIte]
            have h := idxPair.apply_symm_apply (⟨i, hi⟩, s)
            have h1 : (idxPair (idxPair.symm (⟨i, hi⟩, s))).1.val = i := congrArg (fun q => q.1.val) h
            have h2 : (idxPair (idxPair.symm (⟨i, hi⟩, s))).2 = s := congrArg Prod.snd h
            rw [h1, h2]
          · simp [hi]
        right_inv := fun ⟨y, R⟩ => by
          ext p
          · simp only [(idxPair p).1.property, ↓reduceDIte]
            have : (⟨(idxPair p).1.val, (idxPair p).1.property⟩, (idxPair p).2) = idxPair p := rfl
            rw [this, idxPair.symm_apply_apply]
          · simp [p.property] }
    rw [FinDist.prob_eq_expect_ite, FinDist.prob_eq_expect_ite]
    unfold FinDist.expect dist uniformTupleDist
    simp only
    have hstep := Fintype.sum_equiv eqv
      (fun adj => (1 / (n : ℝ) ^ (m * d)) *
        if thr ℓ ≤ (collisionCount (fun p : Fin (ℓ * d) => adj (idxPair p).1.val (idxPair p).2) : ℝ)
        then (1 : ℝ) else 0)
      (fun qr => (1 / (n : ℝ) ^ (m * d)) *
        if thr ℓ ≤ (collisionCount qr.1 : ℝ) then (1 : ℝ) else 0)
      (fun adj => by simp [eqv])
    have hflat_eq : (fun adj : Ω => (1 / (n : ℝ) ^ (m * d)) *
        if thr ℓ ≤ (collisionCount (fun p : Fin (ℓ * d) =>
          adj (e ⟨p.val / d, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩).val
            ⟨p.val % d, Nat.mod_lt p.val hd⟩) : ℝ)
        then (1 : ℝ) else 0) =
      (fun adj : Ω => (1 / (n : ℝ) ^ (m * d)) *
        if thr ℓ ≤ (collisionCount (fun p : Fin (ℓ * d) => adj (idxPair p).1.val (idxPair p).2) : ℝ)
        then (1 : ℝ) else 0) := rfl
    rw [hflat_eq, hstep, Fintype.sum_prod_type]
    have hcardR : Fintype.card Rest = n ^ ((m - ℓ) * d) := by
      have hsub_card : Fintype.card {i : Fin m // i ∉ S} = m - ℓ := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS_card]
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hsub_card,
        ← pow_mul, mul_comm d]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hℓm : ℓ ≤ m := by rw [← hS_card]; exact (Finset.card_le_univ S).trans (by simp)
    have hexp : m * d = ℓ * d + (m - ℓ) * d := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hℓm]
    apply Finset.sum_congr rfl; intro y _
    dsimp only
    calc (∑ _R : Rest, (1 / (n : ℝ) ^ (m * d)) *
            if thr ℓ ≤ (collisionCount y : ℝ) then (1 : ℝ) else 0)
        = (Fintype.card Rest : ℝ) * ((1 / (n : ℝ) ^ (m * d)) *
            if thr ℓ ≤ (collisionCount y : ℝ) then (1 : ℝ) else 0) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (1 / (n : ℝ) ^ (ℓ * d)) *
            if thr ℓ ≤ (collisionCount y : ℝ) then (1 : ℝ) else 0 := by
          rw [hcardR, Nat.cast_pow, hexp, pow_add]; field_simp
  -- Pick canonical enumeration `canonE S : Fin S.card ≃ S` for every `S`.
  have hcanon : ∀ (ℓ : Nat) (S : Finset (Fin m)), S.card = ℓ → Nonempty (Fin ℓ ≃ S) := by
    intro ℓ S hS
    exact ⟨(Fintype.equivFinOfCardEq (by simp [hS])).symm⟩
  -- Collision count depends only on the multiset of pairs `(i ∈ S, s : Fin d)`, WAIT:
  -- Actually `collisionCount` equals `ℓ * d - |Γ(S)|` (`bipartiteFromAdj_collision_bounds`)!
  -- So `collisionCount flat` is INDEPENDENT of the choice of enumeration `e : Fin ℓ ≃ S`!
  have hcoll_indep : ∀ (adj : Ω) (ℓ : Nat) (S : Finset (Fin m)) (e₁ e₂ : Fin ℓ ≃ S),
      collisionCount (fun p : Fin (ℓ * d) =>
        adj (e₁ ⟨p.val / d, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩).val
          ⟨p.val % d, Nat.mod_lt p.val hd⟩) =
      collisionCount (fun p : Fin (ℓ * d) =>
        adj (e₂ ⟨p.val / d, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩).val
          ⟨p.val % d, Nat.mod_lt p.val hd⟩) := by
    intro adj ℓ S e₁ e₂
    have h1 := (bipartiteFromAdj_collision_bounds hd adj S e₁).1
    have h2 := (bipartiteFromAdj_collision_bounds hd adj S e₂).1
    omega
  -- Union bound over `ℓ ∈ [1, k]` and `S ∈ powersetCard ℓ univ`!
  let BadS (ℓ : Nat) (S : Finset (Fin m)) (adj : Ω) : Prop :=
    ∃ e : Fin ℓ ≃ S, thr ℓ ≤ (collisionCount (fun p : Fin (ℓ * d) =>
      adj (e ⟨p.val / d, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩).val ⟨p.val % d, Nat.mod_lt p.val hd⟩) : ℝ)
  have hbad_prob_S : ∀ ℓ ∈ Finset.Icc 1 k, ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
      dist.prob (BadS ℓ S) =
        (uniformTupleDist (ℓ * d) n hn).prob (fun y => thr ℓ ≤ (collisionCount y : ℝ)) := by
    intro ℓ _ S hS
    obtain ⟨e₀⟩ := hcanon ℓ S (Finset.mem_powersetCard.mp hS).2
    rw [← hmarg ℓ S e₀]
    unfold FinDist.prob
    congr 1; ext adj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BadS]
    constructor
    · rintro ⟨e, he⟩; rwa [hcoll_indep adj ℓ S e e₀] at he
    · intro h0; exact ⟨e₀, h0⟩
  have hbad_tot : dist.prob (fun adj => ∃ ℓ ∈ Finset.Icc 1 k,
      ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ, BadS ℓ S adj) < 1 := by
    have hunion : dist.prob (fun adj => ∃ ℓ ∈ Finset.Icc 1 k,
        ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ, BadS ℓ S adj) ≤
        ∑ ℓ ∈ Finset.Icc 1 k, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ, dist.prob (BadS ℓ S) := by
      rw [FinDist.prob_eq_expect_ite]
      simp_rw [FinDist.prob_eq_expect_ite]
      have hsum_exp : (∑ ℓ ∈ Finset.Icc 1 k, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
          dist.expect (fun adj => if BadS ℓ S adj then (1 : ℝ) else 0)) =
          dist.expect (fun adj => ∑ ℓ ∈ Finset.Icc 1 k,
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ, if BadS ℓ S adj then (1 : ℝ) else 0) := by
        rw [FinDist.expect_sum]
        apply Finset.sum_congr rfl; intro ℓ _; rw [FinDist.expect_sum]
      rw [hsum_exp]
      apply FinDist.expect_mono; intro adj
      have hite_nn : ∀ (ℓ : Nat) (S : Finset (Fin m)),
          (0 : ℝ) ≤ if BadS ℓ S adj then (1 : ℝ) else 0 := fun _ _ => by split_ifs <;> norm_num
      by_cases hex : ∃ ℓ ∈ Finset.Icc 1 k, ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ, BadS ℓ S adj
      · simp only [hex, ↓reduceIte]
        rcases hex with ⟨ℓ₀, hℓ₀, S₀, hS₀, hbad₀⟩
        calc (1 : ℝ) = (if BadS ℓ₀ S₀ adj then (1 : ℝ) else 0) := by simp [hbad₀]
          _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ₀,
                if BadS ℓ₀ S adj then (1 : ℝ) else 0 :=
              Finset.single_le_sum (f := fun S => if BadS ℓ₀ S adj then (1 : ℝ) else 0)
                (fun S _ => hite_nn ℓ₀ S) hS₀
          _ ≤ ∑ ℓ ∈ Finset.Icc 1 k, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
                if BadS ℓ S adj then (1 : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun ℓ => ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
                  if BadS ℓ S adj then (1 : ℝ) else 0)
                (fun ℓ _ => Finset.sum_nonneg (fun S _ => hite_nn ℓ S)) hℓ₀
      · simp only [hex, ↓reduceIte]
        exact Finset.sum_nonneg (fun ℓ _ => Finset.sum_nonneg (fun S _ => hite_nn ℓ S))
    have hsum_eq : (∑ ℓ ∈ Finset.Icc 1 k, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
        dist.prob (BadS ℓ S)) =
        ∑ ℓ ∈ Finset.Icc 1 k, (Nat.choose m ℓ : ℝ) *
          (uniformTupleDist (ℓ * d) n hn).prob (fun y => thr ℓ ≤ (collisionCount y : ℝ)) := by
      apply Finset.sum_congr rfl; intro ℓ hℓ
      calc _ = ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
              (uniformTupleDist (ℓ * d) n hn).prob (fun y => thr ℓ ≤ (collisionCount y : ℝ)) :=
            Finset.sum_congr rfl (fun S hS => hbad_prob_S ℓ hℓ S hS)
        _ = (Nat.choose m ℓ : ℝ) * _ := by
            simp [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    linarith
  have hex_good : ∃ adj₀ : Ω, ¬ ∃ ℓ ∈ Finset.Icc 1 k,
      ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ, BadS ℓ S adj₀ := by
    by_contra hno; push Not at hno
    have hprob1 : dist.prob (fun adj => ∃ ℓ ∈ Finset.Icc 1 k,
        ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ, BadS ℓ S adj) = 1 := by
      unfold FinDist.prob
      have hfilt : Finset.univ.filter (fun adj : Ω => ∃ ℓ ∈ Finset.Icc 1 k,
          ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ, BadS ℓ S adj) = Finset.univ := by
        ext adj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hno adj
      rw [hfilt]; exact dist.sum_one
    linarith
  rcases hex_good with ⟨adj₀, hadj₀⟩
  refine ⟨adj₀, ?_⟩
  intro ℓ hℓ hℓk S e flat
  by_contra hge; push Not at hge
  have hScard : S.card = ℓ := by have := Fintype.card_congr e; simpa using this.symm
  exact hadj₀ ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ, hℓk⟩, S,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ⟨e, hge⟩⟩

/-- **Lemma 18 (Lossless Expander with `O(lg m / lg lg m)` Left Degree, GKPV 2012/2013):**
For any `0 < ε < 1/2`, `γ > 0`, `m ≥ 16`, and `1 ≤ k ≤ m`, setting
`d = ⌈(2 / (ε * γ)) * (lg m / lg lg m)⌉` and `n = ⌈(e / ε) * k * d * (lg m)^γ⌉`, there exists
a left-degree-`≤ d` bipartite graph `adj : Fin m → Fin d → Fin n` such that for every subset
`S ⊆ Fin m` of size `1 ≤ |S| ≤ k`:
1. `|Γ(S)| > (1 - ε) * d * |S|` (lossless `(k, (1 - ε) d)` vertex expansion), and
2. `hammingWeight (eval x_S) > (1 - 2 ε) * d * |S|` (unique-neighbor odd-parity guarantee). -/
theorem lemma18_lossless_expander {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγ0 : 0 < γ)
    {m k : Nat} (hm : 16 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    let L : ℝ := Real.logb 2 (m : ℝ)
    let LL : ℝ := Real.logb 2 L
    let d : Nat := Nat.ceil ((2 / (ε * γ)) * (L / LL))
    let n : Nat := Nat.ceil ((Real.exp 1 / ε) * (k : ℝ) * (d : ℝ) * L ^ γ)
    ∃ adj : Fin m → Fin d → Fin n,
      0 < d ∧ 0 < n ∧
      (XORCircuit.ofBipartite (bipartiteFromAdj adj)).wireCount ≤ m * d ∧
      (∀ S : Finset (Fin m), 1 ≤ S.card → S.card ≤ k →
        (1 - ε) * (d : ℝ) * (S.card : ℝ) <
          ((Finset.univ.filter (fun j : Fin n => ∃ i ∈ S, bipartiteFromAdj adj j i = true)).card : ℝ) ∧
        (1 - 2 * ε) * (d : ℝ) * (S.card : ℝ) <
          (hammingWeight ((XORCircuit.ofBipartite (bipartiteFromAdj adj)).eval
            (fun i => decide (i ∈ S))) : ℝ)) := by
  intro L LL d n
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hL_ge4 : (4 : ℝ) ≤ L := by
    have h16 : (2 : ℝ) ^ (4 : Nat) ≤ (m : ℝ) := by norm_num; exact_mod_cast hm
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h16
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hLL_ge2 : (2 : ℝ) ≤ LL := by
    have h4 : (2 : ℝ) ^ (2 : Nat) ≤ L := by norm_num; exact hL_ge4
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h4
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hd_pos_r : (0 : ℝ) < (2 / (ε * γ)) * (L / LL) := by positivity
  have hd_ge : (2 / (ε * γ)) * (L / LL) ≤ (d : ℝ) := Nat.le_ceil _
  have hd_pos : 0 < d := by
    have : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hd_pos_r hd_ge
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hn_ge : (Real.exp 1 / ε) * (k : ℝ) * (d : ℝ) * L ^ γ ≤ (n : ℝ) := Nat.le_ceil _
  have hn_pos_r : (0 : ℝ) < (Real.exp 1 / ε) * (k : ℝ) * (d : ℝ) * L ^ γ := by positivity
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hn_pos_r hn_ge
    exact_mod_cast this
  -- Apply `exists_adj_avoiding_collisions` with `thr ℓ = ε * (ℓ * d)` and `collision_chernoff_tail`.
  have hsum_lt : ∑ ℓ ∈ Finset.Icc 1 k, (Nat.choose m ℓ : ℝ) *
      (uniformTupleDist (ℓ * d) n hn_pos).prob (fun y => ε * ((ℓ * d : Nat) : ℝ) ≤ (collisionCount y : ℝ)) < 1 := by
    have hterm : ∀ ℓ ∈ Finset.Icc 1 k,
        (Nat.choose m ℓ : ℝ) *
          (uniformTupleDist (ℓ * d) n hn_pos).prob (fun y => ε * ((ℓ * d : Nat) : ℝ) ≤ (collisionCount y : ℝ)) ≤
        (1 / (m : ℝ)) ^ ℓ := by
      intro ℓ hℓ
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      have hℓk : ℓ ≤ k := (Finset.mem_Icc.mp hℓ).2
      have hℓd_pos : 0 < ℓ * d := Nat.mul_pos hℓ1 hd_pos
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
      have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      -- Check `((ℓ * d)^2 / n) < ε * (ℓ * d)` because `e * ℓ * d / (ε * n) ≤ L^(-γ) < 1 < e`.
      have hfrac_le : Real.exp 1 * ((ℓ * d : Nat) : ℝ) ^ 2 / ((ε * ((ℓ * d : Nat) : ℝ)) * (n : ℝ)) ≤
          L ^ (-γ) := by
        have hℓk_r : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hℓk
        have h1 : (Real.exp 1 / ε) * (ℓ : ℝ) * (d : ℝ) * L ^ γ ≤ (n : ℝ) := by
          calc (Real.exp 1 / ε) * (ℓ : ℝ) * (d : ℝ) * L ^ γ
              ≤ (Real.exp 1 / ε) * (k : ℝ) * (d : ℝ) * L ^ γ := by
                have hnn : 0 ≤ (Real.exp 1 / ε) * (d : ℝ) * L ^ γ := by positivity
                nlinarith
            _ ≤ (n : ℝ) := hn_ge
        have hLγ_pos : 0 < L ^ γ := Real.rpow_pos_of_pos hL_pos γ
        rw [Real.rpow_neg (le_of_lt hL_pos), div_le_iff₀ (by positivity)]
        have hsimp : Real.exp 1 * ((ℓ * d : Nat) : ℝ) ^ 2 =
            ((Real.exp 1 / ε) * (ℓ : ℝ) * (d : ℝ) * L ^ γ) * ((ε * ((ℓ * d : Nat) : ℝ)) * (L ^ γ)⁻¹) := by
          push_cast; field_simp
        rw [hsimp]
        have hmul := mul_le_mul_of_nonneg_right h1
          (by positivity : 0 ≤ (ε * ((ℓ * d : Nat) : ℝ)) * (L ^ γ)⁻¹)
        linarith
      have hLγ_lt1 : L ^ (-γ) < 1 := by
        rw [Real.rpow_neg (le_of_lt hL_pos), inv_lt_one_iff₀]
        right
        calc (1 : ℝ) = (1 : ℝ) ^ γ := (Real.one_rpow γ).symm
          _ < L ^ γ := Real.rpow_lt_rpow (by norm_num) (by linarith) hγ0
      have hC_gt : ((ℓ * d : Nat) : ℝ) ^ 2 / (n : ℝ) < ε * ((ℓ * d : Nat) : ℝ) := by
        have h1 : Real.exp 1 * ((ℓ * d : Nat) : ℝ) ^ 2 / ((ε * ((ℓ * d : Nat) : ℝ)) * (n : ℝ)) < 1 :=
          lt_of_le_of_lt hfrac_le hLγ_lt1
        have h2 : ((ℓ * d : Nat) : ℝ) ^ 2 / (n : ℝ) <
            Real.exp 1 * ((ℓ * d : Nat) : ℝ) ^ 2 / (n : ℝ) := by
          have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hpos : 0 < ((ℓ * d : Nat) : ℝ) ^ 2 / (n : ℝ) := by positivity
          rw [mul_div_assoc]; nlinarith
        have h3 : Real.exp 1 * ((ℓ * d : Nat) : ℝ) ^ 2 / (n : ℝ) < ε * ((ℓ * d : Nat) : ℝ) := by
          have := (div_lt_one (by positivity : 0 < (ε * ((ℓ * d : Nat) : ℝ)) * (n : ℝ))).mp h1
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
          linarith
        linarith
      have htail := collision_chernoff_tail hn_pos hℓd_pos hC_gt
      have htail_L : (Real.exp 1 * ((ℓ * d : Nat) : ℝ) ^ 2 / ((ε * ((ℓ * d : Nat) : ℝ)) * (n : ℝ))) ^
          (ε * ((ℓ * d : Nat) : ℝ)) ≤ (1 / (m : ℝ)) ^ (2 * ℓ) := by
        have h1 : _ ≤ (L ^ (-γ)) ^ (ε * ((ℓ * d : Nat) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hfrac_le (by positivity)
        have h2 : (L ^ (-γ)) ^ (ε * ((ℓ * d : Nat) : ℝ)) = (2 : ℝ) ^ (-(ε * γ * (ℓ : ℝ) * (d : ℝ) * LL)) := by
          rw [← Real.rpow_mul (le_of_lt hL_pos)]
          have hL2 : L = (2 : ℝ) ^ LL := (Real.rpow_logb (by norm_num) (by norm_num) hL_pos).symm
          conv_lhs => rw [hL2]
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; push_cast; ring
        have h3 : (1 / (m : ℝ)) ^ (2 * ℓ) = (2 : ℝ) ^ (-(2 * (ℓ : ℝ) * L)) := by
          have hm2 : (m : ℝ) = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hm_pos).symm
          rw [one_div_pow, ← Real.rpow_natCast, hm2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; push_cast; ring
        have hexp_le : 2 * (ℓ : ℝ) * L ≤ ε * γ * (ℓ : ℝ) * (d : ℝ) * LL := by
          have hmul := mul_le_mul_of_nonneg_left hd_ge (by positivity : 0 ≤ ε * γ * (ℓ : ℝ) * LL)
          have hsimp : ε * γ * (ℓ : ℝ) * LL * ((2 / (ε * γ)) * (L / LL)) = 2 * (ℓ : ℝ) * L := by
            have hεne : ε ≠ 0 := ne_of_gt hε0
            have hγne : γ ≠ 0 := ne_of_gt hγ0
            have hLLne : LL ≠ 0 := ne_of_gt hLL_pos
            field_simp
          nlinarith
        rw [h2] at h1
        rw [h3]
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      have hchoose_le : (Nat.choose m ℓ : ℝ) ≤ (m : ℝ) ^ ℓ :=
        (Nat.choose_le_pow_div ℓ m).trans
          (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos ℓ))
      calc (Nat.choose m ℓ : ℝ) * (uniformTupleDist (ℓ * d) n hn_pos).prob _
          ≤ (m : ℝ) ^ ℓ * (1 / (m : ℝ)) ^ (2 * ℓ) :=
            mul_le_mul hchoose_le (htail.trans htail_L) (FinDist.prob_nonneg _ _) (by positivity)
        _ = (1 / (m : ℝ)) ^ ℓ := by
            rw [two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_one_div_cancel (ne_of_gt hm_pos),
              one_pow, one_mul]
    calc ∑ ℓ ∈ Finset.Icc 1 k, (Nat.choose m ℓ : ℝ) * _
        ≤ ∑ ℓ ∈ Finset.Icc 1 k, (1 / (m : ℝ)) ^ ℓ := Finset.sum_le_sum hterm
      _ ≤ (1 / (m : ℝ)) / (1 - 1 / (m : ℝ)) := by
          have hm1 : 1 / (m : ℝ) < 1 := by
            rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m)
          exact sum_Icc_pow_le (by positivity) hm1 k
      _ < 1 := by
          have h1 : 0 < 1 - 1 / (m : ℝ) := by
            have : 1 / (m : ℝ) < 1 := by rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m)
            linarith
          rw [div_lt_one h1]
          have hm2 : (2 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 < m)
          have h2 : 1 / (m : ℝ) < 1 / 2 := by
            rw [div_lt_div_iff₀ hm_pos (by norm_num)]; linarith
          linarith
  -- Clean geometric sum bound directly (works even when `k = m`!).
  obtain ⟨adj, hadj⟩ := exists_adj_avoiding_collisions hn_pos hd_pos hkm
    (fun ℓ => ε * ((ℓ * d : Nat) : ℝ)) hsum_lt
  refine ⟨adj, hd_pos, hn_pos, bipartiteFromAdj_wireCount_le adj, ?_⟩
  intro S hS1 hSk
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  let flat : Fin (S.card * d) → Fin n := fun p =>
    adj (e ⟨p.val / d, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩).val
      ⟨p.val % d, Nat.mod_lt p.val hd_pos⟩
  have hlt : (collisionCount flat : ℝ) < ε * ((S.card * d : Nat) : ℝ) := hadj S.card hS1 hSk S e
  have hbounds := bipartiteFromAdj_collision_bounds hd_pos adj S e
  have h1r : ((Finset.univ.filter (fun j : Fin n => ∃ i ∈ S, bipartiteFromAdj adj j i = true)).card : ℝ) +
      (collisionCount flat : ℝ) = ((S.card * d : Nat) : ℝ) := by exact_mod_cast hbounds.1
  have h2r : ((S.card * d : Nat) : ℝ) ≤
      (hammingWeight ((XORCircuit.ofBipartite (bipartiteFromAdj adj)).eval (fun i => decide (i ∈ S))) : ℝ) +
      2 * (collisionCount flat : ℝ) := by exact_mod_cast hbounds.2
  push_cast at hlt h1r h2r
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Corollary 19 (Depth-1 Lossless Expander Range Detector, GKPV 2012/2013):**
Instantiating Lemma 18 with `ε = 1 / 4` yields for any `γ > 0`, `m ≥ 16`, and `1 ≤ ℓ ≤ k ≤ m` a
depth-`1` `(m, n, ℓ, k, ⌈d ℓ / 2⌉, d k)`-range detector with `wireCount ≤ m * d`, where
`d = ⌈(8 / γ) * (lg m / lg lg m)⌉`, `n = ⌈4 e k d (lg m)^γ⌉`, and output density at least
`(ℓ / (2 k)) * (1 / (8 e (lg m)^γ))`. -/
theorem corollary19_lossless_range_detector {γ : ℝ} (hγ0 : 0 < γ)
    {m ℓ k : Nat} (hm : 16 ≤ m) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkm : k ≤ m) :
    let L : ℝ := Real.logb 2 (m : ℝ)
    let LL : ℝ := Real.logb 2 L
    let d : Nat := Nat.ceil ((8 / γ) * (L / LL))
    let n : Nat := Nat.ceil (4 * Real.exp 1 * (k : ℝ) * (d : ℝ) * L ^ γ)
    ∃ C : XORCircuit m n (m + n),
      0 < d ∧ 0 < n ∧ C.HasDepth 1 ∧ C.wireCount ≤ m * d ∧
      (∀ x : Fin m → Bool, ℓ ≤ hammingWeight x → hammingWeight x ≤ k →
        ((d : ℝ) / 2) * (ℓ : ℝ) ≤ (hammingWeight (C.eval x) : ℝ) ∧
        (hammingWeight (C.eval x) : ℝ) ≤ (d : ℝ) * (k : ℝ) ∧
        ((ℓ : ℝ) / (2 * (k : ℝ))) * (1 / (8 * Real.exp 1 * L ^ γ)) ≤
          (hammingWeight (C.eval x) : ℝ) / (n : ℝ)) := by
  intro L LL d n
  have h14_0 : (0 : ℝ) < 1 / 4 := by norm_num
  have h14_1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hk1 : 1 ≤ k := le_trans hℓ1 hℓk
  have hd_eq : Nat.ceil ((2 / ((1 / 4 : ℝ) * γ)) * (L / LL)) = d := by
    change Nat.ceil ((2 / ((1 / 4 : ℝ) * γ)) * (L / LL)) = Nat.ceil ((8 / γ) * (L / LL))
    congr 1; ring
  have hn_eq : Nat.ceil ((Real.exp 1 / (1 / 4 : ℝ)) * (k : ℝ) *
      (Nat.ceil ((2 / ((1 / 4 : ℝ) * γ)) * (L / LL)) : ℝ) * L ^ γ) = n := by
    rw [hd_eq]
    change Nat.ceil ((Real.exp 1 / (1 / 4 : ℝ)) * (k : ℝ) * (d : ℝ) * L ^ γ) =
      Nat.ceil (4 * Real.exp 1 * (k : ℝ) * (d : ℝ) * L ^ γ)
    congr 1; ring
  have hlem := lemma18_lossless_expander h14_0 h14_1 hγ0 hm hk1 hkm
  dsimp only at hlem
  change ∃ adj : Fin m → Fin (Nat.ceil ((2 / ((1 / 4 : ℝ) * γ)) * (L / LL))) →
      Fin (Nat.ceil ((Real.exp 1 / (1 / 4 : ℝ)) * (k : ℝ) *
        (Nat.ceil ((2 / ((1 / 4 : ℝ) * γ)) * (L / LL)) : ℝ) * L ^ γ)), _ at hlem
  rw [hn_eq, hd_eq] at hlem
  rcases hlem with ⟨adj, hd_pos, hn_pos, hwire, hexp⟩
  let C := XORCircuit.ofBipartite (bipartiteFromAdj adj)
  refine ⟨C, hd_pos, hn_pos, XORCircuit.ofBipartite_hasDepth _, hwire, ?_⟩
  intro x hx_lo hx_hi
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => x i = true)
  have hScard : S.card = hammingWeight x := rfl
  have hx_eq : x = fun i => decide (i ∈ S) := by
    funext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; cases x i <;> decide
  have h1 := (hexp S (by omega) (by omega)).2
  rw [← hx_eq, hScard] at h1
  have hlo : ((d : ℝ) / 2) * (ℓ : ℝ) ≤ (hammingWeight (C.eval x) : ℝ) := by
    have hℓw : (ℓ : ℝ) ≤ (hammingWeight x : ℝ) := by exact_mod_cast hx_lo
    have hmul : ((d : ℝ) / 2) * (ℓ : ℝ) ≤ (1 - 2 * (1 / 4 : ℝ)) * (d : ℝ) * (hammingWeight x : ℝ) := by
      have : (1 - 2 * (1 / 4 : ℝ)) * (d : ℝ) = (d : ℝ) / 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hℓw (by positivity)
    linarith
  have hhi : (hammingWeight (C.eval x) : ℝ) ≤ (d : ℝ) * (k : ℝ) := by
    have hle := bipartiteFromAdj_eval_weight_le adj x
    have hle_r : (hammingWeight (C.eval x) : ℝ) ≤ (hammingWeight x : ℝ) * (d : ℝ) := by
      exact_mod_cast hle
    have hwk : (hammingWeight x : ℝ) ≤ (k : ℝ) := by exact_mod_cast hx_hi
    have hmul := mul_le_mul_of_nonneg_right hwk (Nat.cast_nonneg d)
    linarith
  have hdens : ((ℓ : ℝ) / (2 * (k : ℝ))) * (1 / (8 * Real.exp 1 * L ^ γ)) ≤
      (hammingWeight (C.eval x) : ℝ) / (n : ℝ) := by
    have hL_ge4 : (4 : ℝ) ≤ L := by
      have h16 : (2 : ℝ) ^ (4 : Nat) ≤ (m : ℝ) := by norm_num; exact_mod_cast hm
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h16
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    have hLγ1 : (1 : ℝ) ≤ L ^ γ := Real.one_le_rpow (by linarith) (le_of_lt hγ0)
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hkd1 : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by exact_mod_cast Nat.mul_pos hk1 hd_pos
    have hprod1 : (1 : ℝ) ≤ 4 * Real.exp 1 * (k : ℝ) * (d : ℝ) * L ^ γ := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) * L ^ γ := by
        calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
          _ ≤ ((k : ℝ) * (d : ℝ)) * L ^ γ := mul_le_mul hkd1 hLγ1 (by norm_num) (by positivity)
      have h2 : (1 : ℝ) ≤ 4 * Real.exp 1 := by linarith
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ (4 * Real.exp 1) * ((k : ℝ) * (d : ℝ) * L ^ γ) := mul_le_mul h2 h1 (by norm_num) (by positivity)
        _ = 4 * Real.exp 1 * (k : ℝ) * (d : ℝ) * L ^ γ := by ring
    have hn_ub : (n : ℝ) ≤ 8 * Real.exp 1 * (k : ℝ) * (d : ℝ) * L ^ γ := by
      have hlt : (n : ℝ) < 4 * Real.exp 1 * (k : ℝ) * (d : ℝ) * L ^ γ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hLγ_pos : 0 < L ^ γ := by linarith
    have h1 : ((d : ℝ) / 2) * (ℓ : ℝ) / (8 * Real.exp 1 * (k : ℝ) * (d : ℝ) * L ^ γ) =
        ((ℓ : ℝ) / (2 * (k : ℝ))) * (1 / (8 * Real.exp 1 * L ^ γ)) := by
      have hne_d : (d : ℝ) ≠ 0 := ne_of_gt hd_rpos
      have hne_k : (k : ℝ) ≠ 0 := ne_of_gt hk_rpos
      have hne_e : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      have hne_L : L ^ γ ≠ 0 := ne_of_gt hLγ_pos
      field_simp
    calc ((ℓ : ℝ) / (2 * (k : ℝ))) * (1 / (8 * Real.exp 1 * L ^ γ))
        = ((d : ℝ) / 2) * (ℓ : ℝ) / (8 * Real.exp 1 * (k : ℝ) * (d : ℝ) * L ^ γ) := h1.symm
      _ ≤ ((d : ℝ) / 2) * (ℓ : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hn_rpos hn_ub
      _ ≤ (hammingWeight (C.eval x) : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlo (le_of_lt hn_rpos)
  exact ⟨hlo, hhi, hdens⟩

/-- **Theorem 20 (Optimal Depth-2 XOR Code Construction with Small Top Fan-In, GKPV 2012/2013):**
For any `0 < κ < 1`, there exist constants `C_w, C_f > 0` and threshold `m₀` such that for every
`m ≥ m₀`, there exists a depth-`2` `XORCircuit` with `m` inputs and `32 * m` outputs computing a
`(1/32, 1/8)`-good linear code with:
1. `C.wireCount ≤ C_w * m * (lg m / lg lg m)^2` (matching Theorem 8 up to constant factors), and
2. `C.topFanIn ≤ C_f * (lg m)^(1 + κ)`. -/
theorem theorem20_depth2_xor_good_code {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ (C_w C_f : ℝ) (m₀ : Nat), 0 < C_w ∧ 0 < C_f ∧ ∀ m : Nat, m₀ ≤ m →
      ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
        C.HasDepth 2 ∧
        IsGoodCode C.toArbitraryGateCircuit.eval (1 / 32 : ℝ) (1 / 8 : ℝ) ∧
        (C.wireCount : ℝ) ≤ C_w * (m : ℝ) * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ^ 2 ∧
        (C.topFanIn : ℝ) ≤ C_f * (Real.logb 2 (m : ℝ)) ^ (1 + κ) := by
  let γ : ℝ := κ / 3
  let lam : ℝ := κ / 3
  have hγ0 : 0 < γ := by positivity
  have hlam0 : 0 < lam := by positivity
  have hδ_gap : 0 < 1 - (γ + lam) := by unfold γ lam; linarith
  have hκ_gap : 0 < κ - (γ + lam) := by unfold γ lam; linarith
  -- Threshold `m₀` ensuring `L ≥ 16`, `LL ≥ 4`, `L^lam ≥ 2`, `L^(γ+lam) * LL ≤ L`, and `LL ≤ L^(κ - (γ+lam))`!
  let L_thr1 : ℝ := (2 : ℝ) ^ (1 / lam)
  let L_thr2 : ℝ := (8 / (1 - (γ + lam))) ^ (2 / (1 - (γ + lam)))
  let L_thr : ℝ := max 16 (max L_thr1 L_thr2)
  let m₀ : Nat := max 16 (Nat.ceil ((2 : ℝ) ^ L_thr))
  let C_w : ℝ := (64 / (γ * lam)) + (32 * 512 * Real.exp 1 / lam)
  let C_f : ℝ := 512 * Real.exp 1 / lam
  refine ⟨C_w, C_f, m₀, by positivity, by positivity, ?_⟩
  intro m hm
  have hm16 : 16 ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_ge2 : (2 : ℝ) ^ L_thr ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hm))
  set L : ℝ := Real.logb 2 (m : ℝ)
  set LL : ℝ := Real.logb 2 L
  have hL_ge_thr : L_thr ≤ L := by
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) hm_ge2
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
  have hL_ge16 : (16 : ℝ) ≤ L := (le_max_left _ _).trans hL_ge_thr
  have hL_pos : 0 < L := by linarith
  have hLL_ge4 : (4 : ℝ) ≤ LL := by
    have h16 : (2 : ℝ) ^ (4 : Nat) ≤ L := by norm_num; exact hL_ge16
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h16
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hLL_pos : 0 < LL := by linarith
  have hLlam_ge2 : (2 : ℝ) ≤ L ^ lam := by
    have h1 : L_thr1 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge_thr
    have h2 : L_thr1 ^ lam ≤ L ^ lam := Real.rpow_le_rpow (by positivity) h1 (le_of_lt hlam0)
    have h3 : L_thr1 ^ lam = 2 := by
      unfold L_thr1; rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel (ne_of_gt hlam0),
        Real.rpow_one]
    linarith
  have hL_div_LL_ge1 : (1 : ℝ) ≤ L / LL := by
    rw [one_le_div hLL_pos]
    have h1 := logb2_le_two_mul_log (by linarith : (1 : ℝ) ≤ L)
    have h2 := real_log_le_rpow_div hL_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have h3 : L ^ (1 / 2 : ℝ) ≤ L / 4 := by
      have h4 : (4 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
        have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hL_ge16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hs : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
          have : (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      have hsplit : L = L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hL_pos (1 / 2 : ℝ)]
    linarith
  -- Bound `L^(γ + lam) * LL ≤ L`:
  have hLL_le_gap : L ^ (γ + lam) * LL ≤ L := by
    set η : ℝ := (1 - (γ + lam)) / 2
    have hη0 : 0 < η := by positivity
    have hLL_ub : LL ≤ (2 / η) * L ^ η := by
      have h1 := logb2_le_two_mul_log (by linarith : (1 : ℝ) ≤ L)
      have h2 := real_log_le_rpow_div hL_pos hη0
      have h3 : 2 * (L ^ η / η) = (2 / η) * L ^ η := by ring
      linarith
    have h2η_le : 2 / η ≤ L ^ η := by
      have hL2 : L_thr2 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge_thr
      have h1 : L_thr2 ^ η ≤ L ^ η := Real.rpow_le_rpow (by positivity) hL2 (le_of_lt hη0)
      have h2 : L_thr2 ^ η = 8 / (1 - (γ + lam)) := by
        unfold L_thr2 η
        rw [← Real.rpow_mul (by positivity)]
        have hc : (2 / (1 - (γ + lam))) * ((1 - (γ + lam)) / 2) = 1 := by
          have hne : 1 - (γ + lam) ≠ 0 := ne_of_gt hδ_gap; field_simp
        rw [hc, Real.rpow_one]
      have h3 : 2 / η = 4 / (1 - (γ + lam)) := by unfold η; field_simp; ring
      have h4 : 4 / (1 - (γ + lam)) ≤ 8 / (1 - (γ + lam)) :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hδ_gap)
      linarith
    have hLL_le_L2η : LL ≤ L ^ (1 - (γ + lam)) := by
      have h1 : L ^ η * L ^ η = L ^ (1 - (γ + lam)) := by
        rw [← Real.rpow_add hL_pos]; unfold η; congr 1; ring
      have h2 : (2 / η) * L ^ η ≤ L ^ η * L ^ η :=
        mul_le_mul_of_nonneg_right h2η_le (le_of_lt (Real.rpow_pos_of_pos hL_pos _))
      linarith
    calc L ^ (γ + lam) * LL ≤ L ^ (γ + lam) * L ^ (1 - (γ + lam)) :=
          mul_le_mul_of_nonneg_left hLL_le_L2η (le_of_lt (Real.rpow_pos_of_pos hL_pos _))
      _ = L ^ ((γ + lam) + (1 - (γ + lam))) := (Real.rpow_add hL_pos _ _).symm
      _ = L := by ring_nf; exact Real.rpow_one L
  -- Build `t = ⌈L / (lam * LL)⌉` parallel depth-1 range detectors `W_0, ..., W_{t-1}`.
  let t : Nat := Nat.ceil (L / (lam * LL))
  have ht_pos : 0 < t := by
    have : (0 : ℝ) < L / (lam * LL) := by positivity
    exact_mod_cast lt_of_lt_of_le this (Nat.le_ceil _)
  have ht_ub : (t : ℝ) ≤ (2 / lam) * (L / LL) := by
    have hlt : (t : ℝ) < L / (lam * LL) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ (1 / lam) * (L / LL) := by
      have hlam1 : lam ≤ 1 := by unfold lam; linarith
      have : (1 : ℝ) ≤ 1 / lam := (one_le_div hlam0).mpr hlam1
      nlinarith
    have h2 : L / (lam * LL) = (1 / lam) * (L / LL) := by ring
    have h3 : (2 / lam) * (L / LL) = 2 * ((1 / lam) * (L / LL)) := by ring
    linarith
  let loOf (i : Fin t) : Nat :=
    if Nat.floor (L ^ (lam * (i.val : ℝ))) ≤ m then max 1 (Nat.floor (L ^ (lam * (i.val : ℝ)))) else 1
  let hiOf (i : Fin t) : Nat :=
    if Nat.floor (L ^ (lam * (i.val : ℝ))) ≤ m then
      max (loOf i) (min m (Nat.ceil (L ^ (lam * ((i.val + 1 : Nat) : ℝ)))))
    else 1
  have hlo1 : ∀ i : Fin t, 1 ≤ loOf i := by intro i; unfold loOf; split_ifs <;> omega
  have hlohi : ∀ i : Fin t, loOf i ≤ hiOf i := by
    intro i; unfold hiOf; split_ifs with h
    · exact le_max_left _ _
    · simp [loOf, h]
  have hhim : ∀ i : Fin t, hiOf i ≤ m := by
    intro i; unfold hiOf; split_ifs with h
    · apply max_le
      · unfold loOf; simp only [h, ↓reduceIte]; exact max_le hm1 h
      · exact min_le_left _ _
    · exact hm1
  -- Instantiate Corollary 19 for each `i : Fin t`.
  let d : Nat := Nat.ceil ((8 / γ) * (L / LL))
  let nOf (i : Fin t) : Nat := Nat.ceil (4 * Real.exp 1 * (hiOf i : ℝ) * (d : ℝ) * L ^ γ)
  have hW_exists : ∀ i : Fin t, ∃ C : XORCircuit m (nOf i) (m + nOf i),
      0 < nOf i ∧ C.HasDepth 1 ∧ C.wireCount ≤ m * d ∧
      (∀ x : Fin m → Bool, loOf i ≤ hammingWeight x → hammingWeight x ≤ hiOf i →
        ((loOf i : ℝ) / (2 * (hiOf i : ℝ))) * (1 / (8 * Real.exp 1 * L ^ γ)) ≤
          (hammingWeight (C.eval x) : ℝ) / (nOf i : ℝ)) := by
    intro i
    obtain ⟨C, _, hn, hdep, hwire, hspec⟩ :=
      corollary19_lossless_range_detector hγ0 hm16 (hlo1 i) (hlohi i) (hhim i)
    exact ⟨C, hn, hdep, hwire, fun x h1 h2 => (hspec x h1 h2).2.2⟩
  let Ws (i : Fin t) : BundledXOR m (nOf i) := ⟨m + nOf i, (hW_exists i).choose⟩
  obtain ⟨nTot, NMid, CMid, B, hdepMid, hwireMid, hcardB, hevalB⟩ :=
    parFamily_exists (d := 1) le_rfl nOf Ws (fun i => (hW_exists i).choose_spec.2.1)
  -- Apply `xor_top_layer_combiner` on all nonzero inputs `NonZero` (`|NonZero| = 2^m - 1 < 2^m`).
  let NonZero : Finset (Fin m → Bool) := Finset.univ.filter (fun x => 1 ≤ hammingWeight x)
  have hNZ_lt : NonZero.card < 2 ^ m := by
    have h0 : (fun _ : Fin m => false) ∉ NonZero := by
      simp [NonZero, hammingWeight]
    have hsub : NonZero ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => h0 (h ▸ Finset.mem_univ _)⟩
    have hlt := Finset.card_lt_card hsub
    simpa [Fintype.card_fun] using hlt
  let Lsamp : Nat := Nat.ceil (128 * Real.exp 1 * L ^ (γ + lam))
  have hcover : ∀ x ∈ NonZero, ∃ i : Fin t,
      (2 : ℝ) ≤ (((B i).filter (fun j => CMid.eval x j = true)).card : ℝ) / ((B i).card : ℝ) *
        (Lsamp : ℝ) := by
    intro x hx
    have hw1 : 1 ≤ hammingWeight x := (Finset.mem_filter.mp hx).2
    have hwm : hammingWeight x ≤ m := hammingWeight_le x
    have hw_pos : (0 : ℝ) < (hammingWeight x : ℝ) := by exact_mod_cast hw1
    -- Choose `i₀ = ⌊log_2 w / (lam * LL)⌋ < t`.
    have hLt_ge_m : (m : ℝ) ≤ L ^ (lam * (t : ℝ)) := by
      have hm_eq : (m : ℝ) = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hm_pos).symm
      have hL_eq : L ^ (lam * (t : ℝ)) = (2 : ℝ) ^ (lam * (t : ℝ) * LL) := by
        have hL2 : L = (2 : ℝ) ^ LL := (Real.rpow_logb (by norm_num) (by norm_num) hL_pos).symm
        conv_lhs => rw [hL2]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
      rw [hm_eq, hL_eq]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have ht_ge : L / (lam * LL) ≤ (t : ℝ) := Nat.le_ceil _
      have hmul := mul_le_mul_of_nonneg_left ht_ge (by positivity : 0 ≤ lam * LL)
      have hsimp : lam * LL * (L / (lam * LL)) = L := by
        have h1 : lam ≠ 0 := ne_of_gt hlam0
        have h2 : LL ≠ 0 := ne_of_gt hLL_pos
        field_simp
      linarith
    -- Pick the largest `i < t` with `L ^ (lam * i) ≤ w`.
    have hex_i : ∃ i : Fin t, L ^ (lam * (i.val : ℝ)) ≤ (hammingWeight x : ℝ) ∧
        (hammingWeight x : ℝ) ≤ L ^ (lam * ((i.val + 1 : Nat) : ℝ)) := by
      let S_i := (Finset.univ : Finset (Fin t)).filter (fun i => L ^ (lam * (i.val : ℝ)) ≤ (hammingWeight x : ℝ))
      have h0_mem : (⟨0, ht_pos⟩ : Fin t) ∈ S_i := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Nat.cast_zero, mul_zero, Real.rpow_zero]
        exact_mod_cast hw1
      obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := S_i.exists_max_image (fun i : Fin t => i.val) ⟨⟨0, ht_pos⟩, h0_mem⟩
      refine ⟨i₀, (Finset.mem_filter.mp hi₀_mem).2, ?_⟩
      by_cases hlast : i₀.val + 1 < t
      · let i₁ : Fin t := ⟨i₀.val + 1, hlast⟩
        have hnot : i₁ ∉ S_i := by
          intro hm1'
          have hle := hi₀_max i₁ hm1'
          simp [i₁] at hle
        have hgt : (hammingWeight x : ℝ) < L ^ (lam * ((i₀.val + 1 : Nat) : ℝ)) := by
          by_contra hle; push Not at hle
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        exact le_of_lt hgt
      · have heq : i₀.val + 1 = t := by omega
        rw [heq]
        exact (by exact_mod_cast hwm : (hammingWeight x : ℝ) ≤ (m : ℝ)).trans hLt_ge_m
    rcases hex_i with ⟨i, hlo_r, hhi_r⟩
    have hfl_le_m : Nat.floor (L ^ (lam * (i.val : ℝ))) ≤ m := by
      have h1 : (Nat.floor (L ^ (lam * (i.val : ℝ))) : ℝ) ≤ (hammingWeight x : ℝ) :=
        (Nat.floor_le (by positivity)).trans hlo_r
      have h2 : Nat.floor (L ^ (lam * (i.val : ℝ))) ≤ hammingWeight x := by exact_mod_cast h1
      exact h2.trans hwm
    have hlo_le_w : loOf i ≤ hammingWeight x := by
      unfold loOf; simp only [hfl_le_m, ↓reduceIte]
      apply max_le hw1
      exact_mod_cast (Nat.floor_le (by positivity)).trans hlo_r
    have hw_le_hi : hammingWeight x ≤ hiOf i := by
      unfold hiOf; simp only [hfl_le_m, ↓reduceIte]
      apply le_trans _ (le_max_right _ _)
      exact le_min hwm (by exact_mod_cast hhi_r.trans (Nat.le_ceil _))
    -- Ratio bound `hiOf i ≤ 4 * L^lam * loOf i`.
    have hratio : (hiOf i : ℝ) ≤ 4 * L ^ lam * (loOf i : ℝ) := by
      have hlo_ge_half : (1 / 2 : ℝ) * L ^ (lam * (i.val : ℝ)) ≤ (loOf i : ℝ) := by
        have hL_ge1 : (1 : ℝ) ≤ L ^ (lam * (i.val : ℝ)) :=
          Real.one_le_rpow (by linarith) (by positivity)
        unfold loOf; simp only [hfl_le_m, ↓reduceIte]
        by_cases hge2 : (2 : ℝ) ≤ L ^ (lam * (i.val : ℝ))
        · have h1 : L ^ (lam * (i.val : ℝ)) - 1 < (Nat.floor (L ^ (lam * (i.val : ℝ))) : ℝ) := by
            linarith [Nat.lt_floor_add_one (L ^ (lam * (i.val : ℝ)))]
          have h2 : (Nat.floor (L ^ (lam * (i.val : ℝ))) : ℝ) ≤
              ((max 1 (Nat.floor (L ^ (lam * (i.val : ℝ)))) : Nat) : ℝ) := by
            exact_mod_cast le_max_right 1 (Nat.floor (L ^ (lam * (i.val : ℝ))))
          linarith
        · push Not at hge2
          have h1 : (1 : ℝ) ≤ ((max 1 (Nat.floor (L ^ (lam * (i.val : ℝ)))) : Nat) : ℝ) := by
            exact_mod_cast le_max_left 1 (Nat.floor (L ^ (lam * (i.val : ℝ))))
          linarith
      have hhi_le : (hiOf i : ℝ) ≤ 2 * L ^ (lam * ((i.val + 1 : Nat) : ℝ)) := by
        have hpow_ge1 : (1 : ℝ) ≤ L ^ (lam * ((i.val + 1 : Nat) : ℝ)) :=
          Real.one_le_rpow (by linarith) (by positivity)
        have hceil_ub : (Nat.ceil (L ^ (lam * ((i.val + 1 : Nat) : ℝ))) : ℝ) ≤
            2 * L ^ (lam * ((i.val + 1 : Nat) : ℝ)) := by
          linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ (lam * ((i.val + 1 : Nat) : ℝ)))]
        unfold hiOf; simp only [hfl_le_m, ↓reduceIte]
        have hmax : ((max (loOf i) (min m (Nat.ceil (L ^ (lam * ((i.val + 1 : Nat) : ℝ))))) : Nat) : ℝ) ≤
            max (loOf i : ℝ) (Nat.ceil (L ^ (lam * ((i.val + 1 : Nat) : ℝ))) : ℝ) := by
          rw [Nat.cast_max]
          apply max_le
          · exact le_max_left _ _
          · exact (by exact_mod_cast min_le_right m _ : _ ≤ _).trans (le_max_right _ _)
        have hlo_ub : (loOf i : ℝ) ≤ L ^ (lam * ((i.val + 1 : Nat) : ℝ)) := by
          have : (loOf i : ℝ) ≤ (hammingWeight x : ℝ) := by exact_mod_cast hlo_le_w
          linarith
        exact hmax.trans (max_le (by linarith) hceil_ub)
      have hpow_step : L ^ (lam * ((i.val + 1 : Nat) : ℝ)) = L ^ (lam * (i.val : ℝ)) * L ^ lam := by
        rw [← Real.rpow_add hL_pos]; congr 1; push_cast; ring
      rw [hpow_step] at hhi_le
      have hLlam_pos : 0 < L ^ lam := Real.rpow_pos_of_pos hL_pos lam
      nlinarith
    have hdens := (hW_exists i).choose_spec.2.2.2 x hlo_le_w hw_le_hi
    refine ⟨i, ?_⟩
    rw [hevalB x i, hcardB i]
    have hhi_pos : (0 : ℝ) < (hiOf i : ℝ) := by exact_mod_cast le_trans (hlo1 i) (hlohi i)
    have hLlam_pos : 0 < L ^ lam := Real.rpow_pos_of_pos hL_pos lam
    have hLγ_pos : 0 < L ^ γ := Real.rpow_pos_of_pos hL_pos γ
    have hfrac1 : 1 / (8 * L ^ lam) ≤ (loOf i : ℝ) / (2 * (hiOf i : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hdens2 : 1 / (64 * Real.exp 1 * L ^ (γ + lam)) ≤
        (hammingWeight ((Ws i).circ.eval x) : ℝ) / (nOf i : ℝ) := by
      have hprod : 1 / (64 * Real.exp 1 * L ^ (γ + lam)) =
          (1 / (8 * L ^ lam)) * (1 / (8 * Real.exp 1 * L ^ γ)) := by
        rw [Real.rpow_add hL_pos]; field_simp; ring
      rw [hprod]
      exact (mul_le_mul_of_nonneg_right hfrac1 (by positivity)).trans hdens
    have hLsamp_ge : 128 * Real.exp 1 * L ^ (γ + lam) ≤ (Lsamp : ℝ) := Nat.le_ceil _
    have hprod2 : (2 : ℝ) = (1 / (64 * Real.exp 1 * L ^ (γ + lam))) * (128 * Real.exp 1 * L ^ (γ + lam)) := by
      have hne : Real.exp 1 * L ^ (γ + lam) ≠ 0 := by positivity
      field_simp; ring
    calc (2 : ℝ) = (1 / (64 * Real.exp 1 * L ^ (γ + lam))) * (128 * Real.exp 1 * L ^ (γ + lam)) := hprod2
      _ ≤ ((hammingWeight ((Ws i).circ.eval x) : ℝ) / (nOf i : ℝ)) * (Lsamp : ℝ) :=
          mul_le_mul hdens2 hLsamp_ge (by positivity) (by positivity)
  obtain ⟨MTop, hMTop_deg, hMTop_good⟩ :=
    xor_top_layer_combiner hm1 B (fun i => by rw [hcardB i]; exact (hW_exists i).choose_spec.1)
      (fun _ => Lsamp) NonZero hNZ_lt CMid.eval hcover
  let CTop := XORCircuit.ofBipartite MTop
  let CFull := CMid.comp CTop
  refine ⟨NMid + (nTot + 32 * m), CFull, ?_, ?_, ?_, ?_⟩
  · exact XORCircuit.comp_hasDepth CMid CTop hdepMid (XORCircuit.ofBipartite_hasDepth MTop)
  · apply XORCircuit.rangeDetector_isGoodCode CFull (r := 4 * m) (s := 32 * m)
    · intro x hx1 _
      refine ⟨?_, hammingWeight_le _⟩
      have hmem : x ∈ NonZero := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
      have h4m := hMTop_good x hmem
      have heq : hammingWeight (CFull.eval x) =
          (Finset.univ.filter (fun q : Fin (32 * m) =>
            (Finset.univ.filter (fun j : Fin nTot => MTop q j = true ∧ CMid.eval x j = true)).card % 2 = 1)).card := by
        unfold hammingWeight
        congr 1; ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, CFull, XORCircuit.comp_eval,
          CTop, XORCircuit.ofBipartite_eval, decide_eq_true_eq]
      rw [heq]; exact h4m
    · push_cast; ring_nf; exact le_rfl
    · push_cast; ring_nf; exact le_rfl
  · -- Wire count `≤ C_w * m * (L / LL)^2`:
    have hd_ub : (d : ℝ) ≤ (16 / γ) * (L / LL) := by
      have hlt : (d : ℝ) < (8 / γ) * (L / LL) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ (8 / γ) * (L / LL) := by
        have hγ1 : γ ≤ 1 := by unfold γ; linarith
        have : (8 : ℝ) ≤ 8 / γ := by rw [le_div_iff₀ hγ0]; linarith
        nlinarith
      have h2 : (16 / γ) * (L / LL) = 2 * ((8 / γ) * (L / LL)) := by ring
      linarith
    have hLsamp_ub : (Lsamp : ℝ) ≤ 256 * Real.exp 1 * L ^ (γ + lam) := by
      have hlt : (Lsamp : ℝ) < 128 * Real.exp 1 * L ^ (γ + lam) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ 128 * Real.exp 1 * L ^ (γ + lam) := by
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hL1 : (1 : ℝ) ≤ L ^ (γ + lam) := Real.one_le_rpow (by linarith) (by positivity)
        nlinarith
      linarith
    have hwire_mid : (CMid.wireCount : ℝ) ≤ (32 / (γ * lam)) * (m : ℝ) * (L / LL) ^ 2 := by
      have hnat : CMid.wireCount ≤ t * (m * d) := by
        rw [hwireMid]
        calc ∑ i : Fin t, (Ws i).circ.wireCount
            ≤ ∑ _i : Fin t, m * d := Finset.sum_le_sum (fun i _ => (hW_exists i).choose_spec.2.2.1)
          _ = t * (m * d) := by simp [Finset.sum_const, smul_eq_mul]
      have hr : (CMid.wireCount : ℝ) ≤ (t : ℝ) * ((m : ℝ) * (d : ℝ)) := by exact_mod_cast hnat
      have hprod : (t : ℝ) * (d : ℝ) ≤ (32 / (γ * lam)) * (L / LL) ^ 2 := by
        have h1 := mul_le_mul ht_ub hd_ub (Nat.cast_nonneg d) (by positivity)
        have h2 : ((2 / lam) * (L / LL)) * ((16 / γ) * (L / LL)) = (32 / (γ * lam)) * (L / LL) ^ 2 := by
          ring
        linarith
      calc (CMid.wireCount : ℝ) ≤ (m : ℝ) * ((t : ℝ) * (d : ℝ)) := by linarith
        _ ≤ (m : ℝ) * ((32 / (γ * lam)) * (L / LL) ^ 2) := mul_le_mul_of_nonneg_left hprod (le_of_lt hm_pos)
        _ = (32 / (γ * lam)) * (m : ℝ) * (L / LL) ^ 2 := by ring
    have hwire_top : (CTop.wireCount : ℝ) ≤ (32 * 512 * Real.exp 1 / lam) * (m : ℝ) * (L / LL) ^ 2 := by
      have hnat : CTop.wireCount ≤ 32 * m * (t * Lsamp) := by
        rw [XORCircuit.ofBipartite_wireCount]
        calc ∑ q : Fin (32 * m), ∑ j : Fin nTot, (if MTop q j = true then 1 else 0)
            = ∑ q : Fin (32 * m), (Finset.univ.filter (fun j : Fin nTot => MTop q j = true)).card :=
              Finset.sum_congr rfl (fun q _ => (Finset.card_filter _ _).symm)
          _ ≤ ∑ _q : Fin (32 * m), (∑ _i : Fin t, Lsamp) := Finset.sum_le_sum (fun q _ => hMTop_deg q)
          _ = 32 * m * (t * Lsamp) := by simp [Finset.sum_const, smul_eq_mul]
      have hr : (CTop.wireCount : ℝ) ≤ 32 * (m : ℝ) * ((t : ℝ) * (Lsamp : ℝ)) := by exact_mod_cast hnat
      have htL : (t : ℝ) * (Lsamp : ℝ) ≤ (512 * Real.exp 1 / lam) * (L / LL) ^ 2 := by
        have h1 := mul_le_mul ht_ub hLsamp_ub (Nat.cast_nonneg Lsamp) (by positivity)
        have h2 : ((2 / lam) * (L / LL)) * (256 * Real.exp 1 * L ^ (γ + lam)) =
            (512 * Real.exp 1 / lam) * ((L / LL) * L ^ (γ + lam)) := by ring
        have h3 : (L / LL) * L ^ (γ + lam) ≤ (L / LL) ^ 2 := by
          rw [sq]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [le_div_iff₀ hLL_pos]; exact hLL_le_gap
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 512 * Real.exp 1 / lam)
        linarith
      calc (CTop.wireCount : ℝ) ≤ 32 * (m : ℝ) * ((512 * Real.exp 1 / lam) * (L / LL) ^ 2) :=
            hr.trans (mul_le_mul_of_nonneg_left htL (by positivity))
        _ = (32 * 512 * Real.exp 1 / lam) * (m : ℝ) * (L / LL) ^ 2 := by ring
    have hcomp_w : (CFull.wireCount : ℝ) = (CMid.wireCount : ℝ) + (CTop.wireCount : ℝ) := by
      exact_mod_cast XORCircuit.comp_wireCount CMid CTop
    rw [hcomp_w]
    have hCw_ge : (32 / (γ * lam)) * (m : ℝ) * (L / LL) ^ 2 +
        (32 * 512 * Real.exp 1 / lam) * (m : ℝ) * (L / LL) ^ 2 ≤ C_w * (m : ℝ) * (L / LL) ^ 2 := by
      unfold C_w
      have hnn : 0 ≤ (m : ℝ) * (L / LL) ^ 2 := by positivity
      have hcoef : 32 / (γ * lam) + 32 * 512 * Real.exp 1 / lam ≤
          64 / (γ * lam) + 32 * 512 * Real.exp 1 / lam := by
        have : 0 ≤ 32 / (γ * lam) := by positivity
        have h64 : 64 / (γ * lam) = 32 / (γ * lam) + 32 / (γ * lam) := by ring
        linarith
      have := mul_le_mul_of_nonneg_right hcoef hnn
      linarith
    linarith
  · -- Top fan-in `≤ C_f * L ^ (1 + κ)`:
    have htop_le : CFull.topFanIn ≤ t * Lsamp := by
      rw [XORCircuit.topFanIn_le_iff]
      intro q
      -- Every incoming edge to `CFull.outputs q = Fin.natAdd NMid (CTop.outputs q)` comes from
      -- `CMid.outputs j` with `MTop q j = true`!
      have hindeg_eq : CFull.indeg (CFull.outputs q) ≤
          (Finset.univ.filter (fun j : Fin nTot => MTop q j = true)).card := by
        unfold XORCircuit.indeg
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
        have hz : ∑ u : Fin (nTot + 32 * m),
            (if CFull.edge (Fin.natAdd NMid u) (CFull.outputs q) = true then 1 else 0) = 0 :=
          Finset.sum_eq_zero (fun u _ => by
            by_cases hin : ∃ j : Fin nTot, CTop.inputs j = u
            · simp [CFull, XORCircuit.comp, Nat.not_lt.mpr (Nat.le_add_right NMid u.val),
                Nat.not_lt.mpr (Nat.le_add_right NMid (CTop.outputs q).val), hin]
            · simp only [CFull, XORCircuit.comp, Function.Embedding.trans_apply, Fin.natAddEmb_apply,
                Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right NMid u.val),
                Nat.not_lt.mpr (Nat.le_add_right NMid (CTop.outputs q).val),
                ↓reduceDIte, Nat.add_sub_cancel_left, hin]
              have hge : ¬ u.val < nTot := by
                intro hlt; exact hin ⟨⟨u.val, hlt⟩, by ext; simp [CTop, XORCircuit.ofBipartite]⟩
              simp [CTop, XORCircuit.ofBipartite, hge])
        rw [hz, add_zero]
        have hsupp : ∑ u : Fin NMid,
            (if CFull.edge (Fin.castAdd (nTot + 32 * m) u) (CFull.outputs q) = true then 1 else 0) =
            ∑ u ∈ Finset.univ.image CMid.outputs,
              if CFull.edge (Fin.castAdd (nTot + 32 * m) u) (CFull.outputs q) = true then 1 else 0 := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro u _ hnot
          have hno : ¬ ∃ j : Fin nTot, CMid.outputs j = u := fun ⟨j, hj⟩ =>
            hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
          simp [CFull, XORCircuit.comp, u.isLt,
            Nat.not_lt.mpr (Nat.le_add_right NMid (CTop.outputs q).val), hno]
        rw [hsupp, Finset.sum_image (fun a _ b _ h => CMid.outputs.injective h)]
        apply Finset.sum_le_sum; intro j _
        have hex : ∃ j' : Fin nTot, CMid.outputs j' = CMid.outputs j := ⟨j, rfl⟩
        simp only [CFull, XORCircuit.comp, Function.Embedding.trans_apply, Fin.natAddEmb_apply,
          Fin.val_castAdd, (CMid.outputs j).isLt, Fin.val_natAdd,
          Nat.not_lt.mpr (Nat.le_add_right NMid (CTop.outputs q).val), ↓reduceDIte,
          Nat.add_sub_cancel_left, hex]
        rw [CMid.outputs.injective hex.choose_spec]
        simp [CTop, XORCircuit.ofBipartite, j.isLt]
      have hdeg := hMTop_deg q
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdeg
      exact hindeg_eq.trans hdeg
    have hLsamp_ub : (Lsamp : ℝ) ≤ 256 * Real.exp 1 * L ^ (γ + lam) := by
      have hlt : (Lsamp : ℝ) < 128 * Real.exp 1 * L ^ (γ + lam) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ 128 * Real.exp 1 * L ^ (γ + lam) := by
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hL1 : (1 : ℝ) ≤ L ^ (γ + lam) := Real.one_le_rpow (by linarith) (by positivity)
        nlinarith
      linarith
    have htop_r : (CFull.topFanIn : ℝ) ≤ (t : ℝ) * (Lsamp : ℝ) := by exact_mod_cast htop_le
    have h1 := mul_le_mul ht_ub hLsamp_ub (Nat.cast_nonneg Lsamp) (by positivity)
    have h2 : ((2 / lam) * (L / LL)) * (256 * Real.exp 1 * L ^ (γ + lam)) =
        C_f * (L ^ (1 + (γ + lam)) / LL) := by
      unfold C_f
      have hpow : L * L ^ (γ + lam) = L ^ (1 + (γ + lam)) := by
        conv_rhs => rw [Real.rpow_add hL_pos, Real.rpow_one]
      calc ((2 / lam) * (L / LL)) * (256 * Real.exp 1 * L ^ (γ + lam))
          = (512 * Real.exp 1 / lam) * ((L * L ^ (γ + lam)) / LL) := by ring
        _ = (512 * Real.exp 1 / lam) * (L ^ (1 + (γ + lam)) / LL) := by rw [hpow]
    have h3 : L ^ (1 + (γ + lam)) / LL ≤ L ^ (1 + κ) := by
      have hdiv : L ^ (1 + (γ + lam)) / LL ≤ L ^ (1 + (γ + lam)) :=
        div_le_self (by positivity) (by linarith)
      exact hdiv.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C_f)
    linarith

/-! ## Section 2: Depth-1 Linear Detectors (`Lem 21`), Amplification (`Cor 22`, `Lem 23`, `Cor 24`), & Recursion -/

/-- Explicit universal threshold constant `c₀ = (3 · 10⁹)²` for **Lemma 21** and its downstream
corollaries, chosen so `Real.sqrt c₀ = 3 · 10⁹` and the degree-`9` collision union bound
`e · (81 e / 2)⁴ / √c₀ < 1 / 3` holds unconditionally. -/
def gkpvC0 : Nat := (3 * 10 ^ 9) ^ 2

/-- Elementary bound `Real.exp 1 ≤ 3` via `(5 / 6)^6 ≤ exp(-1)`. -/
theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h6 : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
  rw [← Real.exp_nat_mul] at h6
  have hneg : ((6 : Nat) : ℝ) * (-1 / 6 : ℝ) = -1 := by norm_num
  rw [hneg, Real.exp_neg] at h6
  have h3 : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := le_trans (by norm_num) h6
  have hmul := mul_le_mul_of_nonneg_right h3 (le_of_lt (Real.exp_pos 1))
  rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos 1))] at hmul
  linarith

/-- Elementary floor-division lower bound: whenever `1 ≤ k ≤ m`, `(m : ℝ) / (2 * (k : ℝ)) ≤ (m / k : ℝ)`. -/
theorem div_two_mul_le_nat_div {m k : Nat} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (m : ℝ) / (2 * (k : ℝ)) ≤ ((m / k : Nat) : ℝ) := by
  have h1 : 1 ≤ m / k := Nat.div_pos hkm (by omega)
  have hlt : m < (m / k + 1) * k := by
    have := Nat.div_add_mod m k
    have hmod := Nat.mod_lt m (by omega : 0 < k)
    nlinarith
  have h2 : m ≤ 2 * (m / k) * k := by nlinarith
  have h2r : (m : ℝ) ≤ 2 * ((m / k : Nat) : ℝ) * (k : ℝ) := by exact_mod_cast h2
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
  linarith

/-- **Lemma 21 (Depth-1 Linear-Size Range Detector, GKPV 2012/2013):**
For all `gkpvC0 ≤ k ≤ m` and `1 ≤ r ≤ m / k^{3/2}`, setting `n = m / k` and
`kmax = ⌊m / k^{3/2}⌋`, there exists a depth-`1` `XORCircuit` with `m` inputs, `n` outputs,
and at most `9 * m` wires forming an `(m, n, r, kmax, r, n)`-range detector.
(Note: uses left-degree `9` with collision threshold `4 ℓ`, matching Lemma 30 of the paper and
correcting the `C(m, ℓ)` union-bound exponent omitted for degree `3` in the original sketch.) -/
theorem lemma21_depth1_linear_detector {m k r : Nat}
    (hk0 : gkpvC0 ≤ k) (hkm : k ≤ m) (hr1 : 1 ≤ r)
    (_hr_ub : (r : ℝ) ≤ (m : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) :
    let n := m / k
    let kmax := Nat.floor ((m : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ))
    ∃ (N : Nat) (C : XORCircuit m n N),
      C.HasDepth 1 ∧ C.wireCount ≤ 9 * m ∧ C.IsRangeDetector r kmax r n := by
  intro n kmax
  have hk_pos_nat : 1 ≤ k := le_trans (by unfold gkpvC0; omega) hk0
  have hn_pos : 0 < n := Nat.div_pos hkm (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast le_trans hk_pos_nat hkm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hk_ge_c0 : ((3 * 10 ^ 9 : Nat) : ℝ) ^ 2 ≤ (k : ℝ) := by
    have : (3 * 10 ^ 9) ^ 2 ≤ k := hk0
    exact_mod_cast this
  have hsqrt_k : (3 * 10 ^ 9 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have h1 : (3 * 10 ^ 9 : ℝ) = Real.sqrt (((3 * 10 ^ 9 : Nat) : ℝ) ^ 2) := by
      rw [Real.sqrt_sq (by positivity)]; norm_num
    rw [h1]
    exact Real.sqrt_le_sqrt hk_ge_c0
  have hkmax_le_m : kmax ≤ m := by
    apply Nat.floor_le_of_le
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos_nat
    have hpow : (1 : ℝ) ≤ (k : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    exact div_le_self (le_of_lt hm_pos) hpow
  have hk32 : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hk_pos) (by norm_num)]
    norm_num
  have hlb_n : (m : ℝ) / (2 * (k : ℝ)) ≤ (n : ℝ) := div_two_mul_le_nat_div hk_pos_nat hkm
  -- Verify collision-tail hypotheses for `d = 9`, `C ℓ = 4 * ℓ`.
  have hC_gt : ∀ ℓ : Nat, 1 ≤ ℓ → ℓ ≤ kmax →
      ((ℓ * 9 : Nat) : ℝ) ^ 2 / (n : ℝ) < ((4 * ℓ : Nat) : ℝ) := by
    intro ℓ hℓ1 hℓk
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
    have hℓ_ub : (ℓ : ℝ) ≤ (m : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      rw [← hk32]
      exact le_trans (by exact_mod_cast hℓk) (Nat.floor_le (by positivity))
    have hℓk_div_m : (ℓ : ℝ) * (k : ℝ) / (m : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
      have h1 : (ℓ : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ (m : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hℓ_ub
      rw [div_le_div_iff₀ hm_pos (Real.sqrt_pos.mpr hk_pos)]
      nlinarith
    have hinv_n : (ℓ : ℝ) / (n : ℝ) ≤ 2 * ((ℓ : ℝ) * (k : ℝ) / (m : ℝ)) := by
      have h1 : (m : ℝ) ≤ 2 * (k : ℝ) * (n : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp hlb_n
        linarith
      rw [show 2 * ((ℓ : ℝ) * (k : ℝ) / (m : ℝ)) = 2 * (ℓ : ℝ) * (k : ℝ) / (m : ℝ) by ring,
        div_le_div_iff₀ hn_rpos hm_pos]
      nlinarith
    have hbound : ((ℓ * 9 : Nat) : ℝ) ^ 2 / (n : ℝ) ≤ (162 / Real.sqrt (k : ℝ)) * (ℓ : ℝ) := by
      have h1 : ((ℓ * 9 : Nat) : ℝ) ^ 2 / (n : ℝ) = 81 * (ℓ : ℝ) * ((ℓ : ℝ) / (n : ℝ)) := by
        push_cast; ring
      rw [h1]
      have h2 : (ℓ : ℝ) / (n : ℝ) ≤ 2 / Real.sqrt (k : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hℓk_div_m (by norm_num : (0 : ℝ) ≤ 2)
        have hdiv : 2 * (1 / Real.sqrt (k : ℝ)) = 2 / Real.sqrt (k : ℝ) := by ring
        linarith
      calc 81 * (ℓ : ℝ) * ((ℓ : ℝ) / (n : ℝ))
          ≤ 81 * (ℓ : ℝ) * (2 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (162 / Real.sqrt (k : ℝ)) * (ℓ : ℝ) := by ring
    have hsmall : 162 / Real.sqrt (k : ℝ) < 4 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hk_pos)]
      linarith
    have hcast4 : ((4 * ℓ : Nat) : ℝ) = 4 * (ℓ : ℝ) := by push_cast; ring
    rw [hcast4]
    nlinarith
  have hsum_lt1 : ∑ ℓ ∈ Finset.Icc 1 kmax, (Nat.choose m ℓ : ℝ) *
      (Real.exp 1 * ((ℓ * 9 : Nat) : ℝ) ^ 2 / (((4 * ℓ : Nat) : ℝ) * (n : ℝ))) ^ (4 * ℓ : ℝ) < 1 := by
    have hterm : ∀ ℓ ∈ Finset.Icc 1 kmax,
        (Nat.choose m ℓ : ℝ) *
          (Real.exp 1 * ((ℓ * 9 : Nat) : ℝ) ^ 2 / (((4 * ℓ : Nat) : ℝ) * (n : ℝ))) ^ (4 * ℓ : ℝ) ≤
        (1 / 3 : ℝ) ^ ℓ := by
      intro ℓ hℓ
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      have hℓk : ℓ ≤ kmax := (Finset.mem_Icc.mp hℓ).2
      have hℓm : ℓ ≤ m := le_trans hℓk hkmax_le_m
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
      have hchoose := choose_le_exp_pow hℓ1 hℓm
      have hℓ_ub : (ℓ : ℝ) ≤ (m : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [← hk32]
        exact le_trans (by exact_mod_cast hℓk) (Nat.floor_le (by positivity))
      have hratio_ub : (ℓ : ℝ) / (n : ℝ) ≤ 2 * (ℓ : ℝ) * (k : ℝ) / (m : ℝ) := by
        have h1 : (m : ℝ) ≤ 2 * (k : ℝ) * (n : ℝ) := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp hlb_n
          linarith
        rw [div_le_div_iff₀ hn_rpos hm_pos]
        nlinarith
      have hbase_le : Real.exp 1 * ((ℓ * 9 : Nat) : ℝ) ^ 2 / (((4 * ℓ : Nat) : ℝ) * (n : ℝ)) ≤
          (81 * Real.exp 1 / 2) * ((ℓ : ℝ) * (k : ℝ) / (m : ℝ)) := by
        have heq : Real.exp 1 * ((ℓ * 9 : Nat) : ℝ) ^ 2 / (((4 * ℓ : Nat) : ℝ) * (n : ℝ)) =
            (81 * Real.exp 1 / 4) * ((ℓ : ℝ) / (n : ℝ)) := by
          push_cast; field_simp; ring
        rw [heq]
        calc (81 * Real.exp 1 / 4) * ((ℓ : ℝ) / (n : ℝ))
            ≤ (81 * Real.exp 1 / 4) * (2 * (ℓ : ℝ) * (k : ℝ) / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hratio_ub (by positivity)
          _ = (81 * Real.exp 1 / 2) * ((ℓ : ℝ) * (k : ℝ) / (m : ℝ)) := by ring
      have hpow_le : (Real.exp 1 * ((ℓ * 9 : Nat) : ℝ) ^ 2 / (((4 * ℓ : Nat) : ℝ) * (n : ℝ))) ^ (4 * ℓ : ℝ) ≤
          ((81 * Real.exp 1 / 2) ^ 4 * (((ℓ : ℝ) * (k : ℝ) / (m : ℝ)) ^ 4)) ^ ℓ := by
        have hcast : (4 * ℓ : ℝ) = ((4 * ℓ : Nat) : ℝ) := by push_cast; ring
        rw [hcast, Real.rpow_natCast]
        calc _ ≤ ((81 * Real.exp 1 / 2) * ((ℓ : ℝ) * (k : ℝ) / (m : ℝ))) ^ (4 * ℓ) :=
              pow_le_pow_left₀ (by positivity) hbase_le (4 * ℓ)
          _ = (((81 * Real.exp 1 / 2) * ((ℓ : ℝ) * (k : ℝ) / (m : ℝ))) ^ 4) ^ ℓ := by
              rw [← pow_mul]
          _ = ((81 * Real.exp 1 / 2) ^ 4 * (((ℓ : ℝ) * (k : ℝ) / (m : ℝ)) ^ 4)) ^ ℓ := by
              rw [mul_pow]
      have hprod_le : (Nat.choose m ℓ : ℝ) *
          (Real.exp 1 * ((ℓ * 9 : Nat) : ℝ) ^ 2 / (((4 * ℓ : Nat) : ℝ) * (n : ℝ))) ^ (4 * ℓ : ℝ) ≤
          (Real.exp 1 * (81 * Real.exp 1 / 2) ^ 4 *
            ((ℓ : ℝ) ^ 3 * (k : ℝ) ^ 4 / (m : ℝ) ^ 3)) ^ ℓ := by
        calc _ ≤ (Real.exp 1 * (m : ℝ) / (ℓ : ℝ)) ^ ℓ *
              ((81 * Real.exp 1 / 2) ^ 4 * (((ℓ : ℝ) * (k : ℝ) / (m : ℝ)) ^ 4)) ^ ℓ :=
              mul_le_mul hchoose hpow_le (by positivity) (by positivity)
          _ = ((Real.exp 1 * (m : ℝ) / (ℓ : ℝ)) *
              ((81 * Real.exp 1 / 2) ^ 4 * (((ℓ : ℝ) * (k : ℝ) / (m : ℝ)) ^ 4))) ^ ℓ := (mul_pow _ _ ℓ).symm
          _ = (Real.exp 1 * (81 * Real.exp 1 / 2) ^ 4 *
              ((ℓ : ℝ) ^ 3 * (k : ℝ) ^ 4 / (m : ℝ) ^ 3)) ^ ℓ := by
              congr 1; field_simp
      -- Bound `(ℓ / m)^3 * k^4 ≤ 1 / √k ≤ 1 / (3 * 10^9)`.
      have hℓ3 : (ℓ : ℝ) ^ 3 * (k : ℝ) ^ 4 / (m : ℝ) ^ 3 ≤ 1 / Real.sqrt (k : ℝ) := by
        have h1 : (ℓ : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ (m : ℝ) :=
          (le_div_iff₀ (by positivity)).mp hℓ_ub
        have h3 : ((ℓ : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ))) ^ 3 ≤ (m : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h1 3
        have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (le_of_lt hk_pos)
        have hexp : ((ℓ : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ))) ^ 3 =
            (ℓ : ℝ) ^ 3 * (k : ℝ) ^ 4 * Real.sqrt (k : ℝ) := by
          calc ((ℓ : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ))) ^ 3
              = (ℓ : ℝ) ^ 3 * (k : ℝ) ^ 3 * (Real.sqrt (k : ℝ) ^ 2 * Real.sqrt (k : ℝ)) := by ring
            _ = (ℓ : ℝ) ^ 3 * (k : ℝ) ^ 3 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by rw [hsq]
            _ = (ℓ : ℝ) ^ 3 * (k : ℝ) ^ 4 * Real.sqrt (k : ℝ) := by ring
        rw [hexp] at h3
        rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hk_pos)]
        linarith
      have hconst_le : Real.exp 1 * (81 * Real.exp 1 / 2) ^ 4 *
          ((ℓ : ℝ) ^ 3 * (k : ℝ) ^ 4 / (m : ℝ) ^ 3) ≤ 1 / 3 := by
        have he3 := exp_one_le_three
        have h81 : (81 * Real.exp 1 / 2) ^ 4 ≤ (122 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
        have hprod_c : Real.exp 1 * (81 * Real.exp 1 / 2) ^ 4 ≤ 10 ^ 9 := by
          calc Real.exp 1 * (81 * Real.exp 1 / 2) ^ 4
              ≤ 3 * (122 : ℝ) ^ 4 := mul_le_mul he3 h81 (by positivity) (by norm_num)
            _ ≤ 10 ^ 9 := by norm_num
        have hinv_k : 1 / Real.sqrt (k : ℝ) ≤ 1 / (3 * 10 ^ 9 : ℝ) :=
          one_div_le_one_div_of_le (by norm_num) hsqrt_k
        calc Real.exp 1 * (81 * Real.exp 1 / 2) ^ 4 *
              ((ℓ : ℝ) ^ 3 * (k : ℝ) ^ 4 / (m : ℝ) ^ 3)
            ≤ 10 ^ 9 * (1 / (3 * 10 ^ 9 : ℝ)) :=
              mul_le_mul hprod_c (hℓ3.trans hinv_k) (by positivity) (by norm_num)
          _ = 1 / 3 := by norm_num
      exact hprod_le.trans (pow_le_pow_left₀ (by positivity) hconst_le ℓ)
    calc ∑ ℓ ∈ Finset.Icc 1 kmax, (Nat.choose m ℓ : ℝ) *
          (Real.exp 1 * ((ℓ * 9 : Nat) : ℝ) ^ 2 / (((4 * ℓ : Nat) : ℝ) * (n : ℝ))) ^ (4 * ℓ : ℝ)
        ≤ ∑ ℓ ∈ Finset.Icc 1 kmax, (1 / 3 : ℝ) ^ ℓ := Finset.sum_le_sum hterm
      _ ≤ (1 / 3 : ℝ) / (1 - 1 / 3) := sum_Icc_pow_le (by norm_num) (by norm_num) kmax
      _ < 1 := by norm_num
  have hsum_prob_lt1 : ∑ ℓ ∈ Finset.Icc 1 kmax, (Nat.choose m ℓ : ℝ) *
      (uniformTupleDist (ℓ * 9) n hn_pos).prob (fun y => 4 * (ℓ : ℝ) ≤ (collisionCount y : ℝ)) < 1 := by
    have hle : ∑ ℓ ∈ Finset.Icc 1 kmax, (Nat.choose m ℓ : ℝ) *
        (uniformTupleDist (ℓ * 9) n hn_pos).prob (fun y => 4 * (ℓ : ℝ) ≤ (collisionCount y : ℝ)) ≤
        ∑ ℓ ∈ Finset.Icc 1 kmax, (Nat.choose m ℓ : ℝ) *
          (Real.exp 1 * ((ℓ * 9 : Nat) : ℝ) ^ 2 / (((4 * ℓ : Nat) : ℝ) * (n : ℝ))) ^ (4 * ℓ : ℝ) := by
      apply Finset.sum_le_sum; intro ℓ hℓ
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      have hℓk : ℓ ≤ kmax := (Finset.mem_Icc.mp hℓ).2
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have htail := collision_chernoff_tail (L := ℓ * 9) (n := n) (C := 4 * (ℓ : ℝ))
        hn_pos (by omega) (by simpa [Nat.cast_mul] using hC_gt ℓ hℓ1 hℓk)
      simpa [Nat.cast_mul] using htail
    exact lt_of_le_of_lt hle hsum_lt1
  obtain ⟨adj, hadj⟩ := exists_adj_avoiding_collisions hn_pos (by omega : 0 < 9) hkmax_le_m
    (fun ℓ => 4 * (ℓ : ℝ)) hsum_prob_lt1
  let C := XORCircuit.ofBipartite (bipartiteFromAdj adj)
  refine ⟨m + n, C, XORCircuit.ofBipartite_hasDepth _, ?_, ?_⟩
  · have hw : C.wireCount ≤ m * 9 := bipartiteFromAdj_wireCount_le adj
    omega
  · intro x hxl hxu
    refine ⟨?_, hammingWeight_le _⟩
    let S := Finset.univ.filter (fun i : Fin m => x i = true)
    have hScard : S.card = hammingWeight x := rfl
    have h1S : 1 ≤ S.card := le_trans hr1 hxl
    have hSk : S.card ≤ kmax := hxu
    let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    let flat : Fin (S.card * 9) → Fin n := fun p =>
      adj (e ⟨p.val / 9, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩).val
        ⟨p.val % 9, Nat.mod_lt p.val (by omega)⟩
    have hcoll : (collisionCount flat : ℝ) < 4 * (S.card : ℝ) := hadj S.card h1S hSk S e
    have hbounds := bipartiteFromAdj_collision_bounds (by omega : 0 < 9) adj S e
    have hx_eq : x = fun i : Fin m => decide (i ∈ S) := by
      funext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x i <;> decide
    rw [hx_eq]
    have h2 : S.card * 9 ≤
        hammingWeight (C.eval (fun i : Fin m => decide (i ∈ S))) + 2 * collisionCount flat :=
      hbounds.2
    have hlt : collisionCount flat < 4 * S.card := by
      have : ((collisionCount flat : Nat) : ℝ) < ((4 * S.card : Nat) : ℝ) := by
        simpa [Nat.cast_mul] using hcoll
      exact_mod_cast this
    omega

/-- **Corollary 22 (Depth-2 Small-Weight Range Detector, GKPV 2012/2013):**
For every `m ≥ gkpvC0²`, setting `n = m / Nat.sqrt m`, there exists a depth-`2` `XORCircuit`
with `m` inputs, `2 * n` outputs (`1 ≤ n`), and at most `11 * m` wires forming an
`(m, 2 * n, 1, ⌊m^{1/4}⌋, ⌈n / 16⌉, 2 * n)`-range detector (density `≥ 1 / 32`). -/
theorem corollary22_depth2_small_weight {m : Nat} (hm : gkpvC0 ^ 2 ≤ m) :
    let n := m / Nat.sqrt m
    1 ≤ n ∧
    ∃ (N : Nat) (C : XORCircuit m (2 * n) N),
      C.HasDepth 2 ∧ C.wireCount ≤ 11 * m ∧
      C.IsRangeDetector 1 (Nat.floor ((m : ℝ) ^ (1 / 4 : ℝ))) (Nat.ceil ((n : ℝ) / 16)) (2 * n) := by
  intro n
  let k := Nat.sqrt m
  have hk0 : gkpvC0 ≤ k := Nat.le_sqrt.mpr hm
  have hk_pos : 1 ≤ k := le_trans (by unfold gkpvC0; omega) hk0
  have hk2_le : k ^ 2 ≤ m := by rw [sq]; exact Nat.sqrt_le m
  have hkm : k ≤ m := le_trans (by nlinarith) hk2_le
  have hn1 : 1 ≤ n := Nat.div_pos hkm (by omega)
  refine ⟨hn1, ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast le_trans hk_pos hkm
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hk_le_sqrt : (k : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h2 : (k : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hk2_le
    calc (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) := (Real.sqrt_sq (le_of_lt hk_rpos)).symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt h2
  have hk32_le : (k : ℝ) ^ (3 / 2 : ℝ) ≤ (m : ℝ) ^ (3 / 4 : ℝ) := by
    calc (k : ℝ) ^ (3 / 2 : ℝ)
        ≤ ((m : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (le_of_lt hk_rpos) hk_le_sqrt (by norm_num)
      _ = (m : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_mul (le_of_lt hm_pos)]; norm_num
  have hm14_le : (m : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hk_rpos _)]
    calc (m : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ)
        ≤ (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hk32_le (Real.rpow_nonneg (le_of_lt hm_pos) _)
      _ = (m : ℝ) ^ ((1 / 4 : ℝ) + 3 / 4) := (Real.rpow_add hm_pos _ _).symm
      _ = (m : ℝ) := by norm_num
  have h1_le_m14 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast le_trans hk_pos hkm) (by norm_num)
  obtain ⟨N₁, C₁, hdep₁, hwire₁, hdet₁⟩ :=
    lemma21_depth1_linear_detector hk0 hkm (r := 1) le_rfl (by simpa using h1_le_m14.trans hm14_le)
  obtain ⟨N₂, C₂, hdep₂, hwire₂, hdet₂⟩ := proposition17_depth1_good_code n hn1
  let C := C₁.comp C₂
  refine ⟨N₁ + N₂, C, XORCircuit.comp_hasDepth C₁ C₂ hdep₁ hdep₂, ?_, ?_⟩
  · -- Show `n ^ 2 ≤ 2 * m` since `k = Nat.sqrt m ≥ 5` implies `n = m / k ≤ k + 2`.
    have hk_ge5 : 5 ≤ k := le_trans (by unfold gkpvC0; omega) hk0
    have hlt_succ : m < (k + 1) * (k + 1) := Nat.lt_succ_sqrt m
    have hn_le : n ≤ k + 2 := by
      have : m < (k + 3) * k := by nlinarith
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
    have hn2_le : n ^ 2 ≤ 2 * m := by
      have h1 : (k + 2) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      have h2 : n ^ 2 ≤ (k + 2) ^ 2 := Nat.pow_le_pow_left hn_le 2
      omega
    have hcw : C.wireCount = C₁.wireCount + C₂.wireCount := XORCircuit.comp_wireCount C₁ C₂
    omega
  · intro x hx1 hxu
    have hxu' : hammingWeight x ≤ Nat.floor ((m : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) :=
      le_trans hxu (Nat.floor_mono hm14_le)
    have hmid := hdet₁ x hx1 hxu'
    have hout := hdet₂ (C₁.eval x) hmid.1 hmid.2
    have hev : C.eval x = C₂.eval (C₁.eval x) := funext (fun j => XORCircuit.comp_eval C₁ C₂ x j)
    rw [hev]; exact hout

/-- **Lemma 23 (Depth-Preserving Range-Detector Amplification, GKPV 2012/2013):**
For any `0 < α ≤ 1`, `1 ≤ m ≤ n`, `1 ≤ d`, `1 ≤ l`, `u ≤ m`, and any depth-`d`
`(m, n, l, u, ⌈α n⌉, n)`-range detector `C` with at most `w` wires, collapsing a random
half-skip parity layer directly into `C`'s output layer (`collapseTopLayer`) produces a
depth-`d` `(m, 32 * m, l, u, 4 * m, 32 * m)`-range detector with at most `241 * w / α` wires. -/
theorem lemma23_depth_preserving_amp {m n N d w l u : Nat} {α : ℝ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hl : 1 ≤ l) (_hu : u ≤ m)
    (C : XORCircuit m n N) (hdep : C.HasDepth d) (hwire : C.wireCount ≤ w)
    (hdet : C.IsRangeDetector l u (Nat.ceil (α * (n : ℝ))) n) :
    ∃ (N' : Nat) (C' : XORCircuit m (32 * m) N'),
      C'.HasDepth d ∧ (C'.wireCount : ℝ) ≤ (241 / α) * (w : ℝ) ∧
      C'.IsRangeDetector l u (4 * m) (32 * m) := by
  classical
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hmn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let L : Nat := Nat.ceil (2 / α)
  have hL_ge : 2 / α ≤ (L : ℝ) := Nat.le_ceil _
  have hL_pos : 1 ≤ L := by
    have : (1 : ℝ) < (L : ℝ) := by
      have : 2 ≤ 2 / α := by rw [le_div_iff₀ hα0]; linarith
      linarith
    exact_mod_cast le_of_lt this
  have hL_ub : (L : ℝ) ≤ 3 / α := by
    have hlt : (L : ℝ) < 2 / α + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
    have h3 : (3 / α : ℝ) = 2 / α + 1 / α := by ring
    linarith
  -- Sample space: `32 * m` independent rows from `halfSkipDist L n hn_pos`.
  let RowSample := Fin L → Option (Fin n)
  let rDist : FinDist RowSample := halfSkipDist L n hn_pos
  let ProdSample := Fin (32 * m) → RowSample
  let pDist : FinDist ProdSample :=
    { wt := fun F => ∏ q : Fin (32 * m), rDist.wt (F q)
      nonneg := fun F => Finset.prod_nonneg (fun q _ => rDist.nonneg (F q))
      sum_one := by
        rw [← Fintype.prod_sum (f := fun (_q : Fin (32 * m)) (f : RowSample) => rDist.wt f)]
        apply Finset.prod_eq_one; intro _ _; exact rDist.sum_one }
  let mat (F : ProdSample) (q : Fin (32 * m)) (j : Fin n) : Bool :=
    z2ToBool (∑ s : Fin L, match F q s with | none => 0 | some v => if v = j then 1 else 0)
  -- Sum of output indegrees is at most `C.wireCount ≤ w`.
  have hsum_indeg : (∑ j : Fin n, C.indeg (C.outputs j)) ≤ w := by
    have hle_wc : (∑ j : Fin n, C.indeg (C.outputs j)) ≤ C.wireCount := by
      unfold XORCircuit.wireCount ArbitraryGateCircuit.wireCount ArbitraryGateCircuit.toDiGraph
        DiGraph.edgeCount XORCircuit.toArbitraryGateCircuit XORCircuit.indeg
      rw [Finset.card_filter, Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      calc ∑ j : Fin n, (Finset.univ.filter (fun u : Fin N => C.edge u (C.outputs j) = true)).card
          = ∑ v ∈ Finset.univ.image C.outputs,
              (Finset.univ.filter (fun u : Fin N => C.edge u v = true)).card :=
            (Finset.sum_image (f := fun v => (Finset.univ.filter (fun u : Fin N => C.edge u v = true)).card)
              (fun a _ b _ h => C.outputs.injective h)).symm
        _ ≤ ∑ v : Fin N, (Finset.univ.filter (fun u : Fin N => C.edge u v = true)).card :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = ∑ v : Fin N, ∑ u : Fin N, if C.edge u v = true then 1 else 0 :=
            Finset.sum_congr rfl (fun v _ => Finset.card_filter _ _)
    exact hle_wc.trans hwire
  -- Upper bound on collapsed top-layer wires: `topWires F ≤ rawWires F`.
  let rawWires (F : ProdSample) : ℝ :=
    ∑ q : Fin (32 * m), ∑ s : Fin L,
      match F q s with | none => 0 | some j => (C.indeg (C.outputs j) : ℝ)
  have htop_le_raw : ∀ F : ProdSample,
      ((∑ q : Fin (32 * m), ∑ j : Fin n,
        if mat F q j = true then C.indeg (C.outputs j) else 0 : Nat) : ℝ) ≤ rawWires F := by
    intro F
    have hnat : (∑ q : Fin (32 * m), ∑ j : Fin n,
        if mat F q j = true then C.indeg (C.outputs j) else 0) ≤
        ∑ q : Fin (32 * m), ∑ s : Fin L,
          match F q s with | none => 0 | some j => C.indeg (C.outputs j) := by
      apply Finset.sum_le_sum; intro q _
      have hper : ∀ j : Fin n, (if mat F q j = true then C.indeg (C.outputs j) else 0) ≤
          ∑ s : Fin L, match F q s with
            | none => 0 | some v => if v = j then C.indeg (C.outputs j) else 0 := by
        intro j
        by_cases hm : mat F q j = true
        · simp only [hm, ↓reduceIte]
          have hex : ∃ s : Fin L, F q s = some j := by
            by_contra hno; push Not at hno
            have hz : (∑ s : Fin L, match F q s with
                | none => (0 : ZMod 2) | some v => if v = j then 1 else 0) = 0 :=
              Finset.sum_eq_zero (fun s _ => by
                cases hfs : F q s with
                | none => rfl
                | some v =>
                    have hne : v ≠ j := fun heq => hno s (by rw [hfs, heq])
                    simp [hne])
            simp [mat, hz, z2ToBool] at hm
          rcases hex with ⟨s₀, hs₀⟩
          calc C.indeg (C.outputs j)
              = (match F q s₀ with
                  | none => 0 | some v => if v = j then C.indeg (C.outputs j) else 0) := by
                simp [hs₀]
            _ ≤ ∑ s : Fin L, match F q s with
                  | none => 0 | some v => if v = j then C.indeg (C.outputs j) else 0 :=
                Finset.single_le_sum (f := fun s => match F q s with
                  | none => 0 | some v => if v = j then C.indeg (C.outputs j) else 0)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ s₀)
        · simp [hm]
      calc ∑ j : Fin n, (if mat F q j = true then C.indeg (C.outputs j) else 0)
          ≤ ∑ j : Fin n, ∑ s : Fin L, match F q s with
              | none => 0 | some v => if v = j then C.indeg (C.outputs j) else 0 :=
            Finset.sum_le_sum (fun j _ => hper j)
        _ = ∑ s : Fin L, ∑ j : Fin n, match F q s with
              | none => 0 | some v => if v = j then C.indeg (C.outputs j) else 0 := Finset.sum_comm
        _ = ∑ s : Fin L, match F q s with | none => 0 | some j => C.indeg (C.outputs j) := by
            apply Finset.sum_congr rfl; intro s _
            cases F q s with
            | none => simp
            | some v =>
                have : (∑ j : Fin n, if v = j then C.indeg (C.outputs j) else 0) =
                    ∑ j : Fin n, if j = v then C.indeg (C.outputs j) else 0 :=
                  Finset.sum_congr rfl (fun j _ => by
                    if hj : j = v then subst hj; simp else simp [hj, Ne.symm hj])
                rw [this, Finset.sum_ite_eq' Finset.univ v]; simp
    have hnat_r : ((∑ q : Fin (32 * m), ∑ j : Fin n,
        if mat F q j = true then C.indeg (C.outputs j) else 0 : Nat) : ℝ) ≤
        ((∑ q : Fin (32 * m), ∑ s : Fin L,
          match F q s with | none => 0 | some j => C.indeg (C.outputs j) : Nat) : ℝ) := by
      exact_mod_cast hnat
    convert hnat_r using 1
    unfold rawWires
    push_cast
    apply Finset.sum_congr rfl; intro q _
    apply Finset.sum_congr rfl; intro s _
    cases F q s <;> simp
  -- Expectation of `rawWires`: `≤ 16 * L * w`.
  have hE_raw : pDist.expect rawWires ≤ 16 * (L : ℝ) * (w : ℝ) := by
    have hstep_q : ∀ (q : Fin (32 * m)) (s : Fin L),
        pDist.expect (fun F => match F q s with | none => (0 : ℝ) | some j => (C.indeg (C.outputs j) : ℝ)) =
        (1 / (2 * (n : ℝ))) * ∑ j : Fin n, (C.indeg (C.outputs j) : ℝ) := by
      intro q s
      -- Marginalize `pDist` onto coordinate `q` (giving `rDist`), then onto `s`!
      have hmarg_q : pDist.expect (fun F => match F q s with
          | none => (0 : ℝ) | some j => (C.indeg (C.outputs j) : ℝ)) =
          rDist.expect (fun f => match f s with
            | none => (0 : ℝ) | some j => (C.indeg (C.outputs j) : ℝ)) := by
        unfold FinDist.expect pDist
        simp only
        have hrew : ∀ F : ProdSample,
            (∏ q' : Fin (32 * m), rDist.wt (F q')) *
              (match F q s with | none => (0 : ℝ) | some j => (C.indeg (C.outputs j) : ℝ)) =
            ∏ q' : Fin (32 * m), if q' = q then
              rDist.wt (F q') * (match F q' s with | none => (0 : ℝ) | some j => (C.indeg (C.outputs j) : ℝ))
              else rDist.wt (F q') := by
          intro F
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
          simp only [↓reduceIte]
          rw [mul_right_comm]
          congr 1
          apply Finset.prod_congr rfl; intro q' hq'
          simp [(Finset.mem_erase.mp hq').1]
        simp_rw [hrew]
        rw [← Fintype.prod_sum (f := fun (q' : Fin (32 * m)) (f : RowSample) =>
          if q' = q then rDist.wt f * (match f s with | none => (0 : ℝ) | some j => (C.indeg (C.outputs j) : ℝ))
          else rDist.wt f)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
        simp only [↓reduceIte]
        have hone : ∏ q' ∈ Finset.univ.erase q, ∑ f : RowSample,
            (if q' = q then rDist.wt f * (match f s with | none => (0 : ℝ) | some j => (C.indeg (C.outputs j) : ℝ))
            else rDist.wt f) = 1 := by
          apply Finset.prod_eq_one; intro q' hq'
          have hne := (Finset.mem_erase.mp hq').1
          simp only [hne, ↓reduceIte]; exact rDist.sum_one
        rw [hone, mul_one]
      rw [hmarg_q]
      -- Now marginalize `rDist = halfSkipDist L n hn_pos` onto coordinate `s`!
      unfold FinDist.expect rDist halfSkipDist
      simp only
      let sw (o : Option (Fin n)) : ℝ := match o with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * (n : ℝ))
      have hrew2 : ∀ f : RowSample,
          (∏ s' : Fin L, sw (f s')) *
            (match f s with | none => (0 : ℝ) | some j => (C.indeg (C.outputs j) : ℝ)) =
          ∏ s' : Fin L, if s' = s then
            sw (f s') * (match f s' with | none => (0 : ℝ) | some j => (C.indeg (C.outputs j) : ℝ))
            else sw (f s') := by
        intro f
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
        simp only [↓reduceIte]
        rw [mul_right_comm]
        congr 1
        apply Finset.prod_congr rfl; intro s' hs'
        simp [(Finset.mem_erase.mp hs').1]
      change ∑ f : RowSample, (∏ s' : Fin L, sw (f s')) *
          (match f s with | none => (0 : ℝ) | some j => (C.indeg (C.outputs j) : ℝ)) = _
      simp_rw [hrew2]
      rw [← Fintype.prod_sum (f := fun (s' : Fin L) (o : Option (Fin n)) =>
        if s' = s then
          sw o * (match o with | none => (0 : ℝ) | some j => (C.indeg (C.outputs j) : ℝ))
        else sw o)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
      simp only [↓reduceIte]
      have hone2 : ∏ s' ∈ Finset.univ.erase s, ∑ o : Option (Fin n),
          (if s' = s then
            sw o * (match o with | none => (0 : ℝ) | some j => (C.indeg (C.outputs j) : ℝ))
          else sw o) = 1 := by
        apply Finset.prod_eq_one; intro s' hs'
        have hne := (Finset.mem_erase.mp hs').1
        simp only [hne, ↓reduceIte, sw]
        rw [Fintype.sum_option, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp; ring
      rw [hone2, mul_one, Fintype.sum_option]
      simp only [sw, mul_zero, zero_add, ← Finset.mul_sum]
    have hE_eq : pDist.expect rawWires =
        32 * (m : ℝ) * (L : ℝ) * ((1 / (2 * (n : ℝ))) * ∑ j : Fin n, (C.indeg (C.outputs j) : ℝ)) := by
      unfold rawWires
      rw [FinDist.expect_sum]
      calc ∑ q : Fin (32 * m), pDist.expect (fun F => ∑ s : Fin L,
              match F q s with | none => (0 : ℝ) | some j => (C.indeg (C.outputs j) : ℝ))
          = ∑ q : Fin (32 * m), ∑ s : Fin L, pDist.expect (fun F =>
              match F q s with | none => (0 : ℝ) | some j => (C.indeg (C.outputs j) : ℝ)) :=
            Finset.sum_congr rfl (fun q _ => FinDist.expect_sum _ _ _)
        _ = ∑ _q : Fin (32 * m), ∑ _s : Fin L,
              ((1 / (2 * (n : ℝ))) * ∑ j : Fin n, (C.indeg (C.outputs j) : ℝ)) :=
            Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun s _ => hstep_q q s))
        _ = 32 * (m : ℝ) * (L : ℝ) * ((1 / (2 * (n : ℝ))) * ∑ j : Fin n, (C.indeg (C.outputs j) : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hE_eq]
    have hsum_r : (∑ j : Fin n, (C.indeg (C.outputs j) : ℝ)) ≤ (w : ℝ) := by exact_mod_cast hsum_indeg
    have hmn_r : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_rpos).mpr (by exact_mod_cast hmn)
    calc 32 * (m : ℝ) * (L : ℝ) * ((1 / (2 * (n : ℝ))) * ∑ j : Fin n, (C.indeg (C.outputs j) : ℝ))
        = 16 * ((m : ℝ) / (n : ℝ)) * (L : ℝ) * ∑ j : Fin n, (C.indeg (C.outputs j) : ℝ) := by field_simp; ring
      _ ≤ 16 * 1 * (L : ℝ) * (w : ℝ) := by
          have h1 : 16 * ((m : ℝ) / (n : ℝ)) * (L : ℝ) ≤ 16 * 1 * (L : ℝ) := by
            have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
            nlinarith
          exact mul_le_mul h1 hsum_r (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)
      _ = 16 * (L : ℝ) * (w : ℝ) := by ring
  -- Probability of wire blowup (`> 80 * L * w`): `≤ 1 / 5` by Markov!
  have hprob_wire : pDist.prob (fun F => 80 * (L : ℝ) * (w : ℝ) < rawWires F) ≤ 1 / 5 := by
    by_cases hw0 : w = 0
    · subst hw0
      have hzero_raw : ∀ F : ProdSample, rawWires F = 0 := by
        intro F
        have hind0 : ∀ j : Fin n, C.indeg (C.outputs j) = 0 := by
          intro j
          have hle := Finset.single_le_sum (f := fun j => C.indeg (C.outputs j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        unfold rawWires
        apply Finset.sum_eq_zero; intro q _
        apply Finset.sum_eq_zero; intro s _
        cases F q s with | none => rfl | some j => simp [hind0 j]
      have hprob0 : pDist.prob (fun F => (80 : ℝ) * (L : ℝ) * (0 : Nat) < rawWires F) = 0 := by
        unfold FinDist.prob
        have hfilt : Finset.univ.filter (fun F : ProdSample => (80 : ℝ) * (L : ℝ) * (0 : Nat) < rawWires F) = ∅ := by
          ext F; simp [hzero_raw F]
        rw [hfilt]; simp
      rw [hprob0]; norm_num
    · have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw0
      have hthr_pos : (0 : ℝ) < 80 * (L : ℝ) * (w : ℝ) := by positivity
      have hmono : pDist.prob (fun F => 80 * (L : ℝ) * (w : ℝ) < rawWires F) ≤
          pDist.prob (fun F => 80 * (L : ℝ) * (w : ℝ) ≤ rawWires F) := by
        unfold FinDist.prob
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro F hF; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢; exact le_of_lt hF
        · intro F _ _; exact pDist.nonneg F
      have hraw_nn : ∀ F : ProdSample, 0 ≤ rawWires F := fun F =>
        Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun s _ => by
          cases F q s <;> positivity))
      have hmark := pDist.markov_ineq hraw_nn hthr_pos
      calc pDist.prob (fun F => 80 * (L : ℝ) * (w : ℝ) < rawWires F)
          ≤ pDist.prob (fun F => 80 * (L : ℝ) * (w : ℝ) ≤ rawWires F) := hmono
        _ ≤ pDist.expect rawWires / (80 * (L : ℝ) * (w : ℝ)) := hmark
        _ ≤ (16 * (L : ℝ) * (w : ℝ)) / (80 * (L : ℝ) * (w : ℝ)) :=
            div_le_div_of_nonneg_right hE_raw (le_of_lt hthr_pos)
        _ = 1 / 5 := by field_simp; ring
  -- Probability of code failure for each `x ∈ Good`: `≤ exp(-m)`, union bound `< 3 / 4`!
  let Good := (Finset.univ : Finset (Fin m → Bool)).filter (fun x => l ≤ hammingWeight x ∧ hammingWeight x ≤ u)
  have hGood_lt : Good.card < 2 ^ m := by
    have hnot : (fun _ : Fin m => false) ∉ Good := by
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hge; have hz : hammingWeight (fun _ : Fin m => false) = 0 := by simp [hammingWeight]
      omega
    have hss : Good ⊂ Finset.univ := Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr
      ⟨fun _ => false, Finset.mem_univ _, hnot⟩
    simpa [Finset.card_univ] using Finset.card_lt_card hss
  have hfail_x : ∀ x ∈ Good,
      pDist.prob (fun F => hammingWeight ((C.collapseTopLayer (mat F)).eval x) < 4 * m) ≤
        Real.exp (-(m : ℝ)) := by
    intro x hx
    have hxl := (Finset.mem_filter.mp hx).2.1
    have hxu := (Finset.mem_filter.mp hx).2.2
    let S := Finset.univ.filter (fun j : Fin n => C.eval x j = true)
    have hS_ge : Nat.ceil (α * (n : ℝ)) ≤ S.card := (hdet x hxl hxu).1
    -- For each `F` and `q`, `(C.collapseTopLayer (mat F)).eval x q = true` iff `|{s | F q s ∈ some S}|` is odd!
    let ev (f : RowSample) : Bool :=
      decide ((Finset.univ.filter (fun s : Fin L =>
        (match f s with | none => false | some j => decide (j ∈ S)) = true)).card % 2 = 1)
    have heval_eq : ∀ (F : ProdSample) (q : Fin (32 * m)),
        (C.collapseTopLayer (mat F)).eval x q = ev (F q) := by
      intro F q
      rw [XORCircuit.eval_eq_z2ToBool, XORCircuit.collapseTopLayer_evalZ2]
      have hsum_eq : (∑ j : Fin n, if mat F q j = true then C.evalZ2 (fun i => boolToZ2 (x i)) j else 0) =
          ∑ s : Fin L, boolToZ2 (match F q s with | none => false | some j => decide (j ∈ S)) := by
        calc ∑ j : Fin n, (if mat F q j = true then C.evalZ2 (fun i => boolToZ2 (x i)) j else 0)
            = ∑ j : Fin n, boolToZ2 (mat F q j) * C.evalZ2 (fun i => boolToZ2 (x i)) j :=
              Finset.sum_congr rfl (fun j _ => by cases mat F q j <;> simp [boolToZ2])
          _ = ∑ j : Fin n, (∑ s : Fin L, match F q s with
                | none => (0 : ZMod 2) | some v => if v = j then 1 else 0) *
                C.evalZ2 (fun i => boolToZ2 (x i)) j :=
              Finset.sum_congr rfl (fun j _ => by unfold mat; rw [boolToZ2_z2ToBool])
          _ = ∑ j : Fin n, ∑ s : Fin L, (match F q s with
                | none => (0 : ZMod 2) | some v => if v = j then 1 else 0) *
                C.evalZ2 (fun i => boolToZ2 (x i)) j :=
              Finset.sum_congr rfl (fun j _ => Finset.sum_mul _ _ _)
          _ = ∑ s : Fin L, ∑ j : Fin n, (match F q s with
                | none => (0 : ZMod 2) | some v => if v = j then 1 else 0) *
                C.evalZ2 (fun i => boolToZ2 (x i)) j := Finset.sum_comm
          _ = ∑ s : Fin L, boolToZ2 (match F q s with | none => false | some j => decide (j ∈ S)) := by
              apply Finset.sum_congr rfl; intro s _
              cases F q s with
              | none => simp [boolToZ2]
              | some v =>
                  have h1 : (∑ j : Fin n, (if v = j then (1 : ZMod 2) else 0) *
                      C.evalZ2 (fun i => boolToZ2 (x i)) j) =
                      ∑ j : Fin n, if j = v then C.evalZ2 (fun i => boolToZ2 (x i)) j else 0 :=
                    Finset.sum_congr rfl (fun j _ => by
                      if hj : j = v then subst hj; simp else simp [hj, Ne.symm hj])
                  rw [h1, Finset.sum_ite_eq' Finset.univ v]
                  simp only [Finset.mem_univ, ↓reduceIte, S, Finset.mem_filter, true_and,
                    XORCircuit.eval_eq_z2ToBool]
                  rcases z2_eq_zero_or_one (C.evalZ2 (fun i => boolToZ2 (x i)) v) with hz | ho
                  · rw [hz]; decide
                  · rw [ho]; decide
      rw [hsum_eq, z2ToBool_sum_eq_odd]
    have hpx_ge : (1 / 4 : ℝ) ≤ rDist.prob (fun f => ev f = true) := by
      have hp37 := proposition37_half_skip (L := L) hn_pos S
      have h2le : (2 : ℝ) ≤ ((S.card : ℝ) / (n : ℝ)) * (L : ℝ) := by
        have hα_le : α ≤ (S.card : ℝ) / (n : ℝ) := by
          rw [le_div_iff₀ hn_rpos]
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast hS_ge)
        calc (2 : ℝ) = α * (2 / α) := by field_simp
          _ ≤ ((S.card : ℝ) / (n : ℝ)) * (L : ℝ) :=
              mul_le_mul hα_le hL_ge (by positivity) (by positivity)
      have h14 := hp37.2.2 h2le
      have heq_prob : rDist.prob (fun f => ev f = true) =
          (halfSkipDist L n hn_pos).prob (fun f =>
            (Finset.univ.filter (fun i : Fin L =>
              (match f i with | none => false | some u => decide (u ∈ S)) = true)).card % 2 = 1) := by
        unfold rDist FinDist.prob
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ev, decide_eq_true_eq]
      rw [heq_prob]; exact h14
    let px : ℝ := rDist.prob (fun f => ev f = true)
    have hpx0 : 0 ≤ px := rDist.prob_nonneg _
    have hpx1 : px ≤ 1 := rDist.prob_le_one _
    let bDist := bernoulliProdIndepDist (32 * m) (fun _ => px) (fun _ => hpx0) (fun _ => hpx1)
    have hpush : pDist.prob (fun F => hammingWeight ((C.collapseTopLayer (mat F)).eval x) < 4 * m) =
        bDist.prob (fun ω => (Finset.univ.filter (fun q : Fin (32 * m) => ω q = true)).card < 4 * m) := by
      have hwt_ev : ∀ F : ProdSample, hammingWeight ((C.collapseTopLayer (mat F)).eval x) =
          (Finset.univ.filter (fun q : Fin (32 * m) => ev (F q) = true)).card := fun F => by
        unfold hammingWeight; congr 1; ext q; simp [heval_eq F q]
      simp_rw [hwt_ev]
      unfold FinDist.prob
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun F : ProdSample => fun q => ev (F q))
        (t := (Finset.univ : Finset (Fin (32 * m) → Bool)).filter (fun ω =>
          (Finset.univ.filter (fun q : Fin (32 * m) => ω q = true)).card < 4 * m))
        (fun F hF => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢; exact hF)]
      apply Finset.sum_congr rfl; intro ω hω
      have hfib : (Finset.univ.filter (fun F : ProdSample =>
          (Finset.univ.filter (fun q : Fin (32 * m) => ev (F q) = true)).card < 4 * m)).filter
          (fun F => (fun q => ev (F q)) = ω) =
          Finset.univ.filter (fun F : ProdSample => ∀ q : Fin (32 * m), ev (F q) = ω q) := by
        ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
        exact ⟨fun h => h.2, fun h => ⟨by
          have hfeq : Finset.univ.filter (fun q : Fin (32 * m) => ev (F q) = true) =
              Finset.univ.filter (fun q : Fin (32 * m) => ω q = true) := by ext q; simp [h q]
          rw [hfeq]; exact (Finset.mem_filter.mp hω).2, h⟩⟩
      rw [hfib]
      have hrew : ∑ F ∈ Finset.univ.filter (fun F : ProdSample => ∀ q : Fin (32 * m), ev (F q) = ω q),
          pDist.wt F =
          ∑ F : ProdSample, ∏ q : Fin (32 * m), if ev (F q) = ω q then rDist.wt (F q) else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro F _
        by_cases hall : ∀ q : Fin (32 * m), ev (F q) = ω q
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hall hn)]; dsimp only [pDist]
          apply Finset.prod_congr rfl; intro q _; simp [hall q]
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hall)]
          push Not at hall; rcases hall with ⟨q₀, hq₀⟩
          symm; exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])
      rw [hrew, ← Fintype.prod_sum (f := fun (q : Fin (32 * m)) (f : RowSample) =>
        if ev f = ω q then rDist.wt f else 0)]
      unfold bDist bernoulliProdIndepDist; simp only
      apply Finset.prod_congr rfl; intro q _
      rw [← Finset.sum_filter]
      cases hωq : ω q
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnot := rDist.prob_not (fun f => ev f = true)
        unfold px FinDist.prob at hnot ⊢
        have hfilt : Finset.univ.filter (fun f : RowSample => ev f = false) =
            Finset.univ.filter (fun f : RowSample => ¬ ev f = true) := by ext f; cases ev f <;> simp
        rw [hfilt]; linarith
      · simp only [↓reduceIte]; rfl
    rw [hpush]
    have hch := lemma35_chernoff_lower (M := 32 * m) (p := fun _ => px)
      (fun _ => hpx0) (fun _ => hpx1) (ε := 1 / 2) (by norm_num) (by norm_num)
    have hμ : (∑ _q : Fin (32 * m), px) = 32 * (m : ℝ) * px := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hμ_ge : 8 * (m : ℝ) ≤ 32 * (m : ℝ) * px := by nlinarith
    have hsub : bDist.prob (fun ω => (Finset.univ.filter (fun q : Fin (32 * m) => ω q = true)).card < 4 * m) ≤
        bDist.prob (fun ω => (∑ q : Fin (32 * m), if ω q = true then (1 : ℝ) else 0) ≤
          (1 - 1 / 2 : ℝ) * (∑ _q : Fin (32 * m), px)) := by
      unfold FinDist.prob
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hμ]
        have hlt : ((Finset.univ.filter (fun q : Fin (32 * m) => ω q = true)).card : ℝ) < 4 * (m : ℝ) := by
          exact_mod_cast hω
        linarith
      · intro ω _ _; exact bDist.nonneg ω
    have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * (∑ _q : Fin (32 * m), px) / 2)) ≤ Real.exp (-(m : ℝ)) := by
      apply Real.exp_le_exp.mpr; rw [hμ]; linarith
    exact hsub.trans ((hch.1.trans hch.2).trans hexp_le)
  -- Union bound: `Pr[wire blowup] + Pr[code fail] ≤ 1/5 + 3/4 = 19/20 < 1`!
  have hbad_lt1 : pDist.prob (fun F => 80 * (L : ℝ) * (w : ℝ) < rawWires F ∨
      ∃ x ∈ Good, hammingWeight ((C.collapseTopLayer (mat F)).eval x) < 4 * m) < 1 := by
    have h1 := pDist.prob_or_le (fun F => 80 * (L : ℝ) * (w : ℝ) < rawWires F)
      (fun F => ∃ x ∈ Good, hammingWeight ((C.collapseTopLayer (mat F)).eval x) < 4 * m)
    have h2 : pDist.prob (fun F => ∃ x ∈ Good,
        hammingWeight ((C.collapseTopLayer (mat F)).eval x) < 4 * m) ≤
        ∑ x ∈ Good, pDist.prob (fun F => hammingWeight ((C.collapseTopLayer (mat F)).eval x) < 4 * m) := by
      rw [FinDist.prob_eq_expect_ite]; simp_rw [FinDist.prob_eq_expect_ite]; rw [← FinDist.expect_sum]
      apply FinDist.expect_mono; intro F
      by_cases hex : ∃ x ∈ Good, hammingWeight ((C.collapseTopLayer (mat F)).eval x) < 4 * m
      · rcases hex with ⟨x₀, hx₀, hlt⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨x₀, hx₀, hlt⟩ hn)]
        calc (1 : ℝ) = (if hammingWeight ((C.collapseTopLayer (mat F)).eval x₀) < 4 * m then (1 : ℝ) else 0) := by
              simp [hlt]
          _ ≤ _ := Finset.single_le_sum (f := fun x =>
              if hammingWeight ((C.collapseTopLayer (mat F)).eval x) < 4 * m then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hx₀
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hex)]
        exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have hsum_code : ∑ x ∈ Good, pDist.prob (fun F =>
        hammingWeight ((C.collapseTopLayer (mat F)).eval x) < 4 * m) ≤ 3 / 4 := by
      have he83 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith
      have h2e : 2 / Real.exp 1 ≤ 3 / 4 := by
        rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
      have hpow : (2 / Real.exp 1) ^ m ≤ 3 / 4 := by
        have hle1 : (2 / Real.exp 1) ^ m ≤ (2 / Real.exp 1) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by linarith) hm
        exact hle1.trans (by simpa [pow_one] using h2e)
      have hGood_le : (Good.card : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast le_of_lt hGood_lt
      calc _ ≤ ∑ _x ∈ Good, Real.exp (-(m : ℝ)) := Finset.sum_le_sum hfail_x
        _ = (Good.card : ℝ) * Real.exp (-(m : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ m * Real.exp (-(m : ℝ)) := mul_le_mul_of_nonneg_right hGood_le (by positivity)
        _ = (2 / Real.exp 1) ^ m := by
            rw [div_pow, div_eq_mul_inv, Real.exp_neg, show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]
        _ ≤ 3 / 4 := hpow
    linarith
  have hex_good : ∃ F₀ : ProdSample, ¬ (80 * (L : ℝ) * (w : ℝ) < rawWires F₀ ∨
      ∃ x ∈ Good, hammingWeight ((C.collapseTopLayer (mat F₀)).eval x) < 4 * m) := by
    by_contra hno; push Not at hno
    have hprob1 : pDist.prob (fun F => 80 * (L : ℝ) * (w : ℝ) < rawWires F ∨
        ∃ x ∈ Good, hammingWeight ((C.collapseTopLayer (mat F)).eval x) < 4 * m) = 1 := by
      unfold FinDist.prob
      have hfilt : Finset.univ.filter (fun F : ProdSample => 80 * (L : ℝ) * (w : ℝ) < rawWires F ∨
          ∃ x ∈ Good, hammingWeight ((C.collapseTopLayer (mat F)).eval x) < 4 * m) = Finset.univ := by
        ext F; simp [hno F]
      rw [hfilt]; exact pDist.sum_one
    linarith
  rcases hex_good with ⟨F₀, hF₀⟩
  push Not at hF₀
  refine ⟨N + 32 * m, C.collapseTopLayer (mat F₀), XORCircuit.collapseTopLayer_hasDepth C _ hdep, ?_, ?_⟩
  · have hwc := XORCircuit.collapseTopLayer_wireCount_le C (mat F₀)
    have hwc_r : ((C.collapseTopLayer (mat F₀)).wireCount : ℝ) ≤
        (C.wireCount : ℝ) + ((∑ q : Fin (32 * m), ∑ j : Fin n,
          if mat F₀ q j = true then C.indeg (C.outputs j) else 0 : Nat) : ℝ) := by
      exact_mod_cast hwc
    have hcw_le : (C.wireCount : ℝ) ≤ (w : ℝ) := by exact_mod_cast hwire
    have htop := htop_le_raw F₀
    have h1 : (w : ℝ) ≤ (1 / α) * (w : ℝ) := by
      have : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
      nlinarith
    have h2 : 80 * (L : ℝ) * (w : ℝ) ≤ (240 / α) * (w : ℝ) := by
      have := mul_le_mul_of_nonneg_right hL_ub (Nat.cast_nonneg w)
      have h240 : (240 / α) * (w : ℝ) = 80 * ((3 / α) * (w : ℝ)) := by ring
      linarith
    have hsum241 : (1 / α) * (w : ℝ) + (240 / α) * (w : ℝ) = (241 / α) * (w : ℝ) := by ring
    linarith
  · intro x hxl hxu
    exact ⟨hF₀.2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl, hxu⟩), hammingWeight_le _⟩

/-- **Lemma 23 (Depth-1 Corollary):** For all `1 ≤ k ≤ m`, there exists a depth-`1`
`(m, 32 * m, ⌈m / k⌉, m, 4 * m, 32 * m)`-range detector with at most `241 * m * k` wires. -/
theorem lemma23_depth1_linear_k {m k : Nat} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
      C.HasDepth 1 ∧ C.wireCount ≤ 241 * m * k ∧
      C.IsRangeDetector (Nat.ceil ((m : ℝ) / (k : ℝ))) m (4 * m) (32 * m) := by
  have hm : 1 ≤ m := le_trans hk hkm
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hspec := XORCircuit.idCircuit_spec m
  have hl1 : 1 ≤ Nat.ceil ((m : ℝ) / (k : ℝ)) := by
    have hpos : (0 : ℝ) < (m : ℝ) / (k : ℝ) := div_pos (by exact_mod_cast hm) hk_rpos
    exact Nat.ceil_pos.mpr hpos
  have hdet_id : (XORCircuit.idCircuit m).IsRangeDetector
      (Nat.ceil ((m : ℝ) / (k : ℝ))) m (Nat.ceil ((1 / (k : ℝ)) * (m : ℝ))) m := by
    intro x hxl _
    have hev : (XORCircuit.idCircuit m).eval x = x := funext (fun j => hspec.2.2 x j)
    rw [hev, show (1 / (k : ℝ)) * (m : ℝ) = (m : ℝ) / (k : ℝ) by ring]
    exact ⟨hxl, hammingWeight_le x⟩
  obtain ⟨N', C', hdep', hwire', hdet'⟩ :=
    lemma23_depth_preserving_amp (α := 1 / (k : ℝ)) hm le_rfl (by positivity)
      (by rw [div_le_one hk_rpos]; exact_mod_cast hk) hl1 le_rfl
      (XORCircuit.idCircuit m) hspec.1 (le_of_eq hspec.2.1) hdet_id
  refine ⟨N', C', hdep', ?_, hdet'⟩
  have hnat_r : (C'.wireCount : ℝ) ≤ ((241 * m * k : Nat) : ℝ) := by
    have : (241 / (1 / (k : ℝ))) * (m : ℝ) = ((241 * m * k : Nat) : ℝ) := by
      push_cast; field_simp
    linarith
  exact_mod_cast hnat_r

/-- **Corollary 24 (Depth-2 Medium-Weight Range Detector, GKPV 2012/2013):**
For all `gkpvC0 ≤ k` and `k ^ 2 ≤ m`, setting `n = m / k` (`k ≤ n`), there exists a depth-`2`
`(m, 32 * n, ⌈m / k²⌉, ⌊m / k^{3/2}⌋, 4 * n, 32 * n)`-range detector with at most `250 * m` wires. -/
theorem corollary24_depth2_medium_weight {m k : Nat} (hk0 : gkpvC0 ≤ k) (hk2 : k ^ 2 ≤ m) :
    let n := m / k
    1 ≤ n ∧
    ∃ (N : Nat) (C : XORCircuit m (32 * n) N),
      C.HasDepth 2 ∧ C.wireCount ≤ 250 * m ∧
      C.IsRangeDetector (Nat.ceil ((m : ℝ) / (k : ℝ) ^ 2))
        (Nat.floor ((m : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ))) (4 * n) (32 * n) := by
  intro n
  have hk_pos : 1 ≤ k := le_trans (by unfold gkpvC0; omega) hk0
  have hkm : k ≤ m := le_trans (by nlinarith) hk2
  have hkn : k ≤ n := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [sq] using hk2)
  have hn1 : 1 ≤ n := le_trans hk_pos hkn
  refine ⟨hn1, ?_⟩
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast le_trans hk_pos hkm
  let r := Nat.ceil ((m : ℝ) / (k : ℝ) ^ 2)
  have hr1 : 1 ≤ r := Nat.ceil_pos.mpr (by positivity)
  have hr_ub : (r : ℝ) ≤ (m : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) := by
    have hlt : (r : ℝ) < (m : ℝ) / (k : ℝ) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hge1 : (1 : ℝ) ≤ (m : ℝ) / (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hk2
    have hsqrt_ge : (2 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      have : (4 : ℝ) ≤ (k : ℝ) := by
        have h4 : 4 ≤ k := le_trans (by unfold gkpvC0; omega) hk0
        exact_mod_cast h4
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt this
    have hk32 : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hk_rpos) (by norm_num)]; norm_num
    have h2 : 2 * ((m : ℝ) / (k : ℝ) ^ 2) ≤ (m : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) := by
      rw [hk32, show 2 * ((m : ℝ) / (k : ℝ) ^ 2) = 2 * (m : ℝ) / (k : ℝ) ^ 2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (le_of_lt hk_rpos)
      have hstep : 2 * (k : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  obtain ⟨N₁, C₁, hdep₁, hwire₁, hdet₁⟩ := lemma21_depth1_linear_detector hk0 hkm hr1 hr_ub
  obtain ⟨N₂, C₂, hdep₂, hwire₂, hdet₂⟩ := lemma23_depth1_linear_k hk_pos hkn
  refine ⟨N₁ + N₂, C₁.comp C₂, XORCircuit.comp_hasDepth C₁ C₂ hdep₁ hdep₂, ?_, ?_⟩
  · have hnk_le_m : n * k ≤ m := Nat.div_mul_le_self m k
    have hcw : (C₁.comp C₂).wireCount = C₁.wireCount + C₂.wireCount := XORCircuit.comp_wireCount C₁ C₂
    have h241 : 241 * n * k ≤ 241 * m := by nlinarith
    omega
  · intro x hxl hxu
    have hmid := hdet₁ x hxl hxu
    have hnk_le : Nat.ceil ((n : ℝ) / (k : ℝ)) ≤ r := by
      apply Nat.ceil_mono
      have hn_le : (n : ℝ) ≤ (m : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_rpos]; exact_mod_cast Nat.div_mul_le_self m k
      calc (n : ℝ) / (k : ℝ) ≤ ((m : ℝ) / (k : ℝ)) / (k : ℝ) :=
            div_le_div_of_nonneg_right hn_le (le_of_lt hk_rpos)
        _ = (m : ℝ) / (k : ℝ) ^ 2 := by rw [div_div, sq]
    have hout := hdet₂ (C₁.eval x) (le_trans hnk_le hmid.1) hmid.2
    have hev : (C₁.comp C₂).eval x = C₂.eval (C₁.eval x) :=
      funext (fun j => XORCircuit.comp_eval C₁ C₂ x j)
    rw [hev]; exact hout

/-- Monotonicity of `ceilLog2`. -/
theorem ceilLog2_mono {a b : Nat} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b :=
  Nat.clog_mono_right 2 h

/-- Subadditivity of `ceilLog2` under multiplication: `ceilLog2 (a * b) ≤ ceilLog2 a + ceilLog2 b`. -/
theorem ceilLog2_mul_le (a b : Nat) : ceilLog2 (a * b) ≤ ceilLog2 a + ceilLog2 b := by
  unfold ceilLog2
  apply (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by omega) a) (Nat.le_pow_clog (by omega) b)

/-- Power bound for `ceilLog2`: `ceilLog2 (a ^ k) ≤ k * ceilLog2 a`. -/
theorem ceilLog2_pow_le (a : Nat) : ∀ k : Nat, ceilLog2 (a ^ k) ≤ k * ceilLog2 a
  | 0 => by simp [ceilLog2]
  | k + 1 => by
      rw [pow_succ, Nat.add_mul, one_mul]
      exact (ceilLog2_mul_le (a ^ k) a).trans (Nat.add_le_add_right (ceilLog2_pow_le a k) _)

/-- For every `u ≥ 2 ^ 20`, `(3 * ceilLog2 u) ^ 3 < u`. -/
theorem three_mul_ceilLog2_cube_lt {u : Nat} (hu : 2 ^ 20 ≤ u) : (3 * ceilLog2 u) ^ 3 < u := by
  let L := ceilLog2 u
  have hL20 : 20 ≤ L := by
    have h1 := ceilLog2_mono hu
    have h2 : ceilLog2 (2 ^ 20) = 20 := by decide
    omega
  have hpow_lt : 2 ^ (L - 1) < u := by
    by_contra hle; push Not at hle
    have hclog : L ≤ L - 1 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hle
    omega
  have hcube_lt : ∀ n : Nat, 20 ≤ n → (3 * n) ^ 3 < 2 ^ (n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
        by_cases hk20 : 20 ≤ k
        · have hprev := ih hk20
          have hk1 : k - 1 + 1 = k := by omega
          have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
            conv_lhs => rw [← hk1]
            rw [pow_succ, Nat.mul_comm]
          have hstep : (3 * (k + 1)) ^ 3 ≤ 2 * (3 * k) ^ 3 := by
            have hk2 : 400 ≤ k ^ 2 := by nlinarith
            nlinarith
          simp only [Nat.add_sub_cancel]
          omega
        · have hk19 : k = 19 := by omega
          subst hk19; decide
  exact lt_trans (hcube_lt L hL20) hpow_lt

/-- Monotonicity of `iterStar f` whenever `f` is monotone and strictly decreasing on `m ≥ 2`. -/
theorem iterStar_mono {f : Nat → Nat} (hmono : ∀ a b, a ≤ b → f a ≤ f b)
    (hdec : ∀ m, 2 ≤ m → f m < m) : ∀ a b : Nat, a ≤ b → iterStar f a ≤ iterStar f b := by
  intro a b
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
      intro hab
      by_cases ha1 : a ≤ 1
      · have h0 : iterStar f a = 0 := by
          unfold iterStar
          cases ha_eq : a with
          | zero => rfl
          | succ k => simp [iterStarAux, show k + 1 ≤ 1 by omega]
        omega
      · have hb2 : 2 ≤ b := by omega
        rw [iterStar_unfold hdec (by omega : 2 ≤ a), iterStar_unfold hdec hb2]
        exact Nat.add_le_add_left (ih (f b) (hdec b hb2) (f a) (hmono a b hab)) 1

/-- Every level `k ≥ 1` of `gkpvLambda` is monotone in `n`. -/
theorem gkpvLambda_mono : ∀ k : Nat, 1 ≤ k → ∀ a b : Nat, a ≤ b → gkpvLambda k a ≤ gkpvLambda k b
  | 0, hk, _, _, _ => by omega
  | 1, _, a, b, h => ceilLog2_mono h
  | i + 2, _, a, b, h =>
      iterStar_mono (gkpvLambda_mono (i + 1) (by omega)) (gkpvLambda_lt (i + 1) (by omega)) a b h

/-- Every level `k ≥ 1` of `gkpvLambda` satisfies `gkpvLambda k n ≤ ceilLog2 n` for `n ≥ 2`. -/
theorem gkpvLambda_le_ceilLog2 : ∀ k : Nat, 1 ≤ k → ∀ n : Nat, 2 ≤ n → gkpvLambda k n ≤ ceilLog2 n
  | 0, hk, _, _ => by omega
  | 1, _, _, _ => le_rfl
  | i + 2, _, n, hn => by
      -- For `i + 2 ≥ 2`, `iterStar (gkpvLambda (i + 1)) n ≤ iterStar ceilLog2 n ≤ ceilLog2 n`!
      have hle_star : ∀ m : Nat, iterStar (gkpvLambda (i + 1)) m ≤ ceilLog2 m := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
            by_cases hm1 : m ≤ 1
            · cases m with
              | zero => rfl
              | succ r => unfold iterStar; simp [iterStarAux, show r + 1 ≤ 1 by omega]
            · rw [iterStar_unfold (gkpvLambda_lt (i + 1) (by omega)) (by omega)]
              have hfm_le : gkpvLambda (i + 1) m ≤ ceilLog2 m :=
                gkpvLambda_le_ceilLog2 (i + 1) (by omega) m (by omega)
              have hfm_lt : gkpvLambda (i + 1) m < m := gkpvLambda_lt (i + 1) (by omega) m (by omega)
              have hrec := ih (gkpvLambda (i + 1) m) hfm_lt
              have hclog_le : ceilLog2 (gkpvLambda (i + 1) m) ≤ ceilLog2 (ceilLog2 m) :=
                ceilLog2_mono hfm_le
              by_cases hc2 : 2 ≤ ceilLog2 m
              · have hlt := ceilLog2_lt hc2; omega
              · have hc1 : ceilLog2 m = 1 := by
                  have hpos : 1 ≤ ceilLog2 m := by
                    have := ceilLog2_mono (by omega : 2 ≤ m)
                    have h2 : ceilLog2 2 = 1 := by decide
                    omega
                  omega
                have hfm1 : gkpvLambda (i + 1) m ≤ 1 := by omega
                have hz : iterStar (gkpvLambda (i + 1)) (gkpvLambda (i + 1) m) = 0 := by
                  unfold iterStar
                  cases hq : gkpvLambda (i + 1) m with
                  | zero => rfl
                  | succ r => simp [iterStarAux, show r + 1 ≤ 1 by omega]
                omega
      exact hle_star n

/-- Every level `k ≥ 1` of `gkpvLambda` is unbounded. -/
theorem gkpvLambda_unbounded : ∀ k : Nat, 1 ≤ k → ∀ B : Nat, ∃ a : Nat, B < gkpvLambda k a
  | 0, hk, _ => by omega
  | 1, _, B => by
      refine ⟨2 ^ (B + 1), ?_⟩
      have h : ceilLog2 (2 ^ (B + 1)) = B + 1 := by unfold ceilLog2; exact Nat.clog_pow 2 (B + 1) (by omega)
      show B < ceilLog2 (2 ^ (B + 1)); omega
  | i + 2, _, B => by
      classical
      have ih := gkpvLambda_unbounded (i + 1) (by omega)
      -- Build tower `T 0 = 2`, `T (j + 1) = max 2 (witness with gkpvLambda (i + 1) > T j)`.
      let step (x : Nat) : Nat := max 2 (ih x).choose
      let T : Nat → Nat := fun j => Nat.rec 2 (fun _ prev => step prev) j
      have hT_ge : ∀ j : Nat, j ≤ gkpvLambda (i + 2) (T j) := by
        intro j
        induction j with
        | zero => exact Nat.zero_le _
        | succ j ihj =>
            have hT2 : 2 ≤ T (j + 1) := le_max_left 2 _
            change j + 1 ≤ iterStar (gkpvLambda (i + 1)) (T (j + 1))
            rw [iterStar_unfold (gkpvLambda_lt (i + 1) (by omega)) hT2]
            have hgt : T j < gkpvLambda (i + 1) (T (j + 1)) := by
              have hspec := (ih (T j)).choose_spec
              have hle := gkpvLambda_mono (i + 1) (by omega) _ _ (le_max_right 2 (ih (T j)).choose)
              exact lt_of_lt_of_le hspec hle
            have hmono := iterStar_mono (gkpvLambda_mono (i + 1) (by omega))
              (gkpvLambda_lt (i + 1) (by omega)) (T j) (gkpvLambda (i + 1) (T (j + 1))) (le_of_lt hgt)
            change j ≤ iterStar (gkpvLambda (i + 1)) (T j) at ihj
            omega
      exact ⟨T (B + 1), lt_of_lt_of_le (Nat.lt_succ_self B) (hT_ge (B + 1))⟩

/-- Volume bound for the Hamming ball of radius `u` (`1 ≤ u ≤ m`):
`∑ ℓ ∈ Finset.Icc 1 u, Nat.choose m ℓ ≤ (Real.exp 1 * m / u) ^ u`. -/
theorem sum_choose_ball_le {m u : Nat} (hu1 : 1 ≤ u) (hum : u ≤ m) :
    (∑ ℓ ∈ Finset.Icc 1 u, (Nat.choose m ℓ : ℝ)) ≤ (Real.exp 1 * (m : ℝ) / (u : ℝ)) ^ u := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast le_trans hu1 hum
  have hq_le1 : (u : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hum)
  have h1 : ((u : ℝ) / (m : ℝ)) ^ u * ∑ ℓ ∈ Finset.Icc 1 u, (Nat.choose m ℓ : ℝ) ≤
      (1 + (u : ℝ) / (m : ℝ)) ^ m := by
    rw [Finset.mul_sum]
    calc ∑ ℓ ∈ Finset.Icc 1 u, ((u : ℝ) / (m : ℝ)) ^ u * (Nat.choose m ℓ : ℝ)
        ≤ ∑ ℓ ∈ Finset.Icc 1 u, ((u : ℝ) / (m : ℝ)) ^ ℓ * (Nat.choose m ℓ : ℝ) := by
          apply Finset.sum_le_sum; intro ℓ hℓ
          have hℓu : ℓ ≤ u := (Finset.mem_Icc.mp hℓ).2
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by positivity) hq_le1 hℓu) (Nat.cast_nonneg _)
      _ ≤ ∑ ℓ ∈ Finset.range (m + 1), ((u : ℝ) / (m : ℝ)) ^ ℓ * (1 : ℝ) ^ (m - ℓ) * (Nat.choose m ℓ : ℝ) := by
          have hsub : Finset.Icc 1 u ⊆ Finset.range (m + 1) := by
            intro ℓ hℓ; rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hℓ).2; omega
          have heq : ∑ ℓ ∈ Finset.Icc 1 u, ((u : ℝ) / (m : ℝ)) ^ ℓ * (Nat.choose m ℓ : ℝ) =
              ∑ ℓ ∈ Finset.Icc 1 u, ((u : ℝ) / (m : ℝ)) ^ ℓ * (1 : ℝ) ^ (m - ℓ) * (Nat.choose m ℓ : ℝ) :=
            Finset.sum_congr rfl (fun _ _ => by simp)
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ((u : ℝ) / (m : ℝ) + 1) ^ m := (add_pow _ _ _).symm
      _ = (1 + (u : ℝ) / (m : ℝ)) ^ m := by rw [add_comm]
  have h2 : (1 + (u : ℝ) / (m : ℝ)) ^ m ≤ (Real.exp 1) ^ u := by
    calc (1 + (u : ℝ) / (m : ℝ)) ^ m
        ≤ (Real.exp ((u : ℝ) / (m : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((u : ℝ) / (m : ℝ))]) m
      _ = Real.exp ((m : ℝ) * ((u : ℝ) / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp ((u : ℝ) * 1) := by congr 1; field_simp
      _ = (Real.exp 1) ^ u := Real.exp_nat_mul 1 u
  have h3 := h1.trans h2
  have hrew : (Real.exp 1 * (m : ℝ) / (u : ℝ)) ^ u = (Real.exp 1) ^ u * ((m : ℝ) / (u : ℝ)) ^ u := by
    rw [mul_div_assoc, mul_pow]
  rw [hrew]
  have hmul := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ ((m : ℝ) / (u : ℝ)) ^ u)
  have hcancel : ((u : ℝ) / (m : ℝ)) ^ u * ((m : ℝ) / (u : ℝ)) ^ u = 1 := by
    rw [← mul_pow]; have : ((u : ℝ) / (m : ℝ)) * ((m : ℝ) / (u : ℝ)) = 1 := by field_simp
    rw [this, one_pow]
  calc ∑ ℓ ∈ Finset.Icc 1 u, (Nat.choose m ℓ : ℝ)
      = ((u : ℝ) / (m : ℝ)) ^ u * (∑ ℓ ∈ Finset.Icc 1 u, (Nat.choose m ℓ : ℝ)) *
          ((m : ℝ) / (u : ℝ)) ^ u := by
        calc ∑ ℓ ∈ Finset.Icc 1 u, (Nat.choose m ℓ : ℝ)
            = (((u : ℝ) / (m : ℝ)) ^ u * ((m : ℝ) / (u : ℝ)) ^ u) *
                ∑ ℓ ∈ Finset.Icc 1 u, (Nat.choose m ℓ : ℝ) := by rw [hcancel, one_mul]
          _ = _ := by ring
    _ ≤ (Real.exp 1) ^ u * ((m : ℝ) / (u : ℝ)) ^ u := hmul

/-- Depth-1 single-band range detector (building block for **Lemma 26**): for `1 ≤ k ≤ m`,
taking `n = 32 * ⌈m / k⌉ * (ceilLog2 k + 5)` outputs each sampling `4 * k` half-skip input bits
gives a depth-`1` `(m, n, ⌈m / (2 k)⌉, ⌊m / k⌋, ⌈n / 8⌉, n)`-range detector with at most
`256 * m * (ceilLog2 k + 5)` wires. -/
theorem depth1_weight_band_detector {m k : Nat} (hk : 1 ≤ k) (hkm : k ≤ m) :
    let n := 32 * Nat.ceil ((m : ℝ) / (k : ℝ)) * (ceilLog2 k + 5)
    1 ≤ n ∧
    ∃ (N : Nat) (C : XORCircuit m n N),
      C.HasDepth 1 ∧ C.wireCount ≤ 256 * m * (ceilLog2 k + 5) ∧
      C.IsRangeDetector (Nat.ceil ((m : ℝ) / (2 * (k : ℝ)))) (m / k) (n / 8) n := by
  classical
  intro n
  have hm : 1 ≤ m := le_trans hk hkm
  have hm_pos : 0 < m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hceil_pos : 1 ≤ Nat.ceil ((m : ℝ) / (k : ℝ)) := Nat.ceil_pos.mpr (by positivity)
  have hn1 : 1 ≤ n := by
    have : 32 * 1 * 5 ≤ n := by
      unfold n; exact Nat.mul_le_mul (Nat.mul_le_mul_left 32 hceil_pos) (by omega)
    omega
  refine ⟨hn1, ?_⟩
  let L : Nat := 4 * k
  let RowSample := Fin L → Option (Fin m)
  let rDist : FinDist RowSample := halfSkipDist L m hm_pos
  let ProdSample := Fin n → RowSample
  let pDist : FinDist ProdSample :=
    { wt := fun F => ∏ q : Fin n, rDist.wt (F q)
      nonneg := fun F => Finset.prod_nonneg (fun q _ => rDist.nonneg (F q))
      sum_one := by
        rw [← Fintype.prod_sum (f := fun (_q : Fin n) (f : RowSample) => rDist.wt f)]
        apply Finset.prod_eq_one; intro _ _; exact rDist.sum_one }
  let mat (F : ProdSample) (q : Fin n) (i : Fin m) : Bool :=
    z2ToBool (∑ s : Fin L, match F q s with | none => 0 | some v => if v = i then 1 else 0)
  have hrow_deg : ∀ (F : ProdSample) (q : Fin n),
      (Finset.univ.filter (fun i : Fin m => mat F q i = true)).card ≤ L := by
    intro F q
    let S := (Finset.univ : Finset (Fin L)).biUnion (fun s =>
      match F q s with | none => (∅ : Finset (Fin m)) | some v => {v})
    have hsub : Finset.univ.filter (fun i : Fin m => mat F q i = true) ⊆ S := by
      intro i hi
      have htrue := (Finset.mem_filter.mp hi).2
      by_contra hnot
      have hz : (∑ s : Fin L, match F q s with
          | none => (0 : ZMod 2) | some v => if v = i then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun s _ => by
          cases hfs : F q s with
          | none => rfl
          | some v =>
              have hne : v ≠ i := by
                intro heq; subst heq
                exact hnot (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, by simp [hfs]⟩)
              simp [hne])
      simp [mat, hz, z2ToBool] at htrue
    calc _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ ∑ s : Fin L, (match F q s with | none => (∅ : Finset (Fin m)) | some v => {v}).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s : Fin L, 1 := Finset.sum_le_sum
          (f := fun s => (match F q s with | none => (∅ : Finset (Fin m)) | some v => {v}).card)
          (fun s _ => by cases F q s <;> simp)
      _ = L := by simp [Finset.sum_const, smul_eq_mul]
  let Band := (Finset.univ : Finset (Fin m → Bool)).filter
    (fun x => Nat.ceil ((m : ℝ) / (2 * (k : ℝ))) ≤ hammingWeight x ∧ hammingWeight x ≤ m / k)
  have hfail_x : ∀ x ∈ Band,
      pDist.prob (fun F => hammingWeight ((XORCircuit.ofBipartite (mat F)).eval x) < n / 8) ≤
        Real.exp (-((n : ℝ) / 32)) := by
    intro x hx
    have hxl := (Finset.mem_filter.mp hx).2.1
    let S := Finset.univ.filter (fun i : Fin m => x i = true)
    let ev (f : RowSample) : Bool :=
      decide ((Finset.univ.filter (fun s : Fin L =>
        (match f s with | none => false | some i => decide (i ∈ S)) = true)).card % 2 = 1)
    have heval_eq : ∀ (F : ProdSample) (q : Fin n),
        (XORCircuit.ofBipartite (mat F)).eval x q = ev (F q) := by
      intro F q
      rw [XORCircuit.eval_eq_z2ToBool, XORCircuit.ofBipartite_evalZ2]
      have hsum_eq : (∑ i : Fin m, if mat F q i = true then boolToZ2 (x i) else 0) =
          ∑ s : Fin L, boolToZ2 (match F q s with | none => false | some i => decide (i ∈ S)) := by
        calc _ = ∑ i : Fin m, boolToZ2 (mat F q i) * boolToZ2 (x i) :=
              Finset.sum_congr rfl (fun i _ => by cases mat F q i <;> simp [boolToZ2])
          _ = ∑ i : Fin m, (∑ s : Fin L, match F q s with
                | none => (0 : ZMod 2) | some v => if v = i then 1 else 0) * boolToZ2 (x i) :=
              Finset.sum_congr rfl (fun i _ => by unfold mat; rw [boolToZ2_z2ToBool])
          _ = ∑ i : Fin m, ∑ s : Fin L, (match F q s with
                | none => (0 : ZMod 2) | some v => if v = i then 1 else 0) * boolToZ2 (x i) :=
              Finset.sum_congr rfl (fun i _ => Finset.sum_mul _ _ _)
          _ = ∑ s : Fin L, ∑ i : Fin m, (match F q s with
                | none => (0 : ZMod 2) | some v => if v = i then 1 else 0) * boolToZ2 (x i) := Finset.sum_comm
          _ = ∑ s : Fin L, boolToZ2 (match F q s with | none => false | some i => decide (i ∈ S)) := by
              apply Finset.sum_congr rfl; intro s _
              cases F q s with
              | none => simp [boolToZ2]
              | some v =>
                  have h1 : (∑ i : Fin m, (if v = i then (1 : ZMod 2) else 0) * boolToZ2 (x i)) =
                      ∑ i : Fin m, if i = v then boolToZ2 (x i) else 0 :=
                    Finset.sum_congr rfl (fun i _ => by
                      if hi : i = v then subst hi; simp else simp [hi, Ne.symm hi])
                  rw [h1, Finset.sum_ite_eq' Finset.univ v]
                  simp only [Finset.mem_univ, ↓reduceIte, S, Finset.mem_filter, true_and]
                  cases x v <;> simp [boolToZ2]
      rw [hsum_eq, z2ToBool_sum_eq_odd]
    let px : ℝ := rDist.prob (fun f => ev f = true)
    have hpx_ge : (1 / 4 : ℝ) ≤ px := by
      have hp37 := proposition37_half_skip (L := L) hm_pos S
      have h2le : (2 : ℝ) ≤ ((S.card : ℝ) / (m : ℝ)) * (L : ℝ) := by
        have hS_ge : (m : ℝ) / (2 * (k : ℝ)) ≤ (S.card : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast hxl)
        have hL_eq : (L : ℝ) = 4 * (k : ℝ) := by unfold L; push_cast; ring
        rw [hL_eq]
        have h1 : ((m : ℝ) / (2 * (k : ℝ))) / (m : ℝ) * (4 * (k : ℝ)) = 2 := by field_simp; ring
        calc (2 : ℝ) = ((m : ℝ) / (2 * (k : ℝ))) / (m : ℝ) * (4 * (k : ℝ)) := h1.symm
          _ ≤ ((S.card : ℝ) / (m : ℝ)) * (4 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hS_ge (le_of_lt hm_rpos)) (by positivity)
      have h14 := hp37.2.2 h2le
      have heq_prob : px =
          (halfSkipDist L m hm_pos).prob (fun f =>
            (Finset.univ.filter (fun i : Fin L =>
              (match f i with | none => false | some u => decide (u ∈ S)) = true)).card % 2 = 1) := by
        unfold px rDist FinDist.prob
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ev, decide_eq_true_eq]
      rw [heq_prob]; exact h14
    have hpx0 : 0 ≤ px := rDist.prob_nonneg _
    have hpx1 : px ≤ 1 := rDist.prob_le_one _
    let bDist := bernoulliProdIndepDist n (fun _ => px) (fun _ => hpx0) (fun _ => hpx1)
    have hpush : pDist.prob (fun F => hammingWeight ((XORCircuit.ofBipartite (mat F)).eval x) < n / 8) =
        bDist.prob (fun ω => (Finset.univ.filter (fun q : Fin n => ω q = true)).card < n / 8) := by
      have hwt_ev : ∀ F : ProdSample, hammingWeight ((XORCircuit.ofBipartite (mat F)).eval x) =
          (Finset.univ.filter (fun q : Fin n => ev (F q) = true)).card := fun F => by
        unfold hammingWeight; congr 1; ext q; simp [heval_eq F q]
      simp_rw [hwt_ev]
      unfold FinDist.prob
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun F : ProdSample => fun q => ev (F q))
        (t := (Finset.univ : Finset (Fin n → Bool)).filter (fun ω =>
          (Finset.univ.filter (fun q : Fin n => ω q = true)).card < n / 8))
        (fun F hF => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢; exact hF)]
      apply Finset.sum_congr rfl; intro ω hω
      have hfib : (Finset.univ.filter (fun F : ProdSample =>
          (Finset.univ.filter (fun q : Fin n => ev (F q) = true)).card < n / 8)).filter
          (fun F => (fun q => ev (F q)) = ω) =
          Finset.univ.filter (fun F : ProdSample => ∀ q : Fin n, ev (F q) = ω q) := by
        ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
        exact ⟨fun h => h.2, fun h => ⟨by
          have hfeq : Finset.univ.filter (fun q : Fin n => ev (F q) = true) =
              Finset.univ.filter (fun q : Fin n => ω q = true) := by ext q; simp [h q]
          rw [hfeq]; exact (Finset.mem_filter.mp hω).2, h⟩⟩
      rw [hfib]
      have hrew : ∑ F ∈ Finset.univ.filter (fun F : ProdSample => ∀ q : Fin n, ev (F q) = ω q),
          pDist.wt F =
          ∑ F : ProdSample, ∏ q : Fin n, if ev (F q) = ω q then rDist.wt (F q) else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro F _
        by_cases hall : ∀ q : Fin n, ev (F q) = ω q
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hall hn)]; dsimp only [pDist]
          apply Finset.prod_congr rfl; intro q _; simp [hall q]
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hall)]
          push Not at hall; rcases hall with ⟨q₀, hq₀⟩
          symm; exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])
      rw [hrew, ← Fintype.prod_sum (f := fun (q : Fin n) (f : RowSample) =>
        if ev f = ω q then rDist.wt f else 0)]
      unfold bDist bernoulliProdIndepDist; simp only
      apply Finset.prod_congr rfl; intro q _
      rw [← Finset.sum_filter]
      cases hωq : ω q
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnot := rDist.prob_not (fun f => ev f = true)
        unfold px FinDist.prob at hnot ⊢
        have hfilt : Finset.univ.filter (fun f : RowSample => ev f = false) =
            Finset.univ.filter (fun f : RowSample => ¬ ev f = true) := by ext f; cases ev f <;> simp
        rw [hfilt]; linarith
      · simp only [↓reduceIte]; rfl
    rw [hpush]
    have hch := lemma35_chernoff_lower (M := n) (p := fun _ => px)
      (fun _ => hpx0) (fun _ => hpx1) (ε := 1 / 2) (by norm_num) (by norm_num)
    have hμ : (∑ _q : Fin n, px) = (n : ℝ) * px := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsub : bDist.prob (fun ω => (Finset.univ.filter (fun q : Fin n => ω q = true)).card < n / 8) ≤
        bDist.prob (fun ω => (∑ q : Fin n, if ω q = true then (1 : ℝ) else 0) ≤
          (1 - 1 / 2 : ℝ) * (∑ _q : Fin n, px)) := by
      unfold FinDist.prob
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hμ]
        have hlt : ((Finset.univ.filter (fun q : Fin n => ω q = true)).card : ℝ) < ((n / 8 : Nat) : ℝ) := by
          exact_mod_cast hω
        have hdiv : ((n / 8 : Nat) : ℝ) ≤ (n : ℝ) / 8 := by
          rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 8
        nlinarith
      · intro ω _ _; exact bDist.nonneg ω
    have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * (∑ _q : Fin n, px) / 2)) ≤ Real.exp (-((n : ℝ) / 32)) := by
      apply Real.exp_le_exp.mpr; rw [hμ]; nlinarith
    exact hsub.trans ((hch.1.trans hch.2).trans hexp_le)
  -- Union bound over `Band`: `|Band| ≤ (2 * e * k)^{m / k} < exp(n / 32)`.
  have hbad_lt1 : pDist.prob (fun F => ∃ x ∈ Band,
      hammingWeight ((XORCircuit.ofBipartite (mat F)).eval x) < n / 8) < 1 := by
    have hu1 : 1 ≤ m / k := Nat.div_pos hkm (by omega)
    have hum : m / k ≤ m := Nat.div_le_self m k
    have hBand_card : (Band.card : ℝ) ≤ (2 * Real.exp 1 * (k : ℝ)) ^ (m / k) := by
      -- Map each `x ∈ Band` injectively to its support `S_x` of size `∈ Icc 1 (m / k)`.
      have hcard_nat : Band.card ≤ ∑ ℓ ∈ Finset.Icc 1 (m / k), Nat.choose m ℓ := by
        let bigU := (Finset.Icc 1 (m / k)).biUnion (fun ℓ => (Finset.univ : Finset (Fin m)).powersetCard ℓ)
        have hinj : Band.card ≤ bigU.card := by
          have heq : Band.card = (Band.image (fun x => Finset.univ.filter (fun i : Fin m => x i = true))).card :=
            (Finset.card_image_of_injective Band (fun x₁ x₂ h => by
              funext i
              have hi := Finset.ext_iff.mp h i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all)).symm
          rw [heq]
          apply Finset.card_le_card
          intro S hS
          rcases Finset.mem_image.mp hS with ⟨x, hx, rfl⟩
          have hxl := (Finset.mem_filter.mp hx).2.1
          have hxu := (Finset.mem_filter.mp hx).2.2
          have h1_le : 1 ≤ (Finset.univ.filter (fun i : Fin m => x i = true)).card := by
            have hc1 : 1 ≤ Nat.ceil ((m : ℝ) / (2 * (k : ℝ))) := Nat.ceil_pos.mpr (by positivity)
            exact le_trans hc1 hxl
          exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_Icc.mpr ⟨h1_le, hxu⟩,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
        calc Band.card ≤ bigU.card := hinj
          _ ≤ ∑ ℓ ∈ Finset.Icc 1 (m / k), ((Finset.univ : Finset (Fin m)).powersetCard ℓ).card :=
              Finset.card_biUnion_le
          _ = ∑ ℓ ∈ Finset.Icc 1 (m / k), Nat.choose m ℓ :=
              Finset.sum_congr rfl (fun ℓ _ => by simp [Finset.card_powersetCard])
      have hcard_r : (Band.card : ℝ) ≤ ∑ ℓ ∈ Finset.Icc 1 (m / k), (Nat.choose m ℓ : ℝ) := by
        exact_mod_cast hcard_nat
      have hball := sum_choose_ball_le hu1 hum
      have hdiv_le : (m : ℝ) / ((m / k : Nat) : ℝ) ≤ 2 * (k : ℝ) := by
        have hlb := div_two_mul_le_nat_div hk hkm
        have hu_rpos : (0 : ℝ) < ((m / k : Nat) : ℝ) := by exact_mod_cast hu1
        rw [div_le_iff₀ hu_rpos]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp hlb
        linarith
      have hbase : Real.exp 1 * (m : ℝ) / ((m / k : Nat) : ℝ) ≤ 2 * Real.exp 1 * (k : ℝ) := by
        rw [mul_div_assoc]
        calc Real.exp 1 * ((m : ℝ) / ((m / k : Nat) : ℝ))
            ≤ Real.exp 1 * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
          _ = 2 * Real.exp 1 * (k : ℝ) := by ring
      exact hcard_r.trans (hball.trans (pow_le_pow_left₀ (by positivity) hbase (m / k)))
    have hlog_k : (2 * Real.exp 1 * (k : ℝ)) ≤ Real.exp ((ceilLog2 k : ℝ) + 3) := by
      have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ (ceilLog2 k) := by
        exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) k
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2k : (2 : ℝ) ^ (ceilLog2 k) ≤ Real.exp (ceilLog2 k : ℝ) := by
        calc (2 : ℝ) ^ (ceilLog2 k) ≤ (Real.exp 1) ^ (ceilLog2 k) :=
              pow_le_pow_left₀ (by norm_num) h2_le_e (ceilLog2 k)
          _ = Real.exp ((ceilLog2 k : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
          _ = Real.exp (ceilLog2 k : ℝ) := by ring_nf
      have h2e_le : 2 * Real.exp 1 ≤ Real.exp 3 := by
        have h1 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        calc 2 * Real.exp 1 ≤ Real.exp 2 * Real.exp 1 := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = Real.exp 3 := by rw [← Real.exp_add]; norm_num
      calc 2 * Real.exp 1 * (k : ℝ)
          ≤ Real.exp 3 * Real.exp (ceilLog2 k : ℝ) :=
            mul_le_mul h2e_le (hk_pow.trans h2k) (by positivity) (by positivity)
        _ = Real.exp ((ceilLog2 k : ℝ) + 3) := by rw [← Real.exp_add]; ring_nf
    have hprod_lt1 : (Band.card : ℝ) * Real.exp (-((n : ℝ) / 32)) < 1 := by
      have hBand_exp : (Band.card : ℝ) ≤ Real.exp (((m / k : Nat) : ℝ) * ((ceilLog2 k : ℝ) + 3)) := by
        calc (Band.card : ℝ) ≤ (2 * Real.exp 1 * (k : ℝ)) ^ (m / k) := hBand_card
          _ ≤ (Real.exp ((ceilLog2 k : ℝ) + 3)) ^ (m / k) :=
              pow_le_pow_left₀ (by positivity) hlog_k (m / k)
          _ = Real.exp (((m / k : Nat) : ℝ) * ((ceilLog2 k : ℝ) + 3)) := (Real.exp_nat_mul _ _).symm
      have hn32_ge : (((m / k : Nat) : ℝ) * ((ceilLog2 k : ℝ) + 5)) ≤ (n : ℝ) / 32 := by
        have hdiv_le_ceil : ((m / k : Nat) : ℝ) ≤ (Nat.ceil ((m : ℝ) / (k : ℝ)) : ℝ) := by
          have h1 : ((m / k : Nat) : ℝ) ≤ (m : ℝ) / (k : ℝ) := by
            rw [le_div_iff₀ hk_rpos]; exact_mod_cast Nat.div_mul_le_self m k
          exact h1.trans (Nat.le_ceil _)
        have hn_eq : (n : ℝ) / 32 = (Nat.ceil ((m : ℝ) / (k : ℝ)) : ℝ) * ((ceilLog2 k : ℝ) + 5) := by
          unfold n; push_cast; ring
        rw [hn_eq]
        exact mul_le_mul_of_nonneg_right hdiv_le_ceil (by positivity)
      have hu_rpos : (0 : ℝ) < ((m / k : Nat) : ℝ) := by exact_mod_cast hu1
      calc (Band.card : ℝ) * Real.exp (-((n : ℝ) / 32))
          ≤ Real.exp (((m / k : Nat) : ℝ) * ((ceilLog2 k : ℝ) + 3)) * Real.exp (-((n : ℝ) / 32)) :=
            mul_le_mul_of_nonneg_right hBand_exp (by positivity)
        _ = Real.exp (((m / k : Nat) : ℝ) * ((ceilLog2 k : ℝ) + 3) - (n : ℝ) / 32) := by
            rw [← Real.exp_add]; ring_nf
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
        _ = 1 := Real.exp_zero
    have hunion : pDist.prob (fun F => ∃ x ∈ Band,
        hammingWeight ((XORCircuit.ofBipartite (mat F)).eval x) < n / 8) ≤
        ∑ x ∈ Band, pDist.prob (fun F => hammingWeight ((XORCircuit.ofBipartite (mat F)).eval x) < n / 8) := by
      rw [FinDist.prob_eq_expect_ite]; simp_rw [FinDist.prob_eq_expect_ite]; rw [← FinDist.expect_sum]
      apply FinDist.expect_mono; intro F
      by_cases hex : ∃ x ∈ Band, hammingWeight ((XORCircuit.ofBipartite (mat F)).eval x) < n / 8
      · rcases hex with ⟨x₀, hx₀, hlt⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨x₀, hx₀, hlt⟩ hn)]
        calc (1 : ℝ) = (if hammingWeight ((XORCircuit.ofBipartite (mat F)).eval x₀) < n / 8 then (1 : ℝ) else 0) := by
              simp [hlt]
          _ ≤ _ := Finset.single_le_sum (f := fun x =>
              if hammingWeight ((XORCircuit.ofBipartite (mat F)).eval x) < n / 8 then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hx₀
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hex)]
        exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have hsum_le : ∑ x ∈ Band, pDist.prob (fun F =>
        hammingWeight ((XORCircuit.ofBipartite (mat F)).eval x) < n / 8) ≤
        (Band.card : ℝ) * Real.exp (-((n : ℝ) / 32)) := by
      calc _ ≤ ∑ _x ∈ Band, Real.exp (-((n : ℝ) / 32)) := Finset.sum_le_sum hfail_x
        _ = (Band.card : ℝ) * Real.exp (-((n : ℝ) / 32)) := by simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hex_good : ∃ F₀ : ProdSample, ¬ ∃ x ∈ Band,
      hammingWeight ((XORCircuit.ofBipartite (mat F₀)).eval x) < n / 8 := by
    by_contra hno; push Not at hno
    have hprob1 : pDist.prob (fun F => ∃ x ∈ Band,
        hammingWeight ((XORCircuit.ofBipartite (mat F)).eval x) < n / 8) = 1 := by
      unfold FinDist.prob
      have hfilt : Finset.univ.filter (fun F : ProdSample => ∃ x ∈ Band,
          hammingWeight ((XORCircuit.ofBipartite (mat F)).eval x) < n / 8) = Finset.univ := by
        ext F; simp [hno F]
      rw [hfilt]; exact pDist.sum_one
    linarith
  rcases hex_good with ⟨F₀, hF₀⟩
  push Not at hF₀
  refine ⟨m + n, XORCircuit.ofBipartite (mat F₀), XORCircuit.ofBipartite_hasDepth _, ?_, ?_⟩
  · -- Wire count `≤ n * L ≤ 256 * m * (ceilLog2 k + 5)` (since `⌈m / k⌉ ≤ 2 * m / k`).
    have hwc_le : (XORCircuit.ofBipartite (mat F₀)).wireCount ≤ n * L := by
      rw [XORCircuit.ofBipartite_wireCount]
      calc ∑ q : Fin n, ∑ i : Fin m, (if mat F₀ q i = true then 1 else 0)
          = ∑ q : Fin n, (Finset.univ.filter (fun i : Fin m => mat F₀ q i = true)).card :=
            Finset.sum_congr rfl (fun q _ => (Finset.card_filter _ _).symm)
        _ ≤ ∑ _q : Fin n, L := Finset.sum_le_sum (fun q _ => hrow_deg F₀ q)
        _ = n * L := by simp [Finset.sum_const, smul_eq_mul]
    have hceil_ub : Nat.ceil ((m : ℝ) / (k : ℝ)) * k ≤ 2 * m := by
      have h1 : (Nat.ceil ((m : ℝ) / (k : ℝ)) : ℝ) < (m : ℝ) / (k : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hge1 : (1 : ℝ) ≤ (m : ℝ) / (k : ℝ) := by rw [le_div_iff₀ hk_rpos, one_mul]; exact_mod_cast hkm
      have h2 : (Nat.ceil ((m : ℝ) / (k : ℝ)) : ℝ) * (k : ℝ) ≤ 2 * (m : ℝ) := by
        have hlt2 : (Nat.ceil ((m : ℝ) / (k : ℝ)) : ℝ) ≤ 2 * ((m : ℝ) / (k : ℝ)) := by linarith
        have := mul_le_mul_of_nonneg_right hlt2 (le_of_lt hk_rpos)
        have hsimp : 2 * ((m : ℝ) / (k : ℝ)) * (k : ℝ) = 2 * (m : ℝ) := by field_simp
        linarith
      exact_mod_cast h2
    have hnL : n * L ≤ 256 * m * (ceilLog2 k + 5) := by
      unfold n L
      calc 32 * Nat.ceil ((m : ℝ) / (k : ℝ)) * (ceilLog2 k + 5) * (4 * k)
          = 128 * (Nat.ceil ((m : ℝ) / (k : ℝ)) * k) * (ceilLog2 k + 5) := by ring
        _ ≤ 128 * (2 * m) * (ceilLog2 k + 5) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 128 hceil_ub)
        _ = 256 * m * (ceilLog2 k + 5) := by ring
    exact hwc_le.trans hnL
  · intro x hxl hxu
    exact ⟨hF₀ x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl, hxu⟩), hammingWeight_le _⟩

/-- **Lemma 26 (Depth-2 Base Range Detector, `O(m (lg r + 1)²)` Wires, GKPV 2012/2013):**
There exists a universal constant `c₂ > 0` (`c₂ = 4096`) such that for all `1 ≤ r ≤ m`, there
exists a depth-`2` `(m, 32 * m, ⌈m / r⌉, m, 4 * m, 32 * m)`-range detector with at most
`c₂ * m * (ceilLog2 r + 1)²` wires. -/
theorem lemma26_depth2_base_log_sq :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (m r : Nat), 1 ≤ r → r ≤ m →
      ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
        C.HasDepth 2 ∧ (C.wireCount : ℝ) ≤ c₂ * (m : ℝ) * ((ceilLog2 r : ℝ) + 1) ^ 2 ∧
        C.IsRangeDetector (Nat.ceil ((m : ℝ) / (r : ℝ))) m (4 * m) (32 * m) := by
  classical
  refine ⟨4096, by norm_num, ?_⟩
  intro m r hr1 hrm
  have hm1 : 1 ≤ m := le_trans hr1 hrm
  by_cases hr_eq1 : r = 1
  · subst hr_eq1
    obtain ⟨N, C, hdep1, hwire1, hdet1⟩ := lemma23_depth1_linear_k (m := m) (k := 1) le_rfl hm1
    have hdep2 : C.HasDepth 2 := by
      rcases hdep1 with ⟨L, hs, hl⟩; exact ⟨L, hs, fun v => le_trans (hl v) (by omega)⟩
    refine ⟨N, C, hdep2, ?_, hdet1⟩
    have hw_r : (C.wireCount : ℝ) ≤ 241 * (m : ℝ) := by
      have : C.wireCount ≤ 241 * m := by simpa using hwire1
      exact_mod_cast this
    have hc : (1 : ℝ) ≤ ((ceilLog2 1 : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (ceilLog2 1 : ℝ) := Nat.cast_nonneg _
      nlinarith
    nlinarith
  · -- `2 ≤ r ≤ m`: partition `[⌈m / r⌉, m]` into `t = ceilLog2 r` dyadic weight bands `k_i = 2^i`.
    let t := ceilLog2 r
    have ht1 : 1 ≤ t := by
      have := ceilLog2_mono (by omega : 2 ≤ r)
      have h2 : ceilLog2 2 = 1 := by decide
      omega
    have hk_lt_r : ∀ i : Fin t, 2 ^ i.val < r := by
      intro i
      by_contra hge; push Not at hge
      have hcl : t ≤ i.val := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hge
      omega
    have hk_pos : ∀ i : Fin t, 1 ≤ 2 ^ i.val := fun i => Nat.one_le_pow i.val 2 (by omega)
    have hband : ∀ i : Fin t,
        let k : Nat := 2 ^ i.val
        let n : Nat := 32 * Nat.ceil ((m : ℝ) / (k : ℝ)) * (ceilLog2 k + 5)
        1 ≤ n ∧ ∃ (N : Nat) (C : XORCircuit m n N),
          C.HasDepth 1 ∧ C.wireCount ≤ 256 * m * (ceilLog2 k + 5) ∧
          C.IsRangeDetector (Nat.ceil ((m : ℝ) / (2 * (k : ℝ)))) (m / k) (n / 8) n :=
      fun i => depth1_weight_band_detector (hk_pos i) (le_trans (le_of_lt (hk_lt_r i)) hrm)
    let nOf (i : Fin t) : Nat := 32 * Nat.ceil ((m : ℝ) / ((2 ^ i.val : Nat) : ℝ)) * (ceilLog2 (2 ^ i.val) + 5)
    let Ws (i : Fin t) : BundledXOR m (nOf i) :=
      ⟨(hband i).2.choose, (hband i).2.choose_spec.choose⟩
    obtain ⟨nTot, NMid, CMid, B, hdepMid, hwireMid, hcardB, hevalB⟩ :=
      parFamily_exists (d := 1) le_rfl nOf Ws (fun i => (hband i).2.choose_spec.choose_spec.1)
    let Good := (Finset.univ : Finset (Fin m → Bool)).filter
      (fun x => Nat.ceil ((m : ℝ) / (r : ℝ)) ≤ hammingWeight x ∧ hammingWeight x ≤ m)
    have hGood_lt : Good.card < 2 ^ m := by
      have hnot : (fun _ : Fin m => false) ∉ Good := by
        simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro hge
        have hc1 : 1 ≤ Nat.ceil ((m : ℝ) / (r : ℝ)) := Nat.ceil_pos.mpr (by positivity)
        have hz : hammingWeight (fun _ : Fin m => false) = 0 := by simp [hammingWeight]
        omega
      have hss : Good ⊂ Finset.univ := Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr
        ⟨fun _ => false, Finset.mem_univ _, hnot⟩
      simpa [Finset.card_univ] using Finset.card_lt_card hss
    have hcover : ∀ x ∈ Good, ∃ i : Fin t,
        (2 : ℝ) ≤ (((B i).filter (fun j => CMid.eval x j = true)).card : ℝ) / ((B i).card : ℝ) * (32 : ℝ) := by
      intro x hx
      have hxl := (Finset.mem_filter.mp hx).2.1
      have hxu := (Finset.mem_filter.mp hx).2.2
      -- Find largest `i < t` with `hammingWeight x ≤ m / 2^i`!
      have hex_i : ∃ i : Nat, i < t ∧ hammingWeight x ≤ m / 2 ^ i :=
        ⟨0, by omega, by simpa using hxu⟩
      -- Take the largest `i < t` with `hammingWeight x ≤ m / 2^i` via `Finset.max'`.
      let Sidx := (Finset.range t).filter (fun i => hammingWeight x ≤ m / 2 ^ i)
      have hS_ne : Sidx.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hxu⟩⟩
      let i0 := Sidx.max' hS_ne
      have hi0_mem := Finset.mem_filter.mp (Finset.max'_mem Sidx hS_ne)
      have hi0_lt : i0 < t := Finset.mem_range.mp hi0_mem.1
      have hi0_ub : hammingWeight x ≤ m / 2 ^ i0 := hi0_mem.2
      have hi0_lb : Nat.ceil ((m : ℝ) / (2 * ((2 ^ i0 : Nat) : ℝ))) ≤ hammingWeight x := by
        by_cases hlast : i0 + 1 = t
        · have hr_le : r ≤ 2 ^ t := Nat.le_pow_clog (by omega : 1 < 2) r
          have h2eq : 2 * ((2 ^ i0 : Nat) : ℝ) = ((2 ^ t : Nat) : ℝ) := by
            rw [← hlast, pow_succ]; push_cast; ring
          have hmono : (m : ℝ) / (2 * ((2 ^ i0 : Nat) : ℝ)) ≤ (m : ℝ) / (r : ℝ) := by
            rw [h2eq]
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by exact_mod_cast hr1)
              (by exact_mod_cast hr_le)
          exact le_trans (Nat.ceil_mono hmono) hxl
        · have hnot_mem : i0 + 1 ∉ Sidx := fun hm => by
            have := Finset.le_max' Sidx (i0 + 1) hm; omega
          have hgt : m / 2 ^ (i0 + 1) < hammingWeight x := by
            by_contra hle; push Not at hle
            exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
          have hceil_le : Nat.ceil ((m : ℝ) / (2 * ((2 ^ i0 : Nat) : ℝ))) ≤ m / 2 ^ (i0 + 1) + 1 := by
            apply Nat.ceil_le.mpr
            have hlt_div : m < (m / 2 ^ (i0 + 1) + 1) * 2 ^ (i0 + 1) := by
              have := Nat.div_add_mod m (2 ^ (i0 + 1))
              have hmod := Nat.mod_lt m (by positivity : 0 < 2 ^ (i0 + 1))
              nlinarith
            have hlt_r : (m : ℝ) < ((m / 2 ^ (i0 + 1) + 1 : Nat) : ℝ) * (2 * ((2 ^ i0 : Nat) : ℝ)) := by
              have heq : 2 ^ (i0 + 1) = 2 * 2 ^ i0 := by rw [pow_succ, Nat.mul_comm]
              have hlt_div' : m < (m / 2 ^ (i0 + 1) + 1) * (2 * 2 ^ i0) := by
                conv_rhs at hlt_div => arg 2; rw [heq]
                exact hlt_div
              exact_mod_cast hlt_div'
            rw [div_le_iff₀ (by positivity)]
            exact le_of_lt hlt_r
          omega
      refine ⟨⟨i0, hi0_lt⟩, ?_⟩
      rw [hevalB x ⟨i0, hi0_lt⟩, hcardB ⟨i0, hi0_lt⟩]
      have hdet_i := (hband ⟨i0, hi0_lt⟩).2.choose_spec.choose_spec.2.2 x hi0_lb hi0_ub
      have hn_eq : nOf ⟨i0, hi0_lt⟩ = 8 * (nOf ⟨i0, hi0_lt⟩ / 8) := by
        unfold nOf
        have hfac : 32 * Nat.ceil ((m : ℝ) / ((2 ^ i0 : Nat) : ℝ)) * (ceilLog2 (2 ^ i0) + 5) =
            8 * (4 * Nat.ceil ((m : ℝ) / ((2 ^ i0 : Nat) : ℝ)) * (ceilLog2 (2 ^ i0) + 5)) := by ring
        rw [hfac, Nat.mul_div_cancel_left _ (by omega)]
      have hn_pos : (0 : ℝ) < (nOf ⟨i0, hi0_lt⟩ : ℝ) := by exact_mod_cast (hband ⟨i0, hi0_lt⟩).1
      have hwt_ge : (nOf ⟨i0, hi0_lt⟩ : ℝ) / 8 ≤ (hammingWeight ((Ws ⟨i0, hi0_lt⟩).circ.eval x) : ℝ) := by
        have h1nat : nOf ⟨i0, hi0_lt⟩ / 8 ≤ hammingWeight ((Ws ⟨i0, hi0_lt⟩).circ.eval x) := hdet_i.1
        have h1 : ((nOf ⟨i0, hi0_lt⟩ / 8 : Nat) : ℝ) ≤ (hammingWeight ((Ws ⟨i0, hi0_lt⟩).circ.eval x) : ℝ) := by
          exact_mod_cast h1nat
        have h2 : (nOf ⟨i0, hi0_lt⟩ : ℝ) / 8 = ((nOf ⟨i0, hi0_lt⟩ / 8 : Nat) : ℝ) := by
          have : (nOf ⟨i0, hi0_lt⟩ : ℝ) = 8 * ((nOf ⟨i0, hi0_lt⟩ / 8 : Nat) : ℝ) := by exact_mod_cast hn_eq
          linarith
        linarith
      have hdens : (1 / 8 : ℝ) ≤ (hammingWeight ((Ws ⟨i0, hi0_lt⟩).circ.eval x) : ℝ) / (nOf ⟨i0, hi0_lt⟩ : ℝ) := by
        rw [le_div_iff₀ hn_pos]; linarith
      linarith
    obtain ⟨MTop, hMTop_deg, hMTop_good⟩ :=
      xor_top_layer_combiner hm1 B (fun i => by rw [hcardB i]; exact (hband i).1)
        (fun _ => 32) Good hGood_lt CMid.eval hcover
    let CTop := XORCircuit.ofBipartite MTop
    let CFull := CMid.comp CTop
    refine ⟨NMid + (nTot + 32 * m), CFull,
      XORCircuit.comp_hasDepth CMid CTop hdepMid (XORCircuit.ofBipartite_hasDepth MTop), ?_, ?_⟩
    · -- Wire count `≤ 256 * m * t * (t + 5) + 32 * m * 32 * t ≤ 4096 * m * (t + 1)^2`!
      have hmid_w : CMid.wireCount ≤ 256 * m * t * (t + 5) := by
        rw [hwireMid]
        calc ∑ i : Fin t, (Ws i).circ.wireCount
            ≤ ∑ i : Fin t, 256 * m * (ceilLog2 (2 ^ i.val) + 5) :=
              Finset.sum_le_sum (fun i _ => (hband i).2.choose_spec.choose_spec.2.1)
          _ ≤ ∑ _i : Fin t, 256 * m * (t + 5) := by
              apply Finset.sum_le_sum; intro i _
              have hcl : ceilLog2 (2 ^ i.val) = i.val := by
                unfold ceilLog2; exact Nat.clog_pow 2 i.val (by omega)
              rw [hcl]; exact Nat.mul_le_mul_left _ (by omega)
          _ = 256 * m * t * (t + 5) := by simp [Finset.sum_const, smul_eq_mul]; ring
      have htop_w : CTop.wireCount ≤ 32 * m * (32 * t) := by
        rw [XORCircuit.ofBipartite_wireCount]
        calc ∑ q : Fin (32 * m), ∑ j : Fin nTot, (if MTop q j = true then 1 else 0)
            = ∑ q : Fin (32 * m), (Finset.univ.filter (fun j : Fin nTot => MTop q j = true)).card :=
              Finset.sum_congr rfl (fun q _ => (Finset.card_filter _ _).symm)
          _ ≤ ∑ _q : Fin (32 * m), (∑ _i : Fin t, 32) := Finset.sum_le_sum (fun q _ => hMTop_deg q)
          _ = 32 * m * (32 * t) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      have htot_nat : CFull.wireCount ≤ 4096 * m * (t + 1) ^ 2 := by
        rw [XORCircuit.comp_wireCount]
        have h1 : 256 * t * (t + 5) + 1024 * t ≤ 4096 * (t + 1) ^ 2 := by nlinarith
        calc CMid.wireCount + CTop.wireCount
            ≤ 256 * m * t * (t + 5) + 32 * m * (32 * t) := Nat.add_le_add hmid_w htop_w
          _ = m * (256 * t * (t + 5) + 1024 * t) := by ring
          _ ≤ m * (4096 * (t + 1) ^ 2) := Nat.mul_le_mul_left m h1
          _ = 4096 * m * (t + 1) ^ 2 := by ring
      have htot_r : (CFull.wireCount : ℝ) ≤ ((4096 * m * (t + 1) ^ 2 : Nat) : ℝ) := by
        exact_mod_cast htot_nat
      simpa [t] using htot_r
    · intro x hxl hxu
      refine ⟨?_, hammingWeight_le _⟩
      have hmem : x ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl, hxu⟩
      have h4m := hMTop_good x hmem
      have heq : hammingWeight (CFull.eval x) =
          (Finset.univ.filter (fun q : Fin (32 * m) =>
            (Finset.univ.filter (fun j : Fin nTot => MTop q j = true ∧ CMid.eval x j = true)).card % 2 = 1)).card := by
        unfold hammingWeight; congr 1; ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, CFull, XORCircuit.comp_eval,
          CTop, XORCircuit.ofBipartite_eval, decide_eq_true_eq]
      rw [heq]; exact h4m

/-- Zero-gap floor/ceiling dichotomy on `Nat`: for any `w : Nat` and `0 ≤ z : ℝ`, either
`w ≤ ⌊z⌋` or `⌈z⌉ ≤ w`. -/
theorem nat_le_floor_or_ceil_le (w : Nat) {z : ℝ} (_hz : 0 ≤ z) :
    w ≤ Nat.floor z ∨ Nat.ceil z ≤ w := by
  by_cases h : w ≤ Nat.floor z
  · exact Or.inl h
  · right
    apply Nat.ceil_le.mpr
    have hlt : Nat.floor z < w := Nat.lt_of_not_ge h
    have h1 : (Nat.floor z : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hlt
    linarith [Nat.lt_floor_add_one z]

/-- Small-`m` fallback `(1/32, 1/8)`-good linear code (`(m, 32*m, 1, m, 4*m, 32*m)`-range detector)
of depth `≤ d` (`d ≥ 1`) with wire count at most `7712 * m^2`, obtained by composing
**Proposition 17** with **Lemma 23**. -/
theorem small_m_depth1_32m_detector {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
      C.HasDepth d ∧ C.wireCount ≤ 7712 * m ^ 2 ∧ C.IsRangeDetector 1 m (4 * m) (32 * m) := by
  obtain ⟨N₀, C₀, hdep₀, hwire₀, hdet₀⟩ := proposition17_depth1_good_code m hm
  have hdet' : C₀.IsRangeDetector 1 m (Nat.ceil ((1 / 32 : ℝ) * ((2 * m : Nat) : ℝ))) (2 * m) := by
    have hEq : (1 / 32 : ℝ) * ((2 * m : Nat) : ℝ) = (m : ℝ) / 16 := by push_cast; ring
    rw [hEq]; exact hdet₀
  obtain ⟨N', C', hdep', hwire', hdet'⟩ :=
    lemma23_depth_preserving_amp (α := 1 / 32) hm (by omega : m ≤ 2 * m)
      (by norm_num) (by norm_num) le_rfl le_rfl C₀ hdep₀ hwire₀ hdet'
  have hdep_d : C'.HasDepth d := by
    rcases hdep' with ⟨L, hs, hl⟩; exact ⟨L, hs, fun v => le_trans (hl v) hd⟩
  have hwc_nat : C'.wireCount ≤ 7712 * m ^ 2 := by
    have hr : (C'.wireCount : ℝ) ≤ ((7712 * m ^ 2 : Nat) : ℝ) := by
      have h1 : (241 / (1 / 32 : ℝ)) * ((m ^ 2 : Nat) : ℝ) = ((7712 * m ^ 2 : Nat) : ℝ) := by
        push_cast; ring
      linarith
    exact_mod_cast hr
  exact ⟨N', C', hdep_d, hwc_nat, hdet'⟩

/-- **Lemma 25 (Depth-`d → d + 2` Wire Recursion `f² → f*`, GKPV 2012/2013):**
For any `d ≥ 2`, `c_d ≥ 1`, and monotone unbounded function `f : Nat → Nat` satisfying
`∀ a ≥ 2, f a ≤ ceilLog2 a`, if for all `1 ≤ r ≤ m` there exists a depth-`d`
`(m, 32 * m, ⌈m / r⌉, m, 4 * m, 32 * m)`-range detector with at most `c_d * m * (f r + 1)²` wires,
then there exists `c_{d+2} > 0` such that for all `1 ≤ r ≤ m`, there exists a depth-`(d + 2)`
`(m, 32 * m, ⌈m / r⌉, m, 4 * m, 32 * m)`-range detector with at most
`c_{d+2} * m * (iterStar f r + 1)` wires. -/
theorem lemma25_depth_recursion {d : Nat} (hd : 2 ≤ d) {c_d : ℝ} (hcd : 1 ≤ c_d)
    {f : Nat → Nat} (hf_mono : ∀ a b, a ≤ b → f a ≤ f b)
    (hf_unb : ∀ B : Nat, ∃ a : Nat, B < f a)
    (hf_le_log : ∀ a : Nat, 2 ≤ a → f a ≤ ceilLog2 a)
    (hbase : ∀ (m r : Nat), 1 ≤ r → r ≤ m →
      ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
        C.HasDepth d ∧ (C.wireCount : ℝ) ≤ c_d * (m : ℝ) * ((f r : ℝ) + 1) ^ 2 ∧
        C.IsRangeDetector (Nat.ceil ((m : ℝ) / (r : ℝ))) m (4 * m) (32 * m)) :
    ∃ c_next : ℝ, 0 < c_next ∧ ∀ (m r : Nat), 1 ≤ r → r ≤ m →
      ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
        C.HasDepth (d + 2) ∧ (C.wireCount : ℝ) ≤ c_next * (m : ℝ) * ((iterStar f r : ℝ) + 1) ∧
        C.IsRangeDetector (Nat.ceil ((m : ℝ) / (r : ℝ))) m (4 * m) (32 * m) := by
  classical
  have hf_dec : ∀ a : Nat, 2 ≤ a → f a < a := fun a ha =>
    lt_of_le_of_lt (hf_le_log a ha) (ceilLog2_lt ha)
  -- Pick `B₀ ≥ 2^20` so that every `a > B₀` satisfies `gkpvC0 < f a` and `2^20 ≤ f a`.
  let B_f : Nat := (hf_unb (max gkpvC0 (2 ^ 20))).choose
  have hBf_spec : max gkpvC0 (2 ^ 20) < f B_f := (hf_unb (max gkpvC0 (2 ^ 20))).choose_spec
  let B₀ : Nat := max B_f (2 ^ 20)
  have hB₀_gt : ∀ a : Nat, B₀ < a → gkpvC0 ≤ f a ∧ 2 ^ 20 ≤ f a ∧ 2 ≤ a := by
    intro a ha
    have hfa : max gkpvC0 (2 ^ 20) < f a :=
      lt_of_lt_of_le hBf_spec (hf_mono B_f a (le_trans (le_max_left _ _) (le_of_lt ha)))
    have ha20 : 2 ^ 20 < a := lt_of_le_of_lt (le_max_right _ _) ha
    exact ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hfa),
      le_of_lt (lt_of_le_of_lt (le_max_right _ _) hfa), by omega⟩
  -- For `a > B₀`: `2 * (f a)^3 < a` and `f ((f a)^3)^3 < f a`.
  have hcube_drop : ∀ a : Nat, B₀ < a → 2 * (f a) ^ 3 < a := by
    intro a ha
    have ha20 : 2 ^ 20 ≤ a := le_trans (le_max_right _ _) (le_of_lt ha)
    have hfa_le := hf_le_log a (by omega)
    have hlt := three_mul_ceilLog2_cube_lt ha20
    have h1 : 2 * (f a) ^ 3 ≤ (3 * ceilLog2 a) ^ 3 := by
      have : (f a) ^ 3 ≤ (ceilLog2 a) ^ 3 := Nat.pow_le_pow_left hfa_le 3
      have h3 : (3 * ceilLog2 a) ^ 3 = 27 * (ceilLog2 a) ^ 3 := by ring
      omega
    exact lt_of_le_of_lt h1 hlt
  have htwo_step : ∀ a : Nat, B₀ < a → (f ((f a) ^ 3)) ^ 3 < f a := by
    intro a ha
    have hfa20 : 2 ^ 20 ≤ f a := (hB₀_gt a ha).2.1
    have hfa3_ge2 : 2 ≤ (f a) ^ 3 := by
      have : 2 ≤ f a := by omega
      exact le_trans this (Nat.le_self_pow (by omega) _)
    have h1 : f ((f a) ^ 3) ≤ 3 * ceilLog2 (f a) :=
      (hf_le_log _ hfa3_ge2).trans (ceilLog2_pow_le (f a) 3)
    exact lt_of_le_of_lt (Nat.pow_le_pow_left h1 3) (three_mul_ceilLog2_cube_lt hfa20)
  -- Define chain `kSeq k₁ i`: `kSeq k₁ 0 = k₁`, `kSeq k₁ (i + 1) = (f (kSeq k₁ i)) ^ 3`.
  let kSeq (k₁ : Nat) : Nat → Nat := fun i => Nat.rec k₁ (fun _ prev => (f prev) ^ 3) i
  have hkSeq_len : ∀ k₁ : Nat, ∃ t : Nat, t ≤ 2 * iterStar f k₁ + 2 ∧
      kSeq k₁ t ≤ B₀ ∧ (∀ i : Nat, i < t → B₀ < kSeq k₁ i) := by
    intro k₁
    induction hstar : iterStar f k₁ using Nat.strong_induction_on generalizing k₁ with
    | h s ih =>
        by_cases h0 : k₁ ≤ B₀
        · exact ⟨0, by omega, h0, fun i hi => by omega⟩
        · push Not at h0
          by_cases h1 : (f k₁) ^ 3 ≤ B₀
          · refine ⟨1, by omega, h1, fun i hi => ?_⟩
            have hi0 : i = 0 := by omega
            subst hi0; exact h0
          · push Not at h1
            have hk2_lt : (f ((f k₁) ^ 3)) ^ 3 < f k₁ := htwo_step k₁ h0
            have hk1_ge2 : 2 ≤ k₁ := (hB₀_gt k₁ h0).2.2
            have hunf := iterStar_unfold hf_dec hk1_ge2
            have hs_lt : iterStar f ((f ((f k₁) ^ 3)) ^ 3) < s := by
              have hm := iterStar_mono hf_mono hf_dec _ _ (le_of_lt hk2_lt)
              omega
            obtain ⟨t', ht'_ub, ht'_le, ht'_gt⟩ := ih _ hs_lt ((f ((f k₁) ^ 3)) ^ 3) rfl
            have hshift : ∀ j : Nat, kSeq k₁ (j + 2) = kSeq ((f ((f k₁) ^ 3)) ^ 3) j := by
              intro j; induction j with
              | zero => rfl
              | succ j ihj => change (f (kSeq k₁ (j + 2))) ^ 3 = _; rw [ihj]
            refine ⟨t' + 2, by omega, by rw [hshift]; exact ht'_le, fun i hi => ?_⟩
            match i with
            | 0 => exact h0
            | 1 => exact h1
            | j + 2 => rw [hshift]; exact ht'_gt j (by omega)
  let M0 : Nat := max (gkpvC0 ^ 2) ((2 * B₀ + 4) ^ 4)
  let c_next : ℝ := 7712 * (M0 : ℝ) + 241 * ((B₀ : ℝ) + 1) + 4 * (9 + 4 * c_d + 2048) + 5000
  refine ⟨c_next, by positivity, ?_⟩
  intro m r hr1 hrm
  have hm1 : 1 ≤ m := le_trans hr1 hrm
  by_cases hsmall : m < M0 ∨ r ≤ B₀
  · rcases hsmall with hm_lt | hr_le
    · obtain ⟨N, C, hdep, hwire, hdet⟩ := small_m_depth1_32m_detector hm1 (by omega : 1 ≤ d + 2)
      refine ⟨N, C, hdep, ?_, ?_⟩
      · have hw_r : (C.wireCount : ℝ) ≤ 7712 * (M0 : ℝ) * (m : ℝ) := by
          have h1 : C.wireCount ≤ 7712 * M0 * m := by nlinarith
          exact_mod_cast h1
        have h1le : (1 : ℝ) ≤ (iterStar f r : ℝ) + 1 := by
          have : (0 : ℝ) ≤ (iterStar f r : ℝ) := Nat.cast_nonneg _
          linarith
        have hcn : 7712 * (M0 : ℝ) ≤ c_next := by unfold c_next; linarith
        have hcm : 0 ≤ c_next * (m : ℝ) := by positivity
        calc (C.wireCount : ℝ) ≤ 7712 * (M0 : ℝ) * (m : ℝ) := hw_r
          _ ≤ c_next * (m : ℝ) := mul_le_mul_of_nonneg_right hcn (Nat.cast_nonneg m)
          _ ≤ c_next * (m : ℝ) * ((iterStar f r : ℝ) + 1) := by nlinarith
      · intro x hxl hxu
        have h1x : 1 ≤ hammingWeight x := le_trans (Nat.ceil_pos.mpr (by positivity)) hxl
        exact hdet x h1x hxu
    · obtain ⟨N, C, hdep1, hwire1, hdet1⟩ := lemma23_depth1_linear_k hr1 hrm
      have hdep : C.HasDepth (d + 2) := by
        rcases hdep1 with ⟨L, hs, hl⟩; exact ⟨L, hs, fun v => le_trans (hl v) (by omega)⟩
      refine ⟨N, C, hdep, ?_, hdet1⟩
      have hw_r : (C.wireCount : ℝ) ≤ 241 * (B₀ : ℝ) * (m : ℝ) := by
        have h1 : C.wireCount ≤ 241 * B₀ * m := by nlinarith
        exact_mod_cast h1
      have h1le : (1 : ℝ) ≤ (iterStar f r : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (iterStar f r : ℝ) := Nat.cast_nonneg _
        linarith
      have hcn : 241 * (B₀ : ℝ) ≤ c_next := by unfold c_next; linarith
      have hcm : 0 ≤ c_next * (m : ℝ) := by positivity
      calc (C.wireCount : ℝ) ≤ 241 * (B₀ : ℝ) * (m : ℝ) := hw_r
        _ ≤ c_next * (m : ℝ) := mul_le_mul_of_nonneg_right hcn (Nat.cast_nonneg m)
        _ ≤ c_next * (m : ℝ) * ((iterStar f r : ℝ) + 1) := by nlinarith
  · push Not at hsmall
    rcases hsmall with ⟨hm_ge, hr_gt⟩
    have hm_c02 : gkpvC0 ^ 2 ≤ m := le_trans (le_max_left _ _) hm_ge
    have hm_256 : 256 ≤ m := by
      have : 256 ≤ (2 * B₀ + 4) ^ 4 := by
        have : 4 ≤ 2 * B₀ + 4 := by omega
        calc 256 = 4 ^ 4 := by norm_num
          _ ≤ (2 * B₀ + 4) ^ 4 := Nat.pow_le_pow_left this 4
      exact le_trans this (le_trans (le_max_right _ _) hm_ge)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hB0_le_m : B₀ ≤ m := by
      have : B₀ ≤ (2 * B₀ + 4) ^ 4 := by
        have h1 : B₀ ≤ 2 * B₀ + 4 := by omega
        exact le_trans h1 (Nat.le_self_pow (by omega) _)
      exact le_trans this (le_trans (le_max_right _ _) hm_ge)
    -- `k₁ = min r (4 * ⌊m^{3/4}⌋)`: satisfies `k₁ ≤ m` and if `k₁ < r` then `⌈m / k₁⌉ ≤ ⌊m^{1/4}⌋`.
    let k₁ : Nat := min r (4 * Nat.floor ((m : ℝ) ^ (3 / 4 : ℝ)))
    have hm14_ge4 : (4 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (256 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_256
      calc (4 : ℝ) = ((4 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ = (256 : ℝ) ^ (1 / 4 : ℝ) := by norm_num
        _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
    have hm34_ge8 : (8 : ℝ) ≤ (m : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : (m : ℝ) ^ (3 / 4 : ℝ) = ((m : ℝ) ^ (1 / 4 : ℝ)) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul (le_of_lt hm_pos)]; norm_num
      rw [h1]
      calc (8 : ℝ) ≤ (4 : ℝ) ^ (3 : ℝ) := by norm_num
        _ ≤ ((m : ℝ) ^ (1 / 4 : ℝ)) ^ (3 : ℝ) := Real.rpow_le_rpow (by norm_num) hm14_ge4 (by norm_num)
    have hk1_le_m : k₁ ≤ m := le_trans (min_le_left _ _) hrm
    have hk1_pos : 1 ≤ k₁ := by
      apply le_min hr1
      have : 1 ≤ Nat.floor ((m : ℝ) ^ (3 / 4 : ℝ)) := Nat.le_floor (by linarith)
      omega
    obtain ⟨t, ht_ub, hkt_le, hki_gt⟩ := hkSeq_len k₁
    have ht_ub_r : t ≤ 2 * iterStar f r + 2 :=
      ht_ub.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (iterStar_mono hf_mono hf_dec k₁ r (min_le_left _ _))) 2)
    -- Every `i < t` has `kSeq k₁ i ≤ k₁ ≤ 4 * m^{3/4}` (chain is decreasing!).
    have hkSeq_le_k1 : ∀ i : Nat, i ≤ t → kSeq k₁ i ≤ k₁ := by
      intro i hi
      induction i with
      | zero => exact le_rfl
      | succ j ih =>
          have hj_gt : B₀ < kSeq k₁ j := hki_gt j (by omega)
          have hdrop := hcube_drop (kSeq k₁ j) hj_gt
          have hprev := ih (by omega)
          change (f (kSeq k₁ j)) ^ 3 ≤ k₁
          omega
    -- Build the `t` middle blocks `W_i` (`i : Fin t`, depth `≤ d + 1`, wires `≤ (9 + 4 c_d) * m`),
    -- plus `W_small` (depth `2 ≤ d + 1`) and `W_big` (depth `1 ≤ d + 1`).
    have hWi : ∀ i : Fin t,
        1 ≤ m / (f (kSeq k₁ i.val)) ^ 2 ∧
        ∃ (N : Nat) (C : XORCircuit m (32 * (m / (f (kSeq k₁ i.val)) ^ 2)) N),
          C.HasDepth (d + 1) ∧ (C.wireCount : ℝ) ≤ (9 + 4 * c_d) * (m : ℝ) ∧
          C.IsRangeDetector (Nat.ceil ((m : ℝ) / (Nat.cast (kSeq k₁ i.val) : ℝ)))
            (Nat.floor ((m : ℝ) / (Nat.cast (kSeq k₁ (i.val + 1)) : ℝ)))
            (4 * (m / (f (kSeq k₁ i.val)) ^ 2)) (32 * (m / (f (kSeq k₁ i.val)) ^ 2)) := by
      intro i
      let ki : Nat := kSeq k₁ i.val
      let ni : Nat := m / (f ki) ^ 2
      change 1 ≤ ni ∧ ∃ (N : Nat) (C : XORCircuit m (32 * ni) N),
        C.HasDepth (d + 1) ∧ (C.wireCount : ℝ) ≤ (9 + 4 * c_d) * (m : ℝ) ∧
        C.IsRangeDetector (Nat.ceil ((m : ℝ) / (Nat.cast ki : ℝ)))
          (Nat.floor ((m : ℝ) / (Nat.cast (kSeq k₁ (i.val + 1)) : ℝ))) (4 * ni) (32 * ni)
      have hki_gt0 : B₀ < ki := hki_gt i.val i.isLt
      have hfk_c0 : gkpvC0 ≤ f ki := (hB₀_gt ki hki_gt0).1
      have hfk_pos : 1 ≤ f ki := le_trans (by unfold gkpvC0; omega) hfk_c0
      have hfk2_c0 : gkpvC0 ≤ (f ki) ^ 2 := le_trans hfk_c0 (by nlinarith)
      have hdrop := hcube_drop ki hki_gt0
      have hki_le_m : ki ≤ m := le_trans (hkSeq_le_k1 i.val (le_of_lt i.isLt)) hk1_le_m
      have hfk2_le_m : (f ki) ^ 2 ≤ m := by
        have : (f ki) ^ 2 ≤ (f ki) ^ 3 := by nlinarith
        omega
      have hni1 : 1 ≤ ni := Nat.div_pos hfk2_le_m (by positivity)
      refine ⟨hni1, ?_⟩
      let rIn := Nat.ceil ((m : ℝ) / (Nat.cast ki : ℝ))
      have hrIn1 : 1 ≤ rIn := Nat.ceil_pos.mpr (by
        have : (0 : ℝ) < (Nat.cast ki : ℝ) := by exact_mod_cast (by omega : 0 < ki)
        positivity)
      have hpow32 : (((f ki) ^ 2 : Nat) : ℝ) ^ (3 / 2 : ℝ) = ((f ki : ℝ) ^ 3) := by
        have h1 : (((f ki) ^ 2 : Nat) : ℝ) = (f ki : ℝ) ^ (2 : ℝ) := by push_cast; rw [Real.rpow_two]
        rw [h1, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have hrIn_ub : (rIn : ℝ) ≤ (m : ℝ) / (((f ki) ^ 2 : Nat) : ℝ) ^ (3 / 2 : ℝ) := by
        rw [hpow32]
        have hki_rpos : (0 : ℝ) < (Nat.cast ki : ℝ) := by exact_mod_cast (by omega : 0 < ki)
        have h1 : (1 : ℝ) ≤ (m : ℝ) / (Nat.cast ki : ℝ) := by
          rw [le_div_iff₀ hki_rpos, one_mul]; exact_mod_cast hki_le_m
        have hlt : (rIn : ℝ) < (m : ℝ) / (Nat.cast ki : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : 2 * ((f ki : ℝ) ^ 3) ≤ (Nat.cast ki : ℝ) := by exact_mod_cast le_of_lt hdrop
        have hdiv : 2 * ((m : ℝ) / (Nat.cast ki : ℝ)) ≤ (m : ℝ) / (f ki : ℝ) ^ 3 := by
          rw [show 2 * ((m : ℝ) / (Nat.cast ki : ℝ)) = 2 * (m : ℝ) / (Nat.cast ki : ℝ) by ring,
            div_le_div_iff₀ hki_rpos (by positivity)]
          nlinarith
        linarith
      obtain ⟨N₁, C₁, hdep₁, hwire₁, hdet₁⟩ :=
        lemma21_depth1_linear_detector hfk2_c0 hfk2_le_m hrIn1 hrIn_ub
      let ri := min ni ki
      have hri1 : 1 ≤ ri := le_min hni1 (by omega)
      have hri_le_ni : ri ≤ ni := min_le_left _ _
      obtain ⟨N₂, C₂, hdep₂, hwire₂, hdet₂⟩ := hbase ni ri hri1 hri_le_ni
      refine ⟨N₁ + N₂, C₁.comp C₂, ?_, ?_, ?_⟩
      · have hcomp := XORCircuit.comp_hasDepth C₁ C₂ hdep₁ hdep₂
        simpa [Nat.add_comm] using hcomp
      · have hwc : ((C₁.comp C₂).wireCount : ℝ) = (C₁.wireCount : ℝ) + (C₂.wireCount : ℝ) := by
          exact_mod_cast XORCircuit.comp_wireCount C₁ C₂
        have hw1 : (C₁.wireCount : ℝ) ≤ 9 * (m : ℝ) := by exact_mod_cast hwire₁
        have hfri : f ri ≤ f ki := hf_mono ri ki (min_le_right _ _)
        have hfp1 : ((f ri : ℝ) + 1) ^ 2 ≤ 4 * (f ki : ℝ) ^ 2 := by
          have h1 : (f ri : ℝ) ≤ (f ki : ℝ) := by exact_mod_cast hfri
          have h2 : (1 : ℝ) ≤ (f ki : ℝ) := by exact_mod_cast hfk_pos
          nlinarith
        have hni_le : (ni : ℝ) * (f ki : ℝ) ^ 2 ≤ (m : ℝ) := by
          have : ni * (f ki) ^ 2 ≤ m := Nat.div_mul_le_self m ((f ki) ^ 2)
          exact_mod_cast this
        have hw2 : (C₂.wireCount : ℝ) ≤ 4 * c_d * (m : ℝ) := by
          calc (C₂.wireCount : ℝ) ≤ c_d * (ni : ℝ) * ((f ri : ℝ) + 1) ^ 2 := hwire₂
            _ ≤ c_d * (ni : ℝ) * (4 * (f ki : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left hfp1 (by positivity)
            _ = 4 * c_d * ((ni : ℝ) * (f ki : ℝ) ^ 2) := by ring
            _ ≤ 4 * c_d * (m : ℝ) := mul_le_mul_of_nonneg_left hni_le (by positivity)
        linarith
      · intro x hxl hxu
        have hknext : ((kSeq k₁ (i.val + 1) : Nat) : ℝ) = (((f ki) ^ 2 : Nat) : ℝ) ^ (3 / 2 : ℝ) := by
          rw [hpow32]; change (((f ki) ^ 3 : Nat) : ℝ) = _; push_cast; ring
        have hxu' : hammingWeight x ≤ Nat.floor ((m : ℝ) / (((f ki) ^ 2 : Nat) : ℝ) ^ (3 / 2 : ℝ)) := by
          rwa [← hknext]
        have hmid := hdet₁ x hxl hxu'
        have hri_ceil : Nat.ceil ((ni : ℝ) / (ri : ℝ)) ≤ rIn := by
          rcases le_total ni ki with hle | hle
          · have hri_eq : ri = ni := min_eq_left hle
            rw [hri_eq]
            have hni_rpos : (0 : ℝ) < (ni : ℝ) := by exact_mod_cast hni1
            have : (ni : ℝ) / (ni : ℝ) = 1 := div_self (ne_of_gt hni_rpos)
            rw [this, Nat.ceil_one]; exact hrIn1
          · have hri_eq : ri = ki := min_eq_right hle
            rw [hri_eq]
            apply Nat.ceil_mono
            have hni_m : (ni : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_le_self m ((f ki) ^ 2)
            exact div_le_div_of_nonneg_right hni_m (Nat.cast_nonneg ki)
        have hout := hdet₂ (C₁.eval x) (le_trans hri_ceil hmid.1) hmid.2
        have hev : (C₁.comp C₂).eval x = C₂.eval (C₁.eval x) :=
          funext (fun j => XORCircuit.comp_eval C₁ C₂ x j)
        rw [hev]; exact hout
    -- Auxiliary blocks `W_small` (Cor 22) and `W_big` (Lem 23 with `k = B₀`).
    obtain ⟨hnS_pos, NS, CS, hdepS, hwireS, hdetS⟩ := corollary22_depth2_small_weight hm_c02
    have hB0_pos : 1 ≤ B₀ := by unfold B₀; omega
    obtain ⟨NB, CB, hdepB, hwireB, hdetB⟩ := lemma23_depth1_linear_k hB0_pos hB0_le_m
    -- Bundle all `t + 2` blocks (`0..t-1` = `W_i`, `t` = `W_small`, `t+1` = `W_big`).
    let nW : Fin t → Nat := fun i => 32 * (m / (f (kSeq k₁ i.val)) ^ 2)
    let Wfam : ∀ i : Fin t, BundledXOR m (nW i) :=
      fun i => ⟨(hWi i).2.choose, (hWi i).2.choose_spec.choose⟩
    let WS : BundledXOR m (2 * (m / Nat.sqrt m)) := ⟨NS, CS⟩
    let WB : BundledXOR m (32 * m) := ⟨NB, CB⟩
    let nOf : Fin (t + 2) → Nat := nPlusTwo nW (2 * (m / Nat.sqrt m)) (32 * m)
    let Ws : ∀ idx : Fin (t + 2), BundledXOR m (nOf idx) := bundlePlusTwo nW Wfam WS WB
    have hnOf_pos : ∀ idx : Fin (t + 2), 0 < nOf idx :=
      nPlusTwo_pos nW (fun i => by have h := (hWi i).1; dsimp only [nW]; omega)
        (by omega) (by omega)
    have hWs_dep : ∀ idx : Fin (t + 2), (Ws idx).circ.HasDepth (d + 1) :=
      bundlePlusTwo_hasDepth nW Wfam WS WB
        (fun i => (hWi i).2.choose_spec.choose_spec.1)
        (by rcases hdepS with ⟨L, hs, hl⟩; exact ⟨L, hs, fun v => le_trans (hl v) (by omega)⟩)
        (by rcases hdepB with ⟨L, hs, hl⟩; exact ⟨L, hs, fun v => le_trans (hl v) (by omega)⟩)
    obtain ⟨nTot, NMid, CMid, B, hdepMid, hwireMid, hcardB, hevalB⟩ :=
      parFamily_exists (d := d + 1) (by omega) nOf Ws hWs_dep
    let Good := (Finset.univ : Finset (Fin m → Bool)).filter
      (fun x => Nat.ceil ((m : ℝ) / (r : ℝ)) ≤ hammingWeight x ∧ hammingWeight x ≤ m)
    have hGood_lt : Good.card < 2 ^ m := by
      have hnot : (fun _ : Fin m => false) ∉ Good := by
        simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro hge
        have hc1 : 1 ≤ Nat.ceil ((m : ℝ) / (r : ℝ)) := Nat.ceil_pos.mpr (by positivity)
        have hz : hammingWeight (fun _ : Fin m => false) = 0 := by simp [hammingWeight]
        omega
      have hss : Good ⊂ Finset.univ := Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr
        ⟨fun _ => false, Finset.mem_univ _, hnot⟩
      simpa [Finset.card_univ] using Finset.card_lt_card hss
    have hcover : ∀ x ∈ Good, ∃ idx : Fin (t + 2),
        (2 : ℝ) ≤ (((B idx).filter (fun j => CMid.eval x j = true)).card : ℝ) / ((B idx).card : ℝ) * (64 : ℝ) := by
      intro x hx
      have hxl := (Finset.mem_filter.mp hx).2.1
      have hxu := (Finset.mem_filter.mp hx).2.2
      have hx1 : 1 ≤ hammingWeight x := le_trans (Nat.ceil_pos.mpr (by positivity)) hxl
      -- Case 1: `hammingWeight x ≤ ⌊m^{1/4}⌋` -> covered by `W_small` (index `(Fin.last t).castSucc`).
      by_cases hS : hammingWeight x ≤ Nat.floor ((m : ℝ) ^ (1 / 4 : ℝ))
      · refine ⟨(Fin.last t).castSucc, ?_⟩
        rw [hevalB x (Fin.last t).castSucc, hcardB (Fin.last t).castSucc]
        have hdet := hdetS x hx1 hS
        have hws_eq : hammingWeight ((Ws (Fin.last t).castSucc).circ.eval x) = hammingWeight (CS.eval x) :=
          bundlePlusTwo_eval_weight_penult nW Wfam WS WB x
        have hn_eq : nOf (Fin.last t).castSucc = 2 * (m / Nat.sqrt m) := nPlusTwo_penult nW _ _
        rw [hws_eq, hn_eq]
        have hns_rpos : (0 : ℝ) < ((m / Nat.sqrt m : Nat) : ℝ) := by exact_mod_cast hnS_pos
        have hwt_ge : ((m / Nat.sqrt m : Nat) : ℝ) / 16 ≤ (hammingWeight (CS.eval x) : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hdet.1)
        have hdens : (1 / 32 : ℝ) ≤ (hammingWeight (CS.eval x) : ℝ) / ((2 * (m / Nat.sqrt m) : Nat) : ℝ) := by
          rw [le_div_iff₀ (by rw [Nat.cast_mul, Nat.cast_ofNat]; positivity), Nat.cast_mul, Nat.cast_ofNat]
          linarith only [hwt_ge]
        linarith only [hdens]
      · -- Case 2: `⌊m^{1/4}⌋ < hammingWeight x`, so `⌈m / k₁⌉ ≤ hammingWeight x`!
        have hge_k1 : Nat.ceil ((m : ℝ) / (k₁ : ℝ)) ≤ hammingWeight x := by
          by_cases hmin : r ≤ 4 * Nat.floor ((m : ℝ) ^ (3 / 4 : ℝ))
          · have hk1_eq : k₁ = r := min_eq_left hmin
            rwa [hk1_eq]
          · have hk1_eq : k₁ = 4 * Nat.floor ((m : ℝ) ^ (3 / 4 : ℝ)) := min_eq_right (le_of_not_ge hmin)
            have hk1_ge : 2 * (m : ℝ) ^ (3 / 4 : ℝ) ≤ (k₁ : ℝ) := by
              rw [hk1_eq, Nat.cast_mul, Nat.cast_ofNat]
              have hfl : (m : ℝ) ^ (3 / 4 : ℝ) - 1 < (Nat.floor ((m : ℝ) ^ (3 / 4 : ℝ)) : ℝ) :=
                Nat.sub_one_lt_floor _
              linarith only [hfl, hm34_ge8]
            have hdiv_le : (m : ℝ) / (k₁ : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) / 2 := by
              rw [div_le_div_iff₀ (by exact_mod_cast hk1_pos) (by norm_num)]
              have hprod : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) = (m : ℝ) := by
                rw [← Real.rpow_add hm_pos]; norm_num
              have hnn : 0 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
              nlinarith only [hk1_ge, hprod, hnn]
            have hceil_le : Nat.ceil ((m : ℝ) / (k₁ : ℝ)) ≤ Nat.floor ((m : ℝ) ^ (1 / 4 : ℝ)) := by
              have h1a : (Nat.ceil ((m : ℝ) / (k₁ : ℝ)) : ℝ) < (m : ℝ) ^ (1 / 4 : ℝ) / 2 + 1 :=
                lt_of_lt_of_le (Nat.ceil_lt_add_one (by positivity)) (by linarith only [hdiv_le])
              exact Nat.le_floor (by linarith only [h1a, hm14_ge4])
            omega
        -- Subcase 2a: `⌈m / B₀⌉ ≤ hammingWeight x` -> covered by `W_big` (`Fin.last (t + 1)`).
        by_cases hB : Nat.ceil ((m : ℝ) / (B₀ : ℝ)) ≤ hammingWeight x
        · refine ⟨Fin.last (t + 1), ?_⟩
          rw [hevalB x (Fin.last (t + 1)), hcardB (Fin.last (t + 1))]
          have hdet := hdetB x hB hxu
          have hws_eq : hammingWeight ((Ws (Fin.last (t + 1))).circ.eval x) = hammingWeight (CB.eval x) :=
            bundlePlusTwo_eval_weight_last nW Wfam WS WB x
          have hn_eq : nOf (Fin.last (t + 1)) = 32 * m := nPlusTwo_last nW _ _
          rw [hws_eq, hn_eq]
          have hwt_ge : ((4 * m : Nat) : ℝ) ≤ (hammingWeight (CB.eval x) : ℝ) := by exact_mod_cast hdet.1
          rw [Nat.cast_mul, Nat.cast_ofNat] at hwt_ge
          have hdens : (1 / 8 : ℝ) ≤ (hammingWeight (CB.eval x) : ℝ) / ((32 * m : Nat) : ℝ) := by
            rw [le_div_iff₀ (by rw [Nat.cast_mul, Nat.cast_ofNat]; positivity), Nat.cast_mul, Nat.cast_ofNat]
            linarith only [hwt_ge]
          linarith only [hdens]
        · -- Subcase 2b: `⌈m / k₁⌉ ≤ wt(x) < ⌈m / B₀⌉ ≤ ⌈m / k_t⌉`, so some `i < t` catches `x`!
          have hlt_kt : hammingWeight x ≤ Nat.floor ((m : ℝ) / (Nat.cast (kSeq k₁ t) : ℝ)) := by
            have hkt_r : (Nat.cast (kSeq k₁ t) : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hkt_le
            have hkt_pos : 0 < kSeq k₁ t := by
              cases ht0 : t with
              | zero => exact hk1_pos
              | succ s =>
                  have h1 : 1 ≤ f (kSeq k₁ s) := le_trans (by unfold gkpvC0; omega)
                    (hB₀_gt (kSeq k₁ s) (hki_gt s (by omega))).1
                  change 0 < (f (kSeq k₁ s)) ^ 3; positivity
            have hdiv : (m : ℝ) / (B₀ : ℝ) ≤ (m : ℝ) / (Nat.cast (kSeq k₁ t) : ℝ) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by exact_mod_cast hkt_pos) hkt_r
            have hlt : hammingWeight x < Nat.ceil ((m : ℝ) / (Nat.cast (kSeq k₁ t) : ℝ)) :=
              lt_of_lt_of_le (Nat.lt_of_not_ge hB) (Nat.ceil_mono hdiv)
            rcases nat_le_floor_or_ceil_le (hammingWeight x)
                (by positivity : 0 ≤ (m : ℝ) / (Nat.cast (kSeq k₁ t) : ℝ)) with h | h
            · exact h
            · omega
          have hex_i : ∃ i : Nat, i < t ∧
              hammingWeight x ≤ Nat.floor ((m : ℝ) / (Nat.cast (kSeq k₁ (i + 1)) : ℝ)) := by
            cases ht0 : t with
            | zero =>
                have hle_B0 : k₁ ≤ B₀ := by simpa [kSeq, ht0] using hkt_le
                have hcm := Nat.ceil_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg m)
                  (by exact_mod_cast hk1_pos) (by exact_mod_cast hle_B0 : (k₁ : ℝ) ≤ (B₀ : ℝ)))
                exact absurd (le_trans hcm hge_k1) hB
            | succ s => exact ⟨s, by omega, by simpa [ht0] using hlt_kt⟩
          let i0 := Nat.find hex_i
          have hi0_lt : i0 < t := (Nat.find_spec hex_i).1
          have hi0_ub := (Nat.find_spec hex_i).2
          have hi0_lb : Nat.ceil ((m : ℝ) / (Nat.cast (kSeq k₁ i0) : ℝ)) ≤ hammingWeight x := by
            cases hi0_eq : i0 with
            | zero => exact hge_k1
            | succ j =>
                have hnot := Nat.find_min hex_i (by omega : j < i0)
                rcases nat_le_floor_or_ceil_le (hammingWeight x)
                    (by positivity : 0 ≤ (m : ℝ) / (Nat.cast (kSeq k₁ (j + 1)) : ℝ)) with h | h
                · exact absurd ⟨by omega, h⟩ hnot
                · exact h
          let idx0 : Fin (t + 2) := (⟨i0, hi0_lt⟩ : Fin t).castSucc.castSucc
          refine ⟨idx0, ?_⟩
          rw [hevalB x idx0, hcardB idx0]
          have hdet := (hWi ⟨i0, hi0_lt⟩).2.choose_spec.choose_spec.2.2 x hi0_lb hi0_ub
          let ni := m / (f (kSeq k₁ i0)) ^ 2
          have hni_pos : (0 : ℝ) < (ni : ℝ) := by exact_mod_cast (hWi ⟨i0, hi0_lt⟩).1
          have hws_eq : hammingWeight ((Ws idx0).circ.eval x) =
              hammingWeight ((hWi ⟨i0, hi0_lt⟩).2.choose_spec.choose.eval x) :=
            bundlePlusTwo_eval_weight_cast nW Wfam WS WB ⟨i0, hi0_lt⟩ x
          have hn_eq : nOf idx0 = 32 * ni := nPlusTwo_cast nW _ _ ⟨i0, hi0_lt⟩
          rw [hws_eq, hn_eq]
          have hwt_ge : ((4 * ni : Nat) : ℝ) ≤
              (hammingWeight ((hWi ⟨i0, hi0_lt⟩).2.choose_spec.choose.eval x) : ℝ) := by
            exact_mod_cast hdet.1
          rw [Nat.cast_mul, Nat.cast_ofNat] at hwt_ge
          have hdens : (1 / 8 : ℝ) ≤
              (hammingWeight ((hWi ⟨i0, hi0_lt⟩).2.choose_spec.choose.eval x) : ℝ) / ((32 * ni : Nat) : ℝ) := by
            rw [le_div_iff₀ (by rw [Nat.cast_mul, Nat.cast_ofNat]; positivity), Nat.cast_mul, Nat.cast_ofNat]
            linarith only [hwt_ge]
          linarith only [hdens]
    obtain ⟨MTop, hMTop_deg, hMTop_good⟩ :=
      xor_top_layer_combiner hm1 B (fun idx => by rw [hcardB idx]; exact hnOf_pos idx)
        (fun _ => 64) Good hGood_lt CMid.eval hcover
    let CTop := XORCircuit.ofBipartite MTop
    let CFull := CMid.comp CTop
    refine ⟨NMid + (nTot + 32 * m), CFull,
      XORCircuit.comp_hasDepth (d₁ := d + 1) (d₂ := 1) CMid CTop hdepMid
        (XORCircuit.ofBipartite_hasDepth MTop), ?_, ?_⟩
    · have hmid_w : (CMid.wireCount : ℝ) ≤
          ((9 + 4 * c_d) * (t : ℝ) + 11 + 241 * (B₀ : ℝ)) * (m : ℝ) := by
        rw [hwireMid, show Ws = bundlePlusTwo nW Wfam WS WB from rfl, bundlePlusTwo_sum_wireCount,
          Nat.cast_add, Nat.cast_add, Nat.cast_sum]
        have hW_sum : (∑ i : Fin t, ((Wfam i).circ.wireCount : ℝ)) ≤ (t : ℝ) * ((9 + 4 * c_d) * (m : ℝ)) := by
          calc _ ≤ ∑ _i : Fin t, ((9 + 4 * c_d) * (m : ℝ)) :=
                Finset.sum_le_sum (fun i _ => (hWi i).2.choose_spec.choose_spec.2.1)
            _ = (t : ℝ) * ((9 + 4 * c_d) * (m : ℝ)) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hS_r : (WS.circ.wireCount : ℝ) ≤ 11 * (m : ℝ) := by
          have : CS.wireCount ≤ 11 * m := hwireS
          exact_mod_cast this
        have hB_r : (WB.circ.wireCount : ℝ) ≤ 241 * (B₀ : ℝ) * (m : ℝ) := by
          have : CB.wireCount ≤ 241 * B₀ * m := by nlinarith only [hwireB]
          exact_mod_cast this
        have hlin : (t : ℝ) * ((9 + 4 * c_d) * (m : ℝ)) + 11 * (m : ℝ) + 241 * (B₀ : ℝ) * (m : ℝ) =
            ((9 + 4 * c_d) * (t : ℝ) + 11 + 241 * (B₀ : ℝ)) * (m : ℝ) := by ring
        linarith only [hW_sum, hS_r, hB_r, hlin]
      have htop_w : (CTop.wireCount : ℝ) ≤ 2048 * ((t : ℝ) + 2) * (m : ℝ) := by
        have hnat : CTop.wireCount ≤ 2048 * (t + 2) * m := by
          rw [XORCircuit.ofBipartite_wireCount]
          calc ∑ q : Fin (32 * m), ∑ j : Fin nTot, (if MTop q j = true then 1 else 0)
              = ∑ q : Fin (32 * m), (Finset.univ.filter (fun j : Fin nTot => MTop q j = true)).card :=
                Finset.sum_congr rfl (fun q _ => (Finset.card_filter _ _).symm)
            _ ≤ ∑ _q : Fin (32 * m), (∑ _idx : Fin (t + 2), 64) := Finset.sum_le_sum (fun q _ => hMTop_deg q)
            _ = 2048 * (t + 2) * m := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
        exact_mod_cast hnat
      have hcomp_w : (CFull.wireCount : ℝ) = (CMid.wireCount : ℝ) + (CTop.wireCount : ℝ) := by
        exact_mod_cast XORCircuit.comp_wireCount CMid CTop
      have ht_r : (t : ℝ) ≤ 2 * (iterStar f r : ℝ) + 2 := by exact_mod_cast ht_ub_r
      rw [hcomp_w]
      have hcoef : (9 + 4 * c_d) * (t : ℝ) + 11 + 241 * (B₀ : ℝ) + 2048 * ((t : ℝ) + 2) ≤
          c_next * ((iterStar f r : ℝ) + 1) := by
        have h0 : 0 ≤ (iterStar f r : ℝ) := Nat.cast_nonneg _
        have hM0 : 0 ≤ (M0 : ℝ) := Nat.cast_nonneg _
        have hB0 : 0 ≤ (B₀ : ℝ) := Nat.cast_nonneg _
        have h1 : (9 + 4 * c_d + 2048) * (t : ℝ) ≤
            (9 + 4 * c_d + 2048) * (2 * (iterStar f r : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left ht_r (by linarith only [hcd])
        have h2 : 11 + 241 * (B₀ : ℝ) + 4096 ≤
            (241 * ((B₀ : ℝ) + 1) + 5000) * ((iterStar f r : ℝ) + 1) :=
          le_trans (by linarith only [hB0]) (le_mul_of_one_le_right (by positivity) (by linarith only [h0]))
        have h3 : (2 * (9 + 4 * c_d + 2048) + (241 * ((B₀ : ℝ) + 1) + 5000)) *
            ((iterStar f r : ℝ) + 1) ≤ c_next * ((iterStar f r : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by
            have hc_def : c_next = 7712 * (M0 : ℝ) + 241 * ((B₀ : ℝ) + 1) +
                4 * (9 + 4 * c_d + 2048) + 5000 := rfl
            linarith only [hc_def, hM0, hcd]) (by linarith only [h0])
        linarith only [h1, h2, h3]
      have hsum_b : (CMid.wireCount : ℝ) + (CTop.wireCount : ℝ) ≤
          ((9 + 4 * c_d) * (t : ℝ) + 11 + 241 * (B₀ : ℝ) + 2048 * ((t : ℝ) + 2)) * (m : ℝ) := by
        have hring : ((9 + 4 * c_d) * (t : ℝ) + 11 + 241 * (B₀ : ℝ)) * (m : ℝ) +
            2048 * ((t : ℝ) + 2) * (m : ℝ) =
            ((9 + 4 * c_d) * (t : ℝ) + 11 + 241 * (B₀ : ℝ) + 2048 * ((t : ℝ) + 2)) * (m : ℝ) := by ring
        linarith only [hmid_w, htop_w, hring]
      calc (CMid.wireCount : ℝ) + (CTop.wireCount : ℝ)
          ≤ ((9 + 4 * c_d) * (t : ℝ) + 11 + 241 * (B₀ : ℝ) + 2048 * ((t : ℝ) + 2)) * (m : ℝ) := hsum_b
        _ ≤ (c_next * ((iterStar f r : ℝ) + 1)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg m)
        _ = c_next * (m : ℝ) * ((iterStar f r : ℝ) + 1) := by ring
    · intro x hxl hxu
      refine ⟨?_, hammingWeight_le _⟩
      have hmem : x ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl, hxu⟩
      have h4m := hMTop_good x hmem
      have heq : hammingWeight (CFull.eval x) =
          (Finset.univ.filter (fun q : Fin (32 * m) =>
            (Finset.univ.filter (fun j : Fin nTot => MTop q j = true ∧ CMid.eval x j = true)).card % 2 = 1)).card := by
        unfold hammingWeight; congr 1; ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, CFull, XORCircuit.comp_eval,
          CTop, XORCircuit.ofBipartite_eval, decide_eq_true_eq]
      rw [heq]; exact h4m

end PNP.GKPV12HigherDepthRangeDetectors

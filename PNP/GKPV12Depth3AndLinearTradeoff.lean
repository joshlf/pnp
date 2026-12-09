/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GKPV12ArbitraryGateCodeMatroid
import PNP.GKPV12Depth2And3CodeWireBounds
import PNP.GKPV12XORCircuitAndChernoffCore
import PNP.GKPV12HigherDepthRangeDetectors

/-!
# Depth-3 Codes, Linear-Wire Slow-Depth Tradeoff, Explicit Top Layer, and Hashing-to-Codes

This module formalizes the remaining code-construction, explicitness, and hashing-to-code reduction
theorems of:
- Anna Gál, Kristoffer Arnsfelt Hansen, Michal Koucký, Pavel Pudlák, and Emanuele Viola,
  *Tight bounds on computing error-correcting codes by bounded-depth circuits with arbitrary gates*,
  STOC 2012 (`https://doi.org/10.1145/2213977.2214023`) and IEEE Trans. Inf. Theory 59(10):6611–6627,
  2013 (`https://doi.org/10.1109/tit.2013.2270275`).
- Peter Bro Miltersen, *Error correcting codes, perfect hashing circuits, and deterministic dynamic
  dictionaries*, SODA 1998, pp. 556–563.

## Contents

1. **Higher-Depth Hierarchy (`Cor 27`) & Depth-3 `O(m · lg lg m)` Good Linear Codes (`Thm 28`):**
   - `higher_depth_range_detector_hierarchy` and **Corollary 27** (`corollary27_higher_depth_lambda`):
     depth-`(2 k)` / `(2 k + 1)` (`k ≥ 2`) `(1/32, 1/8)`-good linear codes with `O(m (λ_k(m) + 1))`
     wires by iterating **Lemma 25** from **Lemma 26**.
   - **Theorem 28** (`theorem28_depth3_loglog`): depth-`3` `XORCircuit` with `O(m · (lg lg m + 1))`
     wires computing a `(1/32, 1/8)`-good linear code via `k_{i+1} = ⌈k_i^{3/4}⌉`, **Corollary 24**,
     **Corollary 22**, and **Lemma 23**.
2. **Unbounded-Depth Linear-Wire Tradeoff (`Lemma 30`, `Corollary 29`, `Theorem 2`):**
   - `lemma30_depth_tradeoff_step`: depth-`d → d + 2` block-length expansion `m / c₀ → m` adding
     `(9 + (2 c₀^{3/2} + 16) · 32) m` wires via `addTopLayerWithInputs` and **Lemma 21**.
   - `corollary29_linear_wire_tradeoff`: iterating **Lemma 30** `⌈log_{c₀} (f m + 1)⌉` times converts
     `O(m · f(m))` wires at depth `d₀` into linear `O(m)` wires at depth `d₀ + 2 ⌈log_{c₀} (f m + 1)⌉`.
   - `theorem2_linear_wire_slow_depth`: for every `d ≥ 1`, `0 < ρ ≤ 1/32`, `0 < δ ≤ 1/8`, linear
     `O(m)` wires suffice at depth `max 1 (gkpvLambda d m)`.
3. **Explicit Top-Layer Combiner (`Claim 34`) & Sparse Generator-Matrix Factorization:**
   - `claim34_explicit_supergraph`: explicit deterministic bipartite routing from `t = ceilLog2 m`
     geometrically decaying detector groups (`|G_i| ≤ b m / c^{i+1}`) to `ℓ = m / ceilLog2 m`
     super-nodes with degree `O(lg m)` and guaranteed `≥ (α / 2) ℓ` active super-nodes.
   - `claim34_explicit_top_layer`: depth-`1` parity top layer with `O(m)` outputs, `O(lg m)` output
     degree, `O(m lg m)` wires, and `Ω(1)` relative Hamming weight.
   - `LayeredXORMatrixFactorization`: explicit sparse matrix factorization `G = G_d ··· G_1` over
     `ZMod 2` and its transpose `Gᵀ = G₁ᵀ ··· G_dᵀ` preserving total nonzero entry count.
4. **Pairwise-Independent Hashing Implies Good Codes (`Fact 4`) & Lower-Bound Transfer:**
   - `IsPairwiseIndepHash`, `fact4_hash_implies_good_code`, and `fact4_hash_implies_good_code_analytic`.
   - `ArbitraryGateCircuit.fixRightInputs`: depth- and wire-preserving seed specialization transferring
     arbitrary-gate code wire lower bounds directly to pairwise-independent hash circuits.
-/

namespace PNP.GKPV12Depth3AndLinearTradeoff

open scoped BigOperators
open PNP.GKPV12ArbitraryGateCodeMatroid
open PNP.GKPV12Depth2And3CodeWireBounds
open PNP.GKPV12XORCircuitAndChernoffCore
open PNP.GKPV12HigherDepthRangeDetectors

/-! ## Section 1: Higher-Depth Hierarchy (`Cor 27`) & Depth-3 `O(m · lg lg m)` Codes (`Thm 28`) -/

/-- Recursive range-detector wire hierarchy: for every `k ≥ 1`, there exists `c_k ≥ 1` such that
for all `1 ≤ r ≤ m`, there exists a depth-`(2 * k)` `(m, 32 * m, ⌈m / r⌉, m, 4 * m, 32 * m)`-range
detector with at most `c_k * m * (gkpvLambda k r + 1)` wires when `k ≥ 2` (and
`c_1 * m * (gkpvLambda 1 r + 1)²` wires when `k = 1`). -/
theorem higher_depth_range_detector_hierarchy :
    ∀ k : Nat, 1 ≤ k → ∃ c_k : ℝ, 1 ≤ c_k ∧ ∀ (m r : Nat), 1 ≤ r → r ≤ m →
      ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
        C.HasDepth (2 * k) ∧
        (C.wireCount : ℝ) ≤ c_k * (m : ℝ) *
          (if k = 1 then ((gkpvLambda 1 r : ℝ) + 1) ^ 2 else (gkpvLambda k r : ℝ) + 1) ∧
        C.IsRangeDetector (Nat.ceil ((m : ℝ) / (r : ℝ))) m (4 * m) (32 * m) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
      intro _
      cases k with
      | zero =>
          obtain ⟨c₂, hc₂, h26⟩ := lemma26_depth2_base_log_sq
          refine ⟨max 1 c₂, le_max_left _ _, fun m r hr1 hrm => ?_⟩
          obtain ⟨N, C, hdep, hwire, hdet⟩ := h26 m r hr1 hrm
          refine ⟨N, C, hdep, ?_, hdet⟩
          simp only [↓reduceIte, gkpvLambda]
          have hle := le_max_right (1 : ℝ) c₂
          have hnn : 0 ≤ (m : ℝ) * ((ceilLog2 r : ℝ) + 1) ^ 2 := by positivity
          calc (C.wireCount : ℝ) ≤ c₂ * (m : ℝ) * ((ceilLog2 r : ℝ) + 1) ^ 2 := hwire
            _ = c₂ * ((m : ℝ) * ((ceilLog2 r : ℝ) + 1) ^ 2) := by ring
            _ ≤ max 1 c₂ * ((m : ℝ) * ((ceilLog2 r : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_right hle hnn
            _ = max 1 c₂ * (m : ℝ) * ((ceilLog2 r : ℝ) + 1) ^ 2 := by ring
      | succ k' =>
          obtain ⟨c_prev, hc_prev, hprev⟩ := ih (by omega)
          have hbase_sq : ∀ (m r : Nat), 1 ≤ r → r ≤ m →
              ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
                C.HasDepth (2 * (k' + 1)) ∧
                (C.wireCount : ℝ) ≤ c_prev * (m : ℝ) * ((gkpvLambda (k' + 1) r : ℝ) + 1) ^ 2 ∧
                C.IsRangeDetector (Nat.ceil ((m : ℝ) / (r : ℝ))) m (4 * m) (32 * m) := by
            intro m r hr1 hrm
            obtain ⟨N, C, hdep, hwire, hdet⟩ := hprev m r hr1 hrm
            refine ⟨N, C, hdep, ?_, hdet⟩
            by_cases hk0 : k' = 0
            · subst hk0; simpa using hwire
            · simp only [show k' + 1 ≠ 1 by omega, ↓reduceIte] at hwire
              have hge1 : (1 : ℝ) ≤ (gkpvLambda (k' + 1) r : ℝ) + 1 := by
                have : (0 : ℝ) ≤ (gkpvLambda (k' + 1) r : ℝ) := Nat.cast_nonneg _
                linarith
              have hsq : (gkpvLambda (k' + 1) r : ℝ) + 1 ≤ ((gkpvLambda (k' + 1) r : ℝ) + 1) ^ 2 := by nlinarith
              calc (C.wireCount : ℝ) ≤ c_prev * (m : ℝ) * ((gkpvLambda (k' + 1) r : ℝ) + 1) := hwire
                _ ≤ c_prev * (m : ℝ) * ((gkpvLambda (k' + 1) r : ℝ) + 1) ^ 2 :=
                    mul_le_mul_of_nonneg_left hsq (by positivity)
          obtain ⟨c_next, hc_next, hnext⟩ := lemma25_depth_recursion (d := 2 * (k' + 1)) (by omega)
            hc_prev (gkpvLambda_mono (k' + 1) (by omega))
            (gkpvLambda_unbounded (k' + 1) (by omega))
            (gkpvLambda_le_ceilLog2 (k' + 1) (by omega)) hbase_sq
          refine ⟨max 1 c_next, le_max_left _ _, fun m r hr1 hrm => ?_⟩
          obtain ⟨N, C, hdep, hwire, hdet⟩ := hnext m r hr1 hrm
          have hdep_eq : 2 * (k' + 1) + 2 = 2 * (k' + 2) := by omega
          refine ⟨N, C, hdep_eq ▸ hdep, ?_, hdet⟩
          simp only [show k' + 2 ≠ 1 by omega, ↓reduceIte]
          change (C.wireCount : ℝ) ≤ max 1 c_next * (m : ℝ) * ((iterStar (gkpvLambda (k' + 1)) r : ℝ) + 1)
          have hle := le_max_right (1 : ℝ) c_next
          have hnn : 0 ≤ (m : ℝ) * ((iterStar (gkpvLambda (k' + 1)) r : ℝ) + 1) := by positivity
          calc (C.wireCount : ℝ) ≤ c_next * (m : ℝ) * ((iterStar (gkpvLambda (k' + 1)) r : ℝ) + 1) := hwire
            _ = c_next * ((m : ℝ) * ((iterStar (gkpvLambda (k' + 1)) r : ℝ) + 1)) := by ring
            _ ≤ max 1 c_next * ((m : ℝ) * ((iterStar (gkpvLambda (k' + 1)) r : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right hle hnn
            _ = max 1 c_next * (m : ℝ) * ((iterStar (gkpvLambda (k' + 1)) r : ℝ) + 1) := by ring

/-- **Corollary 27 (Higher-Depth `O(m · λ_k(m))`-Wire Good Linear Codes, GKPV 2012/2013):**
For every integer `k ≥ 2`, there exists a constant `c_k > 0` such that for every `m ≥ 1`, there
exists a depth-`(2 * k)` (hence also depth-`(2 * k + 1)`) `XORCircuit` with `m` inputs, `32 * m`
outputs, and at most `c_k * m * (gkpvLambda k m + 1)` wires computing a `(1/32, 1/8)`-good linear
code (in fact an `(m, 32 * m, 1, m, 4 * m, 32 * m)`-range detector). -/
theorem corollary27_higher_depth_lambda {k : Nat} (hk : 2 ≤ k) :
    ∃ c_k : ℝ, 0 < c_k ∧ ∀ m : Nat, 1 ≤ m →
      ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
        C.HasDepth (2 * k) ∧ C.HasDepth (2 * k + 1) ∧
        (C.wireCount : ℝ) ≤ c_k * (m : ℝ) * ((gkpvLambda k m : ℝ) + 1) ∧
        C.IsRangeDetector 1 m (4 * m) (32 * m) ∧
        IsGoodCode C.toArbitraryGateCircuit.eval (1 / 32 : ℝ) (1 / 8 : ℝ) := by
  obtain ⟨c_k, hc_k, hhier⟩ := higher_depth_range_detector_hierarchy k (by omega)
  refine ⟨c_k, by linarith, fun m hm => ?_⟩
  obtain ⟨N, C, hdep, hwire, hdet⟩ := hhier m m hm le_rfl
  simp only [show k ≠ 1 by omega, ↓reduceIte] at hwire
  have hceil1 : Nat.ceil ((m : ℝ) / (m : ℝ)) = 1 := by
    rw [div_self (by exact_mod_cast (by omega : m ≠ 0)), Nat.ceil_one]
  rw [hceil1] at hdet
  have hdep2 : C.HasDepth (2 * k + 1) := by
    rcases hdep with ⟨L, hs, hl⟩; exact ⟨L, hs, fun v => le_trans (hl v) (by omega)⟩
  have hgood : IsGoodCode C.toArbitraryGateCircuit.eval (1 / 32 : ℝ) (1 / 8 : ℝ) :=
    C.rangeDetector_isGoodCode hdet (by push_cast; ring_nf; exact le_rfl)
      (by push_cast; ring_nf; exact le_rfl)
  exact ⟨N, C, hdep, hdep2, hwire, hdet, hgood⟩

/-- **Theorem 28 (Depth-3 `O(m · lg lg m)`-Wire Good Linear Codes, GKPV 2012/2013):**
There exists a universal constant `c₃ > 0` such that for every `m ≥ 1`, there exists a depth-`3`
`XORCircuit` with `m` inputs, `32 * m` outputs, and at most `c₃ * m * (ceilLog2 (ceilLog2 m) + 1)`
wires computing a `(1/32, 1/8)`-good linear code (an `(m, 32 * m, 1, m, 4 * m, 32 * m)`-range
detector). -/
theorem theorem28_depth3_loglog :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ m : Nat, 1 ≤ m →
      ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
        C.HasDepth 3 ∧
        (C.wireCount : ℝ) ≤ c₃ * (m : ℝ) * ((ceilLog2 (ceilLog2 m) : ℝ) + 1) ∧
        C.IsRangeDetector 1 m (4 * m) (32 * m) ∧
        IsGoodCode C.toArbitraryGateCircuit.eval (1 / 32 : ℝ) (1 / 8 : ℝ) := by
  classical
  have hc0_256 : 256 ≤ gkpvC0 := by unfold gkpvC0; norm_num
  -- Step function `stepK a = ⌈a^{3/4}⌉` decreases `ceilLog2 a` by factor `≤ 7/8` per step (`a ≥ 256`).
  let stepK (a : Nat) : Nat := Nat.ceil ((a : ℝ) ^ (3 / 4 : ℝ))
  have hstep_log : ∀ a : Nat, 256 ≤ a → 8 * ceilLog2 (stepK a) ≤ 7 * ceilLog2 a := by
    intro a ha
    let L := ceilLog2 a
    have hL8 : 8 ≤ L := by
      have h1 := ceilLog2_mono ha; have h256 : ceilLog2 256 = 8 := by decide
      dsimp only [L]; omega
    have ha_pow : (a : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) a
    have h34_pow : (a : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ ((3 * L / 4 + 1 : Nat) : ℝ) := by
      have h1 : (a : ℝ) ^ (3 / 4 : ℝ) ≤ ((2 : ℝ) ^ (L : ℝ)) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg a) (by simpa [Real.rpow_natCast] using ha_pow) (by norm_num)
      have h2 : ((2 : ℝ) ^ (L : ℝ)) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ ((L : ℝ) * (3 / 4 : ℝ)) := by
        rw [← Real.rpow_mul (by norm_num)]
      have h3 : (L : ℝ) * (3 / 4 : ℝ) ≤ ((3 * L / 4 + 1 : Nat) : ℝ) := by
        have hnat : 3 * L < 4 * (3 * L / 4 + 1) := by omega
        have hr : (3 * L : ℝ) < 4 * ((3 * L / 4 + 1 : Nat) : ℝ) := by exact_mod_cast hnat
        linarith
      exact h1.trans (h2 ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) h3)
    have hstep_le_pow : stepK a ≤ 2 ^ (3 * L / 4 + 1) := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact h34_pow
    have hclog_le : ceilLog2 (stepK a) ≤ 3 * L / 4 + 1 :=
      (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hstep_le_pow
    change 8 * ceilLog2 (stepK a) ≤ 7 * L
    omega
  -- Chain `k3Seq k0 i` reaches `≤ gkpvC0` in at most `8 * ceilLog2 (ceilLog2 k0) + 16` steps.
  let k3Seq (k0 : Nat) : Nat → Nat := fun i => Nat.rec k0 (fun _ prev => stepK prev) i
  have hshift_gen : ∀ (b s j : Nat), k3Seq b (s + j) = k3Seq (k3Seq b s) j := by
    intro b s j; induction j with
    | zero => rfl
    | succ j ihj =>
        change stepK (k3Seq b (s + j)) = stepK (k3Seq (k3Seq b s) j)
        rw [ihj]
  have hmono_le_c0 : ∀ (b r : Nat), b ≤ gkpvC0 → k3Seq b r ≤ gkpvC0 := by
    intro b r hb; induction r with
    | zero => exact hb
    | succ r ihr =>
        change stepK (k3Seq b r) ≤ gkpvC0
        apply Nat.ceil_le.mpr
        have h1 : (Nat.cast (k3Seq b r) : ℝ) ≤ (gkpvC0 : ℝ) := by exact_mod_cast ihr
        have hc01 : (1 : ℝ) ≤ (gkpvC0 : ℝ) := by exact_mod_cast (by omega : 1 ≤ gkpvC0)
        calc (Nat.cast (k3Seq b r) : ℝ) ^ (3 / 4 : ℝ)
            ≤ (gkpvC0 : ℝ) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num)
          _ ≤ (gkpvC0 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc01 (by norm_num)
          _ = (gkpvC0 : ℝ) := Real.rpow_one _
  have hfirst_le : ∀ (a n : Nat), k3Seq a n ≤ gkpvC0 →
      ∃ t ≤ n, k3Seq a t ≤ gkpvC0 ∧ ∀ i < t, gkpvC0 < k3Seq a i := by
    intro a n; induction n with
    | zero => intro h0; exact ⟨0, le_rfl, h0, fun i hi => by omega⟩
    | succ n ihn =>
        intro hsn
        rcases le_or_gt (k3Seq a n) gkpvC0 with hn | hn
        · obtain ⟨t, ht, htle, hti⟩ := ihn hn
          exact ⟨t, le_trans ht (Nat.le_succ n), htle, hti⟩
        · refine ⟨n + 1, le_rfl, hsn, fun i hi => ?_⟩
          rcases lt_or_ge gkpvC0 (k3Seq a i) with hgt | hle
          · exact hgt
          · exfalso
            have h1 := hmono_le_c0 (k3Seq a i) (n - i) hle
            rw [← hshift_gen a i (n - i), show i + (n - i) = n by omega] at h1
            omega
  have h8step_half : ∀ a : Nat, 256 ≤ k3Seq a 8 → 2 * ceilLog2 (k3Seq a 8) ≤ ceilLog2 a := by
    intro a h8
    have hge_all : ∀ j : Nat, j ≤ 8 → 256 ≤ k3Seq a j := by
      intro j hj
      rcases le_or_gt 256 (k3Seq a j) with hge | hlt
      · exact hge
      · exfalso
        have hstay : ∀ r : Nat, k3Seq a (j + r) < 256 := by
          intro r; induction r with
          | zero => simpa using hlt
          | succ r ihr =>
              change stepK (k3Seq a (j + r)) < 256
              have h1 : (Nat.cast (k3Seq a (j + r)) : ℝ) < 256 := by exact_mod_cast ihr
              have h2 : (Nat.cast (k3Seq a (j + r)) : ℝ) ^ (3 / 4 : ℝ) < (256 : ℝ) ^ (3 / 4 : ℝ) :=
                Real.rpow_lt_rpow (Nat.cast_nonneg _) h1 (by norm_num)
              have h256 : (256 : ℝ) ^ (3 / 4 : ℝ) = 64 := by
                have : (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) := by norm_num
                rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
              rw [h256] at h2
              have hceil : stepK (k3Seq a (j + r)) ≤ 64 :=
                Nat.ceil_le.mpr (by push_cast; linarith only [h2])
              omega
        have := hstay (8 - j); rw [show j + (8 - j) = 8 by omega] at this; omega
    have hstep8 : ∀ j : Nat, j ≤ 8 → 8 ^ j * ceilLog2 (k3Seq a j) ≤ 7 ^ j * ceilLog2 a := by
      intro j hj; induction j with
      | zero => simp [k3Seq]
      | succ j ihj =>
          have h1 := hstep_log (k3Seq a j) (hge_all j (by omega))
          have h2 := ihj (by omega)
          have h3 : 8 ^ (j + 1) * ceilLog2 (k3Seq a (j + 1)) =
              8 ^ j * (8 * ceilLog2 (stepK (k3Seq a j))) := by rw [pow_succ]; ring
          have h4 : 7 ^ (j + 1) * ceilLog2 a = 7 * (7 ^ j * ceilLog2 a) := by rw [pow_succ]; ring
          rw [h3, h4]
          calc 8 ^ j * (8 * ceilLog2 (stepK (k3Seq a j)))
              ≤ 8 ^ j * (7 * ceilLog2 (k3Seq a j)) := Nat.mul_le_mul_left _ h1
            _ = 7 * (8 ^ j * ceilLog2 (k3Seq a j)) := by ring
            _ ≤ 7 * (7 ^ j * ceilLog2 a) := Nat.mul_le_mul_left 7 h2
    have hfin := hstep8 8 le_rfl
    have h78 : 2 * 7 ^ 8 ≤ 8 ^ 8 := by decide
    nlinarith
  have hk3_len : ∀ a : Nat, ∃ t : Nat, t ≤ 8 * ceilLog2 (ceilLog2 a) + 16 ∧
      k3Seq a t ≤ gkpvC0 ∧ (∀ i : Nat, i < t → gkpvC0 < k3Seq a i) := by
    intro a
    induction hl : ceilLog2 a using Nat.strong_induction_on generalizing a with
    | h L ih =>
        rcases le_or_gt a gkpvC0 with h0 | h0
        · exact ⟨0, by omega, h0, fun i hi => by omega⟩
        · rcases le_or_gt (k3Seq a 8) gkpvC0 with h8 | h8
          · obtain ⟨t, ht, htle, hti⟩ := hfirst_le a 8 h8
            exact ⟨t, by omega, htle, hti⟩
          · have ha8_256 : 256 ≤ k3Seq a 8 := by omega
            have hhalf := h8step_half a ha8_256
            have hL8 : 8 ≤ L := by
              have h256a : 256 ≤ a := by omega
              have h1 := ceilLog2_mono h256a
              have h256 : ceilLog2 256 = 8 := by decide
              omega
            have hL_lt : ceilLog2 (k3Seq a 8) < L := by omega
            obtain ⟨t', ht'_ub, ht'_le, ht'_gt⟩ := ih _ hL_lt (k3Seq a 8) rfl
            have hcl_pos : 1 ≤ ceilLog2 L := by
              have h1 := ceilLog2_mono (by omega : 2 ≤ L)
              have h2 : ceilLog2 2 = 1 := by decide
              omega
            have hclog_drop : ceilLog2 (ceilLog2 (k3Seq a 8)) + 1 ≤ ceilLog2 L := by
              have hle2 : ceilLog2 (k3Seq a 8) ≤ L / 2 := by omega
              have hpow : 2 ^ ceilLog2 (ceilLog2 (k3Seq a 8)) ≤ 2 ^ (ceilLog2 L - 1) := by
                have h1 : ceilLog2 (k3Seq a 8) ≤ 2 ^ (ceilLog2 L - 1) := by
                  have hL_le : L ≤ 2 ^ ceilLog2 L := Nat.le_pow_clog (by omega : 1 < 2) L
                  have h2eq : 2 ^ ceilLog2 L = 2 * 2 ^ (ceilLog2 L - 1) := by
                    have hsub : ceilLog2 L - 1 + 1 = ceilLog2 L := by omega
                    conv_lhs => rw [← hsub, pow_succ, Nat.mul_comm]
                  omega
                have hcl_le := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h1
                exact Nat.pow_le_pow_right (by omega) hcl_le
              have hcl_le' : ceilLog2 (ceilLog2 (k3Seq a 8)) ≤ ceilLog2 L - 1 :=
                (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
              omega
            have hpref_gt : ∀ j : Nat, j < 8 → gkpvC0 < k3Seq a j := by
              intro j hj
              rcases lt_or_ge gkpvC0 (k3Seq a j) with hgt | hle
              · exact hgt
              · exfalso
                have h1 := hmono_le_c0 (k3Seq a j) (8 - j) hle
                rw [← hshift_gen a j (8 - j), show j + (8 - j) = 8 by omega] at h1
                omega
            refine ⟨8 + t', by omega,
              by rw [hshift_gen a 8 t']; exact ht'_le, fun i hi => ?_⟩
            by_cases hi8 : i < 8
            · exact hpref_gt i hi8
            · rw [show i = 8 + (i - 8) by omega, hshift_gen a 8 (i - 8)]
              exact ht'_gt (i - 8) (by omega)
  let M3 : Nat := (2 * gkpvC0 + 4) ^ 4
  let c₃ : ℝ := 7712 * (M3 : ℝ) + 241 * ((gkpvC0 : ℝ) ^ 2) + 200000
  have hc₃_pos : 0 < c₃ := by
    dsimp only [c₃]
    have h1 : 0 ≤ (M3 : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ (gkpvC0 : ℝ) ^ 2 := sq_nonneg _
    linarith only [h1, h2]
  refine ⟨c₃, hc₃_pos, ?_⟩
  intro m hm1
  by_cases hm_lt : m < M3
  · obtain ⟨N, C, hdep, hwire, hdet⟩ := small_m_depth1_32m_detector hm1 (by omega : 1 ≤ 3)
    have hgood : IsGoodCode C.toArbitraryGateCircuit.eval (1 / 32 : ℝ) (1 / 8 : ℝ) :=
      C.rangeDetector_isGoodCode hdet (by push_cast; ring_nf; exact le_rfl)
        (by push_cast; ring_nf; exact le_rfl)
    refine ⟨N, C, hdep, ?_, hdet, hgood⟩
    have hw_r : (C.wireCount : ℝ) ≤ 7712 * (M3 : ℝ) * (m : ℝ) := by
      have : C.wireCount ≤ 7712 * M3 * m := by nlinarith only [hwire, hm_lt]
      exact_mod_cast this
    have hc : 7712 * (M3 : ℝ) ≤ c₃ := by
      dsimp only [c₃]; have h2 : 0 ≤ (gkpvC0 : ℝ) ^ 2 := sq_nonneg _; linarith only [h2]
    have h1 : (1 : ℝ) ≤ (ceilLog2 (ceilLog2 m) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (ceilLog2 (ceilLog2 m) : ℝ) := Nat.cast_nonneg _
      linarith
    have hcm : 0 ≤ c₃ * (m : ℝ) := mul_nonneg (le_of_lt hc₃_pos) (Nat.cast_nonneg m)
    calc (C.wireCount : ℝ) ≤ 7712 * (M3 : ℝ) * (m : ℝ) := hw_r
      _ ≤ c₃ * (m : ℝ) := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m)
      _ ≤ c₃ * (m : ℝ) * ((ceilLog2 (ceilLog2 m) : ℝ) + 1) := le_mul_of_one_le_right hcm h1
  · push Not at hm_lt
    have hm_c02 : gkpvC0 ^ 2 ≤ m := by
      have h1 : gkpvC0 ^ 2 ≤ (2 * gkpvC0 + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (2 * gkpvC0 + 4) ^ 2 ≤ M3 :=
        Nat.pow_le_pow_right (by omega : 0 < 2 * gkpvC0 + 4) (by omega : 2 ≤ 4)
      exact le_trans (le_trans h1 h2) hm_lt
    let k0 : Nat := Nat.sqrt m
    have hk02 : k0 ^ 2 ≤ m := by rw [sq]; exact Nat.sqrt_le m
    have hk0_le_m : k0 ≤ m := Nat.sqrt_le_self m
    obtain ⟨t, ht_ub, hkt_le, hki_gt⟩ := hk3_len k0
    have ht_ub_m : t ≤ 8 * ceilLog2 (ceilLog2 m) + 16 :=
      ht_ub.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8
        (ceilLog2_mono (ceilLog2_mono hk0_le_m))) 16)
    have hki_le_k0 : ∀ i : Nat, i ≤ t → k3Seq k0 i ≤ k0 := by
      intro i hi; induction i with
      | zero => exact le_rfl
      | succ j ih =>
          have hj_gt : gkpvC0 < k3Seq k0 j := hki_gt j (by omega)
          have hprev := ih (by omega)
          have hle : stepK (k3Seq k0 j) ≤ k3Seq k0 j := by
            apply Nat.ceil_le.mpr
            have h1 : (1 : ℝ) ≤ (Nat.cast (k3Seq k0 j) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ k3Seq k0 j)
            calc (Nat.cast (k3Seq k0 j) : ℝ) ^ (3 / 4 : ℝ)
                ≤ (Nat.cast (k3Seq k0 j) : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
              _ = (Nat.cast (k3Seq k0 j) : ℝ) := Real.rpow_one _
          exact le_trans hle hprev
    have hWi : ∀ i : Fin t,
        1 ≤ m / k3Seq k0 i.val ∧
        ∃ (N : Nat) (C : XORCircuit m (32 * (m / k3Seq k0 i.val)) N),
          C.HasDepth 2 ∧ C.wireCount ≤ 250 * m ∧
          C.IsRangeDetector (Nat.ceil ((m : ℝ) / (Nat.cast (k3Seq k0 i.val) : ℝ) ^ 2))
            (Nat.floor ((m : ℝ) / (Nat.cast (k3Seq k0 i.val) : ℝ) ^ (3 / 2 : ℝ)))
            (4 * (m / k3Seq k0 i.val)) (32 * (m / k3Seq k0 i.val)) := by
      intro i
      have hki_gt0 : gkpvC0 < k3Seq k0 i.val := hki_gt i.val i.isLt
      have hki2 : (k3Seq k0 i.val) ^ 2 ≤ m :=
        le_trans (Nat.pow_le_pow_left (hki_le_k0 i.val (le_of_lt i.isLt)) 2) hk02
      exact corollary24_depth2_medium_weight (le_of_lt hki_gt0) hki2
    obtain ⟨hnS_pos, NS, CS, hdepS, hwireS, hdetS⟩ := corollary22_depth2_small_weight hm_c02
    have hc02_pos : 1 ≤ gkpvC0 ^ 2 := Nat.one_le_pow 2 gkpvC0 (by omega)
    obtain ⟨NB, CB, hdepB, hwireB, hdetB⟩ := lemma23_depth1_linear_k hc02_pos hm_c02
    let nW : Fin t → Nat := fun i => 32 * (m / k3Seq k0 i.val)
    let Wfam : ∀ i : Fin t, BundledXOR m (nW i) :=
      fun i => ⟨(hWi i).2.choose, (hWi i).2.choose_spec.choose⟩
    let WS : BundledXOR m (2 * (m / Nat.sqrt m)) := ⟨NS, CS⟩
    let WB : BundledXOR m (32 * m) := ⟨NB, CB⟩
    let nOf : Fin (t + 2) → Nat := nPlusTwo nW (2 * (m / Nat.sqrt m)) (32 * m)
    let Ws : ∀ idx : Fin (t + 2), BundledXOR m (nOf idx) := bundlePlusTwo nW Wfam WS WB
    have hnOf_pos : ∀ idx : Fin (t + 2), 0 < nOf idx :=
      nPlusTwo_pos nW (fun i => by have h := (hWi i).1; dsimp only [nW]; omega)
        (by omega) (by omega)
    have hWs_dep : ∀ idx : Fin (t + 2), (Ws idx).circ.HasDepth 2 :=
      bundlePlusTwo_hasDepth nW Wfam WS WB
        (fun i => (hWi i).2.choose_spec.choose_spec.1) hdepS
        (by rcases hdepB with ⟨L, hs, hl⟩; exact ⟨L, hs, fun v => le_trans (hl v) (by omega)⟩)
    obtain ⟨nTot, NMid, CMid, B, hdepMid, hwireMid, hcardB, hevalB⟩ :=
      parFamily_exists (d := 2) (by omega) nOf Ws hWs_dep
    let NonZero := (Finset.univ : Finset (Fin m → Bool)).filter (fun x => 1 ≤ hammingWeight x)
    have hNZ_lt : NonZero.card < 2 ^ m := by
      have hnot : (fun _ : Fin m => false) ∉ NonZero := by
        simp only [NonZero, Finset.mem_filter, Finset.mem_univ, true_and]
        have hz : hammingWeight (fun _ : Fin m => false) = 0 := by simp [hammingWeight]
        omega
      have hss : NonZero ⊂ Finset.univ := Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr
        ⟨fun _ => false, Finset.mem_univ _, hnot⟩
      simpa [Finset.card_univ] using Finset.card_lt_card hss
    have hcover : ∀ x ∈ NonZero, ∃ idx : Fin (t + 2),
        (2 : ℝ) ≤ (((B idx).filter (fun j => CMid.eval x j = true)).card : ℝ) / ((B idx).card : ℝ) * (64 : ℝ) := by
      intro x hx
      have hx1 : 1 ≤ hammingWeight x := (Finset.mem_filter.mp hx).2
      have hxu : hammingWeight x ≤ m := hammingWeight_le x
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
        have hdens : (1 / 32 : ℝ) ≤
            (hammingWeight (CS.eval x) : ℝ) / ((2 * (m / Nat.sqrt m) : Nat) : ℝ) := by
          rw [le_div_iff₀ (by rw [Nat.cast_mul, Nat.cast_ofNat]; positivity), Nat.cast_mul, Nat.cast_ofNat]
          linarith only [hwt_ge]
        linarith only [hdens]
      · by_cases hB : Nat.ceil ((m : ℝ) / (gkpvC0 ^ 2 : Nat)) ≤ hammingWeight x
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
        · have hge_k0 : Nat.ceil ((m : ℝ) / (Nat.cast k0 : ℝ) ^ 2) ≤ hammingWeight x := by
            have hk0_ge : 4 ≤ k0 := le_trans (by omega : 4 ≤ gkpvC0) (Nat.le_sqrt.mpr hm_c02)
            have hlt_s : m < (k0 + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt m
            have hm_le2 : m ≤ 2 * k0 ^ 2 := by nlinarith only [hk0_ge, hlt_s]
            have hk0_rpos : (0 : ℝ) < (Nat.cast k0 : ℝ) ^ 2 := by
              have : (0 : ℝ) < (Nat.cast k0 : ℝ) := by exact_mod_cast (by omega : 0 < k0)
              positivity
            have hdiv2 : (m : ℝ) / (Nat.cast k0 : ℝ) ^ 2 ≤ 2 := by
              rw [div_le_iff₀ hk0_rpos]; exact_mod_cast hm_le2
            have hc2 : Nat.ceil ((m : ℝ) / (Nat.cast k0 : ℝ) ^ 2) ≤ 2 := Nat.ceil_le.mpr hdiv2
            have hfl2 : 2 ≤ Nat.floor ((m : ℝ) ^ (1 / 4 : ℝ)) := by
              apply Nat.le_floor
              have h16 : (16 : ℝ) ≤ (m : ℝ) := by
                have h16m : 16 ≤ m := le_trans (by nlinarith only [hc0_256] : 16 ≤ gkpvC0 ^ 2) hm_c02
                exact_mod_cast h16m
              calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
                    rw [← Real.rpow_mul (by norm_num)]; norm_num
                _ = (16 : ℝ) ^ (1 / 4 : ℝ) := by norm_num
                _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
            exact le_trans hc2 (le_trans hfl2 (le_of_lt (Nat.lt_of_not_ge hS)))
          have hlt_kt : hammingWeight x < Nat.ceil ((m : ℝ) / (Nat.cast (k3Seq k0 t) : ℝ) ^ 2) := by
            have hkt_pos : 1 ≤ k3Seq k0 t := by
              cases ht0 : t with
              | zero => exact le_trans (by omega : 1 ≤ gkpvC0) (Nat.le_sqrt.mpr hm_c02)
              | succ s =>
                  have hgt_s := hki_gt s (by omega)
                  have h1 : (1 : ℝ) ≤ (Nat.cast (k3Seq k0 s) : ℝ) := by
                    exact_mod_cast (by omega : 1 ≤ k3Seq k0 s)
                  change 1 ≤ Nat.ceil ((Nat.cast (k3Seq k0 s) : ℝ) ^ (3 / 4 : ℝ))
                  exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith only [h1]) _)
            have hkt_rpos : (0 : ℝ) < (Nat.cast (k3Seq k0 t) : ℝ) ^ 2 := by
              have : (0 : ℝ) < (Nat.cast (k3Seq k0 t) : ℝ) := by exact_mod_cast hkt_pos
              positivity
            have hdiv : (m : ℝ) / ((gkpvC0 ^ 2 : Nat) : ℝ) ≤
                (m : ℝ) / (Nat.cast (k3Seq k0 t) : ℝ) ^ 2 := by
              apply div_le_div_of_nonneg_left (Nat.cast_nonneg m) hkt_rpos
              have : (k3Seq k0 t) ^ 2 ≤ gkpvC0 ^ 2 := Nat.pow_le_pow_left hkt_le 2
              exact_mod_cast this
            exact lt_of_lt_of_le (Nat.lt_of_not_ge hB) (Nat.ceil_mono hdiv)
          have hoverlap : ∀ i : Nat, Nat.ceil ((m : ℝ) / (Nat.cast (k3Seq k0 (i + 1)) : ℝ) ^ 2) ≤
              Nat.ceil ((m : ℝ) / (Nat.cast (k3Seq k0 i) : ℝ) ^ (3 / 2 : ℝ)) := by
            intro i
            rcases Nat.eq_zero_or_pos (k3Seq k0 i) with h0 | hpos
            · have hstep0 : k3Seq k0 (i + 1) = 0 := by
                change Nat.ceil ((Nat.cast (k3Seq k0 i) : ℝ) ^ (3 / 4 : ℝ)) = 0
                rw [h0]; norm_num
              rw [h0, hstep0]; norm_num
            · apply Nat.ceil_mono
              have hki_pos : (0 : ℝ) < (Nat.cast (k3Seq k0 i) : ℝ) := by exact_mod_cast hpos
              have hle : (Nat.cast (k3Seq k0 i) : ℝ) ^ (3 / 4 : ℝ) ≤
                  (Nat.cast (k3Seq k0 (i + 1)) : ℝ) := Nat.le_ceil _
              have hsq : (Nat.cast (k3Seq k0 i) : ℝ) ^ (3 / 2 : ℝ) ≤
                  (Nat.cast (k3Seq k0 (i + 1)) : ℝ) ^ 2 := by
                calc (Nat.cast (k3Seq k0 i) : ℝ) ^ (3 / 2 : ℝ)
                    = ((Nat.cast (k3Seq k0 i) : ℝ) ^ (3 / 4 : ℝ)) ^ (2 : ℝ) := by
                      rw [← Real.rpow_mul (le_of_lt hki_pos)]; norm_num
                  _ = ((Nat.cast (k3Seq k0 i) : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := Real.rpow_two _
                  _ ≤ (Nat.cast (k3Seq k0 (i + 1)) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) (Real.rpow_pos_of_pos hki_pos _) hsq
          have ht_pos : 0 < t := by
            by_contra ht0; have ht_eq : t = 0 := by omega
            rw [ht_eq] at hlt_kt
            change hammingWeight x < Nat.ceil ((m : ℝ) / (Nat.cast k0 : ℝ) ^ 2) at hlt_kt
            omega
          let Sidx := (Finset.range t).filter (fun i =>
            Nat.ceil ((m : ℝ) / (Nat.cast (k3Seq k0 i) : ℝ) ^ 2) ≤ hammingWeight x)
          have hS_ne : Sidx.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_pos, hge_k0⟩⟩
          let i0 := Sidx.max' hS_ne
          have hi0_mem := Finset.mem_filter.mp (Finset.max'_mem Sidx hS_ne)
          have hi0_lt : i0 < t := Finset.mem_range.mp hi0_mem.1
          have hi0_lb : Nat.ceil ((m : ℝ) / (Nat.cast (k3Seq k0 i0) : ℝ) ^ 2) ≤ hammingWeight x := hi0_mem.2
          have hi0_ub : hammingWeight x ≤ Nat.floor ((m : ℝ) / (Nat.cast (k3Seq k0 i0) : ℝ) ^ (3 / 2 : ℝ)) := by
            have hlt_next : hammingWeight x < Nat.ceil ((m : ℝ) / (Nat.cast (k3Seq k0 (i0 + 1)) : ℝ) ^ 2) := by
              by_cases hlast : i0 + 1 = t
              · rwa [hlast]
              · by_contra hge; push Not at hge
                have hmem : i0 + 1 ∈ Sidx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
                have := Finset.le_max' Sidx (i0 + 1) hmem; omega
            have hlt_32 : hammingWeight x < Nat.ceil ((m : ℝ) / (Nat.cast (k3Seq k0 i0) : ℝ) ^ (3 / 2 : ℝ)) :=
              lt_of_lt_of_le hlt_next (hoverlap i0)
            rcases nat_le_floor_or_ceil_le (hammingWeight x)
                (by positivity : 0 ≤ (m : ℝ) / (Nat.cast (k3Seq k0 i0) : ℝ) ^ (3 / 2 : ℝ)) with h | h
            · exact h
            · omega
          let idx0 : Fin (t + 2) := (⟨i0, hi0_lt⟩ : Fin t).castSucc.castSucc
          refine ⟨idx0, ?_⟩
          rw [hevalB x idx0, hcardB idx0]
          have hdet := (hWi ⟨i0, hi0_lt⟩).2.choose_spec.choose_spec.2.2 x hi0_lb hi0_ub
          let ni := m / k3Seq k0 i0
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
              (hammingWeight ((hWi ⟨i0, hi0_lt⟩).2.choose_spec.choose.eval x) : ℝ) /
                ((32 * ni : Nat) : ℝ) := by
            rw [le_div_iff₀ (by rw [Nat.cast_mul, Nat.cast_ofNat]; positivity), Nat.cast_mul, Nat.cast_ofNat]
            linarith only [hwt_ge]
          linarith only [hdens]
    obtain ⟨MTop, hMTop_deg, hMTop_good⟩ :=
      xor_top_layer_combiner hm1 B (fun idx => by rw [hcardB idx]; exact hnOf_pos idx)
        (fun _ => 64) NonZero hNZ_lt CMid.eval hcover
    let CTop := XORCircuit.ofBipartite MTop
    let CFull := CMid.comp CTop
    have hdet_full : CFull.IsRangeDetector 1 m (4 * m) (32 * m) := by
      intro x hx1 _
      refine ⟨?_, hammingWeight_le _⟩
      have hmem : x ∈ NonZero := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
      have h4m := hMTop_good x hmem
      have heq : hammingWeight (CFull.eval x) =
          (Finset.univ.filter (fun q : Fin (32 * m) =>
            (Finset.univ.filter (fun j : Fin nTot => MTop q j = true ∧ CMid.eval x j = true)).card % 2 = 1)).card := by
        unfold hammingWeight; congr 1; ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, CFull, XORCircuit.comp_eval,
          CTop, XORCircuit.ofBipartite_eval, decide_eq_true_eq]
      rw [heq]; exact h4m
    have hgood : IsGoodCode CFull.toArbitraryGateCircuit.eval (1 / 32 : ℝ) (1 / 8 : ℝ) :=
      CFull.rangeDetector_isGoodCode hdet_full (by push_cast; ring_nf; exact le_rfl)
        (by push_cast; ring_nf; exact le_rfl)
    refine ⟨NMid + (nTot + 32 * m), CFull,
      XORCircuit.comp_hasDepth (d₁ := 2) (d₂ := 1) CMid CTop hdepMid
        (XORCircuit.ofBipartite_hasDepth MTop), ?_, hdet_full, hgood⟩
    have hmid_w : CMid.wireCount ≤ (250 * t + 11 + 241 * gkpvC0 ^ 2) * m := by
      rw [hwireMid, show Ws = bundlePlusTwo nW Wfam WS WB from rfl, bundlePlusTwo_sum_wireCount]
      have hW_sum : (∑ i : Fin t, (Wfam i).circ.wireCount) ≤ t * (250 * m) := by
        calc _ ≤ ∑ _i : Fin t, (250 * m) :=
              Finset.sum_le_sum (fun i _ => (hWi i).2.choose_spec.choose_spec.2.1)
          _ = t * (250 * m) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hS_w : WS.circ.wireCount ≤ 11 * m := hwireS
      have hB_w : WB.circ.wireCount ≤ 241 * gkpvC0 ^ 2 * m := by nlinarith only [hwireB]
      have hring : t * (250 * m) + 11 * m + 241 * gkpvC0 ^ 2 * m =
          (250 * t + 11 + 241 * gkpvC0 ^ 2) * m := by ring
      omega
    have htop_w : CTop.wireCount ≤ 2048 * (t + 2) * m := by
      rw [XORCircuit.ofBipartite_wireCount]
      calc ∑ q : Fin (32 * m), ∑ j : Fin nTot, (if MTop q j = true then 1 else 0)
          = ∑ q : Fin (32 * m), (Finset.univ.filter (fun j : Fin nTot => MTop q j = true)).card :=
            Finset.sum_congr rfl (fun q _ => (Finset.card_filter _ _).symm)
        _ ≤ ∑ _q : Fin (32 * m), (∑ _idx : Fin (t + 2), 64) := Finset.sum_le_sum (fun q _ => hMTop_deg q)
        _ = 2048 * (t + 2) * m := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hcomp_w : (CFull.wireCount : ℝ) = (CMid.wireCount : ℝ) + (CTop.wireCount : ℝ) := by
      exact_mod_cast XORCircuit.comp_wireCount CMid CTop
    have ht_r : (t : ℝ) ≤ 8 * (ceilLog2 (ceilLog2 m) : ℝ) + 16 := by exact_mod_cast ht_ub_m
    have hmid_r : (CMid.wireCount : ℝ) ≤ (250 * (t : ℝ) + 11 + 241 * (gkpvC0 : ℝ) ^ 2) * (m : ℝ) := by
      exact_mod_cast hmid_w
    have htop_r : (CTop.wireCount : ℝ) ≤ 2048 * ((t : ℝ) + 2) * (m : ℝ) := by exact_mod_cast htop_w
    rw [hcomp_w]
    have hcoef : 250 * (t : ℝ) + 11 + 241 * (gkpvC0 : ℝ) ^ 2 + 2048 * ((t : ℝ) + 2) ≤
        c₃ * ((ceilLog2 (ceilLog2 m) : ℝ) + 1) := by
      have h0 : 0 ≤ (ceilLog2 (ceilLog2 m) : ℝ) := Nat.cast_nonneg _
      have hM3 : 0 ≤ (M3 : ℝ) := Nat.cast_nonneg _
      have hc0 : 0 ≤ (gkpvC0 : ℝ) ^ 2 := sq_nonneg (gkpvC0 : ℝ)
      have hpos_c : 0 ≤ 241 * (gkpvC0 : ℝ) ^ 2 + 200000 - 2298 * 8 := by linarith only [hc0]
      have h1 : 2298 * (t : ℝ) ≤ 2298 * (8 * (ceilLog2 (ceilLog2 m) : ℝ) + 16) := by
        linarith only [ht_r]
      have h2 : 11 + 241 * (gkpvC0 : ℝ) ^ 2 + 4096 + 2298 * 16 ≤
          (241 * (gkpvC0 : ℝ) ^ 2 + 200000 - 2298 * 8) * ((ceilLog2 (ceilLog2 m) : ℝ) + 1) :=
        le_trans (by linarith only [hc0]) (le_mul_of_one_le_right hpos_c (by linarith only [h0]))
      have h3 : (2298 * 8 + (241 * (gkpvC0 : ℝ) ^ 2 + 200000 - 2298 * 8)) *
          ((ceilLog2 (ceilLog2 m) : ℝ) + 1) ≤ c₃ * ((ceilLog2 (ceilLog2 m) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by
          have hc_def : c₃ = 7712 * (M3 : ℝ) + 241 * ((gkpvC0 : ℝ) ^ 2) + 200000 := rfl
          linarith only [hc_def, hM3]) (by linarith only [h0])
      linarith only [h1, h2, h3]
    have hsum_b : (CMid.wireCount : ℝ) + (CTop.wireCount : ℝ) ≤
        (250 * (t : ℝ) + 11 + 241 * (gkpvC0 : ℝ) ^ 2 + 2048 * ((t : ℝ) + 2)) * (m : ℝ) := by
      have hring : (250 * (t : ℝ) + 11 + 241 * (gkpvC0 : ℝ) ^ 2) * (m : ℝ) +
          2048 * ((t : ℝ) + 2) * (m : ℝ) =
          (250 * (t : ℝ) + 11 + 241 * (gkpvC0 : ℝ) ^ 2 + 2048 * ((t : ℝ) + 2)) * (m : ℝ) := by ring
      linarith only [hmid_r, htop_r, hring]
    calc (CMid.wireCount : ℝ) + (CTop.wireCount : ℝ)
        ≤ (250 * (t : ℝ) + 11 + 241 * (gkpvC0 : ℝ) ^ 2 + 2048 * ((t : ℝ) + 2)) * (m : ℝ) := hsum_b
      _ ≤ (c₃ * ((ceilLog2 (ceilLog2 m) : ℝ) + 1)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg m)
      _ = c₃ * (m : ℝ) * ((ceilLog2 (ceilLog2 m) : ℝ) + 1) := by ring

/-! ## Section 2: Unbounded-Depth Linear-Wire Tradeoff (`Lem 30`, `Cor 29`, `Thm 2`) -/

/-- Exact square root `√gkpvC0 = 3 · 10⁹`, so `gkpvC0 = gkpvC0Half ^ 2` and
`gkpvC0 ^ (3 / 2) = gkpvC0Half ^ 3`. -/
def gkpvC0Half : Nat := 3 * 10 ^ 9

/-- Exact per-input linear wire constant `9 + (2 c₀^{3/2} + 16) · 32` of **Lemma 30**. -/
def gkpvLem30Slope : Nat := 9 + (2 * gkpvC0Half ^ 3 + 16) * 32

/-- Exact real-power identity `(gkpvC0 : ℝ) ^ (3 / 2 : ℝ) = ((gkpvC0Half ^ 3 : Nat) : ℝ)`. -/
theorem gkpvC0_rpow_three_halves :
    (gkpvC0 : ℝ) ^ (3 / 2 : ℝ) = ((gkpvC0Half ^ 3 : Nat) : ℝ) := by
  have hsq : (gkpvC0 : ℝ) = (gkpvC0Half : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; unfold gkpvC0 gkpvC0Half; push_cast; norm_num
  rw [hsq, ← Real.rpow_mul (Nat.cast_nonneg _)]
  unfold gkpvC0Half; push_cast; norm_num

/-- **Lemma 30 (Depth-`d → d + 2` Linear-Wire Block Expansion, GKPV 2012/2013):**
For any `m ≥ gkpvC0`, `d ≥ 1`, and depth-`d` `(m / gkpvC0, 32 * (m / gkpvC0), 1, m / gkpvC0,
4 * (m / gkpvC0), 32 * (m / gkpvC0))`-range detector `C₀` with `C₀.wireCount ≤ w`, there exists a
depth-`(d + 2)` `(m, 32 * m, 1, m, 4 * m, 32 * m)`-range detector `C` with
`C.wireCount ≤ w + gkpvLem30Slope * m`. -/
theorem lemma30_depth_tradeoff_step {m d w N₀ : Nat}
    (hm : gkpvC0 ≤ m) (hd : 1 ≤ d)
    (C₀ : XORCircuit (m / gkpvC0) (32 * (m / gkpvC0)) N₀)
    (hdep₀ : C₀.HasDepth d) (hwire₀ : C₀.wireCount ≤ w)
    (hdet₀ : C₀.IsRangeDetector 1 (m / gkpvC0) (4 * (m / gkpvC0)) (32 * (m / gkpvC0))) :
    ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
      C.HasDepth (d + 2) ∧ C.wireCount ≤ w + gkpvLem30Slope * m ∧
      C.IsRangeDetector 1 m (4 * m) (32 * m) := by
  classical
  have hm1 : 1 ≤ m := le_trans (by unfold gkpvC0; omega) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let NonZero : Finset (Fin m → Bool) := Finset.univ.filter (fun x => 1 ≤ hammingWeight x)
  have hNZ_lt : NonZero.card < 2 ^ m := by
    have hnot : (fun _ : Fin m => false) ∉ NonZero := by
      simp only [NonZero, Finset.mem_filter, Finset.mem_univ, true_and]
      have hz : hammingWeight (fun _ : Fin m => false) = 0 := by simp [hammingWeight]
      omega
    have hss : NonZero ⊂ Finset.univ := Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr
      ⟨fun _ => false, Finset.mem_univ _, hnot⟩
    simpa [Finset.card_univ] using Finset.card_lt_card hss
  by_cases hlt : m < gkpvC0Half ^ 3
  · -- When `m < c₀^{3/2}`, every nonzero input already has density `≥ 1 / m > 1 / c₀^{3/2}`,
    -- so a single depth-1 parity layer sampling `2 c₀^{3/2}` raw input bits suffices!
    let B : Fin 1 → Finset (Fin m) := fun _ => Finset.univ
    have hBpos : ∀ i : Fin 1, 0 < (B i).card := fun _ => by simp [B]; omega
    have hcover : ∀ x ∈ NonZero, ∃ i : Fin 1,
        (2 : ℝ) ≤ (((B i).filter (fun j => x j = true)).card : ℝ) / ((B i).card : ℝ) *
          ((2 * gkpvC0Half ^ 3 : Nat) : ℝ) := by
      intro x hx
      refine ⟨0, ?_⟩
      have hx1 : (1 : ℝ) ≤ (hammingWeight x : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx).2
      have hcard_eq : ((B 0).filter (fun j => x j = true)).card = hammingWeight x := rfl
      have hB0 : ((B 0).card : ℝ) = (m : ℝ) := by simp [B]
      rw [hcard_eq, hB0]
      have hm_le : (m : ℝ) ≤ ((gkpvC0Half ^ 3 : Nat) : ℝ) := by exact_mod_cast le_of_lt hlt
      have h1 : (2 : ℝ) ≤ ((2 * gkpvC0Half ^ 3 : Nat) : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos, Nat.cast_mul, Nat.cast_ofNat]; linarith only [hm_le]
      calc (2 : ℝ) ≤ ((2 * gkpvC0Half ^ 3 : Nat) : ℝ) / (m : ℝ) := h1
        _ = (1 / (m : ℝ)) * ((2 * gkpvC0Half ^ 3 : Nat) : ℝ) := by ring
        _ ≤ ((hammingWeight x : ℝ) / (m : ℝ)) * ((2 * gkpvC0Half ^ 3 : Nat) : ℝ) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx1 (le_of_lt hm_pos)) (by positivity)
    obtain ⟨MTop, hMTop_deg, hMTop_good⟩ :=
      xor_top_layer_combiner hm1 B hBpos (fun _ => 2 * gkpvC0Half ^ 3) NonZero hNZ_lt (fun x => x) hcover
    let C := XORCircuit.ofBipartite MTop
    have hdep : C.HasDepth (d + 2) := by
      rcases XORCircuit.ofBipartite_hasDepth MTop with ⟨L, hs, hl⟩
      exact ⟨L, hs, fun v => le_trans (hl v) (by omega)⟩
    have hwire : C.wireCount ≤ w + gkpvLem30Slope * m := by
      have hwc : C.wireCount ≤ 32 * m * (2 * gkpvC0Half ^ 3) := by
        rw [XORCircuit.ofBipartite_wireCount]
        calc ∑ q : Fin (32 * m), ∑ i : Fin m, (if MTop q i = true then 1 else 0)
            = ∑ q : Fin (32 * m), (Finset.univ.filter (fun i : Fin m => MTop q i = true)).card :=
              Finset.sum_congr rfl (fun q _ => (Finset.card_filter _ _).symm)
          _ ≤ ∑ _q : Fin (32 * m), (∑ _idx : Fin 1, 2 * gkpvC0Half ^ 3) :=
              Finset.sum_le_sum (fun q _ => hMTop_deg q)
          _ = 32 * m * (2 * gkpvC0Half ^ 3) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      have hle : 32 * m * (2 * gkpvC0Half ^ 3) ≤ gkpvLem30Slope * m := by
        unfold gkpvLem30Slope; nlinarith
      omega
    refine ⟨m + 32 * m, C, hdep, hwire, ?_⟩
    intro x hx1 _
    refine ⟨?_, hammingWeight_le _⟩
    have hmem : x ∈ NonZero := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
    have h4m := hMTop_good x hmem
    have heq : hammingWeight (C.eval x) =
        (Finset.univ.filter (fun q : Fin (32 * m) =>
          (Finset.univ.filter (fun i : Fin m => MTop q i = true ∧ x i = true)).card % 2 = 1)).card := by
      unfold hammingWeight; congr 1; ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, C, XORCircuit.ofBipartite_eval,
        decide_eq_true_eq]
    rw [heq]; exact h4m
  · -- Main case `m ≥ c₀^{3/2}`: compose Lemma 21 (`C₁`) with `C₀`, then attach a direct-skip top
    -- layer (`addTopLayerWithInputs`) sampling `2 c₀^{3/2}` raw inputs and `16` outputs of `C₁.comp C₀`!
    push Not at hlt
    have hr_ub : ((1 : Nat) : ℝ) ≤ (m : ℝ) / (gkpvC0 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [gkpvC0_rpow_three_halves, Nat.cast_one, le_div_iff₀ (by unfold gkpvC0Half; positivity), one_mul]
      exact_mod_cast hlt
    obtain ⟨N₁, C₁, hdep₁, hwire₁, hdet₁⟩ :=
      lemma21_depth1_linear_detector (m := m) (k := gkpvC0) (r := 1) le_rfl hm le_rfl hr_ub
    let n₀ : Nat := m / gkpvC0
    have hn₀_pos : 0 < n₀ := Nat.div_pos hm (by unfold gkpvC0; omega)
    let CComp := C₁.comp C₀
    have hdepComp : CComp.HasDepth (d + 1) := by
      have h := XORCircuit.comp_hasDepth C₁ C₀ hdep₁ hdep₀
      have heq : 1 + d = d + 1 := by omega
      exact heq ▸ h
    have hwireComp : CComp.wireCount ≤ 9 * m + w := by
      have h := XORCircuit.comp_wireCount C₁ C₀; dsimp only [CComp]; omega
    -- Combined output vector `valComb x : Fin (32 * n₀ + m) → Bool` = `(CComp.eval x) ++ x`.
    let nTot : Nat := 32 * n₀ + m
    let valComb (x : Fin m → Bool) (j : Fin nTot) : Bool :=
      if hj : j.val < 32 * n₀ then CComp.eval x ⟨j.val, hj⟩
      else x ⟨j.val - 32 * n₀, by omega⟩
    have hvc_left : ∀ (x : Fin m → Bool) (k : Fin (32 * n₀)),
        valComb x (Fin.castAdd m k) = CComp.eval x k := by
      intro x k; dsimp only [valComb]
      split_ifs with hj
      · congr 1
      · exfalso; exact hj k.isLt
    have hvc_right : ∀ (x : Fin m → Bool) (k : Fin m),
        valComb x (Fin.natAdd (32 * n₀) k) = x k := by
      intro x k; dsimp only [valComb]
      split_ifs with hj
      · exfalso; simp only [Fin.val_natAdd] at hj; omega
      · congr 1; ext; simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]
    let B : Fin 2 → Finset (Fin nTot) := fun idx =>
      if idx.val = 0 then (Finset.univ : Finset (Fin (32 * n₀))).map (Fin.castAddEmb m)
      else (Finset.univ : Finset (Fin m)).map (Fin.natAddEmb (32 * n₀))
    let L : Fin 2 → Nat := fun idx => if idx.val = 0 then 16 else 2 * gkpvC0Half ^ 3
    have hBpos : ∀ idx : Fin 2, 0 < (B idx).card := by
      intro idx; fin_cases idx <;> simp [B] <;> omega
    have hcover : ∀ x ∈ NonZero, ∃ idx : Fin 2,
        (2 : ℝ) ≤ (((B idx).filter (fun j => valComb x j = true)).card : ℝ) / ((B idx).card : ℝ) *
          (L idx : ℝ) := by
      intro x hx
      have hx1 : 1 ≤ hammingWeight x := (Finset.mem_filter.mp hx).2
      by_cases hlow : hammingWeight x ≤ Nat.floor ((m : ℝ) / (gkpvC0 : ℝ) ^ (3 / 2 : ℝ))
      · refine ⟨0, ?_⟩
        have hmid := hdet₁ x hx1 hlow
        have hout := hdet₀ (C₁.eval x) hmid.1 hmid.2
        have hev : CComp.eval x = C₀.eval (C₁.eval x) :=
          funext (fun j => XORCircuit.comp_eval C₁ C₀ x j)
        have hcard : ((B 0).filter (fun j => valComb x j = true)).card = hammingWeight (CComp.eval x) := by
          dsimp only [B]; simp only [Fin.val_zero, ↓reduceIte]
          rw [Finset.card_filter, Finset.sum_map]; unfold hammingWeight; rw [Finset.card_filter]
          apply Finset.sum_congr rfl; intro k _
          change (if valComb x (Fin.castAdd m k) = true then 1 else 0) = _
          rw [hvc_left]
        have hB0 : (B 0).card = 32 * n₀ := by simp [B]
        rw [hcard, hB0, hev]
        have h4 : (4 * n₀ : ℝ) ≤ (hammingWeight (C₀.eval (C₁.eval x)) : ℝ) := by exact_mod_cast hout.1
        have hL0 : (L 0 : ℝ) = 16 := by simp [L]
        rw [hL0]
        have hn0_r : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀_pos
        have hdens : (1 / 8 : ℝ) ≤ (hammingWeight (C₀.eval (C₁.eval x)) : ℝ) / ((32 * n₀ : Nat) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; push_cast; linarith
        linarith
      · refine ⟨1, ?_⟩
        have hgt : (m : ℝ) / ((gkpvC0Half ^ 3 : Nat) : ℝ) < (hammingWeight x : ℝ) := by
          rw [← gkpvC0_rpow_three_halves]
          have h1 : Nat.floor ((m : ℝ) / (gkpvC0 : ℝ) ^ (3 / 2 : ℝ)) + 1 ≤ hammingWeight x := by omega
          have h2 : (Nat.floor ((m : ℝ) / (gkpvC0 : ℝ) ^ (3 / 2 : ℝ)) : ℝ) + 1 ≤ (hammingWeight x : ℝ) := by
            exact_mod_cast h1
          linarith [Nat.lt_floor_add_one ((m : ℝ) / (gkpvC0 : ℝ) ^ (3 / 2 : ℝ))]
        have hcard : ((B 1).filter (fun j => valComb x j = true)).card = hammingWeight x := by
          dsimp only [B]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
          rw [Finset.card_filter, Finset.sum_map]; unfold hammingWeight; rw [Finset.card_filter]
          apply Finset.sum_congr rfl; intro k _
          change (if valComb x (Fin.natAdd (32 * n₀) k) = true then 1 else 0) = _
          rw [hvc_right]
        have hB1 : (B 1).card = m := by simp [B]
        have hL1 : (L 1 : ℝ) = ((2 * gkpvC0Half ^ 3 : Nat) : ℝ) := by simp [L]
        rw [hcard, hB1, hL1]
        have hc0h_pos : (0 : ℝ) < ((gkpvC0Half ^ 3 : Nat) : ℝ) := by unfold gkpvC0Half; positivity
        have hdens : 1 / ((gkpvC0Half ^ 3 : Nat) : ℝ) ≤ (hammingWeight x : ℝ) / (m : ℝ) := by
          rw [div_le_div_iff₀ hc0h_pos hm_pos]
          have hmul := (div_lt_iff₀ hc0h_pos).mp hgt
          linarith only [hmul]
        calc (2 : ℝ) = (1 / ((gkpvC0Half ^ 3 : Nat) : ℝ)) * ((2 * gkpvC0Half ^ 3 : Nat) : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_ofNat]; have := ne_of_gt hc0h_pos; field_simp
          _ ≤ ((hammingWeight x : ℝ) / (m : ℝ)) * ((2 * gkpvC0Half ^ 3 : Nat) : ℝ) :=
              mul_le_mul_of_nonneg_right hdens (by positivity)
    obtain ⟨MTop, hMTop_deg, hMTop_good⟩ :=
      xor_top_layer_combiner hm1 B hBpos L NonZero hNZ_lt valComb hcover
    let MOut : Fin (32 * m) → Fin (32 * n₀) → Bool := fun q j => MTop q (Fin.castAdd m j)
    let MIn : Fin (32 * m) → Fin m → Bool := fun q i => MTop q (Fin.natAdd (32 * n₀) i)
    let CFull := CComp.addTopLayerWithInputs MOut MIn
    refine ⟨(N₁ + N₀) + 32 * m, CFull,
      XORCircuit.addTopLayerWithInputs_hasDepth CComp MOut MIn hdepComp, ?_, ?_⟩
    · -- Wire count `≤ CComp.wireCount + ∑ MOut + ∑ MIn ≤ (9 * m + w) + 32 * m * (16 + 2 c₀^{3/2})`.
      rw [XORCircuit.addTopLayerWithInputs_wireCount]
      have htop_sum :
          (∑ q : Fin (32 * m), ∑ j : Fin (32 * n₀), if MOut q j = true then 1 else 0) +
          (∑ q : Fin (32 * m), ∑ i : Fin m, if MIn q i = true then 1 else 0) ≤
          32 * m * (16 + 2 * gkpvC0Half ^ 3) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ q : Fin (32 * m),
              ((∑ j : Fin (32 * n₀), if MOut q j = true then 1 else 0) +
               (∑ i : Fin m, if MIn q i = true then 1 else 0))
            = ∑ q : Fin (32 * m), (Finset.univ.filter (fun j : Fin nTot => MTop q j = true)).card := by
                apply Finset.sum_congr rfl; intro q _
                rw [Finset.card_filter, Fin.sum_univ_add]
          _ ≤ ∑ _q : Fin (32 * m), (∑ idx : Fin 2, L idx) :=
                Finset.sum_le_sum (fun q _ => hMTop_deg q)
          _ = 32 * m * (16 + 2 * gkpvC0Half ^ 3) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                  Fin.sum_univ_two, L]
                norm_num
      have hslope : 9 * m + 32 * m * (16 + 2 * gkpvC0Half ^ 3) = gkpvLem30Slope * m := by
        unfold gkpvLem30Slope; ring
      calc CComp.wireCount +
            (∑ j' : Fin (32 * m), ∑ j : Fin (32 * (m / gkpvC0)), if MOut j' j = true then 1 else 0) +
            (∑ j' : Fin (32 * m), ∑ i : Fin m, if MIn j' i = true then 1 else 0)
          = CComp.wireCount +
            ((∑ q : Fin (32 * m), ∑ j : Fin (32 * n₀), if MOut q j = true then 1 else 0) +
             (∑ q : Fin (32 * m), ∑ i : Fin m, if MIn q i = true then 1 else 0)) := by
              rw [Nat.add_assoc]
        _ ≤ (9 * m + w) + 32 * m * (16 + 2 * gkpvC0Half ^ 3) := Nat.add_le_add hwireComp htop_sum
        _ = w + (9 * m + 32 * m * (16 + 2 * gkpvC0Half ^ 3)) := by ring
        _ = w + gkpvLem30Slope * m := by rw [hslope]
    · intro x hx1 _
      refine ⟨?_, hammingWeight_le _⟩
      have hmem : x ∈ NonZero := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
      have h4m := hMTop_good x hmem
      have heq : hammingWeight (CFull.eval x) =
          (Finset.univ.filter (fun q : Fin (32 * m) =>
            (Finset.univ.filter (fun j : Fin nTot => MTop q j = true ∧ valComb x j = true)).card % 2 = 1)).card := by
        unfold hammingWeight; congr 1; ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [XORCircuit.eval_eq_z2ToBool, XORCircuit.addTopLayerWithInputs_evalZ2]
        have hsum_eq :
            (∑ j : Fin (32 * n₀), if MOut q j = true then CComp.evalZ2 (fun i => boolToZ2 (x i)) j else 0) +
            (∑ i : Fin m, if MIn q i = true then boolToZ2 (x i) else 0) =
            ∑ j : Fin nTot, boolToZ2 (MTop q j && valComb x j) := by
          rw [Fin.sum_univ_add]
          congr 1
          · apply Finset.sum_congr rfl; intro j _
            rw [hvc_left, XORCircuit.eval_eq_z2ToBool]
            change (if MTop q (Fin.castAdd m j) = true then
                CComp.evalZ2 (fun i => boolToZ2 (x i)) j else 0) =
              boolToZ2 (MTop q (Fin.castAdd m j) &&
                z2ToBool (CComp.evalZ2 (fun i => boolToZ2 (x i)) j))
            rcases Bool.dichotomy (MTop q (Fin.castAdd m j)) with hb | hb
            · rw [hb]; simp [boolToZ2]
            · rcases z2_eq_zero_or_one (CComp.evalZ2 (fun i => boolToZ2 (x i)) j) with hz | hz <;>
                (rw [hb, hz]; decide)
          · apply Finset.sum_congr rfl; intro i _
            rw [hvc_right]
            rcases Bool.dichotomy (MTop q (Fin.natAdd (32 * n₀) i)) with hb | hb <;>
              rcases Bool.dichotomy (x i) with hx_b | hx_b <;>
              simp [MIn, hb, hx_b, boolToZ2]
        rw [hsum_eq, z2ToBool_sum_eq_odd]
        have hfilt : Finset.univ.filter (fun j : Fin nTot => (MTop q j && valComb x j) = true) =
            Finset.univ.filter (fun j : Fin nTot => MTop q j = true ∧ valComb x j = true) := by
          ext j; simp [Bool.and_eq_true]
        rw [hfilt]; simp
      rw [heq]; exact h4m

/-- **Corollary 29 (Iterated Depth-for-Wires Tradeoff, GKPV 2012/2013):**
Given `1 ≤ d₀`, `c_d > 0`, a monotone function `f : Nat → Nat` with `∀ m ≥ 1, f m ≤ m`, and a
family of depth-`d₀` `(m, 32 * m, 1, m, 4 * m, 32 * m)`-range detectors using at most
`c_d * m * (f m + 1)` wires, iterating **Lemma 30** `t = Nat.clog gkpvC0 (f m + 1)` times produces
a depth-`(d₀ + 2 * t)` `(1/32, 1/8)`-good linear code with strictly linear `≤ c * m` wires. -/
theorem corollary29_linear_wire_tradeoff {d₀ : Nat} (hd₀ : 1 ≤ d₀) {c_d : ℝ} (hcd : 0 < c_d)
    {f : Nat → Nat} (hf_mono : ∀ a b, a ≤ b → f a ≤ f b) (hf_le_m : ∀ m, 1 ≤ m → f m ≤ m)
    (hbase : ∀ m : Nat, 1 ≤ m →
      ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
        C.HasDepth d₀ ∧ (C.wireCount : ℝ) ≤ c_d * (m : ℝ) * ((f m : ℝ) + 1) ∧
        C.IsRangeDetector 1 m (4 * m) (32 * m)) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : Nat, 1 ≤ m →
      let t := Nat.clog gkpvC0 (f m + 1)
      ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
        C.HasDepth (d₀ + 2 * t) ∧ (C.wireCount : ℝ) ≤ c * (m : ℝ) ∧
        C.IsRangeDetector 1 m (4 * m) (32 * m) ∧
        IsGoodCode C.toArbitraryGateCircuit.eval (1 / 32 : ℝ) (1 / 8 : ℝ) := by
  let c : ℝ := 2 * c_d * (gkpvC0 : ℝ) + 2 * (gkpvLem30Slope : ℝ) + 1
  have hc_pos : 0 < c := by unfold c gkpvC0; positivity
  refine ⟨c, hc_pos, ?_⟩
  intro m hm t
  have hc0_gt1 : 1 < gkpvC0 := by unfold gkpvC0; omega
  have hc0_ge2 : 2 ≤ gkpvC0 := by unfold gkpvC0; omega
  -- Helper: iterating Lemma 30 `s` times from `m / c₀^s ≥ 1` gives depth `d₀ + 2*s` and
  -- wires `≤ baseWires + 2 * gkpvLem30Slope * m`.
  have hiter : ∀ (s : Nat) (m' : Nat), gkpvC0 ^ s ≤ m' →
      ∃ (N : Nat) (C : XORCircuit m' (32 * m') N),
        C.HasDepth (d₀ + 2 * s) ∧
        (C.wireCount : ℝ) ≤ c_d * ((m' / gkpvC0 ^ s : Nat) : ℝ) * ((f (m' / gkpvC0 ^ s) : ℝ) + 1) +
          2 * (gkpvLem30Slope : ℝ) * (m' : ℝ) ∧
        C.IsRangeDetector 1 m' (4 * m') (32 * m') := by
    intro s
    induction s with
    | zero =>
        intro m' hm'
        have hm'1 : 1 ≤ m' := by simpa using hm'
        obtain ⟨N, C, hdep, hwire, hdet⟩ := hbase m' hm'1
        refine ⟨N, C, by simpa using hdep, ?_, hdet⟩
        have hnn : 0 ≤ 2 * (gkpvLem30Slope : ℝ) * (m' : ℝ) := by positivity
        simpa using (hwire.trans (le_add_of_nonneg_right hnn))
    | succ s ih =>
        intro m' hm'
        have hm'_c0 : gkpvC0 ≤ m' :=
          le_trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_left gkpvC0 (by positivity)) hm'
        have hsub_ge : gkpvC0 ^ s ≤ m' / gkpvC0 :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [pow_succ] using hm')
        obtain ⟨N₀, C₀, hdep₀, hwire₀, hdet₀⟩ := ih (m' / gkpvC0) hsub_ge
        obtain ⟨N, C, hdep, hwire, hdet⟩ :=
          lemma30_depth_tradeoff_step hm'_c0 (by omega : 1 ≤ d₀ + 2 * s) C₀ hdep₀ le_rfl hdet₀
        have hdep_eq : d₀ + 2 * s + 2 = d₀ + 2 * (s + 1) := by omega
        have hdiv_eq : (m' / gkpvC0) / gkpvC0 ^ s = m' / gkpvC0 ^ (s + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        have hgeom : 2 * (gkpvLem30Slope : ℝ) * ((m' / gkpvC0 : Nat) : ℝ) +
            (gkpvLem30Slope : ℝ) * (m' : ℝ) ≤ 2 * (gkpvLem30Slope : ℝ) * (m' : ℝ) := by
          have hhalf : ((m' / gkpvC0 : Nat) : ℝ) ≤ (m' : ℝ) / 2 := by
            have h1 : (m' / gkpvC0) * 2 ≤ m' := by
              have := Nat.div_mul_le_self m' gkpvC0; nlinarith
            have h1r : ((m' / gkpvC0 : Nat) : ℝ) * 2 ≤ (m' : ℝ) := by exact_mod_cast h1
            linarith
          have hs_nn : 0 ≤ (gkpvLem30Slope : ℝ) := Nat.cast_nonneg _
          nlinarith
        refine ⟨N, C, hdep_eq ▸ hdep, ?_, hdet⟩
        have hw_r : (C.wireCount : ℝ) ≤ (C₀.wireCount : ℝ) + (gkpvLem30Slope : ℝ) * (m' : ℝ) := by
          exact_mod_cast hwire
        rw [hdiv_eq] at hwire₀
        linarith
  -- Choose `s = t` if `c₀^t ≤ m`, else `s = t - 1` (since `f m ≤ m` forces `c₀^(t-1) < f m + 1 ≤ 2 m`,
  -- in fact `c₀^(t-1) ≤ m` whenever `t ≥ 1`!).
  by_cases hpow : gkpvC0 ^ t ≤ m
  · obtain ⟨N, C, hdep, hwire, hdet⟩ := hiter t m hpow
    have hgood : IsGoodCode C.toArbitraryGateCircuit.eval (1 / 32 : ℝ) (1 / 8 : ℝ) :=
      C.rangeDetector_isGoodCode hdet (by push_cast; ring_nf; exact le_rfl)
        (by push_cast; ring_nf; exact le_rfl)
    refine ⟨N, C, hdep, ?_, hdet, hgood⟩
    have hfm_le : f (m / gkpvC0 ^ t) + 1 ≤ gkpvC0 ^ t := by
      have h1 : f (m / gkpvC0 ^ t) ≤ f m := hf_mono _ _ (Nat.div_le_self _ _)
      have h2 : f m + 1 ≤ gkpvC0 ^ t := Nat.le_pow_clog hc0_gt1 (f m + 1)
      omega
    have hbase_lin : ((m / gkpvC0 ^ t : Nat) : ℝ) * ((f (m / gkpvC0 ^ t) : ℝ) + 1) ≤ (m : ℝ) := by
      have hnat : (m / gkpvC0 ^ t) * (f (m / gkpvC0 ^ t) + 1) ≤ m :=
        (Nat.mul_le_mul_left _ hfm_le).trans (Nat.div_mul_le_self m (gkpvC0 ^ t))
      exact_mod_cast hnat
    have hc1 : c_d ≤ 2 * c_d * (gkpvC0 : ℝ) := by
      have hc01 : (1 : ℝ) ≤ (gkpvC0 : ℝ) := by unfold gkpvC0; norm_num
      nlinarith only [hcd, hc01]
    have hcm : c_d * ((m / gkpvC0 ^ t : Nat) : ℝ) * ((f (m / gkpvC0 ^ t) : ℝ) + 1) ≤ c_d * (m : ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbase_lin (le_of_lt hcd)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hc_ge : c_d * (m : ℝ) + 2 * (gkpvLem30Slope : ℝ) * (m : ℝ) ≤ c * (m : ℝ) := by
      dsimp only [c]; nlinarith only [hc1, hm_nn]
    linarith only [hwire, hcm, hc_ge]
  · push Not at hpow
    have ht1 : 1 ≤ t := by
      by_contra ht0; have : t = 0 := by omega
      rw [this, pow_zero] at hpow; omega
    have hlt_prev : gkpvC0 ^ (t - 1) < f m + 1 := by
      by_contra hge; push Not at hge
      have := (Nat.clog_le_iff_le_pow hc0_gt1).mpr hge
      omega
    have hprev_le_m : gkpvC0 ^ (t - 1) ≤ m := by
      have := hf_le_m m hm; omega
    obtain ⟨N, C, hdep_s, hwire, hdet⟩ := hiter (t - 1) m hprev_le_m
    have hdep : C.HasDepth (d₀ + 2 * t) := by
      rcases hdep_s with ⟨L, hs, hl⟩; exact ⟨L, hs, fun v => le_trans (hl v) (by omega)⟩
    have hgood : IsGoodCode C.toArbitraryGateCircuit.eval (1 / 32 : ℝ) (1 / 8 : ℝ) :=
      C.rangeDetector_isGoodCode hdet (by push_cast; ring_nf; exact le_rfl)
        (by push_cast; ring_nf; exact le_rfl)
    refine ⟨N, C, hdep, ?_, hdet, hgood⟩
    have hfm_le : f (m / gkpvC0 ^ (t - 1)) + 1 ≤ gkpvC0 * gkpvC0 ^ (t - 1) := by
      have h1 : f (m / gkpvC0 ^ (t - 1)) ≤ f m := hf_mono _ _ (Nat.div_le_self _ _)
      have h2 : f m + 1 ≤ gkpvC0 ^ t := Nat.le_pow_clog hc0_gt1 (f m + 1)
      have h3 : gkpvC0 ^ t = gkpvC0 * gkpvC0 ^ (t - 1) := by
        have hsub : t - 1 + 1 = t := by omega
        conv_lhs => rw [← hsub, pow_succ, Nat.mul_comm]
      omega
    have hbase_lin : ((m / gkpvC0 ^ (t - 1) : Nat) : ℝ) * ((f (m / gkpvC0 ^ (t - 1)) : ℝ) + 1) ≤
        (gkpvC0 : ℝ) * (m : ℝ) := by
      have hnat : (m / gkpvC0 ^ (t - 1)) * (f (m / gkpvC0 ^ (t - 1)) + 1) ≤ gkpvC0 * m := by
        calc _ ≤ (m / gkpvC0 ^ (t - 1)) * (gkpvC0 * gkpvC0 ^ (t - 1)) := Nat.mul_le_mul_left _ hfm_le
          _ = gkpvC0 * ((m / gkpvC0 ^ (t - 1)) * gkpvC0 ^ (t - 1)) := by ring
          _ ≤ gkpvC0 * m := Nat.mul_le_mul_left gkpvC0 (Nat.div_mul_le_self m _)
      exact_mod_cast hnat
    have hcm : c_d * ((m / gkpvC0 ^ (t - 1) : Nat) : ℝ) * ((f (m / gkpvC0 ^ (t - 1)) : ℝ) + 1) ≤
        c_d * (gkpvC0 : ℝ) * (m : ℝ) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbase_lin (le_of_lt hcd)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hc_ge : c_d * (gkpvC0 : ℝ) * (m : ℝ) + 2 * (gkpvLem30Slope : ℝ) * (m : ℝ) ≤ c * (m : ℝ) := by
      have hprod_nn : 0 ≤ c_d * (gkpvC0 : ℝ) * (m : ℝ) := by positivity
      dsimp only [c]; linarith only [hprod_nn, hm_nn]
    linarith only [hwire, hcm, hc_ge]

/-- Elementary upper bound `iterStar f x ≤ x` whenever `f` strictly decreases on `y ≥ 2`. -/
theorem iterStar_le_self {f : Nat → Nat} (hdec : ∀ y, 2 ≤ y → f y < y) :
    ∀ x : Nat, iterStar f x ≤ x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
      by_cases hx1 : x ≤ 1
      · cases x with
        | zero => rfl
        | succ r => unfold iterStar; simp [iterStarAux, show r + 1 ≤ 1 by omega]
      · rw [iterStar_unfold hdec (by omega : 2 ≤ x)]
        have hlt := hdec x (by omega)
        have hrec := ih (f x) hlt
        omega

/-- Elementary step comparison `gkpvLambda (d + 1) m ≤ gkpvLambda d m + 1` for all `d ≥ 1`. -/
theorem gkpvLambda_succ_le {d : Nat} (hd : 1 ≤ d) (m : Nat) :
    gkpvLambda (d + 1) m ≤ gkpvLambda d m + 1 := by
  cases d with
  | zero => omega
  | succ d' =>
      by_cases hm1 : m ≤ 1
      · cases m with
        | zero =>
            change iterStar (gkpvLambda (d' + 1)) 0 ≤ gkpvLambda (d' + 1) 0 + 1
            unfold iterStar; simp [iterStarAux]
        | succ r =>
            change iterStar (gkpvLambda (d' + 1)) (r + 1) ≤ gkpvLambda (d' + 1) (r + 1) + 1
            unfold iterStar; simp [iterStarAux, show r + 1 ≤ 1 by omega]
      · change iterStar (gkpvLambda (d' + 1)) m ≤ gkpvLambda (d' + 1) m + 1
        rw [iterStar_unfold (gkpvLambda_lt (d' + 1) (by omega)) (by omega : 2 ≤ m)]
        have := iterStar_le_self (gkpvLambda_lt (d' + 1) (by omega)) (gkpvLambda (d' + 1) m)
        omega

/-- **Theorem 2 (Linear-Wire Good Linear Codes at Slowly Growing Depth `λ_d(m)`, GKPV 2012/2013):**
For every integer `d ≥ 1` and constants `0 < ρ ≤ 1/32`, `0 < δ ≤ 1/8`, there exists `c > 0` such
that for every `m ≥ 1`, there exists an `XORCircuit` with `m` inputs, `32 * m` outputs, depth at
most `max 1 (gkpvLambda d m)`, and at most `c * m` wires computing a `(ρ, δ)`-good linear code. -/
theorem theorem2_linear_wire_slow_depth {d : Nat} (hd : 1 ≤ d)
    {ρ δ : ℝ} (hρ : ρ ≤ 1 / 32) (hδ : δ ≤ 1 / 8) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : Nat, 1 ≤ m →
      ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
        C.HasDepth (max 1 (gkpvLambda d m)) ∧ (C.wireCount : ℝ) ≤ c * (m : ℝ) ∧
        C.IsRangeDetector 1 m (4 * m) (32 * m) ∧
        IsGoodCode C.toArbitraryGateCircuit.eval ρ δ := by
  classical
  obtain ⟨c_k, hc_k, hcor27⟩ := corollary27_higher_depth_lambda (k := d + 1) (by omega)
  have hf_le_m : ∀ m : Nat, 1 ≤ m → gkpvLambda (d + 1) m ≤ m := by
    intro m hm
    by_cases hm1 : m = 1
    · subst hm1
      cases d with
      | zero => omega
      | succ d' =>
          change iterStar (gkpvLambda (d' + 1)) 1 ≤ 1
          unfold iterStar; simp [iterStarAux]
    · exact (gkpvLambda_le_ceilLog2 (d + 1) (by omega) m (by omega)).trans
        (le_of_lt (ceilLog2_lt (by omega)))
  obtain ⟨c_tr, hc_tr, htrade⟩ := corollary29_linear_wire_tradeoff (d₀ := 2 * (d + 1)) (by omega)
    hc_k (gkpvLambda_mono (d + 1) (by omega)) hf_le_m (fun m hm => by
      obtain ⟨N, C, hdep, _, hwire, hdet, _⟩ := hcor27 m hm
      exact ⟨N, C, hdep, hwire, hdet⟩)
  -- Pick threshold `M_d` where `gkpvLambda d m > 4 * d + 12` for all `m ≥ M_d`.
  obtain ⟨M_d, hMd⟩ := gkpvLambda_unbounded d hd (4 * d + 12)
  let c : ℝ := max c_tr (7712 * (M_d : ℝ) + 1)
  refine ⟨c, lt_of_lt_of_le hc_tr (le_max_left _ _), ?_⟩
  intro m hm
  have hmono_good : ∀ {N : Nat} (C : XORCircuit m (32 * m) N),
      C.IsRangeDetector 1 m (4 * m) (32 * m) →
      IsGoodCode C.toArbitraryGateCircuit.eval ρ δ := by
    intro N C hdet
    have hg0 : IsGoodCode C.toArbitraryGateCircuit.eval (1 / 32 : ℝ) (1 / 8 : ℝ) :=
      C.rangeDetector_isGoodCode hdet (by push_cast; ring_nf; exact le_rfl)
        (by push_cast; ring_nf; exact le_rfl)
    refine ⟨(mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _)).trans hg0.1,
      fun x y hxy => (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans (hg0.2 x y hxy)⟩
  by_cases hm_lt : m < M_d
  · obtain ⟨N, C, hdep, hwire, hdet⟩ :=
      small_m_depth1_32m_detector hm (le_max_left 1 (gkpvLambda d m))
    refine ⟨N, C, hdep, ?_, hdet, hmono_good C hdet⟩
    have hw_r : (C.wireCount : ℝ) ≤ 7712 * (M_d : ℝ) * (m : ℝ) := by
      have : C.wireCount ≤ 7712 * M_d * m := by nlinarith only [hwire, hm_lt]
      exact_mod_cast this
    have hc_ge : 7712 * (M_d : ℝ) ≤ c := by
      calc 7712 * (M_d : ℝ) ≤ 7712 * (M_d : ℝ) + 1 := by linarith
        _ ≤ c := le_max_right _ _
    exact hw_r.trans (mul_le_mul_of_nonneg_right hc_ge (Nat.cast_nonneg m))
  · push Not at hm_lt
    obtain ⟨N, C, hdep_tr, hwire_tr, hdet, _⟩ := htrade m hm
    have hlam_ge : 4 * d + 12 < gkpvLambda d m :=
      lt_of_lt_of_le hMd (gkpvLambda_mono d hd M_d m hm_lt)
    -- Show `2 * (d + 1) + 2 * clog_{c₀}(λ_{d+1}(m) + 1) ≤ λ_d(m)`.
    have hclog_le : Nat.clog gkpvC0 (gkpvLambda (d + 1) m + 1) ≤ gkpvLambda d m / 4 + 2 := by
      have hsucc := gkpvLambda_succ_le hd m
      have hq_ge : 1 ≤ gkpvLambda d m / 4 + 2 := by omega
      apply (Nat.clog_le_iff_le_pow (by unfold gkpvC0; omega)).mpr
      have hpow_ge : ∀ q : Nat, 1 ≤ q → 4 * q ≤ gkpvC0 ^ q := by
        intro q hq
        induction q with
        | zero => omega
        | succ q' ih =>
            by_cases h0 : q' = 0
            · subst h0; unfold gkpvC0; omega
            · have hq'_pos : 1 ≤ q' := by omega
              have hp := ih hq'_pos
              have hq1 : 1 ≤ gkpvC0 ^ q' := Nat.one_le_pow q' gkpvC0 (by unfold gkpvC0; omega)
              have hc0_4 : 4 ≤ gkpvC0 := by unfold gkpvC0; omega
              rw [pow_succ]
              nlinarith only [hp, hq1, hc0_4, hq'_pos]
      have h1 := hpow_ge (gkpvLambda d m / 4 + 2) hq_ge
      have h2 : gkpvLambda (d + 1) m + 1 ≤ 4 * (gkpvLambda d m / 4 + 2) := by omega
      exact le_trans h2 h1
    have hdep_le : 2 * (d + 1) + 2 * Nat.clog gkpvC0 (gkpvLambda (d + 1) m + 1) ≤
        max 1 (gkpvLambda d m) := by
      have h1 : 2 * (d + 1) + 2 * Nat.clog gkpvC0 (gkpvLambda (d + 1) m + 1) ≤ gkpvLambda d m := by
        omega
      exact le_trans h1 (le_max_right 1 _)
    have hdep : C.HasDepth (max 1 (gkpvLambda d m)) := by
      rcases hdep_tr with ⟨L, hs, hl⟩
      exact ⟨L, hs, fun v => le_trans (hl v) hdep_le⟩
    refine ⟨N, C, hdep, ?_, hdet, hmono_good C hdet⟩
    exact hwire_tr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg m))

/-! ## Section 3: Explicit Top-Layer Combiner (`Claim 34`) & Sparse Matrix Factorization -/

/-- Explicit bipartite routing map for **Claim 34** (GKPV Section 6): connects group `i : Fin t`
(size `sz i`) to super-nodes `Fin ℓ` via `u % ℓ = v` when `ℓ ≤ sz i` and `v % sz i = u` when
`sz i < ℓ`. -/
def claim34Edge {t ℓ : Nat} (sz : Fin t → Nat) (v : Fin ℓ) (p : Sigma (fun i : Fin t => Fin (sz i))) :
    Bool :=
  if ℓ ≤ sz p.1 then decide (p.2.val % ℓ = v.val)
  else decide (v.val % sz p.1 = p.2.val)

/-- **Claim 34 Super-Node Routing Lemma (Deterministic Explicit Core):**
For any `b > 1`, `c > 1`, `α > 0`, `m ≥ 4` with `t = ceilLog2 m` and `ℓ = m / t`, and any group
sizes `sz : Fin t → Nat` satisfying `1 ≤ sz i` and `(sz i : ℝ) ≤ b * m / c ^ (i.val + 1)`:
1. Every super-node `v : Fin ℓ` has degree at most `D_max := Nat.ceil ((2 * b / (c - 1) + 1) * t)`.
2. For any Boolean assignment `x` where some group `i₀` has at least `α * sz i₀` ones, at least
   `(α / 2) * ℓ` super-nodes are adjacent to at least one `1`-bit. -/
theorem claim34_explicit_supergraph {b c α : ℝ} (hb : 1 < b) (hc : 1 < c) (hα : 0 < α)
    {m : Nat} (hm : 4 ≤ m) (sz : Fin (ceilLog2 m) → Nat)
    (hsz_pos : ∀ i, 1 ≤ sz i)
    (hsz_ub : ∀ i, (sz i : ℝ) ≤ b * (m : ℝ) / c ^ (i.val + 1)) :
    let t := ceilLog2 m
    let ℓ := m / t
    let D_max := Nat.ceil ((2 * b / (c - 1) + 1) * (t : ℝ))
    0 < ℓ ∧ 1 ≤ D_max ∧
    (∀ v : Fin ℓ, (Finset.univ.filter (fun p : Sigma (fun i : Fin t => Fin (sz i)) =>
      claim34Edge sz v p = true)).card ≤ D_max) ∧
    (∀ x : (i : Fin t) → Fin (sz i) → Bool,
      (∃ i₀ : Fin t, α * (sz i₀ : ℝ) ≤ (hammingWeight (x i₀) : ℝ)) →
      (α / 2) * (ℓ : ℝ) ≤ ((Finset.univ.filter (fun v : Fin ℓ =>
        ∃ p : Sigma (fun i : Fin t => Fin (sz i)),
          claim34Edge sz v p = true ∧ x p.1 p.2 = true)).card : ℝ)) := by
  intro t ℓ D_max
  have ht_pos : 1 ≤ t := by
    have h1 := ceilLog2_mono (by omega : 2 ≤ m); have h2 : ceilLog2 2 = 1 := by decide
    change 1 ≤ ceilLog2 m; omega
  have ht_le_m : t ≤ m := le_of_lt (ceilLog2_lt (by omega : 2 ≤ m))
  have hℓ_pos : 0 < ℓ := Nat.div_pos ht_le_m (by omega)
  have ht_rpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hc1_pos : 0 < c - 1 := by linarith
  have hD_pos : 1 ≤ D_max := Nat.ceil_pos.mpr (by positivity)
  refine ⟨hℓ_pos, hD_pos, ?_, ?_⟩
  · -- Part 1: per-super-node degree bound `≤ D_max`.
    intro v
    -- Fiber bound for each group `i : Fin t`.
    have hgroup_deg : ∀ i : Fin t,
        ((Finset.univ.filter (fun u : Fin (sz i) =>
          claim34Edge sz v ⟨i, u⟩ = true)).card : ℝ) ≤
        2 * b * (t : ℝ) / c ^ (i.val + 1) + 1 := by
      intro i
      by_cases hge : ℓ ≤ sz i
      · -- Every `u` with `u.val % ℓ = v.val` is determined by quotient `q = u.val / ℓ ≤ sz i / ℓ`.
        have hcard_le : (Finset.univ.filter (fun u : Fin (sz i) =>
            claim34Edge sz v ⟨i, u⟩ = true)).card ≤ sz i / ℓ + 1 := by
          have hinj : (Finset.univ.filter (fun u : Fin (sz i) =>
              claim34Edge sz v ⟨i, u⟩ = true)).card ≤ (Finset.range (sz i / ℓ + 1)).card := by
            refine Finset.card_le_card_of_injOn (fun u => u.val / ℓ) ?_ ?_
            · intro u _; dsimp only
              apply Finset.mem_coe.mpr; apply Finset.mem_range.mpr
              have hle : u.val / ℓ ≤ sz i / ℓ := Nat.div_le_div_right (le_of_lt u.isLt)
              omega
            · intro u₁ hu₁ u₂ hu₂ hq
              dsimp only at hq
              have hm1 : u₁.val % ℓ = v.val := by
                have := (Finset.mem_filter.mp hu₁).2
                simpa [claim34Edge, hge] using this
              have hm2 : u₂.val % ℓ = v.val := by
                have := (Finset.mem_filter.mp hu₂).2
                simpa [claim34Edge, hge] using this
              have hd1 := Nat.div_add_mod u₁.val ℓ
              have hd2 := Nat.div_add_mod u₂.val ℓ
              rw [hq, hm1] at hd1; rw [hm2] at hd2
              exact Fin.ext (hd1.symm.trans hd2)
          simpa using hinj
        have hℓ_lb : (m : ℝ) / (2 * (t : ℝ)) ≤ (ℓ : ℝ) := div_two_mul_le_nat_div ht_pos ht_le_m
        have hdiv_r : ((sz i / ℓ : Nat) : ℝ) ≤ (sz i : ℝ) / (ℓ : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hℓ_pos)]
          exact_mod_cast Nat.div_mul_le_self (sz i) ℓ
        have hfrac : (sz i : ℝ) / (ℓ : ℝ) ≤ 2 * b * (t : ℝ) / c ^ (i.val + 1) := by
          have h1 : (sz i : ℝ) / (ℓ : ℝ) ≤ (b * (m : ℝ) / c ^ (i.val + 1)) / ((m : ℝ) / (2 * (t : ℝ))) :=
            div_le_div₀ (by positivity) (hsz_ub i) (by positivity) hℓ_lb
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          have h2 : (b * (m : ℝ) / c ^ (i.val + 1)) / ((m : ℝ) / (2 * (t : ℝ))) =
              2 * b * (t : ℝ) / c ^ (i.val + 1) := by field_simp
          linarith
        have hc_r : ((Finset.univ.filter (fun u : Fin (sz i) =>
            claim34Edge sz v ⟨i, u⟩ = true)).card : ℝ) ≤ ((sz i / ℓ : Nat) : ℝ) + 1 := by
          exact_mod_cast hcard_le
        linarith
      · -- When `sz i < ℓ`, `v.val % sz i` picks a unique `u : Fin (sz i)`, so degree is `1`.
        have hcard1 : (Finset.univ.filter (fun u : Fin (sz i) =>
            claim34Edge sz v ⟨i, u⟩ = true)).card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro u₁ hu₁ u₂ hu₂
          have hm1 : v.val % sz i = u₁.val := by
            have := (Finset.mem_filter.mp hu₁).2
            simpa [claim34Edge, hge] using this
          have hm2 : v.val % sz i = u₂.val := by
            have := (Finset.mem_filter.mp hu₂).2
            simpa [claim34Edge, hge] using this
          exact Fin.ext (hm1.symm.trans hm2)
        have h1r : ((Finset.univ.filter (fun u : Fin (sz i) =>
            claim34Edge sz v ⟨i, u⟩ = true)).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
        have hnn : 0 ≤ 2 * b * (t : ℝ) / c ^ (i.val + 1) := by positivity
        linarith
    have hcard_sigma : (Finset.univ.filter (fun p : Sigma (fun i : Fin t => Fin (sz i)) =>
        claim34Edge sz v p = true)).card =
        ∑ i : Fin t, (Finset.univ.filter (fun u : Fin (sz i) =>
          claim34Edge sz v ⟨i, u⟩ = true)).card := by
      rw [Finset.card_filter, Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro i _
      exact (Finset.card_filter _ _).symm
    have hsum_r : ((Finset.univ.filter (fun p : Sigma (fun i : Fin t => Fin (sz i)) =>
        claim34Edge sz v p = true)).card : ℝ) ≤ (2 * b / (c - 1) + 1) * (t : ℝ) := by
      rw [hcard_sigma, Nat.cast_sum]
      calc ∑ i : Fin t, ((Finset.univ.filter (fun u : Fin (sz i) =>
              claim34Edge sz v ⟨i, u⟩ = true)).card : ℝ)
          ≤ ∑ i : Fin t, (2 * b * (t : ℝ) / c ^ (i.val + 1) + 1) :=
            Finset.sum_le_sum (fun i _ => hgroup_deg i)
        _ = (2 * b * (t : ℝ)) * (∑ i : Fin t, (1 / c) ^ (i.val + 1)) + (t : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · apply Finset.sum_congr rfl; intro i _
              rw [one_div_pow]; ring
            · simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * b * (t : ℝ)) * (1 / (c - 1)) + (t : ℝ) := by
            have hgeom : ∑ i : Fin t, (1 / c) ^ (i.val + 1) ≤ 1 / (c - 1) := by
              have hbij : ∑ i : Fin t, (1 / c) ^ (i.val + 1) =
                  ∑ j ∈ Finset.Icc 1 t, (1 / c) ^ j := by
                refine Finset.sum_bij (fun i _ => i.val + 1) ?_ ?_ ?_ ?_
                · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
                · intro j hj
                  have h1 := (Finset.mem_Icc.mp hj).1
                  have h2 := (Finset.mem_Icc.mp hj).2
                  exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
                · intro _ _; rfl
              rw [hbij]
              have hc_lt1 : 1 / c < 1 := (div_lt_one (by linarith)).mpr hc
              have htail := sum_Icc_pow_le (by positivity : (0 : ℝ) ≤ 1 / c) hc_lt1 t
              have heq : (1 / c) / (1 - 1 / c) = 1 / (c - 1) := by
                have hcne : c ≠ 0 := by linarith
                have hc1ne : c - 1 ≠ 0 := ne_of_gt hc1_pos
                field_simp
              linarith
            have hmul := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 2 * b * (t : ℝ))
            linarith
        _ = (2 * b / (c - 1) + 1) * (t : ℝ) := by ring
    exact_mod_cast hsum_r.trans (Nat.le_ceil _)
  · -- Part 2: at least `(α / 2) * ℓ` super-nodes are hit whenever group `i₀` has `≥ α * sz i₀` ones.
    intro x ⟨i₀, hi₀⟩
    let A : Finset (Fin (sz i₀)) := Finset.univ.filter (fun u => x i₀ u = true)
    have hA_card : α * (sz i₀ : ℝ) ≤ (A.card : ℝ) := hi₀
    let Hit : Finset (Fin ℓ) := Finset.univ.filter (fun v =>
      ∃ p : Sigma (fun i : Fin t => Fin (sz i)), claim34Edge sz v p = true ∧ x p.1 p.2 = true)
    by_cases hge : ℓ ≤ sz i₀
    · -- Every `u ∈ A` maps to `v = ⟨u.val % ℓ, ...⟩ ∈ Hit`, with each fiber of size `≤ sz i₀ / ℓ + 1`.
      have hmap : ∀ u ∈ A, (⟨u.val % ℓ, Nat.mod_lt u.val hℓ_pos⟩ : Fin ℓ) ∈ Hit := by
        intro u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i₀, u⟩, ?_, (Finset.mem_filter.mp hu).2⟩
        simp [claim34Edge, hge]
      have hA_le : A.card ≤ Hit.card * (sz i₀ / ℓ + 1) := by
        calc A.card = ∑ v ∈ Hit, (A.filter (fun u => (⟨u.val % ℓ, Nat.mod_lt u.val hℓ_pos⟩ : Fin ℓ) = v)).card := by
                rw [← Finset.card_biUnion]
                · congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_filter]
                  exact ⟨fun hu => ⟨⟨u.val % ℓ, Nat.mod_lt u.val hℓ_pos⟩, hmap u hu, hu, rfl⟩,
                    fun ⟨_, _, hu, _⟩ => hu⟩
                · intro v₁ _ v₂ _ hne
                  change Disjoint _ _
                  rw [Finset.disjoint_left]; intro u hu₁ hu₂
                  exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
          _ ≤ ∑ _v ∈ Hit, (sz i₀ / ℓ + 1) := by
                apply Finset.sum_le_sum; intro v _
                have hle : (A.filter (fun u => (⟨u.val % ℓ, Nat.mod_lt u.val hℓ_pos⟩ : Fin ℓ) = v)).card ≤
                    (Finset.range (sz i₀ / ℓ + 1)).card := by
                  refine Finset.card_le_card_of_injOn (fun u => u.val / ℓ) ?_ ?_
                  · intro u _; dsimp only
                    apply Finset.mem_coe.mpr; apply Finset.mem_range.mpr
                    have := Nat.div_le_div_right (le_of_lt u.isLt) (c := ℓ); omega
                  · intro u₁ hu₁ u₂ hu₂ hq
                    dsimp only at hq
                    have hm1 : u₁.val % ℓ = v.val := congrArg Fin.val (Finset.mem_filter.mp hu₁).2
                    have hm2 : u₂.val % ℓ = v.val := congrArg Fin.val (Finset.mem_filter.mp hu₂).2
                    have hd1 := Nat.div_add_mod u₁.val ℓ
                    have hd2 := Nat.div_add_mod u₂.val ℓ
                    rw [hq, hm1] at hd1; rw [hm2] at hd2
                    exact Fin.ext (hd1.symm.trans hd2)
                simpa using hle
          _ = Hit.card * (sz i₀ / ℓ + 1) := by simp [Finset.sum_const, smul_eq_mul]
      have hfib_le : ((sz i₀ / ℓ + 1 : Nat) : ℝ) ≤ 2 * (sz i₀ : ℝ) / (ℓ : ℝ) := by
        have h1 : 1 ≤ sz i₀ / ℓ := Nat.div_pos hge hℓ_pos
        have h2 : sz i₀ / ℓ + 1 ≤ 2 * (sz i₀ / ℓ) := by omega
        have h2r : ((sz i₀ / ℓ + 1 : Nat) : ℝ) ≤ 2 * ((sz i₀ / ℓ : Nat) : ℝ) := by exact_mod_cast h2
        have h3 : ((sz i₀ / ℓ : Nat) : ℝ) ≤ (sz i₀ : ℝ) / (ℓ : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hℓ_pos)]; exact_mod_cast Nat.div_mul_le_self (sz i₀) ℓ
        calc ((sz i₀ / ℓ + 1 : Nat) : ℝ) ≤ 2 * ((sz i₀ / ℓ : Nat) : ℝ) := h2r
          _ ≤ 2 * ((sz i₀ : ℝ) / (ℓ : ℝ)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
          _ = 2 * (sz i₀ : ℝ) / (ℓ : ℝ) := by ring
      have hA_le_r : (A.card : ℝ) ≤ (Hit.card : ℝ) * (2 * (sz i₀ : ℝ) / (ℓ : ℝ)) :=
        (by exact_mod_cast hA_le : (A.card : ℝ) ≤ (Hit.card : ℝ) * ((sz i₀ / ℓ + 1 : Nat) : ℝ)).trans
          (mul_le_mul_of_nonneg_left hfib_le (Nat.cast_nonneg _))
      have hsz_rpos : (0 : ℝ) < (sz i₀ : ℝ) := by exact_mod_cast hsz_pos i₀
      have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos
      have hmul : α * (sz i₀ : ℝ) * (ℓ : ℝ) ≤ (Hit.card : ℝ) * (2 * (sz i₀ : ℝ)) := by
        have := mul_le_mul_of_nonneg_right (hA_card.trans hA_le_r) (le_of_lt hℓ_rpos)
        have hcancel : (Hit.card : ℝ) * (2 * (sz i₀ : ℝ) / (ℓ : ℝ)) * (ℓ : ℝ) =
            (Hit.card : ℝ) * (2 * (sz i₀ : ℝ)) := by field_simp
        linarith
      nlinarith
    · -- When `sz i₀ < ℓ`, each `u ∈ A` hits `≥ ℓ / sz i₀` pairwise disjoint super-nodes!
      have hlt : sz i₀ < ℓ := Nat.lt_of_not_ge hge
      have hdisj_sub : A.biUnion (fun u =>
          (Finset.range (ℓ / sz i₀)).attach.image (fun q =>
            (⟨q.val * sz i₀ + u.val, by
              have h1 : (q.val + 1) * sz i₀ ≤ (ℓ / sz i₀) * sz i₀ :=
                Nat.mul_le_mul_right (sz i₀) (Finset.mem_range.mp q.property)
              have h2 : (ℓ / sz i₀) * sz i₀ ≤ ℓ := Nat.div_mul_le_self ℓ (sz i₀)
              have h3 := u.isLt; nlinarith⟩ : Fin ℓ))) ⊆ Hit := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨u, huA, hv_img⟩
        rcases Finset.mem_image.mp hv_img with ⟨q, _, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i₀, u⟩, ?_, (Finset.mem_filter.mp huA).2⟩
        simp only [claim34Edge, hge, ↓reduceIte, decide_eq_true_eq]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
      have hcard_ge : A.card * (ℓ / sz i₀) ≤ Hit.card := by
        have hle := Finset.card_le_card hdisj_sub
        rw [Finset.card_biUnion] at hle
        · have hper : ∀ u ∈ A,
              ((Finset.range (ℓ / sz i₀)).attach.image (fun q =>
                (⟨q.val * sz i₀ + u.val, by
                  have h1 : (q.val + 1) * sz i₀ ≤ (ℓ / sz i₀) * sz i₀ :=
                    Nat.mul_le_mul_right (sz i₀) (Finset.mem_range.mp q.property)
                  have h2 : (ℓ / sz i₀) * sz i₀ ≤ ℓ := Nat.div_mul_le_self ℓ (sz i₀)
                  have h3 := u.isLt; nlinarith⟩ : Fin ℓ))).card = ℓ / sz i₀ := by
            intro u _
            rw [Finset.card_image_of_injective]
            · simp
            · intro q₁ q₂ hq
              have hv := congrArg Fin.val hq; dsimp only at hv
              have hszp : 0 < sz i₀ := hsz_pos i₀
              exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hszp (by omega))
          rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul] at hle
          exact hle
        · intro u₁ _ u₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro v hv₁ hv₂
          rcases Finset.mem_image.mp hv₁ with ⟨q₁, _, rfl⟩
          rcases Finset.mem_image.mp hv₂ with ⟨q₂, _, hq⟩
          have hv := congrArg (fun w : Fin ℓ => w.val % sz i₀) hq
          dsimp only at hv
          rw [Nat.mul_comm q₁.val, Nat.mul_add_mod, Nat.mod_eq_of_lt u₁.isLt,
            Nat.mul_comm q₂.val, Nat.mul_add_mod, Nat.mod_eq_of_lt u₂.isLt] at hv
          exact hne (Fin.ext hv.symm)
      have hdiv_lb : (ℓ : ℝ) / (2 * (sz i₀ : ℝ)) ≤ ((ℓ / sz i₀ : Nat) : ℝ) :=
        div_two_mul_le_nat_div (hsz_pos i₀) (le_of_lt hlt)
      have hsz_rpos : (0 : ℝ) < (sz i₀ : ℝ) := by exact_mod_cast hsz_pos i₀
      calc (α / 2) * (ℓ : ℝ)
          = (α * (sz i₀ : ℝ)) * ((ℓ : ℝ) / (2 * (sz i₀ : ℝ))) := by field_simp
        _ ≤ (A.card : ℝ) * ((ℓ / sz i₀ : Nat) : ℝ) :=
            mul_le_mul hA_card hdiv_lb (by positivity) (Nat.cast_nonneg _)
        _ ≤ (Hit.card : ℝ) := by exact_mod_cast hcard_ge

/-- **Claim 34 (Explicit Depth-1 Parity Top Layer for `O(m · lg m)` Wires, GKPV Section 6):**
Fix `b > 1`, `c > 1`, `α > 0`. For every `m ≥ 4` and `t = ceilLog2 m` detector groups of sizes
`1 ≤ sz i ≤ b m / c^{i+1}`, setting `ℓ = m / t`, `D_max = ⌈(2 b / (c - 1) + 1) t⌉`, and
`n_out = ℓ * (2 * D_max)` (`n_out ≤ 2 * (2 b / (c - 1) + 2) * m = O(m)`), replacing each super-node
of `claim34_explicit_supergraph` with a depth-`1` good linear code on `D_max` bits yields a depth-`1`
parity circuit with `n_out = O(m)` outputs, maximum output degree `≤ D_max = O(lg m)`, wire count
`≤ n_out * D_max = O(m lg m)`, and relative output Hamming weight `≥ α / 64` on every input where
some group has relative Hamming weight `≥ α`. -/
theorem claim34_explicit_top_layer {b c α : ℝ} (hb : 1 < b) (hc : 1 < c) (hα : 0 < α)
    {m : Nat} (hm : 4 ≤ m) (sz : Fin (ceilLog2 m) → Nat)
    (hsz_pos : ∀ i, 1 ≤ sz i)
    (hsz_ub : ∀ i, (sz i : ℝ) ≤ b * (m : ℝ) / c ^ (i.val + 1)) :
    let t := ceilLog2 m
    let ℓ := m / t
    let D_max := Nat.ceil ((2 * b / (c - 1) + 1) * (t : ℝ))
    let nIn := ∑ i : Fin t, sz i
    let nOut := ℓ * (2 * D_max)
    ∃ (eIn : Sigma (fun i : Fin t => Fin (sz i)) ≃ Fin nIn)
      (C : XORCircuit nIn nOut (nIn + nOut)),
      C.HasDepth 1 ∧
      C.topFanIn ≤ D_max ∧
      C.wireCount ≤ nOut * D_max ∧
      (nOut : ℝ) ≤ 2 * (2 * b / (c - 1) + 2) * (m : ℝ) ∧
      (∀ x : (i : Fin t) → Fin (sz i) → Bool,
        (∃ i₀ : Fin t, α * (sz i₀ : ℝ) ≤ (hammingWeight (x i₀) : ℝ)) →
        (α / 64) * (nOut : ℝ) ≤
          (hammingWeight (C.eval (fun idx => x (eIn.symm idx).1 (eIn.symm idx).2)) : ℝ)) := by
  classical
  intro t ℓ D_max nIn nOut
  obtain ⟨hℓ_pos, hD_pos, hdeg_le, hhit_ge⟩ :=
    claim34_explicit_supergraph hb hc hα hm sz hsz_pos hsz_ub
  have h2D_pos : 0 < 2 * D_max := by
    have : 1 ≤ D_max := hD_pos; omega
  have hq_bound : ∀ q : Fin nOut, q.val < (2 * D_max) * ℓ := fun q => by
    have hq : q.val < ℓ * (2 * D_max) := q.isLt; nlinarith
  have hvr_bound : ∀ (v : Fin ℓ) (r : Fin (2 * D_max)), v.val * (2 * D_max) + r.val < nOut := by
    intro v r
    change v.val * (2 * D_max) + r.val < ℓ * (2 * D_max)
    have h1 : (v.val + 1) * (2 * D_max) ≤ ℓ * (2 * D_max) := Nat.mul_le_mul_right _ v.isLt
    have h2 := r.isLt; nlinarith
  have hcard_sig : Fintype.card (Sigma (fun i : Fin t => Fin (sz i))) = nIn := by
    simp [nIn]
  let eIn : Sigma (fun i : Fin t => Fin (sz i)) ≃ Fin nIn := Fintype.equivFinOfCardEq hcard_sig
  -- Small depth-1 good linear code on `D_max` bits (`proposition17_depth1_good_code`).
  obtain ⟨Nsm, Csm, hdep_sm, _, hdet_sm⟩ := proposition17_depth1_good_code D_max hD_pos
  -- Extract the generator matrix `Gsm : Fin (2 * D_max) → Fin D_max → Bool` of `Csm`.
  let Gsm (r : Fin (2 * D_max)) (a : Fin D_max) : Bool :=
    Csm.eval (fun b => decide (b = a)) r
  have hGsm_eval : ∀ (y : Fin D_max → Bool) (r : Fin (2 * D_max)),
      Csm.eval y r =
        decide ((Finset.univ.filter (fun a : Fin D_max => Gsm r a = true ∧ y a = true)).card % 2 = 1) := by
    intro y r
    rw [XORCircuit.eval_eq_z2ToBool]
    have hy_lin : Csm.evalZ2 (fun a => boolToZ2 (y a)) r =
        ∑ a : Fin D_max, boolToZ2 (Gsm r a && y a) := by
      -- Linear expansion `y = ∑_a y_a · e_a` over `ZMod 2`.
      have hbasis : (fun b : Fin D_max => boolToZ2 (y b)) =
          ∑ a : Fin D_max, (fun b : Fin D_max => if y a = true then (if b = a then (1 : ZMod 2) else 0) else 0) := by
        funext b
        rw [Finset.sum_apply]
        have h1 : (∑ a : Fin D_max, if y a = true then (if b = a then (1 : ZMod 2) else 0) else 0) =
            ∑ a : Fin D_max, if a = b then boolToZ2 (y a) else 0 :=
          Finset.sum_congr rfl (fun a _ => by
            if hab : a = b then subst hab; cases y a <;> simp [boolToZ2]
            else simp [hab, Ne.symm hab])
        rw [h1, Finset.sum_ite_eq' Finset.univ b]; simp
      have hlin_sum : ∀ (S : Finset (Fin D_max)) (f : Fin D_max → Fin D_max → ZMod 2),
          Csm.evalZ2 (fun b => ∑ a ∈ S, f a b) r = ∑ a ∈ S, Csm.evalZ2 (f a) r := by
        intro S f
        induction S using Finset.induction with
        | empty =>
            simp only [Finset.sum_empty]
            exact Csm.evalValZ2_zero (Csm.outputs r)
        | insert a S ha ih =>
            simp only [Finset.sum_insert ha]
            rw [Csm.evalZ2_add (f a) (fun b => ∑ a' ∈ S, f a' b) r, ih]
      have hrew := hlin_sum Finset.univ (fun a b =>
        if y a = true then (if b = a then (1 : ZMod 2) else 0) else 0)
      have harg : (fun b : Fin D_max => boolToZ2 (y b)) =
          (fun b => ∑ a : Fin D_max, if y a = true then (if b = a then (1 : ZMod 2) else 0) else 0) := by
        funext b; rw [congrFun hbasis b, Finset.sum_apply]
      rw [harg, hrew]
      apply Finset.sum_congr rfl; intro a _
      by_cases hya : y a = true
      · simp only [hya, ↓reduceIte, Bool.and_true]
        have heq_in : (fun b : Fin D_max => if b = a then (1 : ZMod 2) else 0) =
            (fun b : Fin D_max => boolToZ2 (decide (b = a))) := by
          funext b; by_cases hba : b = a <;> simp [hba, boolToZ2]
        rw [heq_in, ← boolToZ2_z2ToBool (Csm.evalZ2 _ r), ← XORCircuit.eval_eq_z2ToBool]
      · simp only [hya, Bool.and_false, boolToZ2]
        exact Csm.evalValZ2_zero (Csm.outputs r)
    rw [hy_lin, z2ToBool_sum_eq_odd]
    have hfeq : Finset.univ.filter (fun a : Fin D_max => (Gsm r a && y a) = true) =
        Finset.univ.filter (fun a : Fin D_max => Gsm r a = true ∧ y a = true) := by
      ext a; simp [Bool.and_eq_true]
    rw [hfeq]
  -- Enumerate each super-node `v`'s neighbors `Nbrs v` (`card ≤ D_max`) into `Fin D_max → Option (Fin nIn)`.
  let Nbrs (v : Fin ℓ) : Finset (Fin nIn) :=
    (Finset.univ.filter (fun p : Sigma (fun i : Fin t => Fin (sz i)) => claim34Edge sz v p = true)).map
      eIn.toEmbedding
  have hNbrs_card : ∀ v : Fin ℓ, (Nbrs v).card ≤ D_max := fun v => by
    simp only [Nbrs, Finset.card_map]; exact hdeg_le v
  let slotOf (v : Fin ℓ) (a : Fin D_max) : Option (Fin nIn) :=
    if h : a.val < (Nbrs v).card then
      some (((Fintype.equivFinOfCardEq (Fintype.card_coe (Nbrs v))).symm ⟨a.val, h⟩).val)
    else none
  have hslot_inj : ∀ (v : Fin ℓ) (a₁ a₂ : Fin D_max) (idx : Fin nIn),
      slotOf v a₁ = some idx → slotOf v a₂ = some idx → a₁ = a₂ := by
    intro v a₁ a₂ idx h1 h2
    unfold slotOf at h1 h2
    split_ifs at h1 with ha1
    split_ifs at h2 with ha2
    have heq := Option.some.inj (h1.trans h2.symm)
    have hsub : ((Fintype.equivFinOfCardEq (Fintype.card_coe (Nbrs v))).symm ⟨a₁.val, ha1⟩) =
        ((Fintype.equivFinOfCardEq (Fintype.card_coe (Nbrs v))).symm ⟨a₂.val, ha2⟩) := Subtype.ext heq
    have hfin := (Fintype.equivFinOfCardEq (Fintype.card_coe (Nbrs v))).symm.injective hsub
    exact Fin.ext (congrArg (Fin.val : Fin (Nbrs v).card → Nat) hfin)
  -- Bipartite matrix `M : Fin nOut → Fin nIn → Bool` indexing outputs as `q = v * (2 * D_max) + r`.
  let M (q : Fin nOut) (idx : Fin nIn) : Bool :=
    let v : Fin ℓ := ⟨q.val / (2 * D_max), Nat.div_lt_of_lt_mul (hq_bound q)⟩
    let r : Fin (2 * D_max) := ⟨q.val % (2 * D_max), Nat.mod_lt q.val h2D_pos⟩
    decide (∃ a : Fin D_max, slotOf v a = some idx ∧ Gsm r a = true)
  let C := XORCircuit.ofBipartite M
  have hdeg_q : ∀ q : Fin nOut, (Finset.univ.filter (fun idx : Fin nIn => M q idx = true)).card ≤ D_max := by
    intro q
    let v : Fin ℓ := ⟨q.val / (2 * D_max), Nat.div_lt_of_lt_mul (hq_bound q)⟩
    let r : Fin (2 * D_max) := ⟨q.val % (2 * D_max), Nat.mod_lt q.val h2D_pos⟩
    have hsub : Finset.univ.filter (fun idx : Fin nIn => M q idx = true) ⊆
        (Finset.univ : Finset (Fin D_max)).biUnion (fun a =>
          match slotOf v a with | none => ∅ | some idx => {idx}) := by
      intro idx hidx
      have hM : ∃ a : Fin D_max, slotOf v a = some idx ∧ Gsm r a = true := by
        simpa [M, v, r] using (Finset.mem_filter.mp hidx).2
      rcases hM with ⟨a, ha, _⟩
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [ha]⟩
    calc (Finset.univ.filter (fun idx : Fin nIn => M q idx = true)).card
        ≤ ((Finset.univ : Finset (Fin D_max)).biUnion (fun a =>
            match slotOf v a with | none => ∅ | some idx => {idx})).card := Finset.card_le_card hsub
      _ ≤ ∑ a : Fin D_max, (match slotOf v a with | none => (∅ : Finset (Fin nIn)) | some idx => {idx}).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _a : Fin D_max, 1 :=
            Finset.sum_le_sum (s := Finset.univ)
              (f := fun a : Fin D_max =>
                (match slotOf v a with | none => (∅ : Finset (Fin nIn)) | some idx => {idx}).card)
              (g := fun _ => 1) (fun a _ => by cases slotOf v a <;> simp)
      _ = D_max := by simp [Finset.sum_const]
  refine ⟨eIn, C, XORCircuit.ofBipartite_hasDepth M, ?_, ?_, ?_, ?_⟩
  · -- Top fan-in `≤ D_max`.
    rw [XORCircuit.topFanIn_le_iff]
    intro q
    have hind : C.indeg (C.outputs q) = (Finset.univ.filter (fun idx : Fin nIn => M q idx = true)).card := by
      unfold XORCircuit.indeg
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
      have hz : ∑ q' : Fin nOut,
          (if C.edge (Fin.natAdd nIn q') (C.outputs q) = true then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun q' _ => by
          simp [C, XORCircuit.ofBipartite, Nat.not_lt.mpr (Nat.le_add_right nIn q'.val)])
      rw [hz, add_zero]
      apply Finset.sum_congr rfl; intro idx _
      simp [C, XORCircuit.ofBipartite, idx.isLt]
    rw [hind]; exact hdeg_q q
  · -- Wire count `≤ nOut * D_max`.
    rw [XORCircuit.ofBipartite_wireCount]
    calc ∑ q : Fin nOut, ∑ idx : Fin nIn, (if M q idx = true then 1 else 0)
        = ∑ q : Fin nOut, (Finset.univ.filter (fun idx : Fin nIn => M q idx = true)).card :=
          Finset.sum_congr rfl (fun q _ => (Finset.card_filter _ _).symm)
      _ ≤ ∑ _q : Fin nOut, D_max := Finset.sum_le_sum (fun q _ => hdeg_q q)
      _ = nOut * D_max := by simp [Finset.sum_const, smul_eq_mul]
  · -- Output count `nOut ≤ 2 * (2 * b / (c - 1) + 2) * m`.
    have ht_pos : 1 ≤ t := by
      have h1 := ceilLog2_mono (by omega : 2 ≤ m); have h2 : ceilLog2 2 = 1 := by decide
      change 1 ≤ ceilLog2 m; omega
    have hD_ub : (D_max : ℝ) ≤ (2 * b / (c - 1) + 2) * (t : ℝ) := by
      have hlt : (D_max : ℝ) < (2 * b / (c - 1) + 1) * (t : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
      linarith
    have hℓt : (ℓ : ℝ) * (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_mul_le_self m t
    have h1 : (nOut : ℝ) = 2 * (ℓ : ℝ) * (D_max : ℝ) := by unfold nOut; push_cast; ring
    rw [h1]
    calc 2 * (ℓ : ℝ) * (D_max : ℝ)
        ≤ 2 * (ℓ : ℝ) * ((2 * b / (c - 1) + 2) * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hD_ub (by positivity)
      _ = 2 * (2 * b / (c - 1) + 2) * ((ℓ : ℝ) * (t : ℝ)) := by ring
      _ ≤ 2 * (2 * b / (c - 1) + 2) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hℓt (by positivity)
  · -- Output Hamming weight `≥ (α / 64) * nOut` whenever some group `i₀` has density `≥ α`.
    intro x hgood_in
    let xIn : Fin nIn → Bool := fun idx => x (eIn.symm idx).1 (eIn.symm idx).2
    let yOf (v : Fin ℓ) (a : Fin D_max) : Bool :=
      match slotOf v a with | none => false | some idx => xIn idx
    -- For every `(v, r)`, `C.eval xIn (v * (2 * D_max) + r) = Csm.eval (yOf v) r`!
    have hev_vr : ∀ (v : Fin ℓ) (r : Fin (2 * D_max)),
        C.eval xIn ⟨v.val * (2 * D_max) + r.val, hvr_bound v r⟩ = Csm.eval (yOf v) r := by
      intro v r
      let q : Fin nOut := ⟨v.val * (2 * D_max) + r.val, hvr_bound v r⟩
      change C.eval xIn q = Csm.eval (yOf v) r
      have hdiv : q.val / (2 * D_max) = v.val := by
        simp only [q]; rw [Nat.mul_comm, Nat.mul_add_div h2D_pos, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : q.val % (2 * D_max) = r.val := by
        simp only [q]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hM_iff : ∀ idx : Fin nIn,
          M q idx = true ↔ ∃ a : Fin D_max, slotOf v a = some idx ∧ Gsm r a = true := by
        intro idx
        dsimp only [M]
        have hv_eq : (⟨q.val / (2 * D_max), Nat.div_lt_of_lt_mul (hq_bound q)⟩ : Fin ℓ) = v :=
          Fin.ext hdiv
        have hr_eq : (⟨q.val % (2 * D_max), Nat.mod_lt q.val h2D_pos⟩ : Fin (2 * D_max)) = r :=
          Fin.ext hmod
        rw [hv_eq, hr_eq, decide_eq_true_eq]
      have hcard_eq : (Finset.univ.filter (fun idx : Fin nIn => M q idx = true ∧ xIn idx = true)).card =
          (Finset.univ.filter (fun a : Fin D_max => Gsm r a = true ∧ yOf v a = true)).card := by
        refine Finset.card_bij (fun idx hidx =>
          (by
            have hmem : M q idx = true ∧ xIn idx = true := (Finset.mem_filter.mp hidx).2
            exact ((hM_iff idx).mp hmem.1).choose)) ?_ ?_ ?_
        · intro idx hidx
          have hmem : M q idx = true ∧ xIn idx = true := (Finset.mem_filter.mp hidx).2
          have hspec := ((hM_iff idx).mp hmem.1).choose_spec
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2, ?_⟩
          simp only [yOf, hspec.1]; exact hmem.2
        · intro idx₁ hidx₁ idx₂ hidx₂ ha_eq
          have hmem₁ : M q idx₁ = true ∧ xIn idx₁ = true := (Finset.mem_filter.mp hidx₁).2
          have hmem₂ : M q idx₂ = true ∧ xIn idx₂ = true := (Finset.mem_filter.mp hidx₂).2
          have hspec₁ := ((hM_iff idx₁).mp hmem₁.1).choose_spec
          have hspec₂ := ((hM_iff idx₂).mp hmem₂.1).choose_spec
          exact Option.some.inj (hspec₁.1.symm.trans (by rw [ha_eq]; exact hspec₂.1))
        · intro a ha
          have hmem_a : Gsm r a = true ∧ yOf v a = true := (Finset.mem_filter.mp ha).2
          cases hsl : slotOf v a with
          | none => simp [yOf, hsl] at hmem_a
          | some idx =>
              have hxidx : xIn idx = true := by simpa [yOf, hsl] using hmem_a.2
              refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hM_iff idx).mpr ⟨a, hsl, hmem_a.1⟩, hxidx⟩, ?_⟩
              have hM : ∃ a' : Fin D_max, slotOf v a' = some idx ∧ Gsm r a' = true := ⟨a, hsl, hmem_a.1⟩
              exact hslot_inj v hM.choose a idx hM.choose_spec.1 hsl
      rw [XORCircuit.ofBipartite_eval, hGsm_eval, hcard_eq]
    -- Sum output weight over all hit super-nodes `v ∈ Hit`.
    let Hit : Finset (Fin ℓ) := Finset.univ.filter (fun v =>
      ∃ p : Sigma (fun i : Fin t => Fin (sz i)), claim34Edge sz v p = true ∧ x p.1 p.2 = true)
    have hHit_nz : ∀ v ∈ Hit, 1 ≤ hammingWeight (yOf v) := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨p, hp_edge, hp_one⟩
      have hp_mem : eIn p ∈ Nbrs v := Finset.mem_map.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_edge⟩, rfl⟩
      let eV := Fintype.equivFinOfCardEq (Fintype.card_coe (Nbrs v))
      let a₀ : Fin D_max :=
        ⟨(eV ⟨eIn p, hp_mem⟩).val, lt_of_lt_of_le (eV ⟨eIn p, hp_mem⟩).isLt (hNbrs_card v)⟩
      have hsl : slotOf v a₀ = some (eIn p) := by
        unfold slotOf
        simp only [a₀, (eV ⟨eIn p, hp_mem⟩).isLt, ↓reduceDIte]
        have heq : (⟨(eV ⟨eIn p, hp_mem⟩).val, (eV ⟨eIn p, hp_mem⟩).isLt⟩ : Fin (Nbrs v).card) =
            eV ⟨eIn p, hp_mem⟩ := by ext; rfl
        rw [heq, eV.symm_apply_apply]
      have hy1 : yOf v a₀ = true := by
        dsimp only [yOf, xIn]; rw [hsl]; dsimp only; rw [eIn.symm_apply_apply]; exact hp_one
      exact Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩⟩
    have hwt_eq : hammingWeight (C.eval xIn) = ∑ v : Fin ℓ, hammingWeight (Csm.eval (yOf v)) := by
      unfold hammingWeight
      rw [Finset.card_filter]
      have hbij : (∑ q : Fin nOut, if C.eval xIn q = true then 1 else 0) =
          ∑ p : Fin ℓ × Fin (2 * D_max), if Csm.eval (yOf p.1) p.2 = true then 1 else 0 := by
        let eqv : Fin nOut ≃ Fin ℓ × Fin (2 * D_max) :=
          { toFun := fun q => (⟨q.val / (2 * D_max), Nat.div_lt_of_lt_mul (hq_bound q)⟩,
              ⟨q.val % (2 * D_max), Nat.mod_lt q.val h2D_pos⟩)
            invFun := fun p => ⟨p.1.val * (2 * D_max) + p.2.val, hvr_bound p.1 p.2⟩
            left_inv := fun q => by ext; dsimp; rw [Nat.mul_comm, Nat.div_add_mod]
            right_inv := fun ⟨v, r⟩ => by
              ext
              · dsimp; rw [Nat.mul_comm, Nat.mul_add_div h2D_pos, Nat.div_eq_of_lt r.isLt, add_zero]
              · dsimp; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt] }
        refine Fintype.sum_equiv eqv _ _ (fun q => ?_)
        have hq_eq : q = eqv.symm (eqv q) := (eqv.symm_apply_apply q).symm
        conv_lhs => rw [hq_eq]
        change (if C.eval xIn ⟨(eqv q).1.val * (2 * D_max) + (eqv q).2.val,
          hvr_bound (eqv q).1 (eqv q).2⟩ = true then 1 else 0) = _
        rw [hev_vr]
      rw [hbij, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro v _
      exact (Finset.card_filter _ _).symm
    have hwt_ge : Hit.card * Nat.ceil ((D_max : ℝ) / 16) ≤ hammingWeight (C.eval xIn) := by
      rw [hwt_eq]
      calc Hit.card * Nat.ceil ((D_max : ℝ) / 16)
          = ∑ _v ∈ Hit, Nat.ceil ((D_max : ℝ) / 16) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ Hit, hammingWeight (Csm.eval (yOf v)) :=
            Finset.sum_le_sum (fun v hv => (hdet_sm (yOf v) (hHit_nz v hv) (hammingWeight_le _)).1)
        _ ≤ ∑ v : Fin ℓ, hammingWeight (Csm.eval (yOf v)) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hhit := hhit_ge x hgood_in
    calc (α / 64) * (nOut : ℝ)
        = ((α / 2) * (ℓ : ℝ)) * ((D_max : ℝ) / 16) := by unfold nOut; push_cast; ring
      _ ≤ (Hit.card : ℝ) * (Nat.ceil ((D_max : ℝ) / 16) : ℝ) :=
          mul_le_mul hhit (Nat.le_ceil _) (by positivity) (Nat.cast_nonneg _)
      _ ≤ (hammingWeight (C.eval xIn) : ℝ) := by exact_mod_cast hwt_ge

/-- **Sparse Generator-Matrix Factorization (`G = G_d · ··· · G_1` over `𝔽₂`):**
Represents a linear map `Fin m → ZMod 2 → Fin n → ZMod 2` factored as the product of `d` binary
matrices `G_k : Fin (dim (k+1)) → Fin (dim k) → ZMod 2`, directly modeling the GKPV §1.1
generator-matrix decomposition and its exact transpose `Gᵀ = G₁ᵀ · ··· · G_dᵀ`. -/
structure LayeredXORMatrixFactorization (m n d : Nat) where
  -- Layer widths `dim 0 = m`, `dim d = n`.
  dim : Fin (d + 1) → Nat
  -- Input width matches `m`.
  dim_zero : dim 0 = m
  -- Output width matches `n`.
  dim_last : dim (Fin.last d) = n
  -- Factor matrices `mat k : Fin (dim (k + 1)) × Fin (dim k) → ZMod 2`.
  mat : (k : Fin d) → Fin (dim k.succ) → Fin (dim k.castSucc) → ZMod 2

namespace LayeredXORMatrixFactorization

/-- Evaluate a `LayeredXORMatrixFactorization` layer-by-layer from layer `0` up to layer `k`. -/
def evalAt {m n d : Nat} (F : LayeredXORMatrixFactorization m n d) (x : Fin m → ZMod 2) :
    (k : Nat) → (hk : k ≤ d) → Fin (F.dim ⟨k, Nat.lt_succ_of_le hk⟩) → ZMod 2
  | 0, _, i => x (Fin.cast F.dim_zero i)
  | k + 1, hk, r =>
      ∑ c : Fin (F.dim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        F.mat ⟨k, hk⟩ r c * F.evalAt x k (Nat.le_of_succ_le hk) c

/-- Output linear transformation `G_d · ··· · G_1 · x` computed by `F`. -/
def evalVec {m n d : Nat} (F : LayeredXORMatrixFactorization m n d) (x : Fin m → ZMod 2) :
    Fin n → ZMod 2 :=
  fun j => F.evalAt x d le_rfl (Fin.cast F.dim_last.symm j)

/-- Total number of nonzero entries (`1`s) summed across all `d` factor matrices. -/
def nnz {m n d : Nat} (F : LayeredXORMatrixFactorization m n d) : Nat :=
  ∑ k : Fin d, ∑ r : Fin (F.dim k.succ), ∑ c : Fin (F.dim k.castSucc),
    if F.mat k r c = 1 then 1 else 0

/-- Exact matrix-factorization transpose `Gᵀ = G₁ᵀ · ··· · G_dᵀ` reversing layers and transposing
every factor matrix. -/
def transpose {m n d : Nat} (F : LayeredXORMatrixFactorization m n d) :
    LayeredXORMatrixFactorization n m d where
  dim k := F.dim (Fin.rev k)
  dim_zero := by
    have hrev0 : Fin.rev (0 : Fin (d + 1)) = Fin.last d := by ext; simp [Fin.rev]
    rw [hrev0]; exact F.dim_last
  dim_last := by
    have hrev : Fin.rev (Fin.last d) = (0 : Fin (d + 1)) := by ext; simp [Fin.rev]
    rw [hrev]; exact F.dim_zero
  mat k r c :=
    let k' : Fin d := Fin.rev k
    have h1 : F.dim (Fin.rev k.succ) = F.dim k'.castSucc := by
      congr 1; ext; simp [k', Fin.rev]
    have h2 : F.dim (Fin.rev k.castSucc) = F.dim k'.succ := by
      congr 1; ext; simp [k', Fin.rev]; omega
    F.mat k' (Fin.cast h2 c) (Fin.cast h1 r)

/-- Exact `nnz` preservation under `LayeredXORMatrixFactorization.transpose`. -/
theorem transpose_nnz {m n d : Nat} (F : LayeredXORMatrixFactorization m n d) :
    F.transpose.nnz = F.nnz := by
  unfold nnz transpose
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun k => ?_)
  dsimp only [Fin.revPerm_apply]
  have h1 : F.dim (Fin.rev k.succ) = F.dim (Fin.rev k).castSucc := by
    congr 1; ext; simp [Fin.rev]
  have h2 : F.dim (Fin.rev k.castSucc) = F.dim (Fin.rev k).succ := by
    congr 1; ext; simp [Fin.rev]; omega
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (finCongr h2) _ _ (fun c => ?_)
  refine Fintype.sum_equiv (finCongr h1) _ _ (fun r => ?_)
  rfl

/-- Exact adjointness identity `⟨F · x, y⟩ = ⟨x, Fᵀ · y⟩` over `𝔽₂`. -/
theorem transpose_dot_eq {m n d : Nat} (F : LayeredXORMatrixFactorization m n d)
    (x : Fin m → ZMod 2) (y : Fin n → ZMod 2) :
    (∑ j : Fin n, F.evalVec x j * y j) = ∑ i : Fin m, x i * F.transpose.evalVec y i := by
  -- Prove invariant `∑ u, F.evalAt x k hk u * F.transpose.evalAt y (d - k) _ (cast u)` is independent of `k`.
  have hinv : ∀ (s k : Nat) (hk : k ≤ d), d - k = s →
      (∑ u : Fin (F.dim ⟨k, Nat.lt_succ_of_le hk⟩),
        F.evalAt x k hk u * F.transpose.evalAt y (d - k) (Nat.sub_le d k)
          (Fin.cast (by dsimp only [transpose]; congr 1; ext; simp [Fin.rev]; omega) u)) =
      ∑ j : Fin n, F.evalVec x j * y j := by
    intro s
    induction s with
    | zero =>
        intro k hk hd_sub
        have hkd : k = d := by omega
        subst hkd
        refine (Fintype.sum_equiv (finCongr F.dim_last) _ _ (fun u => ?_))
        congr 1
        have h1 : ∀ (z : Nat) (hz : z ≤ k) (_hz0 : z = 0)
            (w : Fin (F.transpose.dim ⟨z, Nat.lt_succ_of_le hz⟩)),
            w.val = u.val → F.transpose.evalAt y z hz w = y (Fin.cast F.dim_last u) := by
          rintro _ hz rfl w hwu; dsimp only [evalAt]; congr 1; ext; exact hwu
        exact h1 (k - k) _ (Nat.sub_self k) _ rfl
    | succ s ih =>
        intro k hk hd_sub
        have hk1 : k + 1 ≤ d := by omega
        have hsub1 : d - (k + 1) = s := by omega
        have hstep := ih (k + 1) hk1 hsub1
        rw [← hstep]
        have hrew_eval : ∀ r : Fin (F.dim ⟨k + 1, Nat.lt_succ_of_le hk1⟩),
            F.evalAt x (k + 1) hk1 r =
            ∑ c : Fin (F.dim ⟨k, Nat.lt_succ_of_le hk⟩),
              F.mat ⟨k, hk1⟩ r c * F.evalAt x k hk c := fun r => rfl
        have hrev_k : F.dim ⟨k, Nat.lt_succ_of_le hk⟩ =
            F.transpose.dim ⟨d - k, Nat.lt_succ_of_le (Nat.sub_le d k)⟩ := by
          dsimp only [transpose]; congr 1; ext; simp [Fin.rev]; omega
        have hrev_k1 : F.dim ⟨k + 1, Nat.lt_succ_of_le hk1⟩ =
            F.transpose.dim ⟨d - (k + 1), Nat.lt_succ_of_le (Nat.sub_le d (k + 1))⟩ := by
          dsimp only [transpose]; congr 1; ext; simp [Fin.rev]; omega
        have hrev_s : F.transpose.dim ⟨s + 1, Nat.lt_succ_of_le (by omega)⟩ =
            F.dim ⟨k, Nat.lt_succ_of_le hk⟩ := by
          dsimp only [transpose]; congr 1; ext; simp [Fin.rev]; omega
        have hrev_s0 : F.transpose.dim ⟨s, Nat.lt_succ_of_le (by omega)⟩ =
            F.dim ⟨k + 1, Nat.lt_succ_of_le hk1⟩ := by
          dsimp only [transpose]; congr 1; ext; simp [Fin.rev]; omega
        -- Expand `evalAt` on `F.transpose` at `d - k = s + 1`, swap sums, and match `F.evalAt` at `k + 1`!
        have heval_tr_congr : ∀ (a b : Nat) (ha : a ≤ d) (hb : b ≤ d), a = b →
            ∀ (v : Fin (F.transpose.dim ⟨a, Nat.lt_succ_of_le ha⟩))
              (w : Fin (F.transpose.dim ⟨b, Nat.lt_succ_of_le hb⟩)),
            v.val = w.val → F.transpose.evalAt y a ha v = F.transpose.evalAt y b hb w := by
          rintro a _ ha hb rfl v w hvw
          rw [Fin.ext hvw]
        have htr_exp : ∀ u : Fin (F.dim ⟨k, Nat.lt_succ_of_le hk⟩),
            F.transpose.evalAt y (d - k) (Nat.sub_le d k) (Fin.cast hrev_k u) =
            ∑ r : Fin (F.dim ⟨k + 1, Nat.lt_succ_of_le hk1⟩),
              F.mat ⟨k, hk1⟩ r u *
                F.transpose.evalAt y (d - (k + 1)) (Nat.sub_le d (k + 1)) (Fin.cast hrev_k1 r) := by
          intro u
          have heq_t : F.transpose.evalAt y (d - k) (Nat.sub_le d k) (Fin.cast hrev_k u) =
              F.transpose.evalAt y (s + 1) (by omega) (Fin.cast hrev_s.symm u) :=
            heval_tr_congr (d - k) (s + 1) _ _ hd_sub _ _ rfl
          rw [heq_t]
          change ∑ w : Fin (F.transpose.dim ⟨s, Nat.lt_succ_of_le (by omega)⟩),
              F.transpose.mat ⟨s, by omega⟩ (Fin.cast hrev_s.symm u) w *
              F.transpose.evalAt y s (by omega) w = _
          refine Fintype.sum_equiv (finCongr hrev_s0) _ _ (fun w => ?_)
          have hrev_idx : Fin.rev (⟨s, by omega⟩ : Fin d) = ⟨k, hk1⟩ := by
            ext; simp [Fin.rev]; omega
          dsimp only [transpose, finCongr_apply]
          congr 1
          · generalize_proofs hp1 hp2 hp3 hp4
            have hmat_eq : ∀ (a b : Fin d) (hab : a = b)
                (r₁ : Fin (F.dim a.succ)) (c₁ : Fin (F.dim a.castSucc))
                (r₂ : Fin (F.dim b.succ)) (c₂ : Fin (F.dim b.castSucc)),
                r₁.val = r₂.val → c₁.val = c₂.val → F.mat a r₁ c₁ = F.mat b r₂ c₂ := by
              rintro a _ rfl r₁ c₁ r₂ c₂ hr hc
              rw [Fin.ext hr, Fin.ext hc]
            exact hmat_eq _ _ hrev_idx _ _ _ _ rfl rfl
          · exact heval_tr_congr s (d - (k + 1)) _ _ hsub1.symm _ _ rfl
        calc ∑ u : Fin (F.dim ⟨k, Nat.lt_succ_of_le hk⟩),
              F.evalAt x k hk u * F.transpose.evalAt y (d - k) (Nat.sub_le d k) (Fin.cast hrev_k u)
            = ∑ u : Fin (F.dim ⟨k, Nat.lt_succ_of_le hk⟩),
              ∑ r : Fin (F.dim ⟨k + 1, Nat.lt_succ_of_le hk1⟩),
                F.evalAt x k hk u * (F.mat ⟨k, hk1⟩ r u *
                  F.transpose.evalAt y (d - (k + 1)) (Nat.sub_le d (k + 1)) (Fin.cast hrev_k1 r)) := by
              apply Finset.sum_congr rfl; intro u _
              rw [htr_exp u, Finset.mul_sum]
          _ = ∑ r : Fin (F.dim ⟨k + 1, Nat.lt_succ_of_le hk1⟩),
              ∑ u : Fin (F.dim ⟨k, Nat.lt_succ_of_le hk⟩),
                (F.mat ⟨k, hk1⟩ r u * F.evalAt x k hk u) *
                  F.transpose.evalAt y (d - (k + 1)) (Nat.sub_le d (k + 1)) (Fin.cast hrev_k1 r) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro r _
              apply Finset.sum_congr rfl; intro u _; ring
          _ = ∑ r : Fin (F.dim ⟨k + 1, Nat.lt_succ_of_le hk1⟩),
              F.evalAt x (k + 1) hk1 r *
                F.transpose.evalAt y (d - (k + 1)) (Nat.sub_le d (k + 1)) (Fin.cast hrev_k1 r) := by
              apply Finset.sum_congr rfl; intro r _
              rw [← Finset.sum_mul, hrew_eval r]
  have h0 := hinv d 0 (Nat.zero_le d) (Nat.sub_zero d)
  rw [← h0]
  refine Fintype.sum_equiv (finCongr F.dim_zero) _ _ (fun u => ?_)
  dsimp only [evalAt, evalVec, finCongr_apply]
  rfl

end LayeredXORMatrixFactorization

/-- **Sparse Matrix Factorization of Depth-`d` `XORCircuit`s (`G = G_d · ··· · G_1`):**
Every depth-`d` `XORCircuit m n N` (`d ≥ 1`) induces a `LayeredXORMatrixFactorization m n d`
computing the identical `𝔽₂`-linear map `C.evalZ2`, with intermediate layer width `N` and total
nonzero entries `≤ C.wireCount + d * N` (every wire appears once at its destination vertex's layer,
plus diagonal pass-through `1`s for idle layers). -/
theorem xorCircuit_to_matrixFactorization {m n N d : Nat} (hd : 1 ≤ d)
    (C : XORCircuit m n N) (hdep : C.HasDepth d) :
    ∃ F : LayeredXORMatrixFactorization m n d,
      F.nnz ≤ C.wireCount + d * N ∧
      (∀ (x : Fin m → ZMod 2) (j : Fin n), F.evalVec x j = C.evalZ2 x j) := by
  classical
  rcases hdep with ⟨L, hstep, hle⟩
  -- Normalize layer assignment so inputs lie at layer `0` and outputs lie at layer `d`.
  let L' (v : Fin N) : Nat :=
    if ∃ i : Fin m, C.inputs i = v then 0
    else if ∃ j : Fin n, C.outputs j = v then d
    else L v
  have hstep' : ∀ u v : Fin N, C.edge u v = true → L' u < L' v := by
    intro u v he
    have hv_not_in : ¬ ∃ i : Fin m, C.inputs i = v := by
      rintro ⟨i, rfl⟩; rw [C.inputs_indeg_zero i u] at he; exact Bool.noConfusion he
    have hu_not_out : ¬ ∃ j : Fin n, C.outputs j = u := by
      rintro ⟨j, rfl⟩; rw [C.outputs_outdeg_zero j v] at he; exact Bool.noConfusion he
    have h1 := hstep u v he
    have h2 := hle u
    have h3 := hle v
    by_cases hv_out : ∃ j : Fin n, C.outputs j = v
    · by_cases hu_in : ∃ i : Fin m, C.inputs i = u
      · simp [L', hu_in, hv_not_in, hv_out]; omega
      · simp [L', hu_in, hu_not_out, hv_not_in, hv_out]
        have hlt_d : L u < d := lt_of_lt_of_le h1 h3
        exact hlt_d
    · by_cases hu_in : ∃ i : Fin m, C.inputs i = u
      · simp [L', hu_in, hv_not_in, hv_out]; omega
      · simp [L', hu_in, hu_not_out, hv_not_in, hv_out]; exact h1
  have hle' : ∀ v : Fin N, L' v ≤ d := by
    intro v; unfold L'; split_ifs
    · omega
    · exact le_rfl
    · exact hle v
  -- Layer widths: `dim 0 = m`, `dim k = N` (`0 < k < d`), `dim d = n`.
  let dimFn (k : Fin (d + 1)) : Nat :=
    if k.val = 0 then m else if k.val = d then n else N
  have hdim0 : dimFn 0 = m := by simp [dimFn]
  have hdimL : dimFn (Fin.last d) = n := by simp [dimFn, show d ≠ 0 by omega]
  have hdim_succ_last : ∀ k : Fin d, k.val + 1 = d → dimFn k.succ = n := fun k h => by
    simp only [dimFn, Fin.val_succ, h, show d ≠ 0 by omega, ↓reduceIte]
  have hdim_succ_mid : ∀ k : Fin d, k.val + 1 ≠ d → dimFn k.succ = N := fun k h => by
    simp only [dimFn, Fin.val_succ, Nat.succ_ne_zero, h, ↓reduceIte]
  have hdim_cast_zero : ∀ k : Fin d, k.val = 0 → dimFn k.castSucc = m := fun k h => by
    simp only [dimFn, Fin.val_castSucc, h, ↓reduceIte]
  have hdim_cast_mid : ∀ k : Fin d, k.val ≠ 0 → dimFn k.castSucc = N := fun k h => by
    simp only [dimFn, Fin.val_castSucc, h, ne_of_lt k.isLt, ↓reduceIte]
  -- Embed/project vertex `v : Fin N` at layer `k`: at `k = 0` only inputs exist, at `k = d` only outputs exist.
  let entryOf (k : Fin d) (r : Fin (dimFn k.succ)) (c : Fin (dimFn k.castSucc)) : ZMod 2 :=
    let vr : Fin N :=
      if h : k.val + 1 = d then C.outputs (Fin.cast (hdim_succ_last k h) r)
      else Fin.cast (hdim_succ_mid k h) r
    let vc : Fin N :=
      if h : k.val = 0 then C.inputs (Fin.cast (hdim_cast_zero k h) c)
      else Fin.cast (hdim_cast_mid k h) c
    if L' vr = k.val + 1 then boolToZ2 (C.edge vc vr)
    else if vc = vr then 1 else 0
  let F : LayeredXORMatrixFactorization m n d :=
    { dim := dimFn, dim_zero := hdim0, dim_last := hdimL, mat := entryOf }
  refine ⟨F, ?_, ?_⟩
  · -- `F.nnz ≤ C.wireCount + d * N`: each edge `(vc, vr)` contributes at most once at layer `L' vr - 1`,
    -- and each diagonal `vc = vr` contributes at most `N` per layer.
    unfold LayeredXORMatrixFactorization.nnz
    have hsplit : ∀ k : Fin d,
        (∑ r : Fin (F.dim k.succ), ∑ c : Fin (F.dim k.castSucc), if F.mat k r c = 1 then (1 : Nat) else 0) ≤
        (∑ r : Fin N, ∑ c : Fin N, if L' r = k.val + 1 ∧ C.edge c r = true then (1 : Nat) else 0) + N := by
      intro k
      let vrOf : Fin (dimFn k.succ) ↪ Fin N :=
        if h : k.val + 1 = d then
          (finCongr (hdim_succ_last k h)).toEmbedding.trans C.outputs
        else (finCongr (hdim_succ_mid k h)).toEmbedding
      let vcOf : Fin (dimFn k.castSucc) ↪ Fin N :=
        if h : k.val = 0 then
          (finCongr (hdim_cast_zero k h)).toEmbedding.trans C.inputs
        else (finCongr (hdim_cast_mid k h)).toEmbedding
      have hmat_le : ∀ r c, (if F.mat k r c = 1 then (1 : Nat) else 0) ≤
          (if L' (vrOf r) = k.val + 1 ∧ C.edge (vcOf c) (vrOf r) = true then (1 : Nat) else 0) +
          (if vcOf c = vrOf r then (1 : Nat) else 0) := by
        intro r c
        have hvr_eq : vrOf r = (if h : k.val + 1 = d then
            C.outputs (Fin.cast (hdim_succ_last k h) r)
            else Fin.cast (hdim_succ_mid k h) r) := by
          unfold vrOf; split_ifs <;> rfl
        have hvc_eq : vcOf c = (if h : k.val = 0 then
            C.inputs (Fin.cast (hdim_cast_zero k h) c)
            else Fin.cast (hdim_cast_mid k h) c) := by
          unfold vcOf; split_ifs <;> rfl
        change (if entryOf k r c = 1 then (1 : Nat) else 0) ≤ _
        unfold entryOf
        rw [← hvr_eq, ← hvc_eq]
        by_cases hL : L' (vrOf r) = k.val + 1
        · simp only [hL, ↓reduceIte, true_and]
          cases C.edge (vcOf c) (vrOf r) <;> simp [boolToZ2]
        · simp only [hL, ↓reduceIte, false_and]
          by_cases hEq : vcOf c = vrOf r <;> simp [hEq]
      calc ∑ r : Fin (F.dim k.succ), ∑ c : Fin (F.dim k.castSucc),
              (if F.mat k r c = 1 then (1 : Nat) else 0)
          ≤ ∑ r : Fin (dimFn k.succ), ∑ c : Fin (dimFn k.castSucc),
              ((if L' (vrOf r) = k.val + 1 ∧ C.edge (vcOf c) (vrOf r) = true then (1 : Nat) else 0) +
               (if vcOf c = vrOf r then (1 : Nat) else 0)) :=
            Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun c _ => hmat_le r c))
        _ = (∑ r : Fin (dimFn k.succ), ∑ c : Fin (dimFn k.castSucc),
              if L' (vrOf r) = k.val + 1 ∧ C.edge (vcOf c) (vrOf r) = true then (1 : Nat) else 0) +
            (∑ r : Fin (dimFn k.succ), ∑ c : Fin (dimFn k.castSucc),
              if vcOf c = vrOf r then (1 : Nat) else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ (∑ r : Fin N, ∑ c : Fin N,
              if L' r = k.val + 1 ∧ C.edge c r = true then (1 : Nat) else 0) + N := by
            apply Nat.add_le_add
            · rw [← Finset.sum_image (f := fun r => ∑ c : Fin (dimFn k.castSucc),
                  if L' r = k.val + 1 ∧ C.edge (vcOf c) r = true then (1 : Nat) else 0)
                  (fun a _ b _ h => vrOf.injective h)]
              refine (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans ?_
              apply Finset.sum_le_sum; intro r _
              rw [← Finset.sum_image (f := fun c =>
                  if L' r = k.val + 1 ∧ C.edge c r = true then (1 : Nat) else 0)
                  (fun a _ b _ h => vcOf.injective h)]
              exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
            · rw [← Finset.sum_image (f := fun r => ∑ c : Fin (dimFn k.castSucc),
                  if vcOf c = r then (1 : Nat) else 0) (fun a _ b _ h => vrOf.injective h)]
              refine (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans ?_
              calc ∑ r : Fin N, ∑ c : Fin (dimFn k.castSucc), (if vcOf c = r then (1 : Nat) else 0)
                  ≤ ∑ _r : Fin N, 1 := by
                    apply Finset.sum_le_sum; intro r _
                    rw [← Finset.card_filter]
                    exact Finset.card_le_one.mpr (fun c₁ hc₁ c₂ hc₂ =>
                      vcOf.injective ((Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm))
                _ = N := by simp [Finset.sum_const]
    calc ∑ k : Fin d, ∑ r : Fin (F.dim k.succ), ∑ c : Fin (F.dim k.castSucc),
            (if F.mat k r c = 1 then (1 : Nat) else 0)
        ≤ ∑ k : Fin d, ((∑ r : Fin N, ∑ c : Fin N,
            if L' r = k.val + 1 ∧ C.edge c r = true then (1 : Nat) else 0) + N) :=
          Finset.sum_le_sum (fun k _ => hsplit k)
      _ = (∑ r : Fin N, ∑ c : Fin N, ∑ k : Fin d,
            if L' r = k.val + 1 ∧ C.edge c r = true then (1 : Nat) else 0) + d * N := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.sum_comm]
      _ ≤ C.wireCount + d * N := by
          apply Nat.add_le_add_right
          unfold XORCircuit.wireCount ArbitraryGateCircuit.wireCount ArbitraryGateCircuit.toDiGraph
            DiGraph.edgeCount XORCircuit.toArbitraryGateCircuit
          rw [Finset.card_filter, Fintype.sum_prod_type]
          conv_rhs => rw [Finset.sum_comm]
          apply Finset.sum_le_sum; intro r _
          apply Finset.sum_le_sum; intro c _
          by_cases hcr : C.edge c r = true
          · simp only [hcr, and_true, ↓reduceIte]
            rw [← Finset.card_filter]
            exact Finset.card_le_one.mpr (fun k₁ hk₁ k₂ hk₂ => by
              have h1 := (Finset.mem_filter.mp hk₁).2
              have h2 := (Finset.mem_filter.mp hk₂).2
              exact Fin.ext (by omega))
          · simp [hcr]
  · -- Semantic correctness: at every layer `k ≤ d`, for every vertex `v` with `L' v ≤ k`,
    -- `F.evalAt x k hk` equals `C.evalValZ2 (fun i => x i) v`!
    intro x
    have hF_zero : ∀ (k : Nat) (hk : k < d + 1), k = 0 → F.dim ⟨k, hk⟩ = m := by
      intro k hk h0; subst h0; rfl
    have hF_last : ∀ (k : Nat) (hk : k < d + 1), k = d → F.dim ⟨k, hk⟩ = n := by
      intro k hk hkd; subst hkd; exact hdimL
    have hF_mid : ∀ (k : Nat) (hk : k < d + 1), k ≠ 0 → k ≠ d → F.dim ⟨k, hk⟩ = N := by
      intro k hk h0 hkd; simp only [F, dimFn, h0, hkd, ↓reduceIte]
    have hlayer : ∀ (k : Nat) (hk : k ≤ d) (r : Fin (F.dim ⟨k, Nat.lt_succ_of_le hk⟩)),
        let vr : Fin N :=
          if h0 : k = 0 then C.inputs (Fin.cast (hF_zero k _ h0) r)
          else if hd_eq : k = d then C.outputs (Fin.cast (hF_last k _ hd_eq) r)
          else Fin.cast (hF_mid k _ h0 hd_eq) r
        L' vr ≤ k → F.evalAt x k hk r = C.evalValZ2 x vr := by
      intro k
      induction k with
      | zero =>
          intro hk r vr _
          have hvr : vr = C.inputs (Fin.cast hdim0 r) := rfl
          rw [hvr, C.evalValZ2_input]; rfl
      | succ k ih =>
          intro hk r vr hL_le
          have hvr_eq : vr = (if h : k + 1 = d then
              C.outputs (Fin.cast (hdim_succ_last ⟨k, hk⟩ h) r)
              else Fin.cast (hdim_succ_mid ⟨k, hk⟩ h) r) := by
            simp only [vr, Nat.succ_ne_zero, ↓reduceDIte]
          change ∑ c : Fin (F.dim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
              entryOf ⟨k, hk⟩ r c * F.evalAt x k (Nat.le_of_succ_le hk) c = C.evalValZ2 x vr
          by_cases hL_eq : L' vr = k + 1
          · have hnot_in : ∀ i : Fin m, C.inputs i ≠ vr := by
              intro i hi; rw [← hi] at hL_eq
              have h0 : L' (C.inputs i) = 0 := by simp [L']
              omega
            rw [C.evalValZ2_nonInput x hnot_in]
            by_cases hk0 : k = 0
            · subst hk0
              have hsupp : ∑ u : Fin N, (if C.edge u vr = true then C.evalValZ2 x u else 0) =
                  ∑ u ∈ Finset.univ.image C.inputs, if C.edge u vr = true then C.evalValZ2 x u else 0 := by
                symm; apply Finset.sum_subset (Finset.subset_univ _)
                intro u _ hnot
                by_cases he : C.edge u vr = true
                · have hLu : L' u = 0 := by have := hstep' u vr he; omega
                  have hno : ¬ ∃ i : Fin m, C.inputs i = u := fun ⟨i, hi⟩ =>
                    hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
                  have hnu : ¬ ∃ j : Fin n, C.outputs j = u := by
                    rintro ⟨j, rfl⟩; rw [C.outputs_outdeg_zero j vr] at he; exact Bool.noConfusion he
                  have hL_eq_u : L' u = L u := by simp [L', hno, hnu]
                  have hno_pred : ∀ w : Fin N, C.edge w u = false := by
                    intro w; by_contra hw
                    have hw' : C.edge w u = true := Bool.eq_true_of_not_eq_false hw
                    have := hstep w u hw'; omega
                  have hzero : C.evalValZ2 x u = 0 := by
                    rw [C.evalValZ2_nonInput x (fun i hi => hno ⟨i, hi⟩)]
                    exact Finset.sum_eq_zero (fun w _ => by simp [hno_pred w])
                  simp [he, hzero]
                · simp [he]
              rw [hsupp, Finset.sum_image (fun a _ b _ h => C.inputs.injective h)]
              refine Fintype.sum_equiv (finCongr hdim0) _ _ (fun c => ?_)
              dsimp only [entryOf, finCongr_apply]
              rw [← hvr_eq]
              simp only [hL_eq, ↓reduceIte, ↓reduceDIte]
              have hc_val : F.evalAt x 0 (Nat.le_of_succ_le hk) c = x (Fin.cast hdim0 c) := rfl
              rw [hc_val, C.evalValZ2_input]
              cases C.edge (C.inputs (Fin.cast hdim0 c)) vr <;> simp [boolToZ2]
            · have hdim_k : F.dim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ = N :=
                hF_mid k _ hk0 (by omega)
              refine Fintype.sum_equiv (finCongr hdim_k) _ _ (fun c => ?_)
              dsimp only [entryOf]
              rw [finCongr_apply, ← hvr_eq]
              simp only [hL_eq, hk0, ↓reduceIte, ↓reduceDIte]
              by_cases he : C.edge (Fin.cast hdim_k c) vr = true
              · simp only [he, ↓reduceIte, boolToZ2, one_mul]
                have hLc : L' (Fin.cast hdim_k c) ≤ k := by have := hstep' _ _ he; omega
                have hrec := ih (Nat.le_of_succ_le hk) c (by
                  simp only [hk0, show k ≠ d by omega, ↓reduceDIte]; exact hLc)
                simpa [hk0, show k ≠ d by omega] using hrec
              · have hce : C.edge (Fin.cast hdim_k c) vr = false :=
                  Bool.eq_false_iff.mpr he
                simp only [hce, Bool.false_eq_true, ↓reduceIte, boolToZ2, zero_mul]
          · have hL_lek : L' vr ≤ k := by omega
            by_cases hk0 : k = 0
            · subst hk0
              by_cases hin : ∃ i : Fin m, C.inputs i = vr
              · rcases hin with ⟨i, hi⟩
                let c₀ : Fin (F.dim ⟨0, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) :=
                  Fin.cast (hF_zero 0 _ rfl).symm i
                have h1 : (∑ c : Fin (F.dim ⟨0, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
                    entryOf ⟨0, hk⟩ r c * F.evalAt x 0 (Nat.le_of_succ_le hk) c) =
                    ∑ c : Fin (F.dim ⟨0, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
                      if c = c₀ then x i else 0 := by
                  apply Finset.sum_congr rfl; intro c _
                  dsimp only [entryOf]
                  rw [← hvr_eq]
                  simp only [hL_eq, ↓reduceIte, ↓reduceDIte]
                  by_cases hc : c = c₀
                  · subst hc
                    have hci : C.inputs (Fin.cast (hdim_cast_zero ⟨0, hk⟩ rfl) c₀) = vr := hi
                    simp only [hci, eq_self, ↓reduceIte, one_mul]
                    rfl
                  · have hne : C.inputs (Fin.cast (hdim_cast_zero ⟨0, hk⟩ rfl) c) ≠ vr := by
                      intro hEq; rw [← hi] at hEq
                      have hinj := C.inputs.injective hEq
                      exact hc (Fin.ext (congrArg Fin.val hinj))
                    simp only [hc, hne, ↓reduceIte, zero_mul]
                rw [h1, Finset.sum_ite_eq' Finset.univ c₀]
                simp only [Finset.mem_univ, ↓reduceIte, ← hi, C.evalValZ2_input]
              · have hno_pred : ∀ w : Fin N, C.edge w vr = false := by
                  intro w; by_contra hw
                  have hw' : C.edge w vr = true := Bool.eq_true_of_not_eq_false hw
                  have := hstep' w vr hw'; omega
                have hzero : C.evalValZ2 x vr = 0 := by
                  rw [C.evalValZ2_nonInput x (fun i hi => hin ⟨i, hi⟩)]
                  exact Finset.sum_eq_zero (fun w _ => by simp [hno_pred w])
                rw [hzero]
                apply Finset.sum_eq_zero; intro c _
                dsimp only [entryOf]; rw [← hvr_eq]
                have hne : C.inputs (Fin.cast (hdim_cast_zero ⟨0, hk⟩ rfl) c) ≠ vr :=
                  fun h => hin ⟨_, h⟩
                simp only [hL_eq, hne, ↓reduceIte, ↓reduceDIte, zero_mul]
            · have hdim_k : F.dim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ = N :=
                hF_mid k _ hk0 (by omega)
              let c₀ : Fin (F.dim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) := Fin.cast hdim_k.symm vr
              have h1 : (∑ c : Fin (F.dim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
                  entryOf ⟨k, hk⟩ r c * F.evalAt x k (Nat.le_of_succ_le hk) c) =
                  ∑ c : Fin (F.dim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
                    if c = c₀ then F.evalAt x k (Nat.le_of_succ_le hk) c else 0 := by
                apply Finset.sum_congr rfl; intro c _
                dsimp only [entryOf]; rw [← hvr_eq]
                simp only [hL_eq, hk0, ↓reduceIte, ↓reduceDIte]
                by_cases hc : c = c₀
                · subst hc; simp [c₀]
                · have hne : Fin.cast hdim_k c ≠ vr := fun h =>
                    hc (by ext; simpa [c₀] using congrArg Fin.val h)
                  simp [hc, hne]
              rw [h1, Finset.sum_ite_eq' Finset.univ c₀]
              simp only [Finset.mem_univ, ↓reduceIte]
              have hrec := ih (Nat.le_of_succ_le hk) c₀ (by
                simp only [hk0, show k ≠ d by omega, ↓reduceDIte, c₀, Fin.cast_cast, Fin.cast_eq_self]
                exact hL_lek)
              simpa [hk0, show k ≠ d by omega, c₀] using hrec
    intro j
    unfold LayeredXORMatrixFactorization.evalVec
    have hL_out : L' (C.outputs j) ≤ d := hle' (C.outputs j)
    have hfin := hlayer d le_rfl (Fin.cast F.dim_last.symm j) (by
      simp only [show d ≠ 0 by omega, ↓reduceDIte, Fin.cast_cast, Fin.cast_eq_self]; exact hL_out)
    simpa [show d ≠ 0 by omega, XORCircuit.evalZ2] using hfin

/-! ## Section 4: Pairwise-Independent Hashing Implies Good Codes (`Fact 4`) & LB Transfer -/

/-- A pairwise-independent hash function `h : {0,1}^m × {0,1}^r → {0,1}^n`: for every pair of
distinct messages `x ≠ y` and every pair of output strings `(a, b)`, the fraction of seeds
`R ∈ {0,1}^r` satisfying `h x R = a ∧ h y R = b` equals `1 / 2 ^ (2 * n)`. -/
def IsPairwiseIndepHash {m r n : Nat}
    (h : (Fin m → Bool) → (Fin r → Bool) → (Fin n → Bool)) : Prop :=
  ∀ x y : Fin m → Bool, x ≠ y → ∀ a b : Fin n → Bool,
    ((Finset.univ.filter (fun R : Fin r → Bool => h x R = a ∧ h y R = b)).card : ℝ) /
      ((2 : ℝ) ^ r) = 1 / ((2 : ℝ) ^ (2 * n))

/-- Exact Hamming-ball volume identity:
`|{z : Fin n → Bool | hammingWeight z < D}| = ∑ k ∈ Finset.range D, Nat.choose n k`. -/
theorem card_hammingWeight_lt_eq_sum_choose (n D : Nat) :
    (Finset.univ.filter (fun z : Fin n → Bool => hammingWeight z < D)).card =
      ∑ k ∈ Finset.range D, Nat.choose n k := by
  have hdisj : Finset.univ.filter (fun z : Fin n → Bool => hammingWeight z < D) =
      (Finset.range D).biUnion (fun k => Finset.univ.filter (fun z : Fin n → Bool => hammingWeight z = k)) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun h => ⟨hammingWeight z, h, rfl⟩, fun ⟨_, hk, heq⟩ => heq ▸ hk⟩
  rw [hdisj, Finset.card_biUnion]
  · apply Finset.sum_congr rfl; intro k _
    -- Bijection between `{z : Fin n → Bool | hammingWeight z = k}` and `powersetCard k univ`.
    have hbij : (Finset.univ.filter (fun z : Fin n → Bool => hammingWeight z = k)).card =
        ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
      refine Finset.card_bij (fun z _ => Finset.univ.filter (fun i : Fin n => z i = true)) ?_ ?_ ?_
      · intro z hz
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hz).2⟩
      · intro z₁ _ z₂ _ heq
        funext i
        have hiff : z₁ i = true ↔ z₂ i = true := by
          have := Finset.ext_iff.mp heq i; simpa using this
        cases hz1 : z₁ i <;> cases hz2 : z₂ i <;> simp_all
      · intro S hS
        refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · unfold hammingWeight
          have heq : Finset.univ.filter (fun i : Fin n => decide (i ∈ S) = true) = S := by
            ext i; simp
          rw [heq]; exact (Finset.mem_powersetCard.mp hS).2
        · ext i; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro z hz₁ hz₂
    exact hne ((Finset.mem_filter.mp hz₁).2.symm.trans (Finset.mem_filter.mp hz₂).2)

/-- **Fact 4 (Miltersen 1998, Proposition 7 / GKPV 2012/2013):**
Let `h : {0,1}^m × {0,1}^r → {0,1}^n` be a pairwise-independent hash function with `ρ * n ≤ m`.
For any `0 < δ` such that the Hamming ball of radius `D = ⌈δ * n⌉` satisfies the volume condition
`(2 : ℝ) ^ (2 * m) * (∑ k ∈ Finset.range D, (Nat.choose n k : ℝ)) < 2 * (2 : ℝ) ^ n`, there exists
a fixed seed `R₀ : Fin r → Bool` such that `fun x => h x R₀` is a `(ρ, δ)`-good error-correcting
code. -/
theorem fact4_hash_implies_good_code {m r n : Nat} {ρ δ : ℝ}
    {h : (Fin m → Bool) → (Fin r → Bool) → (Fin n → Bool)}
    (hpi : IsPairwiseIndepHash h) (hρ : ρ * (n : ℝ) ≤ (m : ℝ))
    (hvol : (2 : ℝ) ^ (2 * m) *
      (∑ k ∈ Finset.range (Nat.ceil (δ * (n : ℝ))), (Nat.choose n k : ℝ)) < 2 * (2 : ℝ) ^ n) :
    ∃ R₀ : Fin r → Bool, IsGoodCode (fun x => h x R₀) ρ δ := by
  classical
  let D : Nat := Nat.ceil (δ * (n : ℝ))
  let BadPairs : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
    Finset.univ.filter (fun ab => hammingDist ab.1 ab.2 < D)
  -- `BadPairs.card = 2^n * ∑_{k < D} C(n, k)`.
  have hBP_card : BadPairs.card = 2 ^ n * ∑ k ∈ Finset.range D, Nat.choose n k := by
    rw [← card_hammingWeight_lt_eq_sum_choose n D]
    have hbij : BadPairs.card =
        ((Finset.univ : Finset (Fin n → Bool)) ×ˢ
          (Finset.univ.filter (fun z : Fin n → Bool => hammingWeight z < D))).card := by
      refine Finset.card_bij (fun ab _ => (ab.1, fun j => xor (ab.1 j) (ab.2 j))) ?_ ?_ ?_
      · intro ab hab
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hwt : hammingWeight (fun j => xor (ab.1 j) (ab.2 j)) = hammingDist ab.1 ab.2 := by
          unfold hammingWeight hammingDist; congr 1; ext j
          rcases Bool.dichotomy (ab.1 j) with h1 | h1 <;>
            rcases Bool.dichotomy (ab.2 j) with h2 | h2 <;> simp [h1, h2]
        rw [hwt]; exact (Finset.mem_filter.mp hab).2
      · intro ab₁ _ ab₂ _ heq
        have h1 : ab₁.1 = ab₂.1 := (Prod.mk.inj heq).1
        have h2 : ab₁.2 = ab₂.2 := by
          funext j
          have hj : xor (ab₁.1 j) (ab₁.2 j) = xor (ab₂.1 j) (ab₂.2 j) :=
            congrFun (Prod.mk.inj heq).2 j
          have h1j : ab₁.1 j = ab₂.1 j := congrFun h1 j
          rw [h1j] at hj
          rcases Bool.dichotomy (ab₂.1 j) with hb0 | hb0 <;>
            rcases Bool.dichotomy (ab₁.2 j) with hb1 | hb1 <;>
            rcases Bool.dichotomy (ab₂.2 j) with hb2 | hb2 <;> simp [hb0, hb1, hb2] at hj ⊢
        exact Prod.ext h1 h2
      · intro az haz
        refine ⟨(az.1, fun j => xor (az.1 j) (az.2 j)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hdist : hammingDist az.1 (fun j => xor (az.1 j) (az.2 j)) = hammingWeight az.2 := by
            unfold hammingDist hammingWeight; congr 1; ext j
            rcases Bool.dichotomy (az.1 j) with h1 | h1 <;>
              rcases Bool.dichotomy (az.2 j) with h2 | h2 <;> simp [h1, h2]
          rw [hdist]; exact (Finset.mem_filter.mp (Finset.mem_product.mp haz).2).2
        · refine Prod.ext rfl (funext (fun j => ?_))
          dsimp only
          rcases Bool.dichotomy (az.1 j) with h1 | h1 <;>
            rcases Bool.dichotomy (az.2 j) with h2 | h2 <;> simp [h1, h2]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  -- For any `x ≠ y`, count of seeds `R` with `hammingDist (h x R) (h y R) < D` equals `2^r * (ball / 2^n)`.
  have hpair_prob : ∀ x y : Fin m → Bool, x ≠ y →
      ((Finset.univ.filter (fun R : Fin r → Bool => hammingDist (h x R) (h y R) < D)).card : ℝ) /
        ((2 : ℝ) ^ r) =
      (∑ k ∈ Finset.range D, (Nat.choose n k : ℝ)) / ((2 : ℝ) ^ n) := by
    intro x y hxy
    have hfib : ((Finset.univ.filter (fun R : Fin r → Bool => hammingDist (h x R) (h y R) < D)).card : ℝ) =
        ∑ ab ∈ BadPairs, ((Finset.univ.filter (fun R : Fin r → Bool => h x R = ab.1 ∧ h y R = ab.2)).card : ℝ) := by
      have hnat : (Finset.univ.filter (fun R : Fin r → Bool => hammingDist (h x R) (h y R) < D)).card =
          ∑ ab ∈ BadPairs, (Finset.univ.filter (fun R : Fin r → Bool => h x R = ab.1 ∧ h y R = ab.2)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext R
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, BadPairs]
          exact ⟨fun hlt => ⟨(h x R, h y R), hlt, rfl, rfl⟩, fun ⟨ab, hlt, h1, h2⟩ => h1 ▸ h2 ▸ hlt⟩
        · intro ab₁ _ ab₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro R h1 h2
          exact hne (Prod.ext ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
            ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))
      exact_mod_cast hnat
    rw [hfib, Finset.sum_div]
    calc ∑ ab ∈ BadPairs,
            ((Finset.univ.filter (fun R : Fin r → Bool => h x R = ab.1 ∧ h y R = ab.2)).card : ℝ) /
              ((2 : ℝ) ^ r)
        = ∑ _ab ∈ BadPairs, (1 / ((2 : ℝ) ^ (2 * n))) :=
          Finset.sum_congr rfl (fun ab _ => hpi x y hxy ab.1 ab.2)
      _ = (BadPairs.card : ℝ) / ((2 : ℝ) ^ (2 * n)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ = (∑ k ∈ Finset.range D, (Nat.choose n k : ℝ)) / ((2 : ℝ) ^ n) := by
          rw [hBP_card]; push_cast; rw [two_mul, pow_add]; field_simp
  -- Union bound over distinct ordered pairs `(x, y)` (each bad seed `R` has `≥ 2` bad ordered pairs!).
  let BadSeeds : Finset (Fin r → Bool) :=
    Finset.univ.filter (fun R => ∃ x y : Fin m → Bool, x ≠ y ∧ hammingDist (h x R) (h y R) < D)
  let DistPairs : Finset ((Fin m → Bool) × (Fin m → Bool)) :=
    Finset.univ.filter (fun xy => xy.1 ≠ xy.2)
  have h2Bad : 2 * BadSeeds.card ≤
      ∑ xy ∈ DistPairs, (Finset.univ.filter (fun R : Fin r → Bool => hammingDist (h xy.1 R) (h xy.2 R) < D)).card := by
    have hswap : (∑ xy ∈ DistPairs,
        (Finset.univ.filter (fun R : Fin r → Bool => hammingDist (h xy.1 R) (h xy.2 R) < D)).card) =
        ∑ R : Fin r → Bool, (DistPairs.filter (fun xy => hammingDist (h xy.1 R) (h xy.2 R) < D)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    calc 2 * BadSeeds.card = ∑ _R ∈ BadSeeds, 2 := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ R ∈ BadSeeds, (DistPairs.filter (fun xy => hammingDist (h xy.1 R) (h xy.2 R) < D)).card := by
          apply Finset.sum_le_sum; intro R hR
          rcases (Finset.mem_filter.mp hR).2 with ⟨x, y, hxy, hlt⟩
          have hsymm : hammingDist (h y R) (h x R) = hammingDist (h x R) (h y R) := by
            unfold hammingDist; congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ne_comm
          have hsub : ({(x, y), (y, x)} : Finset _) ⊆
              DistPairs.filter (fun xy => hammingDist (h xy.1 R) (h xy.2 R) < D) := by
            intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp2
            · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, hlt⟩
            · rcases Finset.mem_singleton.mp hp2 with rfl
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩, hsymm ▸ hlt⟩
          have hne_pair : (x, y) ≠ (y, x) := fun heq => hxy (congrArg Prod.fst heq)
          calc 2 = ({(x, y), (y, x)} : Finset _).card := (Finset.card_pair hne_pair).symm
            _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ R : Fin r → Bool, (DistPairs.filter (fun xy => hammingDist (h xy.1 R) (h xy.2 R) < D)).card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hBad_lt : (BadSeeds.card : ℝ) < (2 : ℝ) ^ r := by
    have hDist_le : (DistPairs.card : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      have hnat : DistPairs.card ≤ (Finset.univ : Finset ((Fin m → Bool) × (Fin m → Bool))).card :=
        Finset.card_le_card (Finset.subset_univ _)
      have hcard : (Finset.univ : Finset ((Fin m → Bool) × (Fin m → Bool))).card = 2 ^ (2 * m) := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          ← pow_add, two_mul]
      rw [hcard] at hnat; exact_mod_cast hnat
    have hdiv : 2 * ((BadSeeds.card : ℝ) / (2 : ℝ) ^ r) ≤
        (DistPairs.card : ℝ) * ((∑ k ∈ Finset.range D, (Nat.choose n k : ℝ)) / (2 : ℝ) ^ n) := by
      have h2r : 2 * (BadSeeds.card : ℝ) ≤
          ∑ xy ∈ DistPairs, ((Finset.univ.filter (fun R : Fin r → Bool =>
            hammingDist (h xy.1 R) (h xy.2 R) < D)).card : ℝ) := by exact_mod_cast h2Bad
      have hdiv1 := div_le_div_of_nonneg_right h2r (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)
      rw [mul_div_assoc, Finset.sum_div] at hdiv1
      have hsum_eq : (∑ xy ∈ DistPairs,
          ((Finset.univ.filter (fun R : Fin r → Bool =>
            hammingDist (h xy.1 R) (h xy.2 R) < D)).card : ℝ) / (2 : ℝ) ^ r) =
          (DistPairs.card : ℝ) * ((∑ k ∈ Finset.range D, (Nat.choose n k : ℝ)) / (2 : ℝ) ^ n) := by
        calc _ = ∑ _xy ∈ DistPairs, ((∑ k ∈ Finset.range D, (Nat.choose n k : ℝ)) / (2 : ℝ) ^ n) :=
              Finset.sum_congr rfl (fun xy hxy => hpair_prob xy.1 xy.2 (Finset.mem_filter.mp hxy).2)
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
      linarith
    have hlt2 : 2 * ((BadSeeds.card : ℝ) / (2 : ℝ) ^ r) < 2 := by
      have hsum_nn : 0 ≤ (∑ k ∈ Finset.range D, (Nat.choose n k : ℝ)) / (2 : ℝ) ^ n := by positivity
      calc 2 * ((BadSeeds.card : ℝ) / (2 : ℝ) ^ r)
          ≤ (DistPairs.card : ℝ) * ((∑ k ∈ Finset.range D, (Nat.choose n k : ℝ)) / (2 : ℝ) ^ n) := hdiv
        _ ≤ (2 : ℝ) ^ (2 * m) * ((∑ k ∈ Finset.range D, (Nat.choose n k : ℝ)) / (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right hDist_le hsum_nn
        _ = ((2 : ℝ) ^ (2 * m) * ∑ k ∈ Finset.range D, (Nat.choose n k : ℝ)) / (2 : ℝ) ^ n := by ring
        _ < (2 * (2 : ℝ) ^ n) / (2 : ℝ) ^ n := div_lt_div_of_pos_right hvol (by positivity)
        _ = 2 := by field_simp
    have hlt1 : (BadSeeds.card : ℝ) / (2 : ℝ) ^ r < 1 := by linarith
    exact (div_lt_one (by positivity)).mp hlt1
  have hcard_lt : BadSeeds.card < (Finset.univ : Finset (Fin r → Bool)).card := by
    have : (Finset.univ : Finset (Fin r → Bool)).card = 2 ^ r := by simp
    rw [this]; exact_mod_cast hBad_lt
  obtain ⟨R₀, _, hR₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨R₀, hρ, ?_⟩
  intro x y hxy
  have hge_D : D ≤ hammingDist (h x R₀) (h y R₀) := by
    by_contra hlt; push Not at hlt
    exact hR₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, hxy, hlt⟩)
  exact (Nat.le_ceil _).trans (by exact_mod_cast hge_D)

/-- **Fact 4 (Analytic Entropy-Volume Corollary):**
When `0 < δ`, `1 ≤ n`, `⌈δ * n⌉ ≤ n`, and
`(2 : ℝ) ^ (2 * m) * (1 + (Real.exp 1 * n / ⌈δ * n⌉) ^ ⌈δ * n⌉) < 2 * 2 ^ n`, any
pairwise-independent hash function `h : {0,1}^m × {0,1}^r → {0,1}^n` (`ρ * n ≤ m`) admits a fixed
seed `R₀` computing a `(ρ, δ)`-good code. -/
theorem fact4_hash_implies_good_code_analytic {m r n : Nat} {ρ δ : ℝ}
    {h : (Fin m → Bool) → (Fin r → Bool) → (Fin n → Bool)}
    (hpi : IsPairwiseIndepHash h) (hρ : ρ * (n : ℝ) ≤ (m : ℝ))
    (hδ0 : 0 < δ) (hn1 : 1 ≤ n) (hD_le : Nat.ceil (δ * (n : ℝ)) ≤ n)
    (hvol : (2 : ℝ) ^ (2 * m) *
      (1 + (Real.exp 1 * (n : ℝ) / (Nat.ceil (δ * (n : ℝ)) : ℝ)) ^ Nat.ceil (δ * (n : ℝ))) <
      2 * (2 : ℝ) ^ n) :
    ∃ R₀ : Fin r → Bool, IsGoodCode (fun x => h x R₀) ρ δ := by
  let D := Nat.ceil (δ * (n : ℝ))
  have hD1 : 1 ≤ D := Nat.ceil_pos.mpr (by positivity)
  have hsum_le : (∑ k ∈ Finset.range D, (Nat.choose n k : ℝ)) ≤
      1 + (Real.exp 1 * (n : ℝ) / (D : ℝ)) ^ D := by
    have hsplit : Finset.range D ⊆ insert 0 (Finset.Icc 1 D) := by
      intro k hk; rw [Finset.mem_range] at hk
      by_cases hk0 : k = 0
      · subst hk0; exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    calc ∑ k ∈ Finset.range D, (Nat.choose n k : ℝ)
        ≤ ∑ k ∈ insert 0 (Finset.Icc 1 D), (Nat.choose n k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => Nat.cast_nonneg _)
      _ = 1 + ∑ k ∈ Finset.Icc 1 D, (Nat.choose n k : ℝ) := by
          rw [Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.cast_one]
      _ ≤ 1 + (Real.exp 1 * (n : ℝ) / (D : ℝ)) ^ D := by
          have := sum_choose_ball_le hD1 hD_le; linarith
  exact fact4_hash_implies_good_code hpi hρ
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hvol)

/-- **Seed Specialization for Arbitrary-Gate Circuits (`fixRightInputs`):**
Hard-wiring the `r` right-hand seed inputs of an arbitrary-gate circuit
`G : ArbitraryGateCircuit (m + r) n N` to a fixed seed `R₀ : Fin r → Bool` preserves the exact
underlying DAG, wire count, and depth `d` while computing `fun x => G.eval (Fin.append x R₀)`. -/
noncomputable def fixRightInputs {m r n N : Nat}
    (G : ArbitraryGateCircuit (m + r) n N) (R₀ : Fin r → Bool) : ArbitraryGateCircuit m n N := by
  classical
  exact
  { edge := G.edge
    dag := G.dag
    inputs := (Fin.castAddEmb r).trans G.inputs
    outputs := G.outputs
    inputs_indeg_zero := fun i u => G.inputs_indeg_zero (Fin.castAdd r i) u
    gate := fun v vals =>
      if h : ∃ s : Fin r, G.inputs (Fin.natAdd m s) = v then R₀ h.choose
      else G.gate v vals }

/-- `fixRightInputs` preserves wire count exactly. -/
theorem fixRightInputs_wireCount {m r n N : Nat}
    (G : ArbitraryGateCircuit (m + r) n N) (R₀ : Fin r → Bool) :
    (fixRightInputs G R₀).wireCount = G.wireCount := rfl

/-- `fixRightInputs` preserves circuit depth `d` exactly. -/
theorem fixRightInputs_hasDepth {m r n N d : Nat}
    (G : ArbitraryGateCircuit (m + r) n N) (R₀ : Fin r → Bool) (hdep : G.HasDepth d) :
    (fixRightInputs G R₀).HasDepth d := hdep

/-- Semantic correctness of `fixRightInputs`:
`(fixRightInputs G R₀).eval x = G.eval (Fin.append x R₀)`. -/
theorem fixRightInputs_eval {m r n N : Nat}
    (G : ArbitraryGateCircuit (m + r) n N) (R₀ : Fin r → Bool)
    (x : Fin m → Bool) :
    (fixRightInputs G R₀).eval x = G.eval (Fin.append x R₀) := by
  classical
  have hval : ∀ v : Fin N, (fixRightInputs G R₀).evalVal x v = G.evalVal (Fin.append x R₀) v := by
    intro v
    induction hv : v.val using Nat.strong_induction_on generalizing v with
    | h idx ih =>
        by_cases hL : ∃ i : Fin m, G.inputs (Fin.castAdd r i) = v
        · rcases hL with ⟨i, rfl⟩
          have h1 : (fixRightInputs G R₀).evalVal x (G.inputs (Fin.castAdd r i)) = x i :=
            (fixRightInputs G R₀).evalVal_input x i
          rw [h1, G.evalVal_input, Fin.append_left]
        · have hnoL : ∀ i : Fin m, (fixRightInputs G R₀).inputs i ≠ v := fun i hi => hL ⟨i, hi⟩
          rw [(fixRightInputs G R₀).evalVal_nonInput x hnoL]
          by_cases hR : ∃ s : Fin r, G.inputs (Fin.natAdd m s) = v
          · rcases hR with ⟨s, rfl⟩
            rw [G.evalVal_input, Fin.append_right]
            have hex : ∃ s' : Fin r, G.inputs (Fin.natAdd m s') = G.inputs (Fin.natAdd m s) := ⟨s, rfl⟩
            change (if h : ∃ s' : Fin r, G.inputs (Fin.natAdd m s') = G.inputs (Fin.natAdd m s)
              then R₀ h.choose else _) = R₀ s
            simp only [hex, ↓reduceDIte]
            have hch : hex.choose = s := by
              have hv := congrArg Fin.val (G.inputs.injective hex.choose_spec)
              simp only [Fin.val_natAdd] at hv
              exact Fin.ext (by omega)
            rw [hch]
          · have hnoAll : ∀ k : Fin (m + r), G.inputs k ≠ v := by
              intro k hk
              by_cases hkm : k.val < m
              · exact hL ⟨⟨k.val, hkm⟩, by convert hk using 2; ext; simp⟩
              · exact hR ⟨⟨k.val - m, by omega⟩, by convert hk using 2; ext; simp; omega⟩
            rw [G.evalVal_nonInput (Fin.append x R₀) hnoAll]
            change (if h : ∃ s : Fin r, G.inputs (Fin.natAdd m s) = v then R₀ h.choose
              else G.gate v (fun u _ => (fixRightInputs G R₀).evalVal x u)) = _
            simp only [hR, ↓reduceDIte]
            congr 1; funext u hu
            exact ih u.val (hv ▸ G.dag u v hu) u rfl
  funext j
  exact hval (G.outputs j)

/-- **Theorem 8 Corollary (Unconditional Depth-2 Arbitrary-Gate Code Wire Lower Bound):**
Packages `theorem8_depth2_arbitrary_gate_wire_lb` for arbitrary `0 < ρ` and `0 < δ`, deducing
`m ≤ n`, `ρ ≤ 1`, and `δ ≤ 1` automatically from injectivity and positive minimum distance of
`IsGoodCode` whenever `n ≥ max 1 ⌈1 / ρ⌉`. -/
theorem theorem8_depth2_code_wire_lb {ρ δ : ℝ} (hρ0 : 0 < ρ) (hδ0 : 0 < δ) :
    ∃ (c : ℝ) (N₀ : Nat), 0 < c ∧
      ∀ {m n N : Nat} (G : ArbitraryGateCircuit m n N),
        N₀ ≤ n → G.HasDepth 2 → IsGoodCode G.eval ρ δ →
        c * (n : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤
          (G.wireCount : ℝ) := by
  let N_min : Nat := max 1 (Nat.ceil (1 / ρ))
  have hauto : ∀ {m n : Nat} {E : (Fin m → Bool) → (Fin n → Bool)},
      N_min ≤ n → IsGoodCode E ρ δ → m ≤ n ∧ ρ ≤ 1 ∧ δ ≤ 1 := by
    intro m n E hn hgood
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hρn_ge1 : (1 : ℝ) ≤ ρ * (n : ℝ) := by
      have h1 : 1 / ρ ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right 1 _) hn)
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hρ0)
      have hne : ρ ≠ 0 := ne_of_gt hρ0
      have hcanc : ρ * (1 / ρ) = 1 := by field_simp
      linarith
    have hm1 : 1 ≤ m := by
      have hmr : (1 : ℝ) ≤ (m : ℝ) := hρn_ge1.trans hgood.1
      exact_mod_cast hmr
    have hinj : Function.Injective E := by
      intro x y hEq
      by_contra hxy
      have hd := hgood.2 x y hxy
      have hz : hammingDist (E x) (E y) = 0 := by
        rw [hEq]; unfold hammingDist; simp
      rw [hz, Nat.cast_zero] at hd
      linarith [mul_pos hδ0 hn_pos]
    have hpow : 2 ^ m ≤ 2 ^ n := by
      have hcard := Fintype.card_le_of_injective E hinj
      simpa [Fintype.card_fun] using hcard
    have hmn : m ≤ n := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
    have hρ1 : ρ ≤ 1 := by
      have h1 : ρ * (n : ℝ) ≤ 1 * (n : ℝ) := by
        rw [one_mul]; exact hgood.1.trans (by exact_mod_cast hmn)
      exact le_of_mul_le_mul_right h1 hn_pos
    have hδ1 : δ ≤ 1 := by
      let x₀ : Fin m → Bool := fun _ => false
      let x₁ : Fin m → Bool := fun _ => true
      have hne01 : x₀ ≠ x₁ := fun h => by
        have := congrFun h ⟨0, hm1⟩; exact Bool.noConfusion this
      have hd := hgood.2 x₀ x₁ hne01
      have hle_n : (hammingDist (E x₀) (E x₁) : ℝ) ≤ (n : ℝ) := by
        have : hammingDist (E x₀) (E x₁) ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        simpa using (show (hammingDist (E x₀) (E x₁) : ℝ) ≤ ((Finset.univ : Finset (Fin n)).card : ℝ)
          by exact_mod_cast this)
      have h1 : δ * (n : ℝ) ≤ 1 * (n : ℝ) := by rw [one_mul]; exact hd.trans hle_n
      exact le_of_mul_le_mul_right h1 hn_pos
    exact ⟨hmn, hρ1, hδ1⟩
  by_cases hvalid : ρ ≤ 1 ∧ δ ≤ 1
  · obtain ⟨N₀, hthm8⟩ := theorem8_depth2_arbitrary_gate_wire_lb hρ0 hvalid.1 hδ0 hvalid.2
    refine ⟨δ * min ρ δ / 9600, max N₀ N_min, by have := lt_min hρ0 hδ0; positivity, ?_⟩
    intro m n N G hn hdep2 hgood
    have hmn := (hauto (le_trans (le_max_right N₀ N_min) hn) hgood).1
    exact hthm8 G (le_trans (le_max_left N₀ N_min) hn) hmn hdep2 hgood
  · refine ⟨1, N_min, zero_lt_one, ?_⟩
    intro m n N G hn _ hgood
    have hv := hauto hn hgood
    exact absurd ⟨hv.2.1, hv.2.2⟩ hvalid

/-- **Depth-1 & Depth-2 Wire Lower Bounds for Pairwise-Independent Hash Circuits (GKPV + Miltersen '98):**
Any depth-`1` or depth-`2` arbitrary-gate circuit `G : ArbitraryGateCircuit (m + r) n N` computing a
pairwise-independent hash function satisfying the **Fact 4** volume hypothesis inherits both the
unconditional depth-`1` `Ω(n²)` wire lower bound and **Theorem 8**'s unconditional depth-`2`
`Ω(n (lg n / lg lg n)²)` wire lower bound! -/
theorem hash_circuit_depth1_and_depth2_wire_lb {ρ δ : ℝ}
    (hρ0 : 0 < ρ) (hδ0 : 0 < δ) :
    (∀ {m r n N : Nat} (G : ArbitraryGateCircuit (m + r) n N),
      1 ≤ n → ρ * (n : ℝ) ≤ (m : ℝ) →
      IsPairwiseIndepHash (fun x R => G.eval (Fin.append x R)) →
      (2 : ℝ) ^ (2 * m) *
        (∑ k ∈ Finset.range (Nat.ceil (δ * (n : ℝ))), (Nat.choose n k : ℝ)) < 2 * (2 : ℝ) ^ n →
      G.HasDepth 1 →
      2 ≤ δ * (n : ℝ) →
      (ρ * δ / 2) * (n : ℝ) ^ 2 ≤ (G.wireCount : ℝ)) ∧
    (∃ (c : ℝ) (N₀ : Nat), 0 < c ∧
      ∀ {m r n N : Nat} (G : ArbitraryGateCircuit (m + r) n N),
        N₀ ≤ n → ρ * (n : ℝ) ≤ (m : ℝ) →
        IsPairwiseIndepHash (fun x R => G.eval (Fin.append x R)) →
        (2 : ℝ) ^ (2 * m) *
          (∑ k ∈ Finset.range (Nat.ceil (δ * (n : ℝ))), (Nat.choose n k : ℝ)) < 2 * (2 : ℝ) ^ n →
        G.HasDepth 2 →
        c * (n : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤
          (G.wireCount : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro m r n N G hn1 hρ hpi hvol hdep1 h2δ
    obtain ⟨R₀, hgood⟩ := fact4_hash_implies_good_code hpi hρ hvol
    have hgood' : IsGoodCode (fixRightInputs G R₀).eval ρ δ := by
      convert hgood using 1; funext x; exact fixRightInputs_eval G R₀ x
    have hlb := (depth1_code_wire_lb (fixRightInputs G R₀) hδ0 hn1
      (fixRightInputs_hasDepth G R₀ hdep1) hgood').2 h2δ
    rwa [fixRightInputs_wireCount] at hlb
  · obtain ⟨c, N₀, hc, hthm8⟩ := theorem8_depth2_code_wire_lb hρ0 hδ0
    refine ⟨c, N₀, hc, ?_⟩
    intro m r n N G hn hρ hpi hvol hdep2
    obtain ⟨R₀, hgood⟩ := fact4_hash_implies_good_code hpi hρ hvol
    have hgood' : IsGoodCode (fixRightInputs G R₀).eval ρ δ := by
      convert hgood using 1; funext x; exact fixRightInputs_eval G R₀ x
    have hlb := hthm8 (fixRightInputs G R₀) hn (fixRightInputs_hasDepth G R₀ hdep2) hgood'
    rwa [fixRightInputs_wireCount] at hlb

end PNP.GKPV12Depth3AndLinearTradeoff

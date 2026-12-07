import PNP.ImpagliazzoHardcoreCore

/-!
# Yao's XOR Lemma, Goldreich–Levin List-Decoding, and Unified Hardness Amplification

Building on `PNP.ImpagliazzoHardcoreCore` (which supplies the `B2Circuit`
combinators, the explicit unary DP majority gadget `majorityB2Circuit`,
Impagliazzo's constructive hardcore measure lemma
`impagliazzo_hardcore_measure_exists`, and the pure-rational Chernoff hardcore
set corollary `impagliazzo_hardcore_set_exists`), this module proves the
remaining two pillars of average-case hardness amplification and packages all
three into a unified synthesis:

1. **Yao's (1982) XOR Lemma (Section 1):**
   - Defines the `k`-fold XOR `xorFold f : (Fin k → Fin n → Bool) → Bool`.
   - Proves `yao_xor_corr_bound` by induction on `k` using the exact measure
     splitting `1 = μ(x) + (1 - μ(x))` and zero-overhead prefix/suffix advice
     fixing (`fixPrefixB2`, `fixSuffixB2`, `xorConstB2`) inside `B2Circuit`.
   - Deduces both the sharp bound `yao_xor_lemma_from_hardcore_sharp`
     (`≤ (1 / 2 + (1 - δ)^k / 2 + ε) * (2^n)^k`) and the classic bound
     `yao_xor_lemma_from_hardcore` / `yao_xor_lemma`
     (`≤ (1 / 2 + (1 - δ)^k + ε) * (2^n)^k`).

2. **Goldreich–Levin (1989) Hardcore Bit, Parseval List-Decoding, and
   Pairwise-Independent Reconstruction (Section 2):**
   - Defines the mod-2 inner product `glPred x r`, integer Walsh–Hadamard
     characters `walshChar a r`, and unnormalized Walsh–Hadamard transform
     `walshHat g a`.
   - Proves `walsh_char_sum`, `walsh_orthogonality`, `parseval_identity`
     (`∑_a (walshHat g a)^2 = 2^n * ∑_r (g r)^2` over `ℤ`), and the exact
     integer heavy-coefficient cardinality bound
     `goldreich_levin_heavy_fourier_card_le` completely choice-free
     (`[propext, Quot.sound]`), together with the rational list-decoding
     theorem `goldreich_levin_list_decoding` (`|glHeavyList A ε| ≤ 1 / (4 * ε^2)`).
   - Implements the explicit pairwise-independent bit-recovery algorithm
     `glReconstruct A k S`, proves single-vector uniformity (`linComb_uniform`)
     and pairwise independence (`linComb_pairwise_indep`), derives the
     choice-free integer Chebyshev single-bit error bound
     `glReconstruct_single_bit_error_bound` and full list-recovery bound
     `glReconstruct_list_recovery_nat`, and lifts this to
     `glReconstruct_list_recovery` (recovering `x` with probability `≥ 1 / 2`
     over uniform basis matrices `S`, outputting a list of size `2^k` using
     `2^k - 1` pairwise-independent queries per bit, i.e., `n * (2^k - 1)`
     total queries).

3. **Unified Hardness-Amplification Synthesis (Section 3):**
   - Combines Impagliazzo's hardcore measure and set lemmas, Yao's XOR lemma,
     Parseval's identity, Goldreich–Levin heavy-Fourier list decoding, and
     pairwise-independent reconstruction into `hardness_amplification_synthesis`
     with all polynomial circuit-size, sample-size, and query-complexity
     tradeoffs stated explicitly.

**Scope boundary.** Every quantitative assumption—circuit size
`majorityCircuitSizeBound (impagliazzoRounds ε δ) s`, hardcore-set sample-size
condition `HardcoreSetSampleCondition`, and Goldreich–Levin basis dimension
`2^k - 1 ≥ n / (2 * ε^2)`—appears explicitly in theorem statements. The
pairwise-independent reconstruction `glReconstruct` makes `2^k - 1` queries per
output coordinate (`n * (2^k - 1)` total oracle queries across all `n` bits)
and returns a candidate list of size `2^k`.
-/

namespace PNP.YaoXORAndImpagliazzoHardcore

open PNP.NearMaxCircuitAndLinearBounds
open PNP.ImpagliazzoHardcoreCore

/-! ## Section 1: Yao's (1982) XOR Lemma -/

section YaoXORLemma

/-- `k`-fold XOR of `f : (Fin n → Bool) → Bool` across `k` independent inputs
`xs : Fin k → Fin n → Bool`. -/
def xorFold {k n : Nat} (f : (Fin n → Bool) → Bool) (xs : Fin k → Fin n → Bool) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (f (xs i))) false

private theorem foldl_xor_init {α : Type} (L : List α) (g : α → Bool) (init : Bool) :
    L.foldl (fun acc a => xor acc (g a)) init =
      xor init (L.foldl (fun acc a => xor acc (g a)) false) := by
  induction L generalizing init with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor init (g a)), ih (g a), Bool.xor_assoc]

/-- `xorFold f` on `vecCons x rest` XORs `f x` with `xorFold f rest`. -/
theorem xorFold_cons {k n : Nat} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (rest : Fin k → Fin n → Bool) :
    xorFold f (vecCons x rest) = xor (f x) (xorFold f rest) := by
  dsimp only [xorFold]
  rw [List.finRange_succ, List.foldl_cons, vecCons_zero, Bool.false_xor,
    foldl_xor_init, List.foldl_map]
  congr 1

private theorem b2Corr_xor_right (a b c : Bool) :
    b2Corr a (xor b c) = b2Corr (xor a c) b := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Exact correlation bound for `k`-fold XOR under any `(s, ε)`-hardcore measure `μ` taking values
in `[0, 1]`, proved by induction on `k` via `1 = μ(x) + (1 - μ(x))` and zero-overhead advice
fixing inside `B2Circuit`. -/
theorem yao_xor_corr_bound {n s : Nat} {f : (Fin n → Bool) → Bool}
    {μ : (Fin n → Bool) → ℚ} {ε : ℚ}
    (hμ_bds : ∀ x, 0 ≤ μ x ∧ μ x ≤ 1)
    (hhc : IsHardcoreMeasure f μ s ε) :
    let N : ℚ := ((2 ^ n : Nat) : ℚ)
    let M : ℚ := sumVecsQ n μ
    let Mbar : ℚ := N - M
    ∀ (k : Nat) (C : B2Circuit), C.WellFormed → C.varCount = k * n → C.size ≤ s →
      sumTuplesQ k n (fun xs => b2Corr (evalB2Vec C (concatVecs xs)) (xorFold f xs)) ≤
        Mbar ^ k + 2 * ε * (N ^ k - Mbar ^ k) := by
  intro N M Mbar k
  have hMbar_eq : sumVecsQ n (fun x => 1 - μ x) = Mbar := by
    dsimp only [Mbar, N, M, sumVecsQ]
    rw [list_sumQ_sub, list_sumQ_const, allVecs_length, mul_one]
  induction k with
  | zero =>
      intro C _ _ _
      simp only [sumTuplesQ, allTuples, List.map_singleton, List.sum_singleton, pow_zero,
        sub_self, mul_zero, add_zero]
      dsimp only [b2Corr]
      split_ifs <;> norm_num
  | succ k ih =>
      intro C hC_wf hC_vc hC_sz
      have hsplit_sum :
          sumTuplesQ (k + 1) n (fun xs => b2Corr (evalB2Vec C (concatVecs xs)) (xorFold f xs)) =
            sumVecsQ n (fun x =>
              sumTuplesQ k n (fun rest =>
                b2Corr (evalB2Vec C (concatVecs (vecCons x rest))) (xor (f x) (xorFold f rest)))) := by
        dsimp only [sumTuplesQ, sumVecsQ, allTuples]
        rw [list_sumQ_flatMap]
        refine list_sumQ_congr _ _ _ fun x _ => ?_
        rw [List.map_map]
        refine list_sumQ_congr _ _ _ fun rest _ => ?_
        dsimp only [Function.comp_apply]
        rw [xorFold_cons]
      rw [hsplit_sum]
      let g : (Fin n → Bool) → (Fin k → Fin n → Bool) → ℚ :=
        fun x rest => b2Corr (evalB2Vec C (concatVecs (vecCons x rest))) (xor (f x) (xorFold f rest))
      have hdecomp :
          sumVecsQ n (fun x => sumTuplesQ k n (fun rest => g x rest)) =
            sumTuplesQ k n (fun rest => sumVecsQ n (fun x => μ x * g x rest)) +
            sumVecsQ n (fun x => (1 - μ x) * sumTuplesQ k n (fun rest => g x rest)) := by
        have h1 :
            sumVecsQ n (fun x => sumTuplesQ k n (fun rest => g x rest)) =
              sumVecsQ n (fun x => μ x * sumTuplesQ k n (fun rest => g x rest)) +
              sumVecsQ n (fun x => (1 - μ x) * sumTuplesQ k n (fun rest => g x rest)) := by
          dsimp only [sumVecsQ]
          rw [← list_sumQ_add]
          refine list_sumQ_congr _ _ _ fun x _ => by ring
        rw [h1]
        congr 1
        dsimp only [sumVecsQ, sumTuplesQ]
        have hpull :
            ((allVecs n).map fun x => μ x * ((allTuples k n).map fun rest => g x rest).sum).sum =
              ((allVecs n).map fun x => ((allTuples k n).map fun rest => μ x * g x rest).sum).sum := by
          refine list_sumQ_congr _ _ _ fun x _ => (list_sumQ_mul_left _ _ _).symm
        rw [hpull, list_sumQ_comm]
      rw [hdecomp]
      have hS1 :
          sumTuplesQ k n (fun rest => sumVecsQ n (fun x => μ x * g x rest)) ≤
            N ^ k * (2 * ε * M) := by
        dsimp only [sumTuplesQ]
        have hpt : ∀ rest ∈ allTuples k n,
            sumVecsQ n (fun x => μ x * g x rest) ≤ 2 * ε * M := by
          intro rest _
          let q : Word := vecToWord (concatVecs rest)
          let C_rest : B2Circuit := xorConstB2 (fixSuffixB2 C q) (xorFold f rest)
          have hq_len : q.length = k * n := vecToWord_length _
          have hq_le : q.length ≤ C.varCount := by rw [hq_len, hC_vc, Nat.succ_mul]; omega
          have hCr_wf : C_rest.WellFormed :=
            xorConstB2_wellFormed (fixSuffixB2_wellFormed hC_wf hq_le) _
          have hCr_vc : C_rest.varCount = n := by
            dsimp only [C_rest]
            rw [xorConstB2_varCount, fixSuffixB2_varCount hq_le, hC_vc, hq_len, Nat.succ_mul]
            omega
          have hCr_sz : C_rest.size ≤ s := by
            dsimp only [C_rest]
            rw [xorConstB2_size]
            exact Nat.le_trans (fixSuffixB2_size_le C q) hC_sz
          have hCr_eval : ∀ x : Fin n → Bool,
              evalB2Vec C_rest x = xor (evalB2Vec C (concatVecs (vecCons x rest))) (xorFold f rest) := by
            intro x
            dsimp only [evalB2Vec, C_rest]
            rw [xorConstB2_eval]
            have hlen : (vecToWord x).length + q.length = C.varCount := by
              rw [vecToWord_length, hq_len, hC_vc, Nat.succ_mul]; omega
            rw [fixSuffixB2_eval hC_wf hlen, ← vecToWord_concatVecs_cons]
          have hhc_Cr := hhc C_rest hCr_wf hCr_vc hCr_sz
          have hcorr_eq :
              sumVecsQ n (fun x => μ x * g x rest) = 2 * agreeMeasure μ C_rest f - M := by
            dsimp only [sumVecsQ, agreeMeasure, M]
            have h1 :
                ((allVecs n).map fun x => μ x * g x rest).sum =
                  ((allVecs n).map fun x =>
                    μ x * (if decide (evalB2Vec C_rest x = f x) then (1 : ℚ) else -1)).sum := by
              refine list_sumQ_congr _ _ _ fun x _ => ?_
              dsimp only [g]
              rw [b2Corr_xor_right, ← hCr_eval x]
              dsimp only [b2Corr]
              by_cases h : evalB2Vec C_rest x = f x <;> simp [h]
            have h2 :
                ((allVecs n).map fun x => if decide (evalB2Vec C_rest x = f x) then μ x else 0).sum =
                  ((allVecs n).map fun x => if evalB2Vec C_rest x = f x then μ x else 0).sum := by
              refine list_sumQ_congr _ _ _ fun x _ => by
                by_cases h : evalB2Vec C_rest x = f x <;> simp [h]
            rw [h1, list_sumQ_weighted_corr, h2]
          rw [hcorr_eq]
          linarith
        have hle := list_sumQ_le (allTuples k n) _ (fun _ => 2 * ε * M) hpt
        rw [list_sumQ_const, allTuples_length] at hle
        have hcast : (((2 ^ n) ^ k : Nat) : ℚ) = N ^ k := by
          dsimp only [N]; push_cast; rfl
        rwa [hcast] at hle
      have hS2 :
          sumVecsQ n (fun x => (1 - μ x) * sumTuplesQ k n (fun rest => g x rest)) ≤
            Mbar * (Mbar ^ k + 2 * ε * (N ^ k - Mbar ^ k)) := by
        dsimp only [sumVecsQ]
        have hpt : ∀ x ∈ allVecs n,
            (1 - μ x) * sumTuplesQ k n (fun rest => g x rest) ≤
              (1 - μ x) * (Mbar ^ k + 2 * ε * (N ^ k - Mbar ^ k)) := by
          intro x _
          have h1m_nn : 0 ≤ 1 - μ x := by linarith [(hμ_bds x).2]
          refine mul_le_mul_of_nonneg_left ?_ h1m_nn
          let p : Word := vecToWord x
          let C_x : B2Circuit := xorConstB2 (fixPrefixB2 C p) (f x)
          have hp_len : p.length = n := vecToWord_length x
          have hp_le : p.length ≤ C.varCount := by rw [hp_len, hC_vc, Nat.succ_mul]; omega
          have hCx_wf : C_x.WellFormed :=
            xorConstB2_wellFormed (fixPrefixB2_wellFormed hC_wf hp_le) _
          have hCx_vc : C_x.varCount = k * n := by
            dsimp only [C_x]
            rw [xorConstB2_varCount, fixPrefixB2_varCount hp_le, hC_vc, hp_len, Nat.succ_mul]
            omega
          have hCx_sz : C_x.size ≤ s := by
            dsimp only [C_x]
            rw [xorConstB2_size]
            exact Nat.le_trans (fixPrefixB2_size_le C p) hC_sz
          have hCx_eval : ∀ rest : Fin k → Fin n → Bool,
              evalB2Vec C_x (concatVecs rest) =
                xor (evalB2Vec C (concatVecs (vecCons x rest))) (f x) := by
            intro rest
            dsimp only [evalB2Vec, C_x]
            rw [xorConstB2_eval]
            have hlen : p.length + (vecToWord (concatVecs rest)).length = C.varCount := by
              rw [hp_len, vecToWord_length, hC_vc, Nat.succ_mul]; omega
            rw [fixPrefixB2_eval hC_wf hlen, ← vecToWord_concatVecs_cons]
          have heq :
              sumTuplesQ k n (fun rest => g x rest) =
                sumTuplesQ k n (fun rest => b2Corr (evalB2Vec C_x (concatVecs rest)) (xorFold f rest)) := by
            dsimp only [sumTuplesQ]
            refine list_sumQ_congr _ _ _ fun rest _ => ?_
            dsimp only [g]
            rw [Bool.xor_comm (f x), b2Corr_xor_right, ← hCx_eval rest]
          rw [heq]
          exact ih C_x hCx_wf hCx_vc hCx_sz
        have hle := list_sumQ_le (allVecs n) _
          (fun x => (1 - μ x) * (Mbar ^ k + 2 * ε * (N ^ k - Mbar ^ k))) hpt
        rw [list_sumQ_mul_right] at hle
        dsimp only [sumVecsQ] at hMbar_eq
        rwa [hMbar_eq] at hle
      have hcomb :
          N ^ k * (2 * ε * M) + Mbar * (Mbar ^ k + 2 * ε * (N ^ k - Mbar ^ k)) =
            Mbar ^ (k + 1) + 2 * ε * (N ^ (k + 1) - Mbar ^ (k + 1)) := by
        dsimp only [Mbar]
        rw [pow_succ, pow_succ]
        ring
      linarith

/-- **Yao's (1982) XOR Lemma from a Hardcore Measure — Sharp Form (`yao_xor_lemma_from_hardcore_sharp`):**
Given a `δ`-dense `(s, ε)`-hardcore measure `μ` for `f` (with `0 ≤ ε`), every well-formed
`(k * n)`-input `B2Circuit` `C` of size `≤ s` computes `xorFold f` on at most
`(1 / 2 + (1 - δ)^k / 2 + ε) * (2^n)^k` inputs. -/
theorem yao_xor_lemma_from_hardcore_sharp {n k s : Nat} {f : (Fin n → Bool) → Bool}
    {μ : (Fin n → Bool) → ℚ} {δ ε : ℚ} (hε0 : 0 ≤ ε)
    (hdense : IsDenseMeasure μ δ) (hhc : IsHardcoreMeasure f μ s ε)
    {C : B2Circuit} (hC_wf : C.WellFormed) (hC_vc : C.varCount = k * n) (hC_sz : C.size ≤ s) :
    (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = xorFold f xs)) : ℚ) ≤
      (1 / 2 + (1 - δ) ^ k / 2 + ε) * (((2 ^ n) ^ k : Nat) : ℚ) := by
  set N : ℚ := ((2 ^ n : Nat) : ℚ)
  set M : ℚ := sumVecsQ n μ
  set Mbar : ℚ := N - M
  have hcorr := yao_xor_corr_bound hdense.1 hhc k C hC_wf hC_vc hC_sz
  have hcorr_eq :
      sumTuplesQ k n (fun xs => b2Corr (evalB2Vec C (concatVecs xs)) (xorFold f xs)) =
        2 * (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = xorFold f xs)) : ℚ) -
          (((2 ^ n) ^ k : Nat) : ℚ) := by
    have h1 := list_sumQ_weighted_corr (allTuples k n) (fun _ => (1 : ℚ))
      (fun xs => decide (evalB2Vec C (concatVecs xs) = xorFold f xs))
    have h2 :
        sumTuplesQ k n (fun xs => b2Corr (evalB2Vec C (concatVecs xs)) (xorFold f xs)) =
          ((allTuples k n).map fun xs =>
            (1 : ℚ) * (if decide (evalB2Vec C (concatVecs xs) = xorFold f xs) then (1 : ℚ) else -1)).sum := by
      dsimp only [sumTuplesQ]
      refine list_sumQ_congr _ _ _ fun xs _ => ?_
      dsimp only [b2Corr]
      by_cases h : evalB2Vec C (concatVecs xs) = xorFold f xs <;> simp [h]
    rw [h2, h1, list_sumQ_indicator, list_sumQ_const, allTuples_length, mul_one]
    rfl
  have hMbar_nn : 0 ≤ Mbar := by
    have hM_le : M ≤ N := by
      dsimp only [M, N, sumVecsQ]
      have h := list_sumQ_le (allVecs n) μ (fun _ => 1) (fun x _ => (hdense.1 x).2)
      rwa [list_sumQ_const, allVecs_length, mul_one] at h
    dsimp only [Mbar]; linarith
  have hMbar_le : Mbar ≤ (1 - δ) * N := by
    have := hdense.2
    dsimp only [Mbar, M, N] at this ⊢
    linarith
  have hpow_le : Mbar ^ k ≤ (1 - δ) ^ k * N ^ k := by
    calc Mbar ^ k ≤ ((1 - δ) * N) ^ k := pow_le_pow_left₀ hMbar_nn hMbar_le k
      _ = (1 - δ) ^ k * N ^ k := mul_pow (1 - δ) N k
  have hMbar_pow_nn : 0 ≤ Mbar ^ k := pow_nonneg hMbar_nn k
  have hcast : (((2 ^ n) ^ k : Nat) : ℚ) = N ^ k := by
    dsimp only [N]; push_cast; rfl
  rw [hcorr_eq, hcast] at hcorr
  rw [hcast]
  nlinarith

/-- **Yao's (1982) XOR Lemma from a Hardcore Measure (`yao_xor_lemma_from_hardcore`):**
Given a `δ`-dense `(s, ε)`-hardcore measure `μ` for `f` (with `δ ≤ 1` and `0 ≤ ε`), every
well-formed `(k * n)`-input `B2Circuit` `C` of size `≤ s` computes `xorFold f` on at most
`(1 / 2 + (1 - δ)^k + ε) * (2^n)^k` inputs. -/
theorem yao_xor_lemma_from_hardcore {n k s : Nat} {f : (Fin n → Bool) → Bool}
    {μ : (Fin n → Bool) → ℚ} {δ ε : ℚ} (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε)
    (hdense : IsDenseMeasure μ δ) (hhc : IsHardcoreMeasure f μ s ε)
    {C : B2Circuit} (hC_wf : C.WellFormed) (hC_vc : C.varCount = k * n) (hC_sz : C.size ≤ s) :
    (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = xorFold f xs)) : ℚ) ≤
      (1 / 2 + (1 - δ) ^ k + ε) * (((2 ^ n) ^ k : Nat) : ℚ) := by
  have hsharp := yao_xor_lemma_from_hardcore_sharp hε0 hdense hhc hC_wf hC_vc hC_sz
  have h1d_nn : 0 ≤ (1 - δ) ^ k := pow_nonneg (by linarith) k
  have hN_nn : (0 : ℚ) ≤ (((2 ^ n) ^ k : Nat) : ℚ) := Nat.cast_nonneg _
  nlinarith

/-- **Yao's (1982) XOR Lemma (`yao_xor_lemma`):**
If `f : (Fin n → Bool) → Bool` is mildly hard against `B2Circuit`s of size
`≤ majorityCircuitSizeBound (impagliazzoRounds ε δ) s` with error rate `δ ∈ (0, 1]`, then for
every `k : Nat` and `ε > 0`, every well-formed `(k * n)`-input `B2Circuit` `C` of size `≤ s`
agrees with `xorFold f` on at most `(1 / 2 + (1 - δ)^k + ε) * (2^n)^k` inputs. -/
theorem yao_xor_lemma {n k s : Nat} {f : (Fin n → Bool) → Bool}
    {δ ε : ℚ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hhard : IsMildlyHardB2 f (majorityCircuitSizeBound (impagliazzoRounds ε δ) s) δ)
    {C : B2Circuit} (hC_wf : C.WellFormed) (hC_vc : C.varCount = k * n) (hC_sz : C.size ≤ s) :
    (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = xorFold f xs)) : ℚ) ≤
      (1 / 2 + (1 - δ) ^ k + ε) * (((2 ^ n) ^ k : Nat) : ℚ) := by
  obtain ⟨μ, hdense, hhc⟩ := impagliazzo_hardcore_measure_exists hδ0 hδ1 hε0 hhard
  exact yao_xor_lemma_from_hardcore hδ1 (le_of_lt hε0) hdense hhc hC_wf hC_vc hC_sz

end YaoXORLemma

/-! ## Section 2: Goldreich–Levin (1989) Hardcore Bit, Parseval List-Decoding, & Reconstruction -/

section IntSumHelpers

/-- Choice-free Boolean equality test on bit vectors `Fin n → Bool`. -/
def vecEqb {n : Nat} (x y : Fin n → Bool) : Bool :=
  (List.finRange n).all fun i => x i == y i

/-- `vecEqb x y = true` holds iff `x = y`. -/
theorem vecEqb_eq_true_iff {n : Nat} (x y : Fin n → Bool) :
    vecEqb x y = true ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi := List.all_eq_true.mp h i (List.mem_finRange i)
    exact beq_iff_eq.mp hi
  · intro h
    subst h
    refine List.all_eq_true.mpr fun i _ => by cases x i <;> rfl

/-- `vecEqb x y = false` holds iff `x ≠ y`. -/
theorem vecEqb_eq_false_iff {n : Nat} (x y : Fin n → Bool) :
    vecEqb x y = false ↔ x ≠ y := by
  constructor
  · intro hf heq
    have ht := (vecEqb_eq_true_iff x y).mpr heq
    rw [hf] at ht
    cases ht
  · intro hne
    cases h : vecEqb x y
    · rfl
    · exact absurd ((vecEqb_eq_true_iff x y).mp h) hne

/-- Distributivity of integer `List.sum` over pointwise addition (choice-free). -/
theorem list_sumZ_add {α : Type} (L : List α) (f g : α → Int) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

/-- Distributivity of integer `List.sum` over pointwise subtraction (choice-free). -/
theorem list_sumZ_sub {α : Type} (L : List α) (f g : α → Int) :
    (L.map fun x => f x - g x).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

/-- Factoring a left integer scalar out of `List.sum` (choice-free). -/
theorem list_sumZ_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    (L.map fun x => c * f x).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, Int.mul_zero]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

/-- Factoring a right integer scalar out of `List.sum` (choice-free). -/
theorem list_sumZ_mul_right {α : Type} (L : List α) (f : α → Int) (c : Int) :
    (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, Int.zero_mul]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

/-- Summing an integer constant `c` over `L` equals `(L.length : Int) * c` (choice-free). -/
theorem list_sumZ_const {α : Type} (L : List α) (c : Int) :
    (L.map fun _ => c).sum = (L.length : Int) * c := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Int.ofNat_zero, Int.zero_mul]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih,
        Int.add_mul, Int.one_mul]
      omega

/-- Congruence of integer `List.sum` for functions agreeing on `L` (choice-free). -/
theorem list_sumZ_congr {α : Type} (L : List α) (f g : α → Int) (h : ∀ x ∈ L, f x = g x) :
    (L.map f).sum = (L.map g).sum := by
  rw [List.map_congr_left h]

/-- Monotonicity of integer `List.sum` (choice-free). -/
theorem list_sumZ_le {α : Type} (L : List α) (f g : α → Int) (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

/-- Fubini swap of double integer `List.sum` (choice-free). -/
theorem list_sumZ_comm {α β : Type} (L₁ : List α) (L₂ : List β) (f : α → β → Int) :
    (L₁.map fun a => (L₂.map fun b => f a b).sum).sum =
      (L₂.map fun b => (L₁.map fun a => f a b).sum).sum := by
  induction L₁ with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      rw [list_sumZ_const, Int.mul_zero]
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← list_sumZ_add]

/-- Integer `List.sum` over `L.flatMap f` equals summing inner sums over `L` (choice-free). -/
theorem list_sumZ_flatMap {α β : Type} (L : List α) (f : α → List β) (g : β → Int) :
    ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => rfl
  | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih]

/-- Integer `List.sum` of a Boolean indicator equals `(L.filter p).length` (choice-free). -/
theorem list_sumZ_indicator {α : Type} (L : List α) (p : α → Bool) :
    (L.map fun x => if p x then (1 : Int) else 0).sum = ((L.filter p).length : Int) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, ih]
      · simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
        omega

private theorem list_sumZ_filter_le {α : Type} (L : List α) (p : α → Bool) (g : α → Int)
    (hg : ∀ x ∈ L, 0 ≤ g x) :
    ((L.filter p).map g).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
      have hx := hg x List.mem_cons_self
      have hxs := ih fun y hy => hg y (List.mem_cons_of_mem _ hy)
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega

private theorem list_sumZ_ite_eqb {n : Nat} (L : List (Fin n → Bool)) (hnd : L.Nodup)
    (x : Fin n → Bool) (hx : x ∈ L) (g : (Fin n → Bool) → Int) :
    (L.map fun y => if vecEqb y x then g y else 0).sum = g x := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha_not, has_nd⟩
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · have heq : vecEqb x x = true := (vecEqb_eq_true_iff x x).mpr rfl
        have htail : (as.map fun y => if vecEqb y x then g y else 0).sum = 0 := by
          have h0 : (as.map fun y => if vecEqb y x then g y else 0).sum =
              (as.map fun _ => (0 : Int)).sum := by
            refine list_sumZ_congr as _ _ fun y hy => ?_
            have hne : y ≠ x := fun h => ha_not (h ▸ hy)
            have hf : vecEqb y x = false := (vecEqb_eq_false_iff y x).mpr hne
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
          rw [h0, list_sumZ_const, Int.mul_zero]
        simp only [heq, ↓reduceIte, htail, Int.add_zero]
      · have hne : a ≠ x := fun h => ha_not (h ▸ hmem)
        have hf : vecEqb a x = false := (vecEqb_eq_false_iff a x).mpr hne
        simp only [hf, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
        exact ih has_nd hmem

/-- Translation invariance of `sumVecsZ n` under bitwise XOR with any fixed vector `v` (choice-free). -/
theorem sumVecsZ_xor_shift {n : Nat} (v : Fin n → Bool) (g : (Fin n → Bool) → Int) :
    sumVecsZ n (fun r => g (vecXor r v)) = sumVecsZ n g := by
  induction n with
  | zero =>
      simp only [sumVecsZ, allVecs, List.map_singleton, List.sum_singleton]
      congr 1
      funext i; exact Fin.elim0 i
  | succ n ih =>
      let v0 := v 0
      let v' : Fin n → Bool := fun i => v i.succ
      have hv_eq : v = vecCons v0 v' := (vecCons_eta v).symm
      have hcons_xor : ∀ (b : Bool) (r : Fin n → Bool),
          vecXor (vecCons b r) v = vecCons (xor b v0) (vecXor r v') := by
        intro b r
        funext i
        refine Fin.cases ?_ ?_ i
        · simp only [vecXor, vecCons_zero, v0]
        · intro j; simp only [vecXor, vecCons_succ, v']
      simp only [sumVecsZ, allVecs, List.map_append, List.sum_append, List.map_map]
      have hL :
          ((allVecs n).map ((fun r => g (vecXor r v)) ∘ vecCons false)).sum =
            sumVecsZ n (fun r => g (vecCons v0 r)) := by
        have h1 :
            ((allVecs n).map ((fun r => g (vecXor r v)) ∘ vecCons false)).sum =
              sumVecsZ n (fun r => g (vecCons v0 (vecXor r v'))) := by
          dsimp only [sumVecsZ]
          refine list_sumZ_congr (allVecs n) _ _ fun r _ => ?_
          dsimp only [Function.comp_apply]
          rw [hcons_xor false r, Bool.false_xor]
        rw [h1]
        exact ih v' (fun r => g (vecCons v0 r))
      have hR :
          ((allVecs n).map ((fun r => g (vecXor r v)) ∘ vecCons true)).sum =
            sumVecsZ n (fun r => g (vecCons (!v0) r)) := by
        have h1 :
            ((allVecs n).map ((fun r => g (vecXor r v)) ∘ vecCons true)).sum =
              sumVecsZ n (fun r => g (vecCons (!v0) (vecXor r v'))) := by
          dsimp only [sumVecsZ]
          refine list_sumZ_congr (allVecs n) _ _ fun r _ => ?_
          dsimp only [Function.comp_apply]
          rw [hcons_xor true r, Bool.true_xor]
        rw [h1]
        exact ih v' (fun r => g (vecCons (!v0) r))
      rw [hL, hR]
      dsimp only [sumVecsZ]
      cases v0
      · rfl
      · exact Int.add_comm _ _

end IntSumHelpers

section GoldreichLevinParseval

/-- Goldreich–Levin inner-product mod 2 predicate `⟨x, r⟩ = ⊕_{i < n} (x i ∧ r i)`. -/
def glPred {n : Nat} (x r : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i && r i)) false

/-- Cons expansion of `glPred` on `vecCons x0 x` and `vecCons r0 r`. -/
theorem glPred_cons {n : Nat} (x0 r0 : Bool) (x r : Fin n → Bool) :
    glPred (vecCons x0 x) (vecCons r0 r) = xor (x0 && r0) (glPred x r) := by
  dsimp only [glPred]
  rw [List.finRange_succ, List.foldl_cons, vecCons_zero, vecCons_zero, Bool.false_xor,
    foldl_xor_init, List.foldl_map]
  congr 1

/-- Symmetry of the mod-2 inner product `glPred x r = glPred r x`. -/
theorem glPred_comm {n : Nat} (x r : Fin n → Bool) :
    glPred x r = glPred r x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [← vecCons_eta x, ← vecCons_eta r, glPred_cons, glPred_cons, Bool.and_comm, ih]

/-- `glPred` with `zeroVec n` on the right is always `false`. -/
theorem glPred_zero_right {n : Nat} (x : Fin n → Bool) :
    glPred x (zeroVec n) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hz : zeroVec (n + 1) = vecCons false (zeroVec n) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [← vecCons_eta x, hz, glPred_cons, Bool.and_false, Bool.false_xor, ih]

/-- Left bilinearity of `glPred` over bitwise XOR. -/
theorem glPred_xor_left {n : Nat} (a b r : Fin n → Bool) :
    glPred (vecXor a b) r = xor (glPred a r) (glPred b r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hxor :
          vecXor a b =
            vecCons (xor (a 0) (b 0)) (vecXor (fun i => a i.succ) (fun i => b i.succ)) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hxor, ← vecCons_eta r, glPred_cons, ih]
      conv_rhs => rw [← vecCons_eta a, ← vecCons_eta b, glPred_cons, glPred_cons]
      cases a 0 <;> cases b 0 <;> cases r 0 <;>
        cases glPred (fun i => a i.succ) (fun i => r i.succ) <;>
        cases glPred (fun i => b i.succ) (fun i => r i.succ) <;> rfl

/-- Right bilinearity of `glPred` over bitwise XOR. -/
theorem glPred_xor_right {n : Nat} (x r s : Fin n → Bool) :
    glPred x (vecXor r s) = xor (glPred x r) (glPred x s) := by
  rw [glPred_comm, glPred_xor_left, glPred_comm r x, glPred_comm s x]

/-- Evaluating `glPred x` against the `i`-th standard basis vector extracts `x i`. -/
theorem glPred_basisVec {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    glPred x (basisVec i) = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ ?_ i
      · have hb : basisVec (0 : Fin (n + 1)) = vecCons true (zeroVec n) := by
          funext j
          refine Fin.cases ?_ ?_ j
          · rfl
          · intro k; simp [basisVec, zeroVec]
        rw [← vecCons_eta x, hb, glPred_cons, glPred_zero_right, Bool.and_true, Bool.xor_false]
        rfl
      · intro j
        have hb : basisVec (Fin.succ j) = vecCons false (basisVec j) := by
          funext k
          refine Fin.cases ?_ ?_ k
          · simp [basisVec, (Fin.succ_ne_zero j).symm]
          · intro m
            simp only [basisVec, vecCons_succ, Fin.succ_inj]
        rw [← vecCons_eta x, hb, glPred_cons, Bool.and_false, Bool.false_xor, ih]
        rfl

/-- Character sign `(-1)^b ∈ {+1, -1}` in `ℤ`. -/
def walshSign (b : Bool) : Int :=
  if b then -1 else 1

/-- Homomorphism property `walshSign (xor a b) = walshSign a * walshSign b`. -/
theorem walshSign_xor (a b : Bool) :
    walshSign (xor a b) = walshSign a * walshSign b := by
  cases a <;> cases b <;> rfl

/-- Squaring `walshSign b` always gives `1`. -/
theorem walshSign_mul_self (b : Bool) :
    walshSign b * walshSign b = 1 := by
  cases b <;> rfl

/-- Walsh–Hadamard character `χ_a(r) = (-1)^{⟨a, r⟩}` over `ℤ`. -/
def walshChar {n : Nat} (a r : Fin n → Bool) : Int :=
  walshSign (glPred a r)

/-- Symmetry `walshChar a r = walshChar r a`. -/
theorem walshChar_comm {n : Nat} (a r : Fin n → Bool) :
    walshChar a r = walshChar r a := by
  dsimp only [walshChar]; rw [glPred_comm]

/-- Character multiplication law `χ_a(r) * χ_b(r) = χ_{a ⊕ b}(r)`. -/
theorem walshChar_mul_left {n : Nat} (a b r : Fin n → Bool) :
    walshChar a r * walshChar b r = walshChar (vecXor a b) r := by
  dsimp only [walshChar]
  rw [glPred_xor_left, walshSign_xor]

/-- **Walsh–Hadamard Character Sum (`walsh_char_sum`, choice-free):**
`∑_r (-1)^{⟨a, r⟩}` equals `2^n` if `a = 0^n` and `0` otherwise. -/
theorem walsh_char_sum (n : Nat) (a : Fin n → Bool) :
    sumVecsZ n (fun r => walshChar a r) =
      if vecEqb a (zeroVec n) then ((2 ^ n : Nat) : Int) else 0 := by
  induction n with
  | zero =>
      have ha : vecEqb a (zeroVec 0) = true := (vecEqb_eq_true_iff _ _).mpr (by
        funext i; exact Fin.elim0 i)
      simp only [sumVecsZ, allVecs, List.map_singleton, List.sum_singleton, ha, ↓reduceIte]
      rfl
  | succ n ih =>
      let a0 := a 0
      let a' : Fin n → Bool := fun i => a i.succ
      have ha_eq : a = vecCons a0 a' := (vecCons_eta a).symm
      have hsplit :
          sumVecsZ (n + 1) (fun r => walshChar a r) =
            (1 + walshSign a0) * sumVecsZ n (fun r => walshChar a' r) := by
        simp only [sumVecsZ, allVecs, List.map_append, List.sum_append, List.map_map]
        have h0 :
            ((allVecs n).map (walshChar a ∘ vecCons false)).sum =
              ((allVecs n).map (walshChar a')).sum := by
          refine list_sumZ_congr (allVecs n) _ _ fun r _ => ?_
          dsimp only [Function.comp_apply, walshChar]
          rw [ha_eq, glPred_cons, Bool.and_false, Bool.false_xor]
        have h1 :
            ((allVecs n).map (walshChar a ∘ vecCons true)).sum =
              walshSign a0 * ((allVecs n).map (walshChar a')).sum := by
          rw [← list_sumZ_mul_left]
          refine list_sumZ_congr (allVecs n) _ _ fun r _ => ?_
          dsimp only [Function.comp_apply, walshChar]
          rw [ha_eq, glPred_cons, Bool.and_true, walshSign_xor]
        rw [h0, h1, Int.add_mul, Int.one_mul]
      rw [hsplit, ih a']
      cases ha0 : a0
      · have hiff : vecEqb a (zeroVec (n + 1)) = vecEqb a' (zeroVec n) := by
          cases h1 : vecEqb a' (zeroVec n)
          · refine (vecEqb_eq_false_iff _ _).mpr fun heq => ?_
            have h' : a' = zeroVec n := by funext i; exact congrFun heq i.succ
            have ht := (vecEqb_eq_true_iff _ _).mpr h'
            rw [h1] at ht; cases ht
          · refine (vecEqb_eq_true_iff _ _).mpr ?_
            have h' := (vecEqb_eq_true_iff _ _).mp h1
            funext i
            refine Fin.cases ?_ ?_ i
            · exact ha0
            · intro j; exact congrFun h' j
        rw [hiff]
        dsimp only [walshSign]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases vecEqb a' (zeroVec n)
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
        · simp only [↓reduceIte, Nat.pow_succ]
          omega
      · have hne : vecEqb a (zeroVec (n + 1)) = false := by
          refine (vecEqb_eq_false_iff _ _).mpr fun heq => ?_
          have h0 := congrFun heq 0
          change a0 = false at h0
          rw [ha0] at h0; cases h0
        rw [hne]
        dsimp only [walshSign]
        simp only [↓reduceIte, Bool.false_eq_true]
        have hz : (1 : Int) + -1 = 0 := rfl
        rw [hz, Int.zero_mul]

/-- **Walsh–Hadamard Orthogonality (`walsh_orthogonality`, choice-free):**
`∑_r (-1)^{⟨a, r⟩} (-1)^{⟨b, r⟩}` equals `2^n` if `a = b` and `0` otherwise. -/
theorem walsh_orthogonality (n : Nat) (a b : Fin n → Bool) :
    sumVecsZ n (fun r => walshChar a r * walshChar b r) =
      if vecEqb a b then ((2 ^ n : Nat) : Int) else 0 := by
  have h1 :
      sumVecsZ n (fun r => walshChar a r * walshChar b r) =
        sumVecsZ n (fun r => walshChar (vecXor a b) r) := by
    dsimp only [sumVecsZ]
    refine list_sumZ_congr (allVecs n) _ _ fun r _ => walshChar_mul_left a b r
  rw [h1, walsh_char_sum]
  have hiff : vecEqb (vecXor a b) (zeroVec n) = vecEqb a b := by
    cases h : vecEqb a b
    · refine (vecEqb_eq_false_iff _ _).mpr fun hxz => ?_
      exact (vecEqb_eq_false_iff a b).mp h ((vecXor_eq_zero_iff a b).mp hxz)
    · refine (vecEqb_eq_true_iff _ _).mpr ((vecXor_eq_zero_iff a b).mpr ((vecEqb_eq_true_iff a b).mp h))
  rw [hiff]

/-- Unnormalized integer Walsh–Hadamard transform `ĝ(a) = ∑_r (-1)^{⟨a, r⟩} g(r)`. -/
def walshHat {n : Nat} (g : (Fin n → Bool) → Int) (a : Fin n → Bool) : Int :=
  sumVecsZ n (fun r => walshChar a r * g r)

/-- **Finite Parseval's Identity (`parseval_identity`, 100% choice-free over `ℤ`):**
`∑_a (∑_r (-1)^{⟨a, r⟩} g(r))^2 = 2^n * ∑_r g(r)^2`. -/
theorem parseval_identity (n : Nat) (g : (Fin n → Bool) → Int) :
    sumVecsZ n (fun a => walshHat g a * walshHat g a) =
      ((2 ^ n : Nat) : Int) * sumVecsZ n (fun r => g r * g r) := by
  have hexpand :
      sumVecsZ n (fun a => walshHat g a * walshHat g a) =
        sumVecsZ n (fun a =>
          sumVecsZ n (fun r₁ =>
            sumVecsZ n (fun r₂ =>
              (walshChar r₁ a * walshChar r₂ a) * (g r₁ * g r₂)))) := by
    dsimp only [sumVecsZ, walshHat]
    refine list_sumZ_congr (allVecs n) _ _ fun a _ => ?_
    rw [← list_sumZ_mul_right]
    refine list_sumZ_congr (allVecs n) _ _ fun r₁ _ => ?_
    rw [← list_sumZ_mul_left]
    refine list_sumZ_congr (allVecs n) _ _ fun r₂ _ => ?_
    rw [walshChar_comm a r₁, walshChar_comm a r₂]
    calc
      walshChar r₁ a * g r₁ * (walshChar r₂ a * g r₂)
        = walshChar r₁ a * (g r₁ * (walshChar r₂ a * g r₂)) := Int.mul_assoc _ _ _
      _ = walshChar r₁ a * (walshChar r₂ a * (g r₁ * g r₂)) := by
            rw [← Int.mul_assoc (g r₁), Int.mul_comm (g r₁) (walshChar r₂ a), Int.mul_assoc]
      _ = (walshChar r₁ a * walshChar r₂ a) * (g r₁ * g r₂) := (Int.mul_assoc _ _ _).symm
  rw [hexpand]
  dsimp only [sumVecsZ]
  rw [list_sumZ_comm]
  have hinner :
      ((allVecs n).map fun r₁ =>
        ((allVecs n).map fun a =>
          ((allVecs n).map fun r₂ =>
            (walshChar r₁ a * walshChar r₂ a) * (g r₁ * g r₂)).sum).sum).sum =
      ((allVecs n).map fun r₁ => ((2 ^ n : Nat) : Int) * (g r₁ * g r₁)).sum := by
    refine list_sumZ_congr (allVecs n) _ _ fun r₁ _ => ?_
    rw [list_sumZ_comm]
    have hstep :
        ((allVecs n).map fun r₂ =>
          ((allVecs n).map fun a => (walshChar r₁ a * walshChar r₂ a) * (g r₁ * g r₂)).sum).sum =
        ((allVecs n).map fun r₂ =>
          if vecEqb r₂ r₁ then ((2 ^ n : Nat) : Int) * (g r₂ * g r₂) else 0).sum := by
      refine list_sumZ_congr (allVecs n) _ _ fun r₂ _ => ?_
      rw [list_sumZ_mul_right]
      have horth := walsh_orthogonality n r₁ r₂
      dsimp only [sumVecsZ] at horth
      rw [horth]
      cases h : vecEqb r₂ r₁
      · have h' : vecEqb r₁ r₂ = false :=
          (vecEqb_eq_false_iff r₁ r₂).mpr fun heq => (vecEqb_eq_false_iff r₂ r₁).mp h heq.symm
        simp only [h', Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
      · have heq : r₂ = r₁ := (vecEqb_eq_true_iff r₂ r₁).mp h
        subst heq
        simp only [h, ↓reduceIte]
    rw [hstep]
    exact list_sumZ_ite_eqb (allVecs n) (allVecs_nodup n) r₁ (mem_allVecs r₁)
      (fun r => ((2 ^ n : Nat) : Int) * (g r * g r))
  rw [hinner, list_sumZ_mul_left]

/-- `{+1, -1}` sign representation of a Boolean predictor `A : (Fin n → Bool) → Bool`. -/
def glPredictorSign {n : Nat} (A : (Fin n → Bool) → Bool) (r : Fin n → Bool) : Int :=
  walshSign (A r)

/-- Exact integer relation between `walshHat (glPredictorSign A) a` and the number of inputs `r`
where `A r = glPred a r` (choice-free). -/
theorem walshHat_predictor_eq {n : Nat} (A : (Fin n → Bool) → Bool) (a : Fin n → Bool) :
    walshHat (glPredictorSign A) a =
      2 * (countVecs n (fun r => A r == glPred a r) : Int) - ((2 ^ n : Nat) : Int) := by
  dsimp only [walshHat, sumVecsZ, glPredictorSign, countVecs]
  have h1 :
      ((allVecs n).map fun r => walshChar a r * walshSign (A r)).sum =
        ((allVecs n).map fun r => (if A r == glPred a r then (2 : Int) else 0) - 1).sum := by
    refine list_sumZ_congr (allVecs n) _ _ fun r _ => ?_
    dsimp only [walshChar, walshSign]
    cases A r <;> cases glPred a r <;> rfl
  rw [h1, list_sumZ_sub, list_sumZ_const, allVecs_length, Int.mul_one]
  have h2 :
      ((allVecs n).map fun r => if A r == glPred a r then (2 : Int) else 0).sum =
        2 * ((allVecs n).map fun r => if A r == glPred a r then (1 : Int) else 0).sum := by
    rw [← list_sumZ_mul_left]
    refine list_sumZ_congr (allVecs n) _ _ fun r _ => ?_
    cases A r == glPred a r <;> rfl
  rw [h2, list_sumZ_indicator]

/-- Explicit finite list of all strings `a ∈ {0,1}^n` whose integer Walsh–Hadamard coefficient
against `A` has magnitude `≥ thresh`. -/
def glHeavyListInt {n : Nat} (A : (Fin n → Bool) → Bool) (thresh : Nat) :
    List (Fin n → Bool) :=
  (allVecs n).filter fun a => decide (thresh ≤ (walshHat (glPredictorSign A) a).natAbs)

private theorem int_mul_self_eq_natAbs (z : Int) :
    z * z = ((z.natAbs * z.natAbs : Nat) : Int) := by
  cases z with
  | ofNat m => simp
  | negSucc m =>
      change (-(m + 1 : Int)) * (-(m + 1 : Int)) = _
      rw [Int.neg_mul_neg]
      simp

/-- **Goldreich–Levin Heavy-Fourier Cardinality Bound (`goldreich_levin_heavy_fourier_card_le`,
100% choice-free over `ℕ`):**
For any Boolean predictor `A : (Fin n → Bool) → Bool` and integer threshold `thresh : Nat`,
`|glHeavyListInt A thresh| * thresh^2 ≤ 4^n`. -/
theorem goldreich_levin_heavy_fourier_card_le {n : Nat} (A : (Fin n → Bool) → Bool)
    (thresh : Nat) :
    (glHeavyListInt A thresh).length * (thresh * thresh) ≤ 4 ^ n := by
  have hpars := parseval_identity n (glPredictorSign A)
  have hsq1 : sumVecsZ n (fun r => glPredictorSign A r * glPredictorSign A r) = ((2 ^ n : Nat) : Int) := by
    dsimp only [sumVecsZ, glPredictorSign]
    have h1 :
        ((allVecs n).map fun r => walshSign (A r) * walshSign (A r)).sum =
          ((allVecs n).map fun _ => (1 : Int)).sum :=
      list_sumZ_congr (allVecs n) _ _ fun r _ => walshSign_mul_self (A r)
    rw [h1, list_sumZ_const, allVecs_length, Int.mul_one]
  rw [hsq1] at hpars
  have hfilt_le :
      ((glHeavyListInt A thresh).map fun a =>
        walshHat (glPredictorSign A) a * walshHat (glPredictorSign A) a).sum ≤
      sumVecsZ n (fun a => walshHat (glPredictorSign A) a * walshHat (glPredictorSign A) a) :=
    list_sumZ_filter_le (allVecs n) _ _ fun a _ => by
      rw [int_mul_self_eq_natAbs]; exact Int.natCast_nonneg _
  have hlb :
      ((glHeavyListInt A thresh).length : Int) * ((thresh * thresh : Nat) : Int) ≤
        ((glHeavyListInt A thresh).map fun a =>
          walshHat (glPredictorSign A) a * walshHat (glPredictorSign A) a).sum := by
    rw [← list_sumZ_const]
    refine list_sumZ_le (glHeavyListInt A thresh) _ _ fun a ha => ?_
    have hge : thresh ≤ (walshHat (glPredictorSign A) a).natAbs :=
      of_decide_eq_true (List.mem_filter.mp ha).2
    rw [int_mul_self_eq_natAbs]
    exact Int.ofNat_le.mpr (Nat.mul_le_mul hge hge)
  have htot :
      (((glHeavyListInt A thresh).length * (thresh * thresh) : Nat) : Int) ≤
        ((2 ^ n * 2 ^ n : Nat) : Int) := by
    have h1 := Int.le_trans hlb (Int.le_trans hfilt_le (Int.le_of_eq hpars))
    simpa only [Nat.cast_mul] using h1
  have hnat : (glHeavyListInt A thresh).length * (thresh * thresh) ≤ 2 ^ n * 2 ^ n :=
    Int.ofNat_le.mp htot
  have h4n : 2 ^ n * 2 ^ n = 4 ^ n := by
    rw [← Nat.mul_pow]
  rwa [h4n] at hnat

/-- Explicit finite heavy-Walsh list of all strings `a ∈ {0,1}^n` achieving correlation advantage
`≥ ε` against Boolean predictor `A`. -/
def glHeavyList {n : Nat} (A : (Fin n → Bool) → Bool) (ε : ℚ) : List (Fin n → Bool) :=
  (allVecs n).filter fun a =>
    decide (2 * ε * ((2 ^ n : Nat) : ℚ) ≤ ((walshHat (glPredictorSign A) a).natAbs : ℚ))

/-- **Goldreich–Levin (1989) Parseval List-Decoding Theorem (`goldreich_levin_list_decoding`):**
For every Boolean predictor `A : (Fin n → Bool) → Bool` and every `ε > 0`:
1. The explicit heavy-Walsh list `glHeavyList A ε` has cardinality at most `1 / (4 * ε^2)`.
2. Every secret `x : Fin n → Bool` satisfying `|Pr_r[A r = ⟨x, r⟩] - 1/2| ≥ ε` belongs to
   `glHeavyList A ε`. -/
theorem goldreich_levin_list_decoding {n : Nat} (A : (Fin n → Bool) → Bool)
    {ε : ℚ} (hε : 0 < ε) :
    ((glHeavyList A ε).length : ℚ) ≤ 1 / (4 * ε * ε) ∧
    ∀ x : Fin n → Bool,
      ε ≤ |(countVecs n (fun r => A r == glPred x r) : ℚ) / ((2 ^ n : Nat) : ℚ) - 1 / 2| →
      x ∈ glHeavyList A ε := by
  have h2n_pos : (0 : ℚ) < ((2 ^ n : Nat) : ℚ) := by
    exact_mod_cast Nat.pow_pos (show 0 < 2 by decide) (n := n)
  constructor
  · have hpars := parseval_identity n (glPredictorSign A)
    have hsq1 : sumVecsZ n (fun r => glPredictorSign A r * glPredictorSign A r) = ((2 ^ n : Nat) : Int) := by
      dsimp only [sumVecsZ, glPredictorSign]
      have h1 :
          ((allVecs n).map fun r => walshSign (A r) * walshSign (A r)).sum =
            ((allVecs n).map fun _ => (1 : Int)).sum :=
        list_sumZ_congr (allVecs n) _ _ fun r _ => walshSign_mul_self (A r)
      rw [h1, list_sumZ_const, allVecs_length, Int.mul_one]
    rw [hsq1] at hpars
    have hfilt_le :
        ((glHeavyList A ε).map fun a =>
          walshHat (glPredictorSign A) a * walshHat (glPredictorSign A) a).sum ≤
        ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
      rw [← hpars]
      exact list_sumZ_filter_le (allVecs n) _ _ fun a _ => by
        rw [int_mul_self_eq_natAbs]; exact Int.natCast_nonneg _
    have hfilt_q :
        ((glHeavyList A ε).map fun a =>
          ((walshHat (glPredictorSign A) a : ℚ) * (walshHat (glPredictorSign A) a : ℚ))).sum ≤
        ((2 ^ n : Nat) : ℚ) * ((2 ^ n : Nat) : ℚ) := by
      have hcast :
          (((glHeavyList A ε).map fun a =>
            walshHat (glPredictorSign A) a * walshHat (glPredictorSign A) a).sum : ℚ) ≤
          ((((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) : Int) : ℚ) := by
        exact_mod_cast hfilt_le
      have hmap_cast :
          ∀ L : List (Fin n → Bool),
            (((L.map fun a =>
                walshHat (glPredictorSign A) a * walshHat (glPredictorSign A) a).sum : Int) : ℚ) =
            (L.map fun a =>
              ((walshHat (glPredictorSign A) a : ℚ) *
                (walshHat (glPredictorSign A) a : ℚ))).sum := by
        intro L
        induction L with
        | nil => simp
        | cons a as ih => simp [ih]
      rw [hmap_cast] at hcast
      push_cast at hcast ⊢
      exact hcast
    have hlb :
        ((glHeavyList A ε).length : ℚ) *
          ((2 * ε * ((2 ^ n : Nat) : ℚ)) * (2 * ε * ((2 ^ n : Nat) : ℚ))) ≤
        ((glHeavyList A ε).map fun a =>
          ((walshHat (glPredictorSign A) a : ℚ) * (walshHat (glPredictorSign A) a : ℚ))).sum := by
      rw [← list_sumQ_const]
      refine list_sumQ_le (glHeavyList A ε) _ _ fun a ha => ?_
      have hge : 2 * ε * ((2 ^ n : Nat) : ℚ) ≤ ((walshHat (glPredictorSign A) a).natAbs : ℚ) :=
        of_decide_eq_true (List.mem_filter.mp ha).2
      have hsq_eq :
          (walshHat (glPredictorSign A) a : ℚ) * (walshHat (glPredictorSign A) a : ℚ) =
            ((walshHat (glPredictorSign A) a).natAbs : ℚ) *
              ((walshHat (glPredictorSign A) a).natAbs : ℚ) := by
        have hz := int_mul_self_eq_natAbs (walshHat (glPredictorSign A) a)
        have hq :
            ((walshHat (glPredictorSign A) a * walshHat (glPredictorSign A) a : Int) : ℚ) =
            ((((walshHat (glPredictorSign A) a).natAbs *
                (walshHat (glPredictorSign A) a).natAbs : Nat) : Int) : ℚ) := by
          rw [hz]
        simpa only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using hq
      rw [hsq_eq]
      have h2ε_nn : 0 ≤ 2 * ε * ((2 ^ n : Nat) : ℚ) := by positivity
      exact mul_le_mul hge hge h2ε_nn (le_trans h2ε_nn hge)
    have hmul_le :
        ((glHeavyList A ε).length : ℚ) * (4 * ε * ε) * (((2 ^ n : Nat) : ℚ) * ((2 ^ n : Nat) : ℚ)) ≤
        ((2 ^ n : Nat) : ℚ) * ((2 ^ n : Nat) : ℚ) := by
      have h1 := le_trans hlb hfilt_q
      linarith
    have h2n2_pos : (0 : ℚ) < ((2 ^ n : Nat) : ℚ) * ((2 ^ n : Nat) : ℚ) := mul_pos h2n_pos h2n_pos
    have hcard_mul : ((glHeavyList A ε).length : ℚ) * (4 * ε * ε) ≤ 1 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    exact hcard_mul
  · intro x hx_adv
    refine List.mem_filter.mpr ⟨mem_allVecs x, decide_eq_true ?_⟩
    have hwh := walshHat_predictor_eq A x
    have hwh_q :
        (walshHat (glPredictorSign A) x : ℚ) =
          2 * (countVecs n (fun r => A r == glPred x r) : ℚ) - ((2 ^ n : Nat) : ℚ) := by
      exact_mod_cast hwh
    have habs_eq :
        ((walshHat (glPredictorSign A) x).natAbs : ℚ) = |((walshHat (glPredictorSign A) x) : ℚ)| := by
      have hz : ((walshHat (glPredictorSign A) x).natAbs : Int) = |walshHat (glPredictorSign A) x| :=
        Int.natCast_natAbs _
      have hq : (((walshHat (glPredictorSign A) x).natAbs : Int) : ℚ) =
          ((|walshHat (glPredictorSign A) x| : Int) : ℚ) := by exact_mod_cast hz
      simpa only [Int.cast_natCast, Int.cast_abs] using hq
    rw [habs_eq, hwh_q]
    have hscale :
        |2 * (countVecs n (fun r => A r == glPred x r) : ℚ) - ((2 ^ n : Nat) : ℚ)| =
          2 * ((2 ^ n : Nat) : ℚ) *
            |(countVecs n (fun r => A r == glPred x r) : ℚ) / ((2 ^ n : Nat) : ℚ) - 1 / 2| := by
      have h2n_ne : ((2 ^ n : Nat) : ℚ) ≠ 0 := ne_of_gt h2n_pos
      have hfac :
          2 * (countVecs n (fun r => A r == glPred x r) : ℚ) - ((2 ^ n : Nat) : ℚ) =
            (2 * ((2 ^ n : Nat) : ℚ)) *
              ((countVecs n (fun r => A r == glPred x r) : ℚ) / ((2 ^ n : Nat) : ℚ) - 1 / 2) := by
        field_simp
      rw [hfac, abs_mul, abs_of_pos (by positivity)]
    rw [hscale]
    have h2n2_nn : (0 : ℚ) ≤ 2 * ((2 ^ n : Nat) : ℚ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hx_adv h2n2_nn
    linarith

end GoldreichLevinParseval

section GoldreichLevinReconstruct

/-- Linear combination `r_J = ⊕_{j : J j = true} S j` of `k` basis vectors `S : Fin k → Fin n → Bool`. -/
def linComb {k n : Nat} (S : Fin k → Fin n → Bool) (J : Fin k → Bool) : Fin n → Bool :=
  fun pos => (List.finRange k).foldl (fun acc j => xor acc (J j && S j pos)) false

/-- Cons expansion of `linComb` on `vecCons s0 S'` and `vecCons b0 J'`. -/
theorem linComb_cons {k n : Nat} (s0 : Fin n → Bool) (S' : Fin k → Fin n → Bool)
    (b0 : Bool) (J' : Fin k → Bool) :
    linComb (vecCons s0 S') (vecCons b0 J') =
      if b0 then vecXor s0 (linComb S' J') else linComb S' J' := by
  funext pos
  dsimp only [linComb]
  rw [List.finRange_succ, List.foldl_cons, vecCons_zero, vecCons_zero, Bool.false_xor,
    foldl_xor_init, List.foldl_map]
  cases b0
  · simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [Bool.true_and, ↓reduceIte, vecXor]
    rfl

/-- Right linearity of `linComb` over bitwise XOR of subset masks. -/
theorem linComb_xor_right {k n : Nat} (S : Fin k → Fin n → Bool) (J₁ J₂ : Fin k → Bool) :
    linComb S (vecXor J₁ J₂) = vecXor (linComb S J₁) (linComb S J₂) := by
  induction k with
  | zero =>
      funext pos; rfl
  | succ k ih =>
      have hJ : vecXor J₁ J₂ =
          vecCons (xor (J₁ 0) (J₂ 0)) (vecXor (fun j => J₁ j.succ) (fun j => J₂ j.succ)) := by
        funext j; refine Fin.cases rfl (fun _ => rfl) j
      rw [← vecCons_eta S, hJ, linComb_cons, ih]
      conv_rhs => rw [← vecCons_eta J₁, ← vecCons_eta J₂, linComb_cons, linComb_cons]
      funext pos
      cases J₁ 0 <;> cases J₂ 0 <;>
        simp only [Bool.false_xor, Bool.true_xor, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.not_true, vecXor]
      · cases S 0 pos <;> cases linComb (fun i => S i.succ) (fun j => J₁ j.succ) pos <;>
          cases linComb (fun i => S i.succ) (fun j => J₂ j.succ) pos <;> rfl
      · cases S 0 pos <;> cases linComb (fun i => S i.succ) (fun j => J₁ j.succ) pos <;>
          cases linComb (fun i => S i.succ) (fun j => J₂ j.succ) pos <;> rfl
      · cases S 0 pos <;> cases linComb (fun i => S i.succ) (fun j => J₁ j.succ) pos <;>
          cases linComb (fun i => S i.succ) (fun j => J₂ j.succ) pos <;> rfl

/-- Adjoint identity `⟨x, linComb S J⟩ = ⟨(j ↦ ⟨x, S j⟩), J⟩` linking secret inner products with
basis-vector inner products (choice-free). -/
theorem glPred_linComb {k n : Nat} (x : Fin n → Bool)
    (S : Fin k → Fin n → Bool) (J : Fin k → Bool) :
    glPred x (linComb S J) = glPred (fun j => glPred x (S j)) J := by
  induction k with
  | zero =>
      have hlc : linComb S J = zeroVec n := rfl
      rw [hlc, glPred_zero_right]
      rfl
  | succ k ih =>
      rw [← vecCons_eta S, ← vecCons_eta J, linComb_cons]
      have hvec : (fun j : Fin (k + 1) => glPred x (vecCons (S 0) (fun i => S i.succ) j)) =
          vecCons (glPred x (S 0)) (fun i => glPred x (S i.succ)) := by
        funext j; refine Fin.cases rfl (fun _ => rfl) j
      rw [hvec, glPred_cons]
      cases J 0
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_xor]
        exact ih (fun i => S i.succ) (fun i => J i.succ)
      · simp only [↓reduceIte, Bool.and_true, glPred_xor_right]
        rw [ih (fun i => S i.succ) (fun i => J i.succ)]

/-- **Single-Vector Uniformity (`linComb_uniform`, choice-free over `ℤ`):**
For every nonzero subset mask `J ≠ 0^k`, `linComb S J` is uniformly distributed over `{0,1}^n`
as `S` ranges over `allTuples k n`. -/
theorem linComb_uniform {k n : Nat} {J : Fin k → Bool} (hJ : J ≠ zeroVec k)
    (h : (Fin n → Bool) → Int) :
    sumTuplesZ k n (fun S => h (linComb S J)) =
      (((2 ^ n) ^ (k - 1) : Nat) : Int) * sumVecsZ n h := by
  induction k with
  | zero =>
      exfalso; apply hJ; funext i; exact Fin.elim0 i
  | succ k ih =>
      have hsplit :
          sumTuplesZ (k + 1) n (fun S => h (linComb S J)) =
            sumVecsZ n (fun s0 => sumTuplesZ k n (fun S' => h (linComb (vecCons s0 S') J))) := by
        dsimp only [sumTuplesZ, sumVecsZ, allTuples]
        rw [list_sumZ_flatMap]
        refine list_sumZ_congr (allVecs n) _ _ fun s0 _ => ?_
        rw [List.map_map]; rfl
      rw [hsplit]
      let J0 := J 0
      let J' : Fin k → Bool := fun j => J j.succ
      have hJ_eq : J = vecCons J0 J' := (vecCons_eta J).symm
      cases hJ0 : J0
      · have hJ'_ne : J' ≠ zeroVec k := by
          intro hz
          apply hJ
          funext i
          refine Fin.cases ?_ ?_ i
          · exact hJ0
          · intro j; exact congrFun hz j
        have hstep :
            sumVecsZ n (fun s0 => sumTuplesZ k n (fun S' => h (linComb (vecCons s0 S') J))) =
              sumVecsZ n (fun _ => (((2 ^ n) ^ (k - 1) : Nat) : Int) * sumVecsZ n h) := by
          dsimp only [sumVecsZ]
          refine list_sumZ_congr (allVecs n) _ _ fun s0 _ => ?_
          have heq :
              sumTuplesZ k n (fun S' => h (linComb (vecCons s0 S') J)) =
                sumTuplesZ k n (fun S' => h (linComb S' J')) := by
            dsimp only [sumTuplesZ]
            refine list_sumZ_congr (allTuples k n) _ _ fun S' _ => ?_
            rw [hJ_eq, hJ0, linComb_cons]
            rfl
          rw [heq]
          exact ih hJ'_ne
        rw [hstep]
        dsimp only [sumVecsZ]
        rw [list_sumZ_const, allVecs_length, ← Int.mul_assoc]
        have hk_pos : 1 ≤ k := by
          cases k with
          | zero => exfalso; apply hJ'_ne; funext i; exact Fin.elim0 i
          | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
        have hpow : 2 ^ n * (2 ^ n) ^ (k - 1) = (2 ^ n) ^ k := by
          rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hk_pos]
        have hcast : ((2 ^ n : Nat) : Int) * (((2 ^ n) ^ (k - 1) : Nat) : Int) =
            (((2 ^ n) ^ k : Nat) : Int) := by
          rw [← Nat.cast_mul, hpow]
        rw [hcast, Nat.add_sub_cancel]
      · dsimp only [sumVecsZ, sumTuplesZ]
        rw [list_sumZ_comm]
        have hinner :
            ((allTuples k n).map fun S' =>
              ((allVecs n).map fun s0 => h (linComb (vecCons s0 S') J)).sum).sum =
            ((allTuples k n).map fun _ => sumVecsZ n h).sum := by
          refine list_sumZ_congr (allTuples k n) _ _ fun S' _ => ?_
          have hshift :
              ((allVecs n).map fun s0 => h (linComb (vecCons s0 S') J)).sum =
                sumVecsZ n (fun s0 => h (vecXor s0 (linComb S' J'))) := by
            dsimp only [sumVecsZ]
            refine list_sumZ_congr (allVecs n) _ _ fun s0 _ => ?_
            rw [hJ_eq, hJ0, linComb_cons]
            rfl
          rw [hshift, sumVecsZ_xor_shift]
        rw [hinner, list_sumZ_const, allTuples_length, Nat.add_sub_cancel]
        rfl

/-- **Pairwise Independence of Linear Combinations (`linComb_pairwise_indep`, choice-free over `ℤ`):**
For any two distinct nonzero subset masks `J₁, J₂ : Fin k → Bool`, `(linComb S J₁, linComb S J₂)`
is uniformly distributed over `{0,1}^n × {0,1}^n` as `S` ranges over `allTuples k n`. -/
theorem linComb_pairwise_indep {k n : Nat} {J₁ J₂ : Fin k → Bool}
    (hJ₁ : J₁ ≠ zeroVec k) (hJ₂ : J₂ ≠ zeroVec k) (hne : J₁ ≠ J₂)
    (h₁ h₂ : (Fin n → Bool) → Int) :
    sumTuplesZ k n (fun S => h₁ (linComb S J₁) * h₂ (linComb S J₂)) =
      (((2 ^ n) ^ (k - 2) : Nat) : Int) * sumVecsZ n h₁ * sumVecsZ n h₂ := by
  induction k with
  | zero =>
      exfalso; apply hJ₁; funext i; exact Fin.elim0 i
  | succ k ih =>
      have hsplit :
          sumTuplesZ (k + 1) n (fun S => h₁ (linComb S J₁) * h₂ (linComb S J₂)) =
            sumVecsZ n (fun s0 =>
              sumTuplesZ k n (fun S' =>
                h₁ (linComb (vecCons s0 S') J₁) * h₂ (linComb (vecCons s0 S') J₂))) := by
        dsimp only [sumTuplesZ, sumVecsZ, allTuples]
        rw [list_sumZ_flatMap]
        refine list_sumZ_congr (allVecs n) _ _ fun s0 _ => ?_
        rw [List.map_map]; rfl
      rw [hsplit]
      let b₁ := J₁ 0
      let J₁' : Fin k → Bool := fun j => J₁ j.succ
      let b₂ := J₂ 0
      let J₂' : Fin k → Bool := fun j => J₂ j.succ
      have hJ₁_eq : J₁ = vecCons b₁ J₁' := (vecCons_eta J₁).symm
      have hJ₂_eq : J₂ = vecCons b₂ J₂' := (vecCons_eta J₂).symm
      cases hb1 : b₁ <;> cases hb2 : b₂
      · -- Case `b₁ = false, b₂ = false`: reduce directly to IH on `k`
        have hJ₁'_ne : J₁' ≠ zeroVec k := fun hz => hJ₁ (by
          funext i; refine Fin.cases hb1 (fun j => congrFun hz j) i)
        have hJ₂'_ne : J₂' ≠ zeroVec k := fun hz => hJ₂ (by
          funext i; refine Fin.cases hb2 (fun j => congrFun hz j) i)
        have hne' : J₁' ≠ J₂' := fun heq => hne (by
          funext i; refine Fin.cases (by rw [show J₁ 0 = b₁ from rfl, show J₂ 0 = b₂ from rfl, hb1, hb2])
            (fun j => congrFun heq j) i)
        have hk2 : 2 ≤ k := by
          cases k with
          | zero => exfalso; apply hJ₁'_ne; funext i; exact Fin.elim0 i
          | succ m =>
              cases m with
              | zero =>
                  exfalso
                  have h1 : J₁' 0 = true := by
                    cases hv : J₁' 0
                    · exfalso; apply hJ₁'_ne; funext i; refine Fin.cases hv (fun j => Fin.elim0 j) i
                    · rfl
                  have h2 : J₂' 0 = true := by
                    cases hv : J₂' 0
                    · exfalso; apply hJ₂'_ne; funext i; refine Fin.cases hv (fun j => Fin.elim0 j) i
                    · rfl
                  apply hne'; funext i; refine Fin.cases (by rw [h1, h2]) (fun j => Fin.elim0 j) i
              | succ m' => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m'))
        have hstep :
            sumVecsZ n (fun s0 =>
              sumTuplesZ k n (fun S' =>
                h₁ (linComb (vecCons s0 S') J₁) * h₂ (linComb (vecCons s0 S') J₂))) =
            sumVecsZ n (fun _ => (((2 ^ n) ^ (k - 2) : Nat) : Int) * sumVecsZ n h₁ * sumVecsZ n h₂) := by
          dsimp only [sumVecsZ]
          refine list_sumZ_congr (allVecs n) _ _ fun s0 _ => ?_
          have heq :
              sumTuplesZ k n (fun S' =>
                h₁ (linComb (vecCons s0 S') J₁) * h₂ (linComb (vecCons s0 S') J₂)) =
              sumTuplesZ k n (fun S' => h₁ (linComb S' J₁') * h₂ (linComb S' J₂')) := by
            dsimp only [sumTuplesZ]
            refine list_sumZ_congr (allTuples k n) _ _ fun S' _ => ?_
            rw [hJ₁_eq, hJ₂_eq, hb1, hb2, linComb_cons, linComb_cons]; rfl
          rw [heq]
          exact ih hJ₁'_ne hJ₂'_ne hne'
        rw [hstep]
        dsimp only [sumVecsZ]
        rw [list_sumZ_const, allVecs_length, ← Int.mul_assoc, ← Int.mul_assoc]
        have hpow : 2 ^ n * (2 ^ n) ^ (k - 2) = (2 ^ n) ^ (k + 1 - 2) := by
          have heq : k + 1 - 2 = (k - 2) + 1 := by omega
          rw [heq, Nat.pow_succ']
        have hcast : ((2 ^ n : Nat) : Int) * (((2 ^ n) ^ (k - 2) : Nat) : Int) =
            (((2 ^ n) ^ (k + 1 - 2) : Nat) : Int) := by
          rw [← Nat.cast_mul, hpow]
        rw [hcast]
      · -- Case `b₁ = false, b₂ = true`: `s0` appears only in `J₂`
        have hJ₁'_ne : J₁' ≠ zeroVec k := fun hz => hJ₁ (by
          funext i; refine Fin.cases hb1 (fun j => congrFun hz j) i)
        dsimp only [sumVecsZ, sumTuplesZ]
        rw [list_sumZ_comm]
        have hinner :
            ((allTuples k n).map fun S' =>
              ((allVecs n).map fun s0 =>
                h₁ (linComb (vecCons s0 S') J₁) * h₂ (linComb (vecCons s0 S') J₂)).sum).sum =
            ((allTuples k n).map fun S' => h₁ (linComb S' J₁') * sumVecsZ n h₂).sum := by
          refine list_sumZ_congr (allTuples k n) _ _ fun S' _ => ?_
          have h1 :
              ((allVecs n).map fun s0 =>
                h₁ (linComb (vecCons s0 S') J₁) * h₂ (linComb (vecCons s0 S') J₂)).sum =
              ((allVecs n).map fun s0 =>
                h₁ (linComb S' J₁') * h₂ (vecXor s0 (linComb S' J₂'))).sum := by
            refine list_sumZ_congr (allVecs n) _ _ fun s0 _ => ?_
            rw [hJ₁_eq, hJ₂_eq, hb1, hb2, linComb_cons, linComb_cons]; rfl
          rw [h1, list_sumZ_mul_left]
          congr 1
          exact sumVecsZ_xor_shift (linComb S' J₂') h₂
        rw [hinner, list_sumZ_mul_right]
        have hu := linComb_uniform hJ₁'_ne h₁
        dsimp only [sumTuplesZ] at hu
        rw [hu]
        have hsub : k + 1 - 2 = k - 1 := by omega
        rw [hsub]
        rfl
      · -- Case `b₁ = true, b₂ = false`: `s0` appears only in `J₁`
        have hJ₂'_ne : J₂' ≠ zeroVec k := fun hz => hJ₂ (by
          funext i; refine Fin.cases hb2 (fun j => congrFun hz j) i)
        dsimp only [sumVecsZ, sumTuplesZ]
        rw [list_sumZ_comm]
        have hinner :
            ((allTuples k n).map fun S' =>
              ((allVecs n).map fun s0 =>
                h₁ (linComb (vecCons s0 S') J₁) * h₂ (linComb (vecCons s0 S') J₂)).sum).sum =
            ((allTuples k n).map fun S' => sumVecsZ n h₁ * h₂ (linComb S' J₂')).sum := by
          refine list_sumZ_congr (allTuples k n) _ _ fun S' _ => ?_
          have h1 :
              ((allVecs n).map fun s0 =>
                h₁ (linComb (vecCons s0 S') J₁) * h₂ (linComb (vecCons s0 S') J₂)).sum =
              ((allVecs n).map fun s0 =>
                h₁ (vecXor s0 (linComb S' J₁')) * h₂ (linComb S' J₂')).sum := by
            refine list_sumZ_congr (allVecs n) _ _ fun s0 _ => ?_
            rw [hJ₁_eq, hJ₂_eq, hb1, hb2, linComb_cons, linComb_cons]; rfl
          rw [h1, list_sumZ_mul_right]
          congr 1
          exact sumVecsZ_xor_shift (linComb S' J₁') h₁
        rw [hinner, list_sumZ_mul_left]
        have hu := linComb_uniform hJ₂'_ne h₂
        dsimp only [sumTuplesZ] at hu
        rw [hu]
        have hsub : k + 1 - 2 = k - 1 := by omega
        rw [hsub, ← Int.mul_assoc, Int.mul_comm (sumVecsZ n h₁)]
        rfl
      · -- Case `b₁ = true, b₂ = true`: shift `s0 ↦ u ⊕ linComb S' J₁'`, then apply uniformity on `J₁' ⊕ J₂'`
        have hdiff_ne : vecXor J₁' J₂' ≠ zeroVec k := by
          intro hxz
          have heq' : J₁' = J₂' := (vecXor_eq_zero_iff J₁' J₂').mp hxz
          apply hne
          funext i
          refine Fin.cases (by rw [show J₁ 0 = b₁ from rfl, show J₂ 0 = b₂ from rfl, hb1, hb2])
            (fun j => congrFun heq' j) i
        dsimp only [sumVecsZ, sumTuplesZ]
        rw [list_sumZ_comm]
        have hshift :
            ((allTuples k n).map fun S' =>
              ((allVecs n).map fun s0 =>
                h₁ (linComb (vecCons s0 S') J₁) * h₂ (linComb (vecCons s0 S') J₂)).sum).sum =
            ((allTuples k n).map fun S' =>
              ((allVecs n).map fun u =>
                h₁ u * h₂ (vecXor u (linComb S' (vecXor J₁' J₂')))).sum).sum := by
          refine list_sumZ_congr (allTuples k n) _ _ fun S' _ => ?_
          have hrew :
              ((allVecs n).map fun s0 =>
                h₁ (linComb (vecCons s0 S') J₁) * h₂ (linComb (vecCons s0 S') J₂)).sum =
              sumVecsZ n (fun s0 =>
                h₁ (vecXor s0 (linComb S' J₁')) * h₂ (vecXor s0 (linComb S' J₂'))) := by
            dsimp only [sumVecsZ]
            refine list_sumZ_congr (allVecs n) _ _ fun s0 _ => ?_
            rw [hJ₁_eq, hJ₂_eq, hb1, hb2, linComb_cons, linComb_cons]; rfl
          rw [hrew, ← sumVecsZ_xor_shift (linComb S' J₁')]
          dsimp only [sumVecsZ]
          refine list_sumZ_congr (allVecs n) _ _ fun u _ => ?_
          rw [vecXor_involutive, linComb_xor_right, vecXor_assoc]
        rw [hshift, list_sumZ_comm]
        have houter :
            ((allVecs n).map fun u =>
              ((allTuples k n).map fun S' =>
                h₁ u * h₂ (vecXor u (linComb S' (vecXor J₁' J₂')))).sum).sum =
            ((allVecs n).map fun u =>
              h₁ u * ((((2 ^ n) ^ (k - 1) : Nat) : Int) * sumVecsZ n h₂)).sum := by
          refine list_sumZ_congr (allVecs n) _ _ fun u _ => ?_
          rw [list_sumZ_mul_left]
          congr 1
          have hu := linComb_uniform hdiff_ne (fun w => h₂ (vecXor u w))
          dsimp only [sumTuplesZ] at hu
          rw [hu]
          congr 1
          have hcomm :
              sumVecsZ n (fun w => h₂ (vecXor u w)) = sumVecsZ n (fun w => h₂ (vecXor w u)) := by
            dsimp only [sumVecsZ]
            refine list_sumZ_congr (allVecs n) _ _ fun w _ => by rw [vecXor_comm]
          rw [hcomm, sumVecsZ_xor_shift]
        rw [houter, list_sumZ_mul_right]
        have hsub : k + 1 - 2 = k - 1 := by omega
        rw [hsub, ← Int.mul_assoc, Int.mul_comm ((allVecs n).map h₁).sum]
        rfl

/-- Explicit duplicate-free list of all `2^k - 1` nonzero subset masks `J ∈ {0,1}^k \ {0^k}`. -/
def nonZeroVecs (k : Nat) : List (Fin k → Bool) :=
  (allVecs k).filter fun J => !vecEqb J (zeroVec k)

private theorem filter_vecEqb_singleton {n : Nat} (L : List (Fin n → Bool)) (hnd : L.Nodup)
    (x : Fin n → Bool) (hx : x ∈ L) :
    (L.filter fun y => vecEqb y x).length = 1 := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha_not, has_nd⟩
      simp only [List.filter_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · have ht : vecEqb x x = true := (vecEqb_eq_true_iff x x).mpr rfl
        have htail : (as.filter fun y => vecEqb y x).length = 0 := by
          have hgen : ∀ L : List (Fin n → Bool), x ∉ L → (L.filter fun y => vecEqb y x).length = 0 := by
            intro L hnot
            induction L with
            | nil => rfl
            | cons b bs ihb =>
                simp only [List.filter_cons]
                have hf : vecEqb b x = false :=
                  (vecEqb_eq_false_iff b x).mpr fun h => hnot (h ▸ List.mem_cons_self)
                simp only [hf, Bool.false_eq_true, ↓reduceIte]
                exact ihb fun hm => hnot (List.mem_cons_of_mem b hm)
          exact hgen as ha_not
        simp only [ht, ↓reduceIte, List.length_cons, htail]
      · have hf : vecEqb a x = false :=
          (vecEqb_eq_false_iff a x).mpr fun h => ha_not (h ▸ hmem)
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact ih has_nd hmem

/-- `nonZeroVecs k` contains exactly `2^k - 1` nonzero masks. -/
theorem nonZeroVecs_length (k : Nat) : (nonZeroVecs k).length = 2 ^ k - 1 := by
  have hpart := list_filter_count_add_not (allVecs k) (fun J => vecEqb J (zeroVec k))
  have h1 := filter_vecEqb_singleton (allVecs k) (allVecs_nodup k) (zeroVec k) (mem_allVecs _)
  rw [allVecs_length, h1] at hpart
  dsimp only [nonZeroVecs]
  omega

/-- `nonZeroVecs k` contains no duplicate masks. -/
theorem nonZeroVecs_nodup (k : Nat) : (nonZeroVecs k).Nodup :=
  (allVecs_nodup k).filter _

/-- Every element of `nonZeroVecs k` is distinct from `zeroVec k`. -/
theorem mem_nonZeroVecs_ne {k : Nat} {J : Fin k → Bool} (hJ : J ∈ nonZeroVecs k) :
    J ≠ zeroVec k := by
  have hp := (List.mem_filter.mp hJ).2
  have hf : vecEqb J (zeroVec k) = false := by
    cases h : vecEqb J (zeroVec k)
    · rfl
    · rw [h] at hp; cases hp
  exact (vecEqb_eq_false_iff J (zeroVec k)).mp hf

/-- Pairwise-independent Goldreich–Levin majority vote recovering bit `x i` from basis matrix `S`
and inner-product guess `σ : Fin k → Bool` using `2^k - 1` queries to `A`. -/
def glRecoverBit {k n : Nat} (A : (Fin n → Bool) → Bool)
    (S : Fin k → Fin n → Bool) (σ : Fin k → Bool) (i : Fin n) : Bool :=
  majBits ((nonZeroVecs k).map fun J => xor (A (vecXor (linComb S J) (basisVec i))) (glPred σ J))

/-- Recover a candidate `n`-bit string from basis matrix `S` and inner-product guess `σ`. -/
def glRecoverFromGuess {k n : Nat} (A : (Fin n → Bool) → Bool)
    (S : Fin k → Fin n → Bool) (σ : Fin k → Bool) : Fin n → Bool :=
  fun i => glRecoverBit A S σ i

/-- **Goldreich–Levin Pairwise-Independent Reconstruction Algorithm (`glReconstruct`):**
Given oracle `A : (Fin n → Bool) → Bool`, basis dimension `k`, and basis matrix
`S : Fin k → Fin n → Bool`, returns the list of `2^k` candidate strings obtained by running
`glRecoverFromGuess` over all `σ ∈ {0,1}^k`. Each coordinate `i` queries `A` on the `2^k - 1`
pairwise-independent points `linComb S J ⊕ e_i` (`n * (2^k - 1)` total oracle queries). -/
def glReconstruct {n : Nat} (A : (Fin n → Bool) → Bool) (k : Nat)
    (S : Fin k → Fin n → Bool) : List (Fin n → Bool) :=
  (allVecs k).map (glRecoverFromGuess A S)

/-- `glReconstruct A k S` always outputs exactly `2^k` candidates. -/
theorem glReconstruct_length {n : Nat} (A : (Fin n → Bool) → Bool) (k : Nat)
    (S : Fin k → Fin n → Bool) :
    (glReconstruct A k S).length = 2 ^ k := by
  dsimp only [glReconstruct]
  rw [List.length_map, allVecs_length]

private theorem vote_eq_iff_agree {k n : Nat} (A : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (S : Fin k → Fin n → Bool) (J : Fin k → Bool) (i : Fin n) :
    (xor (A (vecXor (linComb S J) (basisVec i))) (glPred (fun j => glPred x (S j)) J) == x i) =
      (A (vecXor (linComb S J) (basisVec i)) == glPred x (vecXor (linComb S J) (basisVec i))) := by
  rw [← glPred_linComb x S J, glPred_xor_right, glPred_basisVec]
  cases A (vecXor (linComb S J) (basisVec i)) <;> cases glPred x (linComb S J) <;> cases x i <;> rfl

private theorem majBits_ne_implies_count_le (bs : List Bool) (target : Bool)
    (hne : majBits bs ≠ target) :
    2 * (bs.filter fun b => b == target).length ≤ bs.length := by
  dsimp only [majBits, countTrue] at hne
  have hpart := list_filter_count_add_not bs id
  cases target
  · have htrue : 2 * (bs.filter id).length > bs.length := by
      cases hdec : decide (2 * (bs.filter id).length > bs.length)
      · exact absurd hdec hne
      · exact of_decide_eq_true hdec
    have heq : bs.filter (fun b => b == false) = bs.filter (fun b => !id b) := by
      refine List.filter_congr fun b _ => by cases b <;> rfl
    rw [heq]
    omega
  · have hle : ¬ (2 * (bs.filter id).length > bs.length) := by
      intro hgt
      have ht : decide (2 * (bs.filter id).length > bs.length) = true := decide_eq_true hgt
      exact hne ht
    have heq : bs.filter (fun b => b == true) = bs.filter id := by
      refine List.filter_congr fun b _ => by cases b <;> rfl
    rw [heq]
    omega

/-- **Goldreich–Levin Single-Bit Pairwise-Independent Chebyshev Error Bound
(`glReconstruct_single_bit_error_bound`, 100% choice-free over `ℕ`/`ℤ`):**
Let `a = countVecs n (fun r => A r == glPred x r)` with `2^n < 2 * a` and `Δ = 2 * a - 2^n`, and
let `σ_x S = fun j => glPred x (S j)`. For every `k ≥ 1` and coordinate `i : Fin n`, the number of
basis matrices `S ∈ ({0,1}^n)^k` on which `glRecoverBit A S (σ_x S) i ≠ x i` satisfies
`failures * (2^k - 1) * Δ^2 ≤ (2^n)^(k + 2)`. -/
theorem glReconstruct_single_bit_error_bound {k n : Nat} (hk : 1 ≤ k)
    (A : (Fin n → Bool) → Bool) (x : Fin n → Bool) (i : Fin n)
    (hadv : 2 ^ n < 2 * countVecs n (fun r => A r == glPred x r)) :
    let a := countVecs n (fun r => A r == glPred x r)
    let Δ := 2 * a - 2 ^ n
    countTuples k n (fun S => glRecoverBit A S (fun j => glPred x (S j)) i != x i) *
        (2 ^ k - 1) * (Δ * Δ) ≤
      (2 ^ n) ^ (k + 2) := by
  intro a Δ
  set N : Nat := 2 ^ n
  set m : Nat := 2 ^ k - 1
  have hm_pos : 1 ≤ m := by
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    dsimp only [m]; omega
  let good : (Fin n → Bool) → Bool := fun r => A r == glPred x r
  let dev : (Fin n → Bool) → Int := fun r => (if good r then (N : Int) else 0) - (a : Int)
  have hsum_dev : sumVecsZ n dev = 0 := by
    dsimp only [sumVecsZ, dev]
    rw [list_sumZ_sub, list_sumZ_const, allVecs_length]
    have h1 :
        ((allVecs n).map fun r => if good r then (N : Int) else 0).sum =
          (N : Int) * ((allVecs n).map fun r => if good r then (1 : Int) else 0).sum := by
      rw [← list_sumZ_mul_left]
      refine list_sumZ_congr (allVecs n) _ _ fun r _ => by
        cases good r <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.mul_one]
    rw [h1, list_sumZ_indicator]
    have ha_eq : ((allVecs n).filter good).length = a := rfl
    rw [ha_eq, Int.mul_comm]
    omega
  have hsum_dev_sq :
      sumVecsZ n (fun r => dev r * dev r) = (N : Int) * (a : Int) * ((N : Int) - (a : Int)) := by
    dsimp only [sumVecsZ, dev]
    have h1 :
        ((allVecs n).map fun r => ((if good r then (N : Int) else 0) - (a : Int)) *
          ((if good r then (N : Int) else 0) - (a : Int))).sum =
        ((allVecs n).map fun r =>
          (if good r then (N : Int) * ((N : Int) - 2 * (a : Int)) else 0) + (a : Int) * (a : Int)).sum := by
      refine list_sumZ_congr (allVecs n) _ _ fun r _ => ?_
      cases good r
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_sub, Int.neg_mul_neg, Int.zero_add]
      · simp only [↓reduceIte]
        have hsub : ((N : Int) - (a : Int)) * ((N : Int) - (a : Int)) =
            (N : Int) * ((N : Int) - 2 * (a : Int)) + (a : Int) * (a : Int) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
          have h2a :
              (N : Int) * (2 * (a : Int)) = (N : Int) * (a : Int) + (a : Int) * (N : Int) := by
            rw [show (2 : Int) * (a : Int) = (a : Int) + (a : Int) by omega,
              Int.mul_add, Int.mul_comm (a : Int) (N : Int)]
          rw [h2a]
          omega
        exact hsub
    rw [h1, list_sumZ_add, list_sumZ_const, allVecs_length]
    have h2 :
        ((allVecs n).map fun r => if good r then (N : Int) * ((N : Int) - 2 * (a : Int)) else 0).sum =
          ((N : Int) * ((N : Int) - 2 * (a : Int))) *
            ((allVecs n).map fun r => if good r then (1 : Int) else 0).sum := by
      rw [← list_sumZ_mul_left]
      refine list_sumZ_congr (allVecs n) _ _ fun r _ => by
        cases good r <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.mul_one]
    rw [h2, list_sumZ_indicator]
    have ha_eq : ((allVecs n).filter good).length = a := rfl
    rw [ha_eq]
    -- Algebra over `ℤ`: `N*(N - 2a)*a + N*(a*a) = N*a*(N - a)`
    have hfin :
        (N : Int) * ((N : Int) - 2 * (a : Int)) * (a : Int) + (N : Int) * ((a : Int) * (a : Int)) =
          (N : Int) * (a : Int) * ((N : Int) - (a : Int)) := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_sub]
      have h3 : (N : Int) * (2 * (a : Int)) * (a : Int) =
          (N : Int) * ((a : Int) * (a : Int)) + (N : Int) * (a : Int) * (a : Int) := by
        have h4 : (2 : Int) * (a : Int) = (a : Int) + (a : Int) := by omega
        rw [h4, Int.mul_add, Int.add_mul, Int.mul_assoc]
      have h5 : (N : Int) * (N : Int) * (a : Int) = (N : Int) * (a : Int) * (N : Int) := by
        calc (N : Int) * (N : Int) * (a : Int)
            = (N : Int) * ((N : Int) * (a : Int)) := Int.mul_assoc _ _ _
          _ = (N : Int) * ((a : Int) * (N : Int)) := by rw [Int.mul_comm (N : Int) (a : Int)]
          _ = (N : Int) * (a : Int) * (N : Int) := (Int.mul_assoc _ _ _).symm
      omega
    exact hfin
  -- Centered sum `Y S = ∑_{J ∈ nonZeroVecs k} dev (linComb S J ⊕ e_i)`
  let Y : (Fin k → Fin n → Bool) → Int :=
    fun S => ((nonZeroVecs k).map fun J => dev (vecXor (linComb S J) (basisVec i))).sum
  -- Exact second moment: `∑_S (Y S)^2 = m * N^k * a * (N - a)`
  have hvar :
      sumTuplesZ k n (fun S => Y S * Y S) =
        (m : Int) * ((N ^ k : Nat) : Int) * (a : Int) * ((N : Int) - (a : Int)) := by
    have hexp :
        sumTuplesZ k n (fun S => Y S * Y S) =
          ((nonZeroVecs k).map fun J₁ =>
            ((nonZeroVecs k).map fun J₂ =>
              sumTuplesZ k n (fun S =>
                dev (vecXor (linComb S J₁) (basisVec i)) *
                dev (vecXor (linComb S J₂) (basisVec i)))).sum).sum := by
      dsimp only [sumTuplesZ, Y]
      have h1 :
          ((allTuples k n).map fun S =>
            ((nonZeroVecs k).map fun J => dev (vecXor (linComb S J) (basisVec i))).sum *
            ((nonZeroVecs k).map fun J => dev (vecXor (linComb S J) (basisVec i))).sum).sum =
          ((allTuples k n).map fun S =>
            ((nonZeroVecs k).map fun J₁ =>
              ((nonZeroVecs k).map fun J₂ =>
                dev (vecXor (linComb S J₁) (basisVec i)) *
                dev (vecXor (linComb S J₂) (basisVec i))).sum).sum).sum := by
        refine list_sumZ_congr (allTuples k n) _ _ fun S _ => ?_
        rw [← list_sumZ_mul_right]
        refine list_sumZ_congr (nonZeroVecs k) _ _ fun J₁ _ => ?_
        rw [← list_sumZ_mul_left]
      rw [h1, list_sumZ_comm]
      refine list_sumZ_congr (nonZeroVecs k) _ _ fun J₁ _ => list_sumZ_comm _ _ _
    rw [hexp]
    have hdiag :
        ((nonZeroVecs k).map fun J₁ =>
          ((nonZeroVecs k).map fun J₂ =>
            sumTuplesZ k n (fun S =>
              dev (vecXor (linComb S J₁) (basisVec i)) *
              dev (vecXor (linComb S J₂) (basisVec i)))).sum).sum =
        ((nonZeroVecs k).map fun _ =>
          ((N ^ k : Nat) : Int) * (a : Int) * ((N : Int) - (a : Int))).sum := by
      refine list_sumZ_congr (nonZeroVecs k) _ _ fun J₁ hJ₁ => ?_
      have hinner :
          ((nonZeroVecs k).map fun J₂ =>
            sumTuplesZ k n (fun S =>
              dev (vecXor (linComb S J₁) (basisVec i)) *
              dev (vecXor (linComb S J₂) (basisVec i)))).sum =
          ((nonZeroVecs k).map fun J₂ =>
            if vecEqb J₂ J₁ then ((N ^ k : Nat) : Int) * (a : Int) * ((N : Int) - (a : Int)) else 0).sum := by
        refine list_sumZ_congr (nonZeroVecs k) _ _ fun J₂ hJ₂ => ?_
        cases heq : vecEqb J₂ J₁
        · have hne : J₁ ≠ J₂ := fun h => (vecEqb_eq_false_iff J₂ J₁).mp heq h.symm
          have hpi := linComb_pairwise_indep (mem_nonZeroVecs_ne hJ₁) (mem_nonZeroVecs_ne hJ₂) hne
            (fun r => dev (vecXor r (basisVec i))) (fun r => dev (vecXor r (basisVec i)))
          rw [hpi, sumVecsZ_xor_shift, hsum_dev, Int.mul_zero]
          simp only [Bool.false_eq_true, ↓reduceIte]
        · have heq' : J₂ = J₁ := (vecEqb_eq_true_iff J₂ J₁).mp heq
          subst heq'
          have hu := linComb_uniform (mem_nonZeroVecs_ne hJ₁)
            (fun r => dev (vecXor r (basisVec i)) * dev (vecXor r (basisVec i)))
          have hsh := sumVecsZ_xor_shift (basisVec i) (fun r => dev r * dev r)
          rw [hu, hsh, hsum_dev_sq]
          simp only [↓reduceIte]
          have hpow : N ^ (k - 1) * N = N ^ k := by
            rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
          have hcast : ((N ^ (k - 1) : Nat) : Int) * (N : Int) = ((N ^ k : Nat) : Int) := by
            rw [← Nat.cast_mul, hpow]
          rw [← Int.mul_assoc, ← Int.mul_assoc, hcast]
      rw [hinner]
      exact list_sumZ_ite_eqb (nonZeroVecs k) (nonZeroVecs_nodup k) J₁ hJ₁
        (fun _ => ((N ^ k : Nat) : Int) * (a : Int) * ((N : Int) - (a : Int)))
    rw [hdiag, list_sumZ_const, nonZeroVecs_length, ← Int.mul_assoc, ← Int.mul_assoc]
  -- Bound `4 * a * (N - a) ≤ N * N` and Chebyshev on failing basis matrices
  have h4a : 4 * (a : Int) * ((N : Int) - (a : Int)) ≤ (N : Int) * (N : Int) := by
    have hsq : 0 ≤ (2 * (a : Int) - (N : Int)) * (2 * (a : Int) - (N : Int)) := by
      rw [int_mul_self_eq_natAbs]; exact Int.natCast_nonneg _
    have hid :
        (N : Int) * (N : Int) - 4 * (a : Int) * ((N : Int) - (a : Int)) =
          (2 * (a : Int) - (N : Int)) * (2 * (a : Int) - (N : Int)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have h1 :
          4 * (a : Int) * (N : Int) =
            2 * (a : Int) * (N : Int) + (N : Int) * (2 * (a : Int)) := by
        have h4 : (4 : Int) * (a : Int) = 2 * (a : Int) + 2 * (a : Int) := by omega
        rw [h4, Int.add_mul, Int.mul_comm (N : Int) (2 * (a : Int))]
      have h2 : 4 * (a : Int) * (a : Int) = 2 * (a : Int) * (2 * (a : Int)) := by
        have h4 : (4 : Int) * (a : Int) = 2 * (a : Int) + 2 * (a : Int) := by omega
        have h2a : (2 : Int) * (a : Int) = (a : Int) + (a : Int) := by omega
        calc (4 : Int) * (a : Int) * (a : Int)
            = (2 * (a : Int) + 2 * (a : Int)) * (a : Int) := by rw [h4]
          _ = 2 * (a : Int) * (a : Int) + 2 * (a : Int) * (a : Int) := Int.add_mul _ _ _
          _ = 2 * (a : Int) * ((a : Int) + (a : Int)) := (Int.mul_add _ _ _).symm
          _ = 2 * (a : Int) * (2 * (a : Int)) := by rw [← h2a]
      omega
    omega
  let failPred : (Fin k → Fin n → Bool) → Bool :=
    fun S => glRecoverBit A S (fun j => glPred x (S j)) i != x i
  have hcheb_pt : ∀ S ∈ allTuples k n,
      failPred S = true → ((m * Δ : Nat) : Int) * ((m * Δ : Nat) : Int) ≤ 4 * (Y S * Y S) := by
    intro S _ hfail
    have hne : glRecoverBit A S (fun j => glPred x (S j)) i ≠ x i := by
      dsimp only [failPred] at hfail
      intro heq
      rw [heq] at hfail
      cases hxi : x i <;> rw [hxi] at hfail <;> cases hfail
    have hcnt_le := majBits_ne_implies_count_le _ (x i) hne
    rw [List.length_map, nonZeroVecs_length] at hcnt_le
    set z : Nat := ((nonZeroVecs k).filter fun J => good (vecXor (linComb S J) (basisVec i))).length
    have hz_eq :
        (((nonZeroVecs k).map fun J =>
            xor (A (vecXor (linComb S J) (basisVec i))) (glPred (fun j => glPred x (S j)) J)).filter
            fun b => b == x i).length = z := by
      dsimp only [z]
      rw [List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun J _ => ?_
      dsimp only [Function.comp_apply, good]
      exact vote_eq_iff_agree A x S J i
    rw [hz_eq] at hcnt_le
    have hY_eq : Y S = (N : Int) * (z : Int) - (m : Int) * (a : Int) := by
      dsimp only [Y, dev]
      rw [list_sumZ_sub, list_sumZ_const, nonZeroVecs_length]
      have h1 :
          ((nonZeroVecs k).map fun J =>
              if good (vecXor (linComb S J) (basisVec i)) then (N : Int) else 0).sum =
            (N : Int) * ((nonZeroVecs k).map fun J =>
              if good (vecXor (linComb S J) (basisVec i)) then (1 : Int) else 0).sum := by
        rw [← list_sumZ_mul_left]
        refine list_sumZ_congr (nonZeroVecs k) _ _ fun J _ => by
          cases good _ <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.mul_one]
      rw [h1, list_sumZ_indicator]
    have h2Y_le : 2 * Y S ≤ -((m * Δ : Nat) : Int) := by
      have hΔ_int : (Δ : Int) = 2 * (a : Int) - (N : Int) := by
        dsimp only [Δ, N]; omega
      have hmΔ : ((m * Δ : Nat) : Int) = (m : Int) * (2 * (a : Int) - (N : Int)) := by
        rw [Nat.cast_mul, hΔ_int]
      have h2z_le : 2 * (z : Int) ≤ (m : Int) := by
        have h := Int.ofNat_le.mpr hcnt_le
        rw [Nat.cast_mul] at h
        exact h
      have hN_nn : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
      have hmul_le : (N : Int) * (2 * (z : Int)) ≤ (N : Int) * (m : Int) :=
        Int.mul_le_mul_of_nonneg_left h2z_le hN_nn
      rw [hY_eq, hmΔ, Int.mul_sub, Int.mul_sub]
      have h1 : 2 * ((N : Int) * (z : Int)) = (N : Int) * (2 * (z : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm 2 (N : Int), Int.mul_assoc]
      have h2 : (m : Int) * (2 * (a : Int)) = 2 * ((m : Int) * (a : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm (m : Int) 2, Int.mul_assoc]
      have h3 : (m : Int) * (N : Int) = (N : Int) * (m : Int) := Int.mul_comm _ _
      rw [h1, h2, h3]
      omega
    have hpos : ((m * Δ : Nat) : Int) ≤ -(2 * Y S) := by omega
    have hnn : (0 : Int) ≤ ((m * Δ : Nat) : Int) := Int.natCast_nonneg _
    have hsq := Int.mul_le_mul hpos hpos hnn (Int.le_trans hnn hpos)
    have h4eq : -(2 * Y S) * -(2 * Y S) = 4 * (Y S * Y S) := by
      have h2y : 2 * Y S = Y S + Y S := by omega
      calc -(2 * Y S) * -(2 * Y S)
          = (2 * Y S) * (2 * Y S) := Int.neg_mul_neg _ _
        _ = (Y S + Y S) * (Y S + Y S) := by rw [h2y]
        _ = Y S * Y S + Y S * Y S + (Y S * Y S + Y S * Y S) := by
              rw [Int.add_mul, Int.mul_add]
        _ = 4 * (Y S * Y S) := by omega
    rwa [h4eq] at hsq
  have hfilt_le :
      (((allTuples k n).filter failPred).map fun S => 4 * (Y S * Y S)).sum ≤
        sumTuplesZ k n (fun S => 4 * (Y S * Y S)) :=
    list_sumZ_filter_le (allTuples k n) failPred _ fun S _ => by
      rw [int_mul_self_eq_natAbs]; exact Int.mul_nonneg (by decide) (Int.natCast_nonneg _)
  have hlb :
      (countTuples k n failPred : Int) * (((m * Δ : Nat) : Int) * ((m * Δ : Nat) : Int)) ≤
        (((allTuples k n).filter failPred).map fun S => 4 * (Y S * Y S)).sum := by
    dsimp only [countTuples]
    rw [← list_sumZ_const]
    refine list_sumZ_le ((allTuples k n).filter failPred) _ _ fun S hS => ?_
    rcases List.mem_filter.mp hS with ⟨hmem, hfail⟩
    exact hcheb_pt S hmem hfail
  have hub :
      sumTuplesZ k n (fun S => 4 * (Y S * Y S)) ≤
        (m : Int) * ((N ^ k : Nat) : Int) * ((N : Int) * (N : Int)) := by
    dsimp only [sumTuplesZ]
    rw [list_sumZ_mul_left]
    dsimp only [sumTuplesZ] at hvar
    rw [hvar]
    have hcoeff_nn : (0 : Int) ≤ (m : Int) * ((N ^ k : Nat) : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg _)
    have h1 :
        4 * ((m : Int) * ((N ^ k : Nat) : Int) * (a : Int) * ((N : Int) - (a : Int))) =
          ((m : Int) * ((N ^ k : Nat) : Int)) * (4 * (a : Int) * ((N : Int) - (a : Int))) := by
      set c : Int := (m : Int) * ((N ^ k : Nat) : Int)
      calc 4 * (c * (a : Int) * ((N : Int) - (a : Int)))
          = (4 * (c * (a : Int))) * ((N : Int) - (a : Int)) := (Int.mul_assoc _ _ _).symm
        _ = ((4 * c) * (a : Int)) * ((N : Int) - (a : Int)) := by rw [← Int.mul_assoc 4 c]
        _ = ((c * 4) * (a : Int)) * ((N : Int) - (a : Int)) := by rw [Int.mul_comm 4 c]
        _ = (c * (4 * (a : Int))) * ((N : Int) - (a : Int)) := by rw [Int.mul_assoc c 4]
        _ = c * (4 * (a : Int) * ((N : Int) - (a : Int))) := Int.mul_assoc _ _ _
    rw [h1]
    exact Int.mul_le_mul_of_nonneg_left h4a hcoeff_nn
  have hcomb_int :
      ((countTuples k n failPred * (m * Δ) * (m * Δ) : Nat) : Int) ≤
        ((m * (N ^ k * (N * N)) : Nat) : Int) := by
    have h1 := Int.le_trans hlb (Int.le_trans hfilt_le hub)
    have hL :
        (countTuples k n failPred : Int) * (((m * Δ : Nat) : Int) * ((m * Δ : Nat) : Int)) =
          ((countTuples k n failPred * (m * Δ) * (m * Δ) : Nat) : Int) := by
      simp only [Nat.cast_mul, Int.mul_assoc]
    have hR :
        (m : Int) * ((N ^ k : Nat) : Int) * ((N : Int) * (N : Int)) =
          ((m * (N ^ k * (N * N)) : Nat) : Int) := by
      simp only [Nat.cast_mul, Int.mul_assoc]
    rw [← hL, ← hR]
    exact h1
  have hcomb_nat : countTuples k n failPred * (m * Δ) * (m * Δ) ≤ m * (N ^ k * (N * N)) :=
    Int.ofNat_le.mp hcomb_int
  have hrew_l : countTuples k n failPred * (m * Δ) * (m * Δ) =
      m * (countTuples k n failPred * m * (Δ * Δ)) := by
    calc
      countTuples k n failPred * (m * Δ) * (m * Δ)
        = (countTuples k n failPred * m) * (Δ * (m * Δ)) := by
            rw [← Nat.mul_assoc (countTuples k n failPred) m Δ,
              Nat.mul_assoc (countTuples k n failPred * m)]
      _ = (countTuples k n failPred * m) * (m * (Δ * Δ)) := by
            rw [Nat.mul_left_comm Δ m Δ]
      _ = m * (countTuples k n failPred * m * (Δ * Δ)) := by
            rw [Nat.mul_left_comm]
  rw [hrew_l] at hcomb_nat
  have hcancel : countTuples k n failPred * m * (Δ * Δ) ≤ N ^ k * (N * N) :=
    Nat.le_of_mul_le_mul_left hcomb_nat hm_pos
  have hpow2 : N ^ k * (N * N) = N ^ (k + 2) := by
    rw [Nat.pow_add, Nat.pow_two]
  rwa [hpow2] at hcancel

private theorem count_any_fin_le_sum {α : Type} (L : List α) (n : Nat) (p : Fin n → α → Bool) :
    (L.filter fun x => (List.finRange n).any fun i => p i x).length ≤
      ((List.finRange n).map fun i => (L.filter fun x => p i x).length).sum := by
  induction L with
  | nil =>
      simp only [List.filter_nil, List.length_nil]
      exact Nat.zero_le _
  | cons x xs ih =>
      simp only [List.filter_cons]
      have hstep :
          ((List.finRange n).map fun i =>
              (if p i x = true then x :: xs.filter fun y => p i y
               else xs.filter fun y => p i y).length).sum =
          ((List.finRange n).map fun i => if p i x = true then 1 else 0).sum +
          ((List.finRange n).map fun i => (xs.filter fun y => p i y).length).sum := by
        clear * - n p x xs
        induction List.finRange n with
        | nil => rfl
        | cons i is ih2 =>
            simp only [List.map_cons, List.sum_cons, ih2]
            cases p i x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      rw [hstep]
      cases hany : (List.finRange n).any fun i => p i x
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.length_cons]
        rcases List.any_eq_true.mp hany with ⟨i0, hi0_mem, hi0_true⟩
        have hge1 : 1 ≤ ((List.finRange n).map fun i => if p i x = true then 1 else 0).sum := by
          have hmem : (1 : Nat) ∈ (List.finRange n).map fun i => if p i x = true then 1 else 0 :=
            List.mem_map.mpr ⟨i0, hi0_mem, by simp [hi0_true]⟩
          exact List.le_sum_of_mem hmem
        omega

/-- **Goldreich–Levin Pairwise-Independent List Recovery — Choice-Free Integer Core
(`glReconstruct_list_recovery_nat`, `[propext, Quot.sound]`):**
Whenever `1 ≤ k`, `2^n < 2 * a` (where `a = countVecs n (fun r => A r == glPred x r)`), and
`2 * n * (2^n)^2 ≤ (2^k - 1) * (2 * a - 2^n)^2`, the explicit reconstruction list
`glReconstruct A k S` contains `x` for at least half of all `(2^n)^k` basis matrices `S`. -/
theorem glReconstruct_list_recovery_nat {k n : Nat} (hk : 1 ≤ k)
    (A : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (hadv : 2 ^ n < 2 * countVecs n (fun r => A r == glPred x r))
    (hsamples :
      2 * n * (2 ^ n * 2 ^ n) ≤
        (2 ^ k - 1) *
          ((2 * countVecs n (fun r => A r == glPred x r) - 2 ^ n) *
           (2 * countVecs n (fun r => A r == glPred x r) - 2 ^ n))) :
    (2 ^ n) ^ k ≤ 2 * countTuples k n (fun S => (glReconstruct A k S).any fun y => vecEqb y x) := by
  set a := countVecs n (fun r => A r == glPred x r)
  set Δ := 2 * a - 2 ^ n
  set N := 2 ^ n
  set m := 2 ^ k - 1
  let failAll : (Fin k → Fin n → Bool) → Bool :=
    fun S => (List.finRange n).any fun i => glRecoverBit A S (fun j => glPred x (S j)) i != x i
  have hfail_ub : countTuples k n failAll * m * (Δ * Δ) ≤ n * N ^ (k + 2) := by
    have hunion := count_any_fin_le_sum (allTuples k n) n
      (fun i S => glRecoverBit A S (fun j => glPred x (S j)) i != x i)
    have hmul := Nat.mul_le_mul_right (m * (Δ * Δ)) hunion
    rw [Nat.mul_assoc]
    have hdist :
        ∀ (L : List (Fin n)) (g : Fin n → Nat) (c : Nat),
          (L.map g).sum * c = (L.map fun i => g i * c).sum := by
      intro L g c
      induction L with
      | nil => simp
      | cons i is ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]
    rw [hdist] at hmul
    have hsum_le :
        ((List.finRange n).map fun i =>
          ((allTuples k n).filter fun S =>
            glRecoverBit A S (fun j => glPred x (S j)) i != x i).length * (m * (Δ * Δ))).sum ≤
        ((List.finRange n).map fun _ => N ^ (k + 2)).sum := by
      clear hmul hunion
      have hle_list : ∀ (L : List (Fin n)) (f₁ f₂ : Fin n → Nat),
          (∀ i, f₁ i ≤ f₂ i) → (L.map f₁).sum ≤ (L.map f₂).sum := by
        intro L f₁ f₂ h
        induction L with
        | nil => exact Nat.le_refl 0
        | cons i is ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (h i) ih
      refine hle_list (List.finRange n) _ _ fun i => ?_
      have hbit := glReconstruct_single_bit_error_bound hk A x i hadv
      dsimp only [countTuples] at hbit
      rw [← Nat.mul_assoc]
      exact hbit
    have hconst : ((List.finRange n).map fun _ => N ^ (k + 2)).sum = n * N ^ (k + 2) := by
      have hgen : ∀ (L : List (Fin n)) (c : Nat), (L.map fun _ => c).sum = L.length * c := by
        intro L c
        induction L with
        | nil => simp
        | cons _ is ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega
      rw [hgen, List.length_finRange]
    exact Nat.le_trans hmul (hconst ▸ hsum_le)
  have h2fail_le : 2 * countTuples k n failAll ≤ N ^ k := by
    cases n with
    | zero =>
        have hf0 : countTuples k 0 failAll = 0 := by
          dsimp only [countTuples, failAll]
          simp [List.finRange_zero]
        rw [hf0]; exact Nat.zero_le _
    | succ n' =>
        have hpos_rhs : 0 < (n' + 1) * (N * N) :=
          Nat.mul_pos (Nat.succ_pos n') (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
        have h1 :
            (2 * countTuples k (n' + 1) failAll) * ((n' + 1) * (N * N)) ≤
              countTuples k (n' + 1) failAll * (m * (Δ * Δ)) := by
          calc
            (2 * countTuples k (n' + 1) failAll) * ((n' + 1) * (N * N))
              = countTuples k (n' + 1) failAll * (2 * (n' + 1) * (N * N)) := by
                  rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_assoc]
            _ ≤ countTuples k (n' + 1) failAll * (m * (Δ * Δ)) :=
                  Nat.mul_le_mul_left _ hsamples
        have h2 : countTuples k (n' + 1) failAll * (m * (Δ * Δ)) ≤ N ^ k * ((n' + 1) * (N * N)) := by
          rw [← Nat.mul_assoc]
          have hpow : (n' + 1) * N ^ (k + 2) = N ^ k * ((n' + 1) * (N * N)) := by
            rw [Nat.pow_add, Nat.pow_two, Nat.mul_left_comm]
          exact hpow ▸ hfail_ub
        exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) hpos_rhs
  have hpart := list_filter_count_add_not (allTuples k n) failAll
  rw [allTuples_length] at hpart
  have hsucc_ge :
      ((allTuples k n).filter fun S => !failAll S).length ≤
        countTuples k n (fun S => (glReconstruct A k S).any fun y => vecEqb y x) := by
    dsimp only [countTuples]
    have hmono : ∀ (L : List (Fin k → Fin n → Bool)) (p q : (Fin k → Fin n → Bool) → Bool),
        (∀ S, p S = true → q S = true) → (L.filter p).length ≤ (L.filter q).length := by
      intro L p q h
      induction L with
      | nil => exact Nat.le_refl 0
      | cons S Ss ih =>
          simp only [List.filter_cons]
          cases hp : p S
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases q S <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
          · simp only [↓reduceIte, h S hp, List.length_cons]; omega
    refine hmono (allTuples k n) _ _ fun S hnot_fail => ?_
    have hfail_f : failAll S = false := by
      cases h : failAll S
      · rfl
      · rw [h] at hnot_fail; cases hnot_fail
    have hrec_eq : glRecoverFromGuess A S (fun j => glPred x (S j)) = x := by
      funext i
      dsimp only [glRecoverFromGuess]
      cases h1 : glRecoverBit A S (fun j => glPred x (S j)) i <;> cases h2 : x i
      · rfl
      · exfalso
        have htrue : (glRecoverBit A S (fun j => glPred x (S j)) i != x i) = true := by
          rw [h1, h2]; rfl
        have hany : failAll S = true := List.any_eq_true.mpr ⟨i, List.mem_finRange i, htrue⟩
        rw [hany] at hfail_f; cases hfail_f
      · exfalso
        have htrue : (glRecoverBit A S (fun j => glPred x (S j)) i != x i) = true := by
          rw [h1, h2]; rfl
        have hany : failAll S = true := List.any_eq_true.mpr ⟨i, List.mem_finRange i, htrue⟩
        rw [hany] at hfail_f; cases hfail_f
      · rfl
    refine List.any_eq_true.mpr ⟨glRecoverFromGuess A S (fun j => glPred x (S j)), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨fun j => glPred x (S j), mem_allVecs _, rfl⟩
    · exact (vecEqb_eq_true_iff _ _).mpr hrec_eq
  change 2 * ((allTuples k n).filter failAll).length ≤ (2 ^ n) ^ k at h2fail_le
  dsimp only [N]
  omega

/-- **Goldreich–Levin Pairwise-Independent Reconstruction Theorem (`glReconstruct_list_recovery`):**
If `A : (Fin n → Bool) → Bool` predicts `⟨x, r⟩` with advantage `≥ ε > 0`
(`Pr_r[A r = ⟨x, r⟩] ≥ 1/2 + ε`) and `k ≥ 1` satisfies `2^k - 1 ≥ n / (2 * ε^2)`, then
`glReconstruct A k S` outputs a list of `2^k` candidates containing `x` for at least half of all
`(2^n)^k` basis matrices `S`. -/
theorem glReconstruct_list_recovery {k n : Nat} (hk : 1 ≤ k)
    (A : (Fin n → Bool) → Bool) (x : Fin n → Bool) {ε : ℚ} (hε : 0 < ε)
    (hadv : (1 / 2 + ε) * ((2 ^ n : Nat) : ℚ) ≤
      (countVecs n (fun r => A r == glPred x r) : ℚ))
    (hsamples : (n : ℚ) / (2 * ε * ε) ≤ ((2 ^ k - 1 : Nat) : ℚ)) :
    (1 / 2 : ℚ) * (((2 ^ n) ^ k : Nat) : ℚ) ≤
      (countTuples k n (fun S => decide (x ∈ glReconstruct A k S)) : ℚ) := by
  have h2n_pos : (0 : ℚ) < ((2 ^ n : Nat) : ℚ) := by
    exact_mod_cast Nat.pow_pos (show 0 < 2 by decide) (n := n)
  have hadv_nat : 2 ^ n < 2 * countVecs n (fun r => A r == glPred x r) := by
    have hlt_q : ((2 ^ n : Nat) : ℚ) < 2 * (countVecs n (fun r => A r == glPred x r) : ℚ) := by
      nlinarith
    exact_mod_cast hlt_q
  have hΔ_ge : 2 * ε * ((2 ^ n : Nat) : ℚ) ≤
      ((2 * countVecs n (fun r => A r == glPred x r) - 2 ^ n : Nat) : ℚ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hadv_nat)]
    push_cast at hadv ⊢
    linarith
  have hsamples_nat :
      2 * n * (2 ^ n * 2 ^ n) ≤
        (2 ^ k - 1) *
          ((2 * countVecs n (fun r => A r == glPred x r) - 2 ^ n) *
           (2 * countVecs n (fun r => A r == glPred x r) - 2 ^ n)) := by
    have h2ε_nn : 0 ≤ 2 * ε * ((2 ^ n : Nat) : ℚ) := by positivity
    have hΔ2_ge :
        (2 * ε * ((2 ^ n : Nat) : ℚ)) * (2 * ε * ((2 ^ n : Nat) : ℚ)) ≤
          ((2 * countVecs n (fun r => A r == glPred x r) - 2 ^ n : Nat) : ℚ) *
          ((2 * countVecs n (fun r => A r == glPred x r) - 2 ^ n : Nat) : ℚ) :=
      mul_le_mul hΔ_ge hΔ_ge h2ε_nn (le_trans h2ε_nn hΔ_ge)
    have hm_mul : (n : ℚ) ≤ ((2 ^ k - 1 : Nat) : ℚ) * (2 * ε * ε) :=
      (div_le_iff₀ (by positivity)).mp hsamples
    have hq_le :
        2 * (n : ℚ) * (((2 ^ n : Nat) : ℚ) * ((2 ^ n : Nat) : ℚ)) ≤
          ((2 ^ k - 1 : Nat) : ℚ) *
            (((2 * countVecs n (fun r => A r == glPred x r) - 2 ^ n : Nat) : ℚ) *
             ((2 * countVecs n (fun r => A r == glPred x r) - 2 ^ n : Nat) : ℚ)) := by
      have h1 :
          2 * (n : ℚ) * (((2 ^ n : Nat) : ℚ) * ((2 ^ n : Nat) : ℚ)) ≤
            ((2 ^ k - 1 : Nat) : ℚ) *
              ((2 * ε * ((2 ^ n : Nat) : ℚ)) * (2 * ε * ((2 ^ n : Nat) : ℚ))) := by
        have hstep :=
          mul_le_mul_of_nonneg_right hm_mul
            (show (0 : ℚ) ≤ 2 * (((2 ^ n : Nat) : ℚ) * ((2 ^ n : Nat) : ℚ)) by positivity)
        linarith
      have h2 := mul_le_mul_of_nonneg_left hΔ2_ge (Nat.cast_nonneg (2 ^ k - 1))
      linarith
    exact_mod_cast hq_le
  have hcore := glReconstruct_list_recovery_nat hk A x hadv_nat hsamples_nat
  have heq_cnt :
      countTuples k n (fun S => (glReconstruct A k S).any fun y => vecEqb y x) =
        countTuples k n (fun S => decide (x ∈ glReconstruct A k S)) := by
    dsimp only [countTuples]
    congr 1
    refine List.filter_congr fun S _ => ?_
    cases h : (glReconstruct A k S).any fun y => vecEqb y x
    · symm; refine decide_eq_false fun hmem => ?_
      have ht : ((glReconstruct A k S).any fun y => vecEqb y x) = true :=
        List.any_eq_true.mpr ⟨x, hmem, (vecEqb_eq_true_iff x x).mpr rfl⟩
      rw [h] at ht; cases ht
    · symm; refine decide_eq_true ?_
      rcases List.any_eq_true.mp h with ⟨y, hy_mem, hy_eq⟩
      rwa [(vecEqb_eq_true_iff y x).mp hy_eq] at hy_mem
  rw [heq_cnt] at hcore
  have hq : (((2 ^ n) ^ k : Nat) : ℚ) ≤
      2 * (countTuples k n (fun S => decide (x ∈ glReconstruct A k S)) : ℚ) := by
    exact_mod_cast hcore
  linarith

end GoldreichLevinReconstruct

/-! ## Section 3: Unified Hardness-Amplification Synthesis -/

section UnifiedSynthesis

/-- **Unified Hardness-Amplification Synthesis (`hardness_amplification_synthesis`):**
Combines all three pillars of average-case hardness amplification with explicit polynomial circuit-
size, sample-size, and query-complexity tradeoffs:
1. **Impagliazzo Hardcore Measure (`impagliazzo_hardcore_measure_exists`):** From mild hardness of
   `f : (Fin n → Bool) → Bool` against size `majorityCircuitSizeBound (impagliazzoRounds ε δ) s`,
   constructs a `δ`-dense `(s, ε)`-hardcore measure `μ`.
2. **Impagliazzo Hardcore Set (`impagliazzo_hardcore_set_exists`):** Under the sharpened hardness
   parameter `ε' = 1 / (4 * hardcoreSetScale ε)` and `HardcoreSetSampleCondition n s δ ε`,
   extracts a hardcore subset `H` of density `≥ δ / 2`.
3. **Yao's XOR Lemma (`yao_xor_lemma`):** Every well-formed `(k * n)`-input `B2Circuit` of size
   `≤ s` agrees with `xorFold f` on at most `(1 / 2 + (1 - δ)^k + ε) * (2^n)^k` inputs.
4. **Goldreich–Levin Hardcore Bit (`parseval_identity`, `goldreich_levin_list_decoding`,
   `glReconstruct_list_recovery`):** For any predictor `A : (Fin m → Bool) → Bool` with advantage
   `≥ ε_gl > 0` on `glPred x`, `x` belongs to `glHeavyList A ε_gl` of size `≤ 1 / (4 * ε_gl^2)`,
   and pairwise-independent reconstruction `glReconstruct A k_gl S` (`2^k_gl` candidates,
   `2^k_gl - 1` queries per bit) recovers `x` on at least half of all `(2^m)^k_gl` basis matrices. -/
theorem hardness_amplification_synthesis
    {n k s : Nat} {f : (Fin n → Bool) → Bool} {δ ε : ℚ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hhard_meas : IsMildlyHardB2 f (majorityCircuitSizeBound (impagliazzoRounds ε δ) s) δ)
    (hhard_set : IsMildlyHardB2 f
      (majorityCircuitSizeBound
        (impagliazzoRounds (1 / (4 * (hardcoreSetScale ε : ℚ))) δ) s) δ)
    (hsample : HardcoreSetSampleCondition n s δ ε)
    {m k_gl : Nat} (hk_gl : 1 ≤ k_gl)
    (A : (Fin m → Bool) → Bool) (x : Fin m → Bool) {ε_gl : ℚ} (hε_gl : 0 < ε_gl)
    (hadv_gl : (1 / 2 + ε_gl) * ((2 ^ m : Nat) : ℚ) ≤
      (countVecs m (fun r => A r == glPred x r) : ℚ))
    (hsamples_gl : (m : ℚ) / (2 * ε_gl * ε_gl) ≤ ((2 ^ k_gl - 1 : Nat) : ℚ)) :
    (∃ μ : (Fin n → Bool) → ℚ, IsDenseMeasure μ δ ∧ IsHardcoreMeasure f μ s ε) ∧
    (∃ H : (Fin n → Bool) → Bool, IsHardcoreSet f H s δ ε) ∧
    (∀ C : B2Circuit, C.WellFormed → C.varCount = k * n → C.size ≤ s →
      (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = xorFold f xs)) : ℚ) ≤
        (1 / 2 + (1 - δ) ^ k + ε) * (((2 ^ n) ^ k : Nat) : ℚ)) ∧
    (((glHeavyList A ε_gl).length : ℚ) ≤ 1 / (4 * ε_gl * ε_gl) ∧
      x ∈ glHeavyList A ε_gl ∧
      (1 / 2 : ℚ) * (((2 ^ m) ^ k_gl : Nat) : ℚ) ≤
        (countTuples k_gl m (fun S => decide (x ∈ glReconstruct A k_gl S)) : ℚ)) := by
  have hmeas := impagliazzo_hardcore_measure_exists hδ0 hδ1 hε0 hhard_meas
  have hset := impagliazzo_hardcore_set_exists hδ0 hδ1 hε0 hhard_set hsample
  have hgl_list := goldreich_levin_list_decoding A hε_gl
  have hx_abs :
      ε_gl ≤ |(countVecs m (fun r => A r == glPred x r) : ℚ) / ((2 ^ m : Nat) : ℚ) - 1 / 2| := by
    have h2m_pos : (0 : ℚ) < ((2 ^ m : Nat) : ℚ) := by
      exact_mod_cast Nat.pow_pos (show 0 < 2 by decide) (n := m)
    have hdiv : 1 / 2 + ε_gl ≤ (countVecs m (fun r => A r == glPred x r) : ℚ) / ((2 ^ m : Nat) : ℚ) :=
      (le_div_iff₀ h2m_pos).mpr hadv_gl
    have hge : ε_gl ≤ (countVecs m (fun r => A r == glPred x r) : ℚ) / ((2 ^ m : Nat) : ℚ) - 1 / 2 := by
      linarith
    exact le_trans hge (le_abs_self _)
  refine ⟨hmeas, hset, ?_, hgl_list.1, hgl_list.2 x hx_abs,
    glReconstruct_list_recovery hk_gl A x hε_gl hadv_gl hsamples_gl⟩
  intro C hC_wf hC_vc hC_sz
  exact yao_xor_lemma hδ0 hδ1 hε0 hhard_meas hC_wf hC_vc hC_sz

end UnifiedSynthesis

end PNP.YaoXORAndImpagliazzoHardcore

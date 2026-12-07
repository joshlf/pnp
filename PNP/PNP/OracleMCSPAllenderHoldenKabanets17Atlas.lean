/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AHK17OracleCircuitAndMCSPCore
import PNP.AHK17SuccinctLogspaceLiftingCore
import PNP.AHK17NonCompletenessAndZPPTheorem
import PNP.WindowCollapseAndMetaComplexity
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Minimum Oracle Circuit Size Problem Atlas (Allender–Holden–Kabanets 2017)

This module completes the formalization of Eric Allender, Dhiraj Holden, and Valentine Kabanets,
*"The Minimum Oracle Circuit Size Problem"*, *Computational Complexity* **26**(2):469–496
(2017; online 2016), `doi:10.1007/s00037-016-0124-0`, and links its meta-complexity theorems to
five public modules in `PNP`.

## Main Results

1. **Exponential-Time Padding Translation and Conditional `NP` Collapse (`nexp_pad_in_np`,
   `ahk17_np_logspace_mcsp_any_oracle_implies_nexp_in_pspace`,
   `ahk17_np_logspace_mcsp_qbf_implies_nexp_in_pspace`):** Any language in `InNEXP` pads to a
   language in `InNP` via `paddedLang L c k`. Consequently, if every `InNP` language reduces to
   `OracleMCSP qbfOracle` (or `OracleMCSP A` for any `PolyOracleComplete` `A ∈ PSPACE`) under
   logspace many-one reductions `LogspaceManyOneRed`, then `InNEXP ⊆ InPSPACE`.
2. **Non-Uniform and Zero-Error Escape Contrast (`ahk17_pspace_in_ppoly_mcsp_qbf`,
   `ahk17_pspace_reduces_non_succinct_to_mcsp_qbf`):** Every `InPSPACE` language admits
   polynomial-size single-oracle-gate `qbfOracle` circuits on every slice, and a single query to
   `OracleMCSP qbfOracle` on a uniform `m`-bit truth table certifies `qbfOracle`-incompressibility
   with zero error and probability at least `3/4`, isolating uniform succinctness of `≤_m^L` as
   the barrier behind `ahk17_mcsp_qbf_not_logspace_complete_for_pspace`.
3. **Concrete `m = 2` and `XOR_2` `decide` Witnesses:** Exact oracle-free (`size = 7`) vs.
   single-oracle-gate (`size = 5`) circuits for `XOR_2`, plus an exhaustive kernel-checked check
   over all `16` two-bit truth tables within `trivialSize 2 = 26`.
4. **Five Public `PNP` Bridges and Unified Atlas Capstone (`ahk17_oracle_mcsp_grand_atlas`):**
   Bridges into `PNP.WindowCollapseAndMetaComplexity`, `PNP.SelfReduciblePSPACE`,
   `PNP.CKSAPTimeEqPSPACETheorem`, `PNP.FiniteAutomata`, and `PNP.GrandBarrierSynthesis`.
-/

set_option autoImplicit false

namespace PNP.OracleMCSPAllenderHoldenKabanets17Atlas

open PNP.AHK17OracleCircuitAndMCSPCore
open PNP.AHK17SuccinctLogspaceLiftingCore
open PNP.AHK17NonCompletenessAndZPPTheorem

/-! ## Section 1: Timed Combinators, `NEXP` Padding, and Flagship Theorem 2 -/

/-- Unary-operator combinator for `EvalTimed`. -/
private theorem evalTimed_pUn {B T : Nat} {op : SpaceBinOp} {p : SpaceProg} {orc : BitOracle}
    {arg a : Nat} (ha : Nat.size arg ≤ B) (hp : EvalTimed B T p orc arg a)
    (hr_sz : Nat.size (evalBinOp op a) ≤ B) :
    EvalTimed B (T + 2) (pUn op p) orc arg (evalBinOp op a) := by
  unfold pUn
  rcases hp with ⟨t, ht, hle⟩
  have ha_sz : Nat.size a ≤ B := evalST_ok_size_le _ _ _ _ _ ht
  have hop : EvalTimed B 1 (.binOp op) orc a (evalBinOp op a) := by
    refine ⟨1, ?_, le_refl _⟩; rw [evalST_eq]; simp [evalSTInner, ha_sz, hr_sz]
  exact evalTimed_comp ha ⟨t, ht, hle⟩ hop

/-- Timed addition combinator. -/
private theorem evalTimed_pAdd {B T₁ T₂ : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalTimed B T₁ p orc arg a) (hq : EvalTimed B T₂ q orc arg b)
    (h1 : Nat.size (Nat.pair a b) ≤ B) (h2 : Nat.size (a + b) ≤ B) :
    EvalTimed B (T₁ + T₂ + 3) (pAdd p q) orc arg (a + b) := by
  simpa [pAdd, evalBinOp, Nat.unpair_pair] using
    evalTimed_pBin (op := .add) ha hp hq h1 (by simpa [evalBinOp, Nat.unpair_pair] using h2)

/-- Timed subtraction combinator. -/
private theorem evalTimed_pSub {B T₁ T₂ : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalTimed B T₁ p orc arg a) (hq : EvalTimed B T₂ q orc arg b)
    (h1 : Nat.size (Nat.pair a b) ≤ B) (h2 : Nat.size (a - b) ≤ B) :
    EvalTimed B (T₁ + T₂ + 3) (pSub p q) orc arg (a - b) := by
  simpa [pSub, evalBinOp, Nat.unpair_pair] using
    evalTimed_pBin (op := .sub) ha hp hq h1 (by simpa [evalBinOp, Nat.unpair_pair] using h2)

/-- Timed multiplication combinator. -/
private theorem evalTimed_pMul {B T₁ T₂ : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalTimed B T₁ p orc arg a) (hq : EvalTimed B T₂ q orc arg b)
    (h1 : Nat.size (Nat.pair a b) ≤ B) (h2 : Nat.size (a * b) ≤ B) :
    EvalTimed B (T₁ + T₂ + 3) (pMul p q) orc arg (a * b) := by
  simpa [pMul, evalBinOp, Nat.unpair_pair] using
    evalTimed_pBin (op := .mul) ha hp hq h1 (by simpa [evalBinOp, Nat.unpair_pair] using h2)

/-- Timed division combinator. -/
private theorem evalTimed_pDiv {B T₁ T₂ : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalTimed B T₁ p orc arg a) (hq : EvalTimed B T₂ q orc arg b)
    (h1 : Nat.size (Nat.pair a b) ≤ B) (h2 : Nat.size (a / b) ≤ B) :
    EvalTimed B (T₁ + T₂ + 3) (pDiv p q) orc arg (a / b) := by
  simpa [pDiv, evalBinOp, Nat.unpair_pair] using
    evalTimed_pBin (op := .div) ha hp hq h1 (by simpa [evalBinOp, Nat.unpair_pair] using h2)

/-- Timed equality-indicator combinator. -/
private theorem evalTimed_pEq {B T₁ T₂ : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalTimed B T₁ p orc arg a) (hq : EvalTimed B T₂ q orc arg b)
    (h1 : Nat.size (Nat.pair a b) ≤ B) (hB : 1 ≤ B) :
    EvalTimed B (T₁ + T₂ + 3) (pEq p q) orc arg (if a == b then 1 else 0) := by
  have h2 : Nat.size (if a == b then 1 else 0) ≤ B := by
    cases a == b
    · simp
    · simp only [↓reduceIte, show Nat.size 1 = 1 by decide]; exact hB
  simpa [pEq, evalBinOp, Nat.unpair_pair] using
    evalTimed_pBin (op := .eq) ha hp hq h1 (by simpa [evalBinOp, Nat.unpair_pair] using h2)

/-- Timed strict-order-indicator combinator. -/
private theorem evalTimed_pLt {B T₁ T₂ : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalTimed B T₁ p orc arg a) (hq : EvalTimed B T₂ q orc arg b)
    (h1 : Nat.size (Nat.pair a b) ≤ B) (hB : 1 ≤ B) :
    EvalTimed B (T₁ + T₂ + 3) (pLt p q) orc arg (if a < b then 1 else 0) := by
  have h2 : Nat.size (if a < b then 1 else 0) ≤ B := by
    by_cases h : a < b
    · simp only [h, ↓reduceIte, show Nat.size 1 = 1 by decide]; exact hB
    · simp [h]
  simpa [pLt, evalBinOp, Nat.unpair_pair] using
    evalTimed_pBin (op := .lt) ha hp hq h1 (by simpa [evalBinOp, Nat.unpair_pair] using h2)

/-- Timed power-of-two combinator. -/
private theorem evalTimed_pPow2 {B T : Nat} {p : SpaceProg} {orc : BitOracle} {arg a : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalTimed B T p orc arg a) (h2 : a + 1 ≤ B) :
    EvalTimed B (T + 2) (pPow2 p) orc arg (2 ^ a) := by
  simpa [pPow2, evalBinOp] using
    evalTimed_pUn (op := .pow2) ha hp (by simpa [evalBinOp, size_two_pow] using h2)

/-- Timed general exponentiation combinator. -/
private theorem evalTimed_pPow {B T₁ T₂ : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalTimed B T₁ p orc arg a) (hq : EvalTimed B T₂ q orc arg b)
    (h1 : Nat.size (Nat.pair a b) ≤ B) (h2 : Nat.size (a ^ b) ≤ B) :
    EvalTimed B (T₁ + T₂ + 3) (pPow p q) orc arg (a ^ b) := by
  simpa [pPow, evalBinOp, Nat.unpair_pair] using
    evalTimed_pBin (op := .pow) ha hp hq h1 (by simpa [evalBinOp, Nat.unpair_pair] using h2)

/-- Timed bounded scan for leading `true` bits of `u` up to cap `K ≤ u.length`: running
`leadingOnesFromStepProg` for `K` iterations starting from offset `0` returns
`min (leadingOnesCount u) K` in at most `48 * K + 1` steps. -/
private theorem leadingOnesCapLoop_timed {B : Nat} (u : Word) (K : Nat) (hK : K ≤ u.length)
    (hB : 16 * Nat.size u.length + 32 ≤ B) :
    EvalTimed B (48 * K + 1) (.loop leadingOnesFromStepProg) (wordOracle u)
      (Nat.pair K (Nat.pair 0 (Nat.pair 0 0)))
      (if K ≤ min (leadingOnesCount u) K
        then Nat.pair 0 (Nat.pair 0 K)
        else Nat.pair 0 (Nat.pair 1 (min (leadingOnesCount u) K))) := by
  let L := min (leadingOnesCount u) K
  let seq : Nat → Nat := fun k =>
    if k ≤ L then Nat.pair 0 (Nat.pair 0 k) else Nat.pair 0 (Nat.pair 1 L)
  have hL_le : L ≤ u.length := le_trans (Nat.min_le_right _ _) hK
  have h1sz : Nat.size 1 = 1 := by decide
  have h0sz : Nat.size 0 = 0 := Nat.size_zero
  have hseq_sz : ∀ k ≤ K, Nat.size (seq k) ≤ 4 * Nat.size u.length + 4 := by
    intro k hk
    dsimp only [seq]
    split_ifs
    · have hk_sz : Nat.size k ≤ Nat.size u.length := Nat.size_le_size (le_trans hk hK)
      have h1 := size_pair_le 0 k
      have h2 := size_pair_le 0 (Nat.pair 0 k)
      omega
    · have hL_sz : Nat.size L ≤ Nat.size u.length := Nat.size_le_size hL_le
      have h1 := size_pair_le 1 L
      have h2 := size_pair_le 0 (Nat.pair 1 L)
      omega
  have h0_eq : seq 0 = Nat.pair 0 (Nat.pair 0 0) := by simp [seq]
  rw [← h0_eq]
  apply evalTimed_mono (T₁ := K * (47 + 1) + 1) (by omega)
  apply evalTimed_loop (Cstep := 47) K seq
  · have hK_sz : Nat.size K ≤ Nat.size u.length := Nat.size_le_size hK
    have h0 := hseq_sz 0 (Nat.zero_le K)
    have hp := size_pair_le K (seq 0)
    omega
  · intro k hk; have := hseq_sz k hk; omega
  · intro k hk
    have hk_sz : Nat.size k ≤ Nat.size u.length := Nat.size_le_size (le_trans (le_of_lt hk) hK)
    have hsk := hseq_sz k (le_of_lt hk)
    have harg : Nat.size (Nat.pair k (seq k)) ≤ B := by
      have hp := size_pair_le k (seq k); omega
    refine ⟨harg, ?_⟩
    let argk := Nat.pair k (seq k)
    have hidx : EvalTimed B 1 .fst (wordOracle u) argk k := by
      simpa [argk, Nat.unpair_pair] using evalTimed_fst _ argk harg
    have hst : EvalTimed B 1 .snd (wordOracle u) argk (seq k) := by
      simpa [argk, Nat.unpair_pair] using evalTimed_snd _ argk harg
    unfold leadingOnesFromStepProg
    by_cases hkL : k ≤ L
    · have hseqk : seq k = Nat.pair 0 (Nat.pair 0 k) := by simp [seq, hkL]
      have hst' : EvalTimed B 1 .snd (wordOracle u) argk (Nat.pair 0 (Nat.pair 0 k)) := by
        rwa [hseqk] at hst
      have hoff := evalTimed_projFst harg hst'
      have hrest := evalTimed_projSnd harg hst'
      have hdone := evalTimed_projFst harg hrest
      have hcnt := evalTimed_projSnd harg hrest
      apply evalTimed_mono (T₁ := 5 + 41 + 1) (by omega)
      apply evalTimed_cond (T₂ := 41) harg hdone
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      have hpos : EvalTimed B 7 (pAdd (.comp .fst .snd) .fst) (wordOracle u) argk k := by
        have h := evalTimed_pAdd harg hoff hidx
          (by have := size_pair_le 0 k; omega) (by simpa using (by omega : Nat.size k ≤ B))
        simpa using h
      have hlen_e : EvalTimed B 1 .inLen (wordOracle u) argk u.length :=
        evalTimed_inLen _ argk harg (by simp only [wordOracle_len]; omega)
      have hinB := evalTimed_pLt harg hpos hlen_e
        (by have := size_pair_le k u.length; omega) (by omega)
      apply evalTimed_mono (T₁ := 11 + 29 + 1) (by omega)
      apply evalTimed_cond (T₂ := 29) harg hinB
      have hku : k < u.length := lt_of_lt_of_le hk hK
      simp only [hku, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
      have hbit := evalTimed_comp harg hpos
        (evalTimed_inBit_word u k (by omega) (by omega))
      apply evalTimed_mono (T₁ := 10 + 18 + 1) (by omega)
      apply evalTimed_cond (T₂ := 18) harg hbit
      by_cases hltL : k < L
      · have htrue : u.getD k false = true :=
          (getD_leadingOnesCount u).1 k (lt_of_lt_of_le hltL (Nat.min_le_left _ _))
        simp only [htrue, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
        have hk1_sz : Nat.size (k + 1) ≤ Nat.size u.length :=
          Nat.size_le_size (le_trans (by omega) hK)
        have hinc := evalTimed_pAdd harg hcnt (evalTimed_const _ argk 1 harg (by omega))
          (by have := size_pair_le k 1; omega) (by omega)
        have hpair1 := evalTimed_pair harg (evalTimed_const _ argk 0 harg (by omega)) hinc
          (by have := size_pair_le 0 (k + 1); omega)
        have hpair2 := evalTimed_pair harg hoff hpair1
          (by have := size_pair_le 0 (k + 1); have := size_pair_le 0 (Nat.pair 0 (k + 1)); omega)
        have hnext : seq (k + 1) = Nat.pair 0 (Nat.pair 0 (k + 1)) := by
          simp [seq, show k + 1 ≤ L by omega]
        rw [hnext]; exact evalTimed_mono (by omega) hpair2
      · have heqL : k = L := by omega
        have hL_eq : leadingOnesCount u = L := by
          have : L < K := by omega
          dsimp only [L] at this ⊢; omega
        have hfalse : u.getD k false = false := by
          rw [heqL, ← hL_eq]
          exact (getD_leadingOnesCount u).2 (by omega)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
        have hpair1 := evalTimed_pair harg (evalTimed_const _ argk 1 harg (by omega)) hcnt
          (by have := size_pair_le 1 k; omega)
        have hpair2 := evalTimed_pair harg hoff hpair1
          (by have := size_pair_le 1 k; have := size_pair_le 0 (Nat.pair 1 k); omega)
        have hnext : seq (k + 1) = Nat.pair 0 (Nat.pair 1 k) := by
          simp [seq, heqL]
        rw [hnext]; exact evalTimed_mono (by omega) hpair2
    · have hseqk : seq k = Nat.pair 0 (Nat.pair 1 L) := by simp [seq, hkL]
      have hst' : EvalTimed B 1 .snd (wordOracle u) argk (Nat.pair 0 (Nat.pair 1 L)) := by
        rwa [hseqk] at hst
      have hrest := evalTimed_projSnd harg hst'
      have hdone := evalTimed_projFst harg hrest
      apply evalTimed_mono (T₁ := 5 + 41 + 1) (by omega)
      apply evalTimed_cond (T₂ := 41) harg hdone
      simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
      have hnext : seq (k + 1) = seq k := by simp [seq, hkL, show ¬ (k + 1 ≤ L) by omega]
      rw [hnext]; exact evalTimed_mono (by omega) hst

/-- Helper: `L ↦ L + cNP * (L + 1) ^ 2 + cNP` is injective on `Nat` for any `cNP`. -/
private theorem padLen_plus_quad_inj (cNP : Nat) {a b : Nat}
    (h : a + (cNP * (a + 1) ^ 2 + cNP) = b + (cNP * (b + 1) ^ 2 + cNP)) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (a + 1) ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : cNP * (a + 1) ^ 2 ≤ cNP * (b + 1) ^ 2 := Nat.mul_le_mul_left cNP this
    omega
  · have : (b + 1) ^ 2 ≤ (a + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : cNP * (b + 1) ^ 2 ≤ cNP * (a + 1) ^ 2 := Nat.mul_le_mul_left cNP this
    omega

/-- Arithmetic helper: `256 * Nat.size m ≤ m` for every `m ≥ 8192`. -/
private theorem mul_256_size_le {m : Nat} (hm : 8192 ≤ m) : 256 * Nat.size m ≤ m := by
  by_cases hs : Nat.size m ≤ 32
  · omega
  · have hge : 33 ≤ Nat.size m := by omega
    have hpow : 2 ^ (Nat.size m - 1) ≤ m := by
      have hm_pos : 0 < m := by omega
      have h1 := Nat.size_le.mp (le_refl (Nat.size m))
      have h2 := Nat.lt_size.mp (show Nat.size m - 1 < Nat.size m by omega)
      exact h2
    have hlin : ∀ k, 33 ≤ k → 256 * k ≤ 2 ^ (k - 1) := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => norm_num
      | succ d ih =>
          have h1 : 33 + (d + 1) - 1 = (33 + d - 1) + 1 := by omega
          rw [h1, pow_succ]
          omega
    exact le_trans (hlin (Nat.size m) hge) hpow

/-- Scaling constant `D` used in `nexp_pad_in_np` to extract `cap = u.length / D`. -/
private def nexpPadD (c k : Nat) : Nat :=
  4096 + 128 * (Nat.size c + Nat.size k + k + 1)

/-- Quadratic time/witness constant `cNP = 2 * nexpPadD c k` for `nexp_pad_in_np`. -/
private def nexpPadC (c k : Nat) : Nat :=
  2 * nexpPadD c k

/-- Program computing `cap = inLen / nexpPadD c k`. -/
private def nexpCapProg (c k : Nat) : SpaceProg :=
  pDiv .inLen (.const (nexpPadD c k))

/-- Program computing `min (leadingOnesCount u) cap`. -/
private def nexpLeadProg (c k : Nat) : SpaceProg :=
  .comp .snd (.comp .snd (.comp (.loop leadingOnesFromStepProg)
    (.pair (nexpCapProg c k) (.const (Nat.pair 0 (Nat.pair 0 0))))))

/-- Virtual-input length program for `nexp_pad_in_np`: `n + P` from `Nat.pair n (Nat.pair P yLen)`. -/
private def nexpLenSubProg : SpaceProg :=
  pAdd .fst (.comp .fst .snd)

/-- Virtual-input bit-oracle program for `nexp_pad_in_np`, mapping `Nat.pair innerArg j` to bit `j`
of `x ++ wNP.take P`. -/
private def nexpBitSubProg : SpaceProg :=
  let nB : SpaceProg := .comp .fst .fst
  let PB : SpaceProg := .comp .fst (.comp .snd .fst)
  let yLenB : SpaceProg := .comp .snd (.comp .snd .fst)
  .cond (pLt .snd nB)
    (.comp .inBit (pAdd (pAdd nB (.const 1)) .snd))
    (.cond (pLt .snd (pAdd nB PB))
      (.comp .inBit (pAdd yLenB (pSub .snd nB)))
      (.const 0))

/-- Quadratic bound program `cNP * (yLen + 1) ^ 2 + cNP` on `innerArg = Nat.pair n (Nat.pair P yLen)`. -/
private def nexpTCandProg (c k : Nat) : SpaceProg :=
  let yLen2 : SpaceProg := .comp .snd .snd
  pAdd (pMul (.const (nexpPadC c k)) (pPow (pAdd yLen2 (.const 1)) (.const 2))) (.const (nexpPadC c k))

/-- Padding-suffix verification program on `innerArg = Nat.pair n (Nat.pair P yLen)`. -/
private def nexpAllOkProg : SpaceProg :=
  let n2 : SpaceProg := .fst
  let P2 : SpaceProg := .comp .fst .snd
  .comp .snd (.comp (.loop allTrueStepProg)
    (.pair P2 (.pair (pAdd (pMul (.const 2) n2) (.const 1)) (.const 1))))

/-- Virtual-input invocation program for `V` on `innerArg = Nat.pair n (Nat.pair P yLen)`. -/
private def nexpRunProg (V : SpaceProg) (c k : Nat) : SpaceProg :=
  .comp (.subInput nexpLenSubProg nexpBitSubProg (.comp V (.const 0)))
    (.pair (pSub (nexpTCandProg c k) (.const 1)) .id)

/-- Stage-2 verifier program checking length consistency, trailing `1`-pad, and executing `V`. -/
private def nexpStage2Prog (V : SpaceProg) (c k : Nat) : SpaceProg :=
  let yLen2 : SpaceProg := .comp .snd .snd
  .cond (pEq (pAdd yLen2 (nexpTCandProg c k)) .inLen)
    (.cond nexpAllOkProg (nexpRunProg V c k) (.const 0))
    (.const 0)

/-- Stage-1 verifier program checking `n < cap`, `E < cap`, `yLenCand < cap`, then calling stage 2. -/
private def nexpStage1Prog (V : SpaceProg) (c k : Nat) : SpaceProg :=
  let eP : SpaceProg := pAdd (pMul (.const c) (pPow (pAdd .fst (.const 1)) (.const k))) (.const c)
  let pP : SpaceProg := pPow2 eP
  let yLenP : SpaceProg := pAdd (pAdd (pMul (.const 2) .fst) (.const 1)) pP
  .cond (pLt .fst .snd)
    (.cond (pLt eP .snd)
      (.cond (pLt yLenP .snd)
        (.comp (nexpStage2Prog V c k) (.pair .fst (.pair pP yLenP)))
        (.const 0))
      (.const 0))
    (.const 0)

/-- Top-level `NP` verifier program for `paddedLang L c k`. -/
private def nexpVerifierProg (V : SpaceProg) (c k : Nat) : SpaceProg :=
  .comp (nexpStage1Prog V c k) (.pair (nexpLeadProg c k) (nexpCapProg c k))

/-- Local bit-indexing helper for `encodePad x P`. -/
private theorem encodePad_getD_local (x : Word) (P j : Nat) :
    (encodePad x P).getD j false =
      if j < x.length then true
      else if j = x.length then false
      else if j < 2 * x.length + 1 then x.getD (j - (x.length + 1)) false
      else if j < 2 * x.length + 1 + P then true
      else false := by
  unfold encodePad unary
  rw [List.append_assoc, List.append_assoc]
  by_cases h1 : j < x.length
  · simp only [h1, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp; omega : j < (List.replicate x.length true).length),
      List.getElem?_replicate, Option.getD_some]
  · simp only [h1, ↓reduceIte]
    have hrep : (List.replicate x.length true).length ≤ j := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hrep]
    simp only [List.length_replicate]
    by_cases h2 : j = x.length
    · subst h2; simp
    · simp only [h2, ↓reduceIte]
      have hpos : 1 ≤ j - x.length := by omega
      rw [List.getElem?_append_right (by simp; omega : ([false] : Word).length ≤ j - x.length)]
      simp only [List.length_singleton]
      have hsub : j - x.length - 1 = j - (x.length + 1) := by omega
      rw [hsub]
      by_cases h3 : j < 2 * x.length + 1
      · simp only [h3, ↓reduceIte, List.getElem?_append_left (by omega : j - (x.length + 1) < x.length)]
        rfl
      · simp only [h3, ↓reduceIte, List.getElem?_append_right (by omega : x.length ≤ j - (x.length + 1))]
        by_cases h4 : j < 2 * x.length + 1 + P
        · simp only [h4, ↓reduceIte, List.getElem?_replicate,
            show j - (x.length + 1) - x.length < P by omega, Option.getD_some]
        · simp only [h4, ↓reduceIte, List.getElem?_replicate,
            show ¬ (j - (x.length + 1) - x.length < P) by omega, Option.getD_none]

/-- Helper proving constant-time correctness of `nexpBitSubProg` for every query index
`Nat.size j ≤ B_body`. -/
private theorem nexpBitSubProg_timed {subB B_body n P : Nat} {y wNP x : Word}
    (hy_eq : y = encodePad x P) (hx_len : x.length = n) (hP_le : P ≤ wNP.length)
    (hsub_ge : 16 * B_body + 64 * Nat.size (y ++ wNP).length + 128 ≤ subB)
    (hn_sz : Nat.size n ≤ Nat.size (y ++ wNP).length)
    (hP_sz : Nat.size P ≤ Nat.size (y ++ wNP).length)
    (hy_sz : Nat.size y.length ≤ Nat.size (y ++ wNP).length)
    (hinner_sz : Nat.size (Nat.pair n (Nat.pair P y.length)) ≤ 4 * Nat.size (y ++ wNP).length + 8) :
    ∀ j, Nat.size j ≤ B_body →
      ∃ vb tb, evalST subB nexpBitSubProg (wordOracle (y ++ wNP))
        (Nat.pair (Nat.pair n (Nat.pair P y.length)) j) = some (vb, tb) ∧
        tb ≤ 48 ∧ (vb ≠ 0 ↔ (x ++ wNP.take P).getD j false = true) := by
  intro j hj
  let u := y ++ wNP
  let X := x ++ wNP.take P
  let innerArg := Nat.pair n (Nat.pair P y.length)
  let aj := Nat.pair innerArg j
  have h1sz : Nat.size 1 = 1 := by decide
  have hy_len : y.length = 2 * n + 1 + P := by rw [hy_eq, encodePad_length, hx_len]
  have hX_len : X.length = n + P := by simp [X, hx_len, hP_le]
  have haj : Nat.size aj ≤ subB := by
    have := size_pair_le innerArg j; dsimp only [aj, innerArg] at this ⊢; omega
  have h1sub : 1 ≤ subB := by omega
  have hfst_j : EvalTimed subB 1 .fst (wordOracle u) aj innerArg := by
    simpa [aj, Nat.unpair_pair] using evalTimed_fst _ aj haj
  have hj_e : EvalTimed subB 1 .snd (wordOracle u) aj j := by
    simpa [aj, Nat.unpair_pair] using evalTimed_snd _ aj haj
  have hnB_e : EvalTimed subB 3 (.comp .fst .fst) (wordOracle u) aj n :=
    evalTimed_projFst haj hfst_j
  have h2_j : EvalTimed subB 3 (.comp .snd .fst) (wordOracle u) aj (Nat.pair P y.length) :=
    evalTimed_projSnd haj hfst_j
  have hPB_e : EvalTimed subB 5 (.comp .fst (.comp .snd .fst)) (wordOracle u) aj P :=
    evalTimed_projFst haj h2_j
  have hyLB_e : EvalTimed subB 5 (.comp .snd (.comp .snd .fst)) (wordOracle u) aj y.length :=
    evalTimed_projSnd haj h2_j
  have hlt1 := evalTimed_pLt haj hj_e hnB_e
    (by have := size_pair_le j n; omega) h1sub
  unfold nexpBitSubProg
  by_cases hjn : j < n
  · have hn1_e := evalTimed_pAdd haj hnB_e (evalTimed_const _ aj 1 haj (by omega))
      (by have := size_pair_le n 1; omega) (by have := size_add_le n 1; omega)
    have hpos_sz : Nat.size (n + 1 + j) ≤ subB := by
      have h1 := size_add_le n 1; have h2 := size_add_le (n + 1) j; omega
    have hpos_e := evalTimed_pAdd haj hn1_e hj_e
      (by have := size_pair_le (n + 1) j; have := size_add_le n 1; omega) hpos_sz
    have hbit_e := evalTimed_comp haj hpos_e
      (evalTimed_inBit_word u (n + 1 + j) hpos_sz h1sub)
    have hres : EvalTimed subB 48
        (.cond (pLt .snd (.comp .fst .fst))
          (.comp .inBit (pAdd (pAdd (.comp .fst .fst) (.const 1)) .snd))
          (.cond (pLt .snd (pAdd (.comp .fst .fst) (.comp .fst (.comp .snd .fst))))
            (.comp .inBit (pAdd (.comp .snd (.comp .snd .fst)) (pSub .snd (.comp .fst .fst))))
            (.const 0)))
        (wordOracle u) aj (if u.getD (n + 1 + j) false then 1 else 0) := by
      apply evalTimed_mono (T₁ := 7 + 16 + 1) (by omega)
      apply evalTimed_cond (T₂ := 16) haj hlt1
      simp only [hjn, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
      exact evalTimed_mono (by omega) hbit_e
    rcases hres with ⟨tb, htb, htb_le⟩
    have hbit_eq : u.getD (n + 1 + j) false = X.getD j false := by
      have hlt_y : n + 1 + j < y.length := by omega
      have h1 : u.getD (n + 1 + j) false = y.getD (n + 1 + j) false := by
        simp only [u, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_y]
      have h2 : y.getD (n + 1 + j) false = x.getD j false := by
        rw [hy_eq, encodePad_getD_local, hx_len]
        have ha : ¬ (n + 1 + j < n) := by omega
        have hb : n + 1 + j ≠ n := by omega
        have hc : n + 1 + j < 2 * n + 1 := by omega
        simp [ha, hb, hc]
      have h3 : X.getD j false = x.getD j false := by
        simp only [X, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : j < x.length)]
      rw [h1, h2, h3]
    exact ⟨_, tb, htb, htb_le, by rw [hbit_eq]; cases X.getD j false <;> simp⟩
  · have hsum_np_e := evalTimed_pAdd haj hnB_e hPB_e
      (by have := size_pair_le n P; omega) (by have := size_add_le n P; omega)
    have hlt2 := evalTimed_pLt haj hj_e hsum_np_e
      (by have := size_pair_le j (n + P); have := size_add_le n P; omega) h1sub
    by_cases hjnP : j < n + P
    · have hsub_sz : Nat.size (j - n) ≤ B_body :=
        le_trans (Nat.size_le_size (Nat.sub_le j n)) hj
      have hsub_e := evalTimed_pSub haj hj_e hnB_e
        (by have := size_pair_le j n; omega) (by omega)
      have hpos_sz : Nat.size (y.length + (j - n)) ≤ subB := by
        have := size_add_le y.length (j - n); omega
      have hpos_e := evalTimed_pAdd haj hyLB_e hsub_e
        (by have := size_pair_le y.length (j - n); omega) hpos_sz
      have hbit_e := evalTimed_comp haj hpos_e
        (evalTimed_inBit_word u (y.length + (j - n)) hpos_sz h1sub)
      have hres : EvalTimed subB 48
          (.cond (pLt .snd (.comp .fst .fst))
            (.comp .inBit (pAdd (pAdd (.comp .fst .fst) (.const 1)) .snd))
            (.cond (pLt .snd (pAdd (.comp .fst .fst) (.comp .fst (.comp .snd .fst))))
              (.comp .inBit (pAdd (.comp .snd (.comp .snd .fst)) (pSub .snd (.comp .fst .fst))))
              (.const 0)))
          (wordOracle u) aj (if u.getD (y.length + (j - n)) false then 1 else 0) := by
        apply evalTimed_mono (T₁ := 7 + 36 + 1) (by omega)
        apply evalTimed_cond (T₂ := 36) haj hlt1
        simp only [hjn, ↓reduceIte, ne_eq, not_true_eq_false]
        apply evalTimed_mono (T₁ := 15 + 20 + 1) (by omega)
        apply evalTimed_cond (T₂ := 20) haj hlt2
        simp only [hjnP, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
        exact evalTimed_mono (by omega) hbit_e
      rcases hres with ⟨tb, htb, htb_le⟩
      have hbit_eq : u.getD (y.length + (j - n)) false = X.getD j false := by
        have h1 : u.getD (y.length + (j - n)) false = wNP.getD (j - n) false := by
          simp only [u, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_add_right y.length (j - n)),
            Nat.add_sub_cancel_left]
        have h2 : X.getD j false = (wNP.take P).getD (j - n) false := by
          simp only [X, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : x.length ≤ j), hx_len]
        have h3 : (wNP.take P).getD (j - n) false = wNP.getD (j - n) false := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
            show j - n < P by omega, ↓reduceIte]
        rw [h1, h2, h3]
      exact ⟨_, tb, htb, htb_le, by rw [hbit_eq]; cases X.getD j false <;> simp⟩
    · have hres : EvalTimed subB 48
          (.cond (pLt .snd (.comp .fst .fst))
            (.comp .inBit (pAdd (pAdd (.comp .fst .fst) (.const 1)) .snd))
            (.cond (pLt .snd (pAdd (.comp .fst .fst) (.comp .fst (.comp .snd .fst))))
              (.comp .inBit (pAdd (.comp .snd (.comp .snd .fst)) (pSub .snd (.comp .fst .fst))))
              (.const 0)))
          (wordOracle u) aj 0 := by
        apply evalTimed_mono (T₁ := 7 + 36 + 1) (by omega)
        apply evalTimed_cond (T₂ := 36) haj hlt1
        simp only [hjn, ↓reduceIte, ne_eq, not_true_eq_false]
        apply evalTimed_mono (T₁ := 15 + 1 + 1) (by omega)
        apply evalTimed_cond (T₂ := 1) haj hlt2
        simp only [hjnP, ↓reduceIte, ne_eq, not_true_eq_false]
        exact evalTimed_const _ aj 0 haj (by simp)
      rcases hres with ⟨tb, htb, htb_le⟩
      have hgf : X.getD j false = false := by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : X.length ≤ j), Option.getD_none]
      exact ⟨0, tb, htb, htb_le, by rw [hgf]; simp⟩

/-- Stage-2 timed specification for `nexpStage2Prog V c k` on `innerArg = Nat.pair n (Nat.pair P yLenCand)`. -/
private theorem nexpStage2Prog_timed {V : SpaceProg} {c k n P yLenCand Tnp cNP uSz : Nat} {y wNP : Word}
    (hcNP_def : cNP = nexpPadC c k)
    (hTnp_def : Tnp = cNP * (y.length + 1) ^ 2 + cNP)
    (huSz_def : uSz = Nat.size (y ++ wNP).length)
    (hTot : ∀ x w : Word, w.length = 2 ^ (c * (x.length + 1) ^ k + c) →
      ∃ v t, evalST (2 ^ (c * (x.length + 1) ^ k + c)) V (wordOracle (x ++ w)) 0 = some (v, t) ∧
        t ≤ 2 ^ (c * (x.length + 1) ^ k + c))
    (hwNP : wNP.length = Tnp)
    (hP_eq : P = 2 ^ (c * (n + 1) ^ k + c))
    (hyC_def : yLenCand = 2 * n + 1 + P)
    (hlu_eq : leadingOnesCount (y ++ wNP) = n)
    (h1T : 1 ≤ Tnp)
    (hTnp_big_u : 128 * uSz + 512 ≤ Tnp)
    (hTnp_ge : 8192 * (y.length + 1) ^ 2 + 8192 ≤ Tnp)
    (hcNP_256 : 256 * Nat.size cNP ≤ cNP)
    (hcNP_le_Tnp : 2 * cNP ≤ Tnp)
    (hn_sz : Nat.size n ≤ uSz)
    (hP_sz_u : Nat.size P ≤ uSz)
    (hyC_sz : Nat.size yLenCand ≤ uSz)
    (hyC1_sz : Nat.size (yLenCand + 1) ≤ uSz)
    (hinner_sz_u : Nat.size (Nat.pair n (Nat.pair P yLenCand)) ≤ 4 * uSz + 8) :
    ∃ v, EvalTimed Tnp (68 * y.length + 210) (nexpStage2Prog V c k)
        (wordOracle (y ++ wNP)) (Nat.pair n (Nat.pair P yLenCand)) v ∧
      (v ≠ 0 ↔
        yLenCand + (cNP * (yLenCand + 1) ^ 2 + cNP) = (y ++ wNP).length ∧
        (∀ i < P, (y ++ wNP).getD (2 * n + 1 + i) false = true) ∧
        ∃ x : Word, y = padFamily c k x ∧
          ∃ v0 t0, evalST (2 ^ (c * (x.length + 1) ^ k + c)) V
            (wordOracle (x ++ wNP.take (2 ^ (c * (x.length + 1) ^ k + c)))) 0 = some (v0, t0) ∧
            v0 ≠ 0) := by
  obtain ⟨u, hu_def⟩ : ∃ u, u = y ++ wNP := ⟨_, rfl⟩
  obtain ⟨innerArg, hinner_def⟩ : ∃ innerArg, innerArg = Nat.pair n (Nat.pair P yLenCand) := ⟨_, rfl⟩
  rw [← hu_def] at huSz_def hlu_eq ⊢
  rw [← hinner_def] at hinner_sz_u ⊢
  have huLen : u.length = y.length + Tnp := by rw [hu_def, List.length_append, hwNP]
  have h1sz : Nat.size 1 = 1 := by decide
  have h2sz : Nat.size 2 = 2 := by decide
  have hinner_sz : Nat.size innerArg ≤ Tnp := by omega
  have hn2_e : EvalTimed Tnp 1 .fst (wordOracle u) innerArg n := by
    rw [hinner_def]
    simpa [Nat.unpair_pair] using
      evalTimed_fst _ (Nat.pair n (Nat.pair P yLenCand)) (by rwa [← hinner_def])
  have hsnd2_e : EvalTimed Tnp 1 .snd (wordOracle u) innerArg (Nat.pair P yLenCand) := by
    rw [hinner_def]
    simpa [Nat.unpair_pair] using
      evalTimed_snd _ (Nat.pair n (Nat.pair P yLenCand)) (by rwa [← hinner_def])
  have hP2_e : EvalTimed Tnp 3 (.comp .fst .snd) (wordOracle u) innerArg P :=
    evalTimed_projFst hinner_sz hsnd2_e
  have hy2_e : EvalTimed Tnp 3 (.comp .snd .snd) (wordOracle u) innerArg yLenCand :=
    evalTimed_projSnd hinner_sz hsnd2_e
  obtain ⟨Tcand, hTc_def⟩ : ∃ Tcand, Tcand = cNP * (yLenCand + 1) ^ 2 + cNP := ⟨_, rfl⟩
  rw [← hTc_def]
  have hTc_sq_sz : Nat.size ((yLenCand + 1) ^ 2) ≤ 2 * uSz + 1 := by
    have := size_pow_le (yLenCand + 1) 2; omega
  have hTc_mul_sz : Nat.size (cNP * (yLenCand + 1) ^ 2) ≤ Nat.size cNP + 2 * uSz + 2 := by
    have := size_mul_le cNP ((yLenCand + 1) ^ 2); omega
  have hTc_sz : Nat.size Tcand ≤ Nat.size cNP + 2 * uSz + 4 := by
    have := size_add_le (cNP * (yLenCand + 1) ^ 2) cNP; rw [hTc_def]; omega
  have hTc_fit : 4 * (Nat.size cNP + 2 * uSz + 8) ≤ Tnp := by omega
  have hTc_e : EvalTimed Tnp 24 (nexpTCandProg c k) (wordOracle u) innerArg Tcand := by
    unfold nexpTCandProg
    rw [← hcNP_def]
    have h1 := evalTimed_pAdd hinner_sz hy2_e (evalTimed_const _ innerArg 1 hinner_sz (by omega))
      (by have := size_pair_le yLenCand 1; omega) (by omega)
    have h2 := evalTimed_pPow hinner_sz h1 (evalTimed_const _ innerArg 2 hinner_sz (by omega))
      (by have := size_pair_le (yLenCand + 1) 2; omega) (by omega)
    have h3 := evalTimed_pMul hinner_sz (evalTimed_const _ innerArg cNP hinner_sz (by omega)) h2
      (by have := size_pair_le cNP ((yLenCand + 1) ^ 2); omega) (by omega)
    have h4 := evalTimed_pAdd hinner_sz h3 (evalTimed_const _ innerArg cNP hinner_sz (by omega))
      (by have := size_pair_le (cNP * (yLenCand + 1) ^ 2) cNP; omega) (by rw [← hTc_def]; omega)
    rw [hTc_def]; exact evalTimed_mono (by omega) h4
  have hsum_sz : Nat.size (yLenCand + Tcand) ≤ Nat.size cNP + 2 * uSz + 5 := by
    have := size_add_le yLenCand Tcand; omega
  have hsum_e : EvalTimed Tnp 30 (pAdd (.comp .snd .snd) (nexpTCandProg c k))
      (wordOracle u) innerArg (yLenCand + Tcand) :=
    evalTimed_pAdd hinner_sz hy2_e hTc_e
      (by have := size_pair_le yLenCand Tcand; omega) (by omega)
  have hlen2_e : EvalTimed Tnp 1 .inLen (wordOracle u) innerArg u.length :=
    evalTimed_inLen _ innerArg hinner_sz (by rw [wordOracle_len, ← huSz_def]; omega)
  have heq_u_e : EvalTimed Tnp 34
      (pEq (pAdd (.comp .snd .snd) (nexpTCandProg c k)) .inLen) (wordOracle u) innerArg
      (if (yLenCand + Tcand) == u.length then 1 else 0) :=
    evalTimed_pEq hinner_sz hsum_e hlen2_e
      (by have := size_pair_le (yLenCand + Tcand) u.length; rw [← huSz_def] at this; omega) h1T
  by_cases heq_u : yLenCand + Tcand = u.length
  · have hyC_eq : yLenCand = y.length := by
      apply padLen_plus_quad_inj cNP
      rw [← hTc_def, heq_u, huLen, hTnp_def]
    have hTc_eq : Tcand = Tnp := by rw [hTc_def, hyC_eq, ← hTnp_def]
    have hP_le_Ly : P ≤ y.length := by omega
    have h2n_sz : Nat.size (2 * n) ≤ uSz + 3 := by
      have := size_mul_le 2 n; omega
    have h2n1_sz : Nat.size (2 * n + 1) ≤ uSz + 4 := by
      have := size_add_le (2 * n) 1; omega
    have hloop_all := allTrueLoop_timed (B := Tnp) u (2 * n + 1) P (by omega)
    have hall_e : EvalTimed Tnp (20 * P + 25) nexpAllOkProg (wordOracle u) innerArg
        (if ∀ i < P, u.getD (2 * n + 1 + i) false = true then 1 else 0) := by
      unfold nexpAllOkProg
      have h2n := evalTimed_pMul hinner_sz (evalTimed_const _ innerArg 2 hinner_sz (by omega)) hn2_e
        (by have := size_pair_le 2 n; omega) (by omega)
      have hoff := evalTimed_pAdd hinner_sz h2n (evalTimed_const _ innerArg 1 hinner_sz (by omega))
        (by have := size_pair_le (2 * n) 1; omega) (by omega)
      have h1 := evalTimed_pair hinner_sz hoff (evalTimed_const _ innerArg 1 hinner_sz (by omega))
        (by have := size_pair_le (2 * n + 1) 1; omega)
      have h2 := evalTimed_pair hinner_sz hP2_e h1
        (by have := size_pair_le P (Nat.pair (2 * n + 1) 1)
            have := size_pair_le (2 * n + 1) 1; omega)
      have h3 := evalTimed_comp hinner_sz h2 hloop_all
      exact evalTimed_mono (by omega) (evalTimed_projSnd hinner_sz h3)
    by_cases hall : ∀ i < P, u.getD (2 * n + 1 + i) false = true
    · have hP_pos : 1 ≤ P := by rw [hP_eq]; exact Nat.one_le_two_pow
      have hly_eq_n : leadingOnesCount y = n := by
        have hu_y : ∀ j < y.length, u.getD j false = y.getD j false := fun j hj => by
          rw [hu_def]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : y.getD (leadingOnesCount y) false = false :=
            (getD_leadingOnesCount y).2 (by omega)
          have h2 : u.getD (leadingOnesCount y) false = true :=
            (getD_leadingOnesCount u).1 (leadingOnesCount y) (by rw [hlu_eq]; exact hlt)
          have h3 := hu_y (leadingOnesCount y) (by omega)
          rw [h3, h1] at h2; cases h2
        · have h1 : y.getD n false = true := (getD_leadingOnesCount y).1 n hgt
          have h2 : u.getD n false = false := by
            rw [← hlu_eq]; exact (getD_leadingOnesCount u).2 (by rw [hlu_eq, huLen]; omega)
          have h3 := hu_y n (by omega)
          rw [h3, h1] at h2; cases h2
      have hall_y : ∀ i < P, y.getD (2 * n + 1 + i) false = true := by
        intro i hi
        have hlt_y : 2 * n + 1 + i < y.length := by omega
        have := hall i hi
        rw [hu_def] at this
        simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_y] using this
      have hex : ∃ x : Word, y = encodePad x P :=
        (eq_encodePad_iff y P).mpr ⟨by rw [hly_eq_n]; omega, by rw [hly_eq_n]; exact hall_y⟩
      rcases hex with ⟨x, hx_eq⟩
      have hx_len : x.length = n := by
        have hpu : parseUnary y = some (x.length, x ++ List.replicate P true) := by
          rw [hx_eq]; simp [encodePad, List.append_assoc, parseUnary_unary]
        have h1 := (parseUnary_eq_leadingOnesCount y).1 (by rw [hly_eq_n]; omega)
        rw [hpu, hly_eq_n] at h1; exact (Prod.mk.inj (Option.some.inj h1)).1
      have hy_pad : y = padFamily c k x := by
        unfold padFamily; rw [hx_len, ← hP_eq]; exact hx_eq
      have hLy_le_Tnp : y.length ≤ Tnp := by
        have h1 : y.length + 1 ≤ (y.length + 1) ^ 2 := Nat.le_self_pow (by omega) (y.length + 1)
        omega
      let wSub := wNP.take P
      have hwSub_len : wSub.length = P := by simp [wSub, hwNP]; omega
      rcases hTot x wSub (by rw [hx_len, ← hP_eq]; exact hwSub_len) with ⟨v0, t0, ht0, ht0_le⟩
      rw [hx_len, ← hP_eq] at ht0 ht0_le
      let X := x ++ wSub
      have hX_len : X.length = n + P := by simp [X, hx_len, hwSub_len]
      obtain ⟨subB, hsubB_def⟩ : ∃ subB, subB = Tnp - 1 := ⟨_, rfl⟩
      obtain ⟨B_body, hBb_def⟩ : ∃ B_body, B_body = max P (Nat.size innerArg) := ⟨_, rfl⟩
      have hP_le_Bb : P ≤ B_body := by rw [hBb_def]; exact le_max_left _ _
      have hin_le_Bb : Nat.size innerArg ≤ B_body := by rw [hBb_def]; exact le_max_right _ _
      have hBb_le : B_body ≤ y.length + 4 * uSz + 8 := by rw [hBb_def]; omega
      have hsubB_lt : subB < Tnp := by omega
      have hBbody_le : B_body ≤ Tnp := by omega
      have hsubB_ge : 16 * B_body + 64 * uSz + 128 ≤ subB := by
        have : y.length + 1 ≤ (y.length + 1) ^ 2 := Nat.le_self_pow (by omega) (y.length + 1)
        omega
      have hsubArg_sz : Nat.size (Nat.pair subB innerArg) ≤ Tnp := by
        have h1 := size_pair_le subB innerArg
        have h2 : Nat.size subB ≤ uSz := by rw [huSz_def]; exact Nat.size_le_size (by omega)
        omega
      have hlenSub_e : EvalTimed subB 8 nexpLenSubProg (wordOracle u) innerArg X.length := by
        unfold nexpLenSubProg
        have h_in_sub : Nat.size innerArg ≤ subB := by omega
        have h1 : EvalTimed subB 1 .fst (wordOracle u) innerArg n := by
          rw [hinner_def]; simpa [Nat.unpair_pair] using
            evalTimed_fst _ (Nat.pair n (Nat.pair P yLenCand)) (by rwa [← hinner_def])
        have h2 : EvalTimed subB 1 .snd (wordOracle u) innerArg (Nat.pair P yLenCand) := by
          rw [hinner_def]; simpa [Nat.unpair_pair] using
            evalTimed_snd _ (Nat.pair n (Nat.pair P yLenCand)) (by rwa [← hinner_def])
        have h3 := evalTimed_projFst h_in_sub h2
        have h4 := evalTimed_pAdd h_in_sub h1 h3
          (by have := size_pair_le n P; omega)
          (by have := size_add_le n P; omega)
        rw [hX_len]; exact evalTimed_mono (by omega) h4
      have hbitSub : ∀ j, Nat.size j ≤ B_body →
          ∃ vb tb, evalST subB nexpBitSubProg (wordOracle u) (Nat.pair innerArg j) = some (vb, tb) ∧
            tb ≤ 48 ∧ (vb ≠ 0 ↔ X.getD j false = true) := by
        have h := nexpBitSubProg_timed (subB := subB) (B_body := B_body) (y := y) (wNP := wNP)
          hx_eq hx_len (by omega)
          (by rw [← hu_def, ← huSz_def]; exact hsubB_ge)
          (by rw [← hu_def, ← huSz_def]; exact hn_sz)
          (by rw [← hu_def, ← huSz_def]; exact hP_sz_u)
          (by rw [← hu_def, ← huSz_def, ← hyC_eq]; exact hyC_sz)
          (by rw [← hu_def, ← huSz_def, ← hyC_eq, ← hinner_def]; exact hinner_sz_u)
        simpa [← hu_def, ← hyC_eq, ← hinner_def, X, wSub] using h
      have hbody_e : evalST B_body (.comp V (.const 0)) (wordOracle X) innerArg = some (v0, t0 + 2) := by
        have hV_B := evalST_mono_budget hP_le_Bb V (wordOracle X) 0 ht0
        rw [evalST_eq]; simp only [evalSTInner, hin_le_Bb, Nat.size_zero, Nat.zero_le, ↓reduceIte]
        rw [← evalST_eq, hV_B]; dsimp only
        have : 1 + t0 + 1 = t0 + 2 := by omega
        rw [this]
      rcases hlenSub_e with ⟨tLen, htLen, htLen_le⟩
      rcases evalST_subInput_timed hBbody_le hsubB_lt (by omega : 1 ≤ 48)
          nexpLenSubProg nexpBitSubProg (.comp V (.const 0)) (wordOracle u) innerArg X v0 tLen (t0 + 2)
          hsubArg_sz htLen hbitSub hbody_e with ⟨tSub, htSub, htSub_le⟩
      have hsubArg_e : EvalTimed Tnp 30 (.pair (pSub (nexpTCandProg c k) (.const 1)) .id) (wordOracle u)
          innerArg (Nat.pair subB innerArg) := by
        have h1 : EvalTimed Tnp 28 (pSub (nexpTCandProg c k) (.const 1)) (wordOracle u) innerArg subB := by
          have h := evalTimed_pSub hinner_sz hTc_e (evalTimed_const _ innerArg 1 hinner_sz (by omega))
            (by have := size_pair_le Tcand 1; omega)
            (by have : Nat.size (Tcand - 1) ≤ Nat.size Tcand := Nat.size_le_size (Nat.sub_le _ _); omega)
          rw [hTc_eq] at h
          rw [hsubB_def]
          exact h
        exact evalTimed_pair hinner_sz h1 (evalTimed_id _ innerArg hinner_sz) hsubArg_sz
      have hrun_e : EvalTimed Tnp (48 * P + 140) (nexpRunProg V c k) (wordOracle u) innerArg v0 :=
        evalTimed_mono (by omega) (evalTimed_comp hinner_sz hsubArg_e ⟨tSub, htSub, htSub_le⟩)
      have hst2 : EvalTimed Tnp (68 * y.length + 210) (nexpStage2Prog V c k) (wordOracle u) innerArg v0 := by
        unfold nexpStage2Prog
        apply evalTimed_mono (T₁ := 34 + (20 * P + 25 + (48 * P + 140) + 1) + 1) (by omega)
        apply evalTimed_cond (T₂ := 20 * P + 25 + (48 * P + 140) + 1) hinner_sz heq_u_e
        simp only [heq_u, beq_self_eq_true, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
        apply evalTimed_cond hinner_sz hall_e
        rw [show (if ∀ i < P, u.getD (2 * n + 1 + i) false = true then 1 else 0) = 1 by
          split_ifs; rfl]
        simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
        exact hrun_e
      refine ⟨v0, hst2, ?_⟩
      constructor
      · intro hv0
        exact ⟨heq_u, hall, x, hy_pad, v0, t0, by simpa [hx_len, ← hP_eq, wSub, X] using ht0, hv0⟩
      · rintro ⟨_, _, x', hx'_eq, v', t', ht', hv'⟩
        have hxx : x' = x := padFamily_injective c k (hx'_eq.symm.trans hy_pad)
        subst hxx
        rw [hx_len, ← hP_eq] at ht'
        have : v' = v0 := by
          have h1 : some (v', t') = some (v0, t0) := ht'.symm.trans (by simpa [wSub, X] using ht0)
          exact (Prod.mk.inj (Option.some.inj h1)).1
        rwa [← this]
    · have hst2 : EvalTimed Tnp (68 * y.length + 210) (nexpStage2Prog V c k) (wordOracle u) innerArg 0 := by
        unfold nexpStage2Prog
        apply evalTimed_mono (T₁ := 34 + (20 * P + 25 + 1 + 1) + 1) (by omega)
        apply evalTimed_cond (T₂ := 20 * P + 25 + 1 + 1) hinner_sz heq_u_e
        simp only [heq_u, beq_self_eq_true, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
        apply evalTimed_cond (T₂ := 1) hinner_sz hall_e
        rw [show (if ∀ i < P, u.getD (2 * n + 1 + i) false = true then 1 else 0) = 0 by
          split_ifs; rfl]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        exact evalTimed_const _ innerArg 0 hinner_sz (by simp)
      refine ⟨0, hst2, by
        simp only [ne_eq, not_true_eq_false, false_iff]
        rintro ⟨_, h2, _⟩; exact hall h2⟩
  · have hst2 : EvalTimed Tnp (68 * y.length + 210) (nexpStage2Prog V c k) (wordOracle u) innerArg 0 := by
      unfold nexpStage2Prog
      apply evalTimed_mono (T₁ := 34 + 1 + 1) (by omega)
      apply evalTimed_cond (T₂ := 1) hinner_sz heq_u_e
      simp only [show ((yLenCand + Tcand) == u.length) = false by simp [heq_u],
        Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
      exact evalTimed_const _ innerArg 0 hinner_sz (by simp)
    refine ⟨0, hst2, by
      simp only [ne_eq, not_true_eq_false, false_iff]
      rintro ⟨h1, _, _⟩; exact heq_u h1⟩

/-- **Exponential-Time Padding Translation (`nexp_pad_in_np`):**
Every language `L` in `InNEXP` admits padding exponents `(c, k)` such that `paddedLang L c k`
lies in `InNP`. -/
theorem nexp_pad_in_np {L : Word → Prop} (hL : InNEXP L) :
    ∃ c k : Nat, InNP (paddedLang L c k) := by
  rcases hL with ⟨V, c, k, hTot, hIff⟩
  refine ⟨c, k, ?_⟩
  obtain ⟨D, hD_def⟩ : ∃ D, D = nexpPadD c k := ⟨_, rfl⟩
  obtain ⟨cNP, hcNP_def⟩ : ∃ cNP, cNP = nexpPadC c k := ⟨_, rfl⟩
  have hD_ge : 4096 ≤ D := by rw [hD_def, nexpPadD]; omega
  have hcNP_eq2D : cNP = 2 * D := by rw [hcNP_def, nexpPadC, hD_def]
  have hcNP_ge : 8192 ≤ cNP := by omega
  have hcNP_256 : 256 * Nat.size cNP ≤ cNP := mul_256_size_le hcNP_ge
  have hD_sz : Nat.size D ≤ Nat.size cNP := Nat.size_le_size (by omega)
  have hmain : ∀ (y wNP : Word), wNP.length = cNP * (y.length + 1) ^ 2 + cNP →
      let Tnp := cNP * (y.length + 1) ^ 2 + cNP
      ∃ v t, evalST Tnp (nexpVerifierProg V c k) (wordOracle (y ++ wNP)) 0 = some (v, t) ∧ t ≤ Tnp ∧
        (v ≠ 0 ↔ ∃ x : Word, y = padFamily c k x ∧
          ∃ v0 t0, evalST (2 ^ (c * (x.length + 1) ^ k + c)) V
            (wordOracle (x ++ wNP.take (2 ^ (c * (x.length + 1) ^ k + c)))) 0 = some (v0, t0) ∧
            v0 ≠ 0) := by
    intro y wNP hwNP
    dsimp only
    obtain ⟨Ly, hLy_def⟩ : ∃ Ly, Ly = y.length := ⟨_, rfl⟩
    obtain ⟨Tnp, hTnp_def⟩ : ∃ Tnp, Tnp = cNP * (Ly + 1) ^ 2 + cNP := ⟨_, rfl⟩
    obtain ⟨u, hu_def⟩ : ∃ u, u = y ++ wNP := ⟨_, rfl⟩
    rw [← hLy_def] at hwNP ⊢
    rw [← hTnp_def] at hwNP ⊢
    rw [← hu_def]
    have huLen : u.length = Ly + Tnp := by rw [hu_def, List.length_append, ← hLy_def, hwNP]
    have hLy1_sq : Ly + 1 ≤ (Ly + 1) ^ 2 := Nat.le_self_pow (by omega) (Ly + 1)
    have hTnp_ge : 8192 * (Ly + 1) ^ 2 + 8192 ≤ Tnp := by
      rw [hTnp_def]; have := Nat.mul_le_mul_right ((Ly + 1) ^ 2) hcNP_ge; omega
    have hcNP_le_Tnp : 2 * cNP ≤ Tnp := by
      rw [hTnp_def]; have := Nat.le_mul_of_pos_right cNP (by omega : 0 < (Ly + 1) ^ 2); omega
    obtain ⟨cap, hcap_def⟩ : ∃ cap, cap = u.length / D := ⟨_, rfl⟩
    have hcap_lo : 2 * (Ly + 1) ^ 2 + 2 ≤ cap := by
      have h1 : D * (2 * (Ly + 1) ^ 2 + 2) ≤ u.length := by
        rw [huLen, hTnp_def, hcNP_eq2D]
        have : D * (2 * (Ly + 1) ^ 2 + 2) = 2 * D * (Ly + 1) ^ 2 + 2 * D := by ring
        omega
      rw [hcap_def]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h1)
    have hcap_hi : cap ≤ 4 * (Ly + 1) ^ 2 := by
      have h1 : u.length < D * (4 * (Ly + 1) ^ 2 + 1) := by
        rw [huLen, hTnp_def, hcNP_eq2D]
        have he1 : D * (4 * (Ly + 1) ^ 2 + 1) =
            2 * D * (Ly + 1) ^ 2 + 2 * D * Ly ^ 2 + 4 * D * Ly + 2 * D + D := by ring
        have hly : Ly ≤ 4 * D * Ly := by
          have := Nat.le_mul_of_pos_left Ly (by omega : 0 < 4 * D); omega
        omega
      have h2 : u.length / D < 4 * (Ly + 1) ^ 2 + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact h1)
      rw [hcap_def]; omega
    have hcap_le_u : cap ≤ u.length := by rw [hcap_def]; exact Nat.div_le_self u.length D
    have h0sz : Nat.size 0 = 0 := Nat.size_zero
    have h1sz : Nat.size 1 = 1 := by decide
    have h2sz : Nat.size 2 = 2 := by decide
    obtain ⟨uSz, huSz_def⟩ : ∃ uSz, uSz = Nat.size u.length := ⟨_, rfl⟩
    have hu_sz : uSz ≤ 4 * Nat.size (Ly + 1) + Nat.size cNP + 8 := by
      have h1 : u.length ≤ 4 * cNP * (Ly + 1) ^ 2 := by
        rw [huLen, hTnp_def]
        have ha : Ly ≤ cNP * (Ly + 1) ^ 2 := by
          have := Nat.le_mul_of_pos_left ((Ly + 1) ^ 2) (by omega : 0 < cNP); omega
        have hb : cNP ≤ cNP * (Ly + 1) ^ 2 := Nat.le_mul_of_pos_right cNP (by omega)
        have hc : 4 * cNP * (Ly + 1) ^ 2 = cNP * (Ly + 1) ^ 2 + cNP * (Ly + 1) ^ 2 +
            cNP * (Ly + 1) ^ 2 + cNP * (Ly + 1) ^ 2 := by ring
        omega
      have h2 := Nat.size_le_size h1
      have h3 := size_mul_le (4 * cNP) ((Ly + 1) ^ 2)
      have h4 := size_mul_le 4 cNP
      have h5 := size_pow_le (Ly + 1) 2
      have h4sz : Nat.size 4 = 3 := by decide
      rw [huSz_def]; omega
    have hLy1_sz : Nat.size (Ly + 1) ≤ Ly + 1 := nat_size_le_self (Ly + 1)
    have hTnp_big_u : 128 * uSz + 512 ≤ Tnp := by
      have h1 : 128 * Nat.size cNP ≤ cNP := by omega
      have h2 : 512 * (Ly + 1) ≤ 512 * (Ly + 1) ^ 2 := Nat.mul_le_mul_left 512 hLy1_sq
      have h3 : cNP + 512 * (Ly + 1) ^ 2 + 1536 ≤ Tnp := by
        rw [hTnp_def]; have := Nat.mul_le_mul_right ((Ly + 1) ^ 2) hcNP_ge; omega
      omega
    have hcap_sz : Nat.size cap ≤ uSz := by rw [huSz_def]; exact Nat.size_le_size hcap_le_u
    have h1T : 1 ≤ Tnp := by omega
    have hlen_e : EvalTimed Tnp 1 .inLen (wordOracle u) 0 u.length :=
      evalTimed_inLen _ 0 (by simp) (by rw [wordOracle_len, ← huSz_def]; omega)
    have hcap_e : EvalTimed Tnp 5 (nexpCapProg c k) (wordOracle u) 0 cap := by
      unfold nexpCapProg; rw [← hD_def, hcap_def]
      exact evalTimed_pDiv (by simp) hlen_e (evalTimed_const _ 0 D (by simp) (by omega))
        (by have := size_pair_le u.length D; rw [← huSz_def] at this; omega)
        (by rw [← hcap_def]; omega)
    obtain ⟨n, hn_def⟩ : ∃ n, n = min (leadingOnesCount u) cap := ⟨_, rfl⟩
    have hn_le_cap : n ≤ cap := by rw [hn_def]; exact Nat.min_le_right _ _
    have hn_sz : Nat.size n ≤ uSz := by rw [huSz_def]; exact Nat.size_le_size (le_trans hn_le_cap hcap_le_u)
    have hloop_n := leadingOnesCapLoop_timed (B := Tnp) u cap hcap_le_u (by rw [← huSz_def]; omega)
    have h000_sz : Nat.size (Nat.pair 0 (Nat.pair 0 0)) = 0 := by decide
    have hpair_cap0 : EvalTimed Tnp 7 (.pair (nexpCapProg c k) (.const (Nat.pair 0 (Nat.pair 0 0))))
        (wordOracle u) 0 (Nat.pair cap (Nat.pair 0 (Nat.pair 0 0))) :=
      evalTimed_pair (by simp) hcap_e (evalTimed_const _ 0 _ (by simp) (by omega))
        (by have := size_pair_le cap (Nat.pair 0 (Nat.pair 0 0)); omega)
    have hn_e : EvalTimed Tnp (48 * cap + 13) (nexpLeadProg c k) (wordOracle u) 0 n := by
      unfold nexpLeadProg
      have h1 := evalTimed_comp (by simp) hpair_cap0 hloop_n
      by_cases hkn : cap ≤ n
      · have hne : n = cap := by omega
        simp only [show cap ≤ min (leadingOnesCount u) cap by rw [← hn_def]; exact hkn, ↓reduceIte] at h1
        have h2a := evalTimed_projSnd (by simp) h1
        have h2b := evalTimed_projSnd (by simp) h2a
        rw [hne]; exact evalTimed_mono (by omega) h2b
      · simp only [show ¬ (cap ≤ min (leadingOnesCount u) cap) by rw [← hn_def]; exact hkn, ↓reduceIte] at h1
        have h2a := evalTimed_projSnd (by simp) h1
        have h2b := evalTimed_projSnd (by simp) h2a
        rw [hn_def]; exact evalTimed_mono (by omega) h2b
    obtain ⟨arg1, harg1_def⟩ : ∃ arg1, arg1 = Nat.pair n cap := ⟨_, rfl⟩
    have harg1_sz : Nat.size arg1 ≤ Tnp := by rw [harg1_def]; have := size_pair_le n cap; omega
    have hpair1_e : EvalTimed Tnp (48 * cap + 19) (.pair (nexpLeadProg c k) (nexpCapProg c k))
        (wordOracle u) 0 arg1 := by
      rw [harg1_def]; exact evalTimed_mono (by omega) (evalTimed_pair (by simp) hn_e hcap_e (by rwa [← harg1_def]))
    have hn1_e : EvalTimed Tnp 1 .fst (wordOracle u) arg1 n := by
      rw [harg1_def]; simpa [Nat.unpair_pair] using evalTimed_fst _ (Nat.pair n cap) (by rwa [← harg1_def])
    have hcap1_e : EvalTimed Tnp 1 .snd (wordOracle u) arg1 cap := by
      rw [harg1_def]; simpa [Nat.unpair_pair] using evalTimed_snd _ (Nat.pair n cap) (by rwa [← harg1_def])
    have hlt_ncap := evalTimed_pLt harg1_sz hn1_e hcap1_e
      (by have := size_pair_le n cap; omega) h1T
    have hno_pad : ∀ (hfail : ¬ (n < cap ∧ c * (n + 1) ^ k + c < cap ∧
        2 * n + 1 + 2 ^ (c * (n + 1) ^ k + c) < cap ∧
        2 * n + 1 + 2 ^ (c * (n + 1) ^ k + c) +
          (cNP * (2 * n + 1 + 2 ^ (c * (n + 1) ^ k + c) + 1) ^ 2 + cNP) = u.length ∧
        ∀ i < 2 ^ (c * (n + 1) ^ k + c), u.getD (2 * n + 1 + i) false = true)),
        ¬ ∃ x : Word, y = padFamily c k x ∧
          ∃ v0 t0, evalST (2 ^ (c * (x.length + 1) ^ k + c)) V
            (wordOracle (x ++ wNP.take (2 ^ (c * (x.length + 1) ^ k + c)))) 0 = some (v0, t0) ∧
            v0 ≠ 0 := by
      intro hfail ⟨x, hy_eq, _⟩
      have hpu_u : parseUnary u =
          some (x.length, x ++ List.replicate (2 ^ (c * (x.length + 1) ^ k + c)) true ++ wNP) := by
        rw [hu_def, hy_eq]; simp [padFamily, encodePad, List.append_assoc, parseUnary_unary]
      have hlu_eq : leadingOnesCount u = x.length := by
        by_cases hlt : leadingOnesCount u < u.length
        · have h1 := (parseUnary_eq_leadingOnesCount u).1 hlt
          rw [hpu_u] at h1; exact (Prod.mk.inj (Option.some.inj h1)).1.symm
        · have h2 := (parseUnary_eq_leadingOnesCount u).2 (by omega)
          rw [hpu_u] at h2; cases h2
      have hLy_eq : Ly = 2 * x.length + 1 + 2 ^ (c * (x.length + 1) ^ k + c) := by
        rw [hLy_def, hy_eq, padFamily_length]
      have hLy_lt_cap : Ly < cap := by linarith only [hLy1_sq, hcap_lo]
      have hx_lt_cap : x.length < cap := by
        have h1 : x.length ≤ 2 * x.length + 1 := by
          have : 2 * x.length = x.length + x.length := Nat.two_mul x.length
          exact le_trans (Nat.le_add_right x.length x.length) (by rw [← this]; exact Nat.le_succ _)
        have hle : x.length ≤ Ly := by rw [hLy_eq]; exact le_trans h1 (Nat.le_add_right _ _)
        exact lt_of_le_of_lt hle hLy_lt_cap
      have hn_eq_x : n = x.length := by rw [hn_def, hlu_eq]; omega
      have hE_lt : c * (n + 1) ^ k + c < 2 ^ (c * (n + 1) ^ k + c) := Nat.lt_two_pow_self
      have hy_lt_cap : 2 * n + 1 + 2 ^ (c * (n + 1) ^ k + c) < cap := by
        rw [hn_eq_x]; linarith only [hLy_eq, hLy_lt_cap]
      have hlen_ok : 2 * n + 1 + 2 ^ (c * (n + 1) ^ k + c) +
          (cNP * (2 * n + 1 + 2 ^ (c * (n + 1) ^ k + c) + 1) ^ 2 + cNP) = u.length := by
        rw [hn_eq_x, ← hLy_eq, ← hTnp_def, huLen]
      have hall_ok : ∀ i < 2 ^ (c * (n + 1) ^ k + c), u.getD (2 * n + 1 + i) false = true := by
        intro i hi
        have hlt_y : 2 * n + 1 + i < y.length := by rw [← hLy_def, hLy_eq, ← hn_eq_x]; omega
        have hu_y : u.getD (2 * n + 1 + i) false = y.getD (2 * n + 1 + i) false := by
          rw [hu_def]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_y]
        rw [hu_y, hy_eq]; unfold padFamily; rw [encodePad_getD_local, ← hn_eq_x]
        have h1 : ¬ (2 * n + 1 + i < n) := by omega
        have h2 : 2 * n + 1 + i ≠ n := by omega
        have h3 : ¬ (2 * n + 1 + i < 2 * n + 1) := by omega
        have h4 : 2 * n + 1 + i < 2 * n + 1 + 2 ^ (c * (n + 1) ^ k + c) := by omega
        simp [h1, h2, h3, h4]
      exact hfail ⟨by omega, by omega, hy_lt_cap, hlen_ok, hall_ok⟩
    by_cases hncap : n < cap
    · obtain ⟨E, hE_def⟩ : ∃ E, E = c * (n + 1) ^ k + c := ⟨_, rfl⟩
      let eP : SpaceProg := pAdd (pMul (.const c) (pPow (pAdd .fst (.const 1)) (.const k))) (.const c)
      let pP : SpaceProg := pPow2 eP
      let yLenP : SpaceProg := pAdd (pAdd (pMul (.const 2) .fst) (.const 1)) pP
      have h4sz : Nat.size 4 = 3 := by decide
      have hn1_le : n + 1 ≤ 4 * (Ly + 1) ^ 2 := by omega
      have hn1_sz : Nat.size (n + 1) ≤ 2 * (Ly + 1) + 5 := by
        have h1 := Nat.size_le_size hn1_le
        have h2 := size_mul_le 4 ((Ly + 1) ^ 2)
        have h3 := size_pow_le (Ly + 1) 2
        omega
      have hpow_sz : Nat.size ((n + 1) ^ k) ≤ k * (2 * (Ly + 1) + 5) + 1 := by
        have h1 := size_pow_le (n + 1) k
        have h2 := Nat.mul_le_mul_left k hn1_sz
        omega
      have hmul_sz : Nat.size (c * (n + 1) ^ k) ≤ Nat.size c + k * (2 * (Ly + 1) + 5) + 2 := by
        have := size_mul_le c ((n + 1) ^ k); omega
      have hE_sz : Nat.size E ≤ Nat.size c + k * (2 * (Ly + 1) + 5) + 4 := by
        have := size_add_le (c * (n + 1) ^ k) c; rw [hE_def]; omega
      have hE_fit : 32 * (Nat.size c + Nat.size k + k * (2 * (Ly + 1) + 5) + 16) ≤ Tnp := by
        obtain ⟨S, hS_def⟩ : ∃ S, S = (Ly + 1) ^ 2 := ⟨_, rfl⟩
        have hS1 : 1 ≤ S := by rw [hS_def]; exact Nat.one_le_pow 2 (Ly + 1) (by omega)
        have h1 : k * (2 * (Ly + 1) + 5) ≤ 7 * k * S := by
          have : 2 * (Ly + 1) + 5 ≤ 7 * S := by rw [hS_def]; omega
          have := Nat.mul_le_mul_left k this
          simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this
        have h2 : Nat.size c ≤ Nat.size c * S := Nat.le_mul_of_pos_right _ (by omega)
        have h3 : Nat.size k ≤ Nat.size k * S := Nat.le_mul_of_pos_right _ (by omega)
        have h5 : 32 * (Nat.size c + Nat.size k + 7 * k + 16) ≤ cNP := by
          rw [hcNP_eq2D, hD_def, nexpPadD]; omega
        have h6 := Nat.mul_le_mul_right S h5
        have h7 : 32 * (Nat.size c + Nat.size k + 7 * k + 16) * S =
            32 * (Nat.size c * S + Nat.size k * S + 7 * k * S + 16 * S) := by ring
        have hT : cNP * S ≤ Tnp := by rw [hTnp_def, hS_def]; omega
        omega
      have hE_e : EvalTimed Tnp 20 eP (wordOracle u) arg1 E := by
        have h1 := evalTimed_pAdd harg1_sz hn1_e (evalTimed_const _ arg1 1 harg1_sz (by omega))
          (by have := size_pair_le n 1; omega) (by omega)
        have h2 := evalTimed_pPow harg1_sz h1 (evalTimed_const _ arg1 k harg1_sz (by omega))
          (by have := size_pair_le (n + 1) k; omega) (by omega)
        have h3 := evalTimed_pMul harg1_sz (evalTimed_const _ arg1 c harg1_sz (by omega)) h2
          (by have := size_pair_le c ((n + 1) ^ k); omega) (by omega)
        have h4 := evalTimed_pAdd harg1_sz h3 (evalTimed_const _ arg1 c harg1_sz (by omega))
          (by have := size_pair_le (c * (n + 1) ^ k) c; omega) (by rw [← hE_def]; omega)
        rw [hE_def]; exact evalTimed_mono (by omega) h4
      have hlt_Ecap : EvalTimed Tnp 24 (pLt eP .snd) (wordOracle u) arg1 (if E < cap then 1 else 0) :=
        evalTimed_pLt harg1_sz hE_e hcap1_e (by have := size_pair_le E cap; omega) h1T
      by_cases hEcap : E < cap
      · obtain ⟨P, hP_def⟩ : ∃ P, P = 2 ^ E := ⟨_, rfl⟩
        obtain ⟨yLenCand, hyC_def⟩ : ∃ yLenCand, yLenCand = 2 * n + 1 + P := ⟨_, rfl⟩
        have hP_sz : Nat.size P = E + 1 := by rw [hP_def]; exact size_two_pow E
        have hP_e : EvalTimed Tnp 22 pP (wordOracle u) arg1 P := by
          rw [hP_def]; exact evalTimed_pPow2 harg1_sz hE_e (by omega)
        have h2n_sz : Nat.size (2 * n) ≤ uSz + 3 := by
          have := size_mul_le 2 n; omega
        have h2n1_sz : Nat.size (2 * n + 1) ≤ uSz + 4 := by
          have := size_add_le (2 * n) 1; omega
        have h2n_e := evalTimed_pMul harg1_sz (evalTimed_const _ arg1 2 harg1_sz (by omega)) hn1_e
          (by have := size_pair_le 2 n; omega) (by omega)
        have h2n1_e := evalTimed_pAdd harg1_sz h2n_e (evalTimed_const _ arg1 1 harg1_sz (by omega))
          (by have := size_pair_le (2 * n) 1; omega) (by omega)
        have hyC_sz_big : Nat.size yLenCand ≤ max (uSz + 4) (cap + 1) + 1 := by
          have := size_add_le (2 * n + 1) P; rw [hyC_def]; omega
        have hyLenP_e : EvalTimed Tnp 36 yLenP (wordOracle u) arg1 yLenCand := by
          rw [hyC_def]
          exact evalTimed_mono (by omega) (evalTimed_pAdd harg1_sz h2n1_e hP_e
            (by have := size_pair_le (2 * n + 1) P; omega) (by rw [← hyC_def]; omega))
        have hlt_ycap : EvalTimed Tnp 40 (pLt yLenP .snd) (wordOracle u) arg1
            (if yLenCand < cap then 1 else 0) :=
          evalTimed_pLt harg1_sz hyLenP_e hcap1_e
            (by have := size_pair_le yLenCand cap; omega) h1T
        by_cases hycap : yLenCand < cap
        · obtain ⟨innerArg, hinner_def⟩ : ∃ innerArg, innerArg = Nat.pair n (Nat.pair P yLenCand) := ⟨_, rfl⟩
          have hyC_sz : Nat.size yLenCand ≤ uSz := by
            rw [huSz_def]; exact Nat.size_le_size (le_trans (le_of_lt hycap) hcap_le_u)
          have hyC1_sz : Nat.size (yLenCand + 1) ≤ uSz := by
            rw [huSz_def]; exact Nat.size_le_size (by omega)
          have hP_sz_u : Nat.size P ≤ uSz := by
            rw [huSz_def]; exact Nat.size_le_size (by omega)
          have hinner_sz_u : Nat.size innerArg ≤ 4 * uSz + 8 := by
            have h1 := size_pair_le P yLenCand
            have h2 := size_pair_le n (Nat.pair P yLenCand)
            rw [hinner_def]; omega
          have hinner_sz : Nat.size innerArg ≤ Tnp := by omega
          have hpair_in_e : EvalTimed Tnp 64 (.pair .fst (.pair pP yLenP)) (wordOracle u) arg1 innerArg := by
            have h1 := evalTimed_pair harg1_sz hP_e hyLenP_e
              (by have := size_pair_le P yLenCand; omega)
            rw [hinner_def]
            exact evalTimed_mono (by omega) (evalTimed_pair harg1_sz hn1_e h1 (by rwa [← hinner_def]))
          have hlu_eq_n : leadingOnesCount u = n := by rw [hn_def] at hncap ⊢; omega
          rcases nexpStage2Prog_timed hcNP_def (by rw [← hLy_def]; exact hTnp_def)
              (by rw [← hu_def]; exact huSz_def) hTot hwNP
              (by rw [hP_def, hE_def]) hyC_def (by rw [← hu_def]; exact hlu_eq_n)
              h1T hTnp_big_u (by rw [← hLy_def]; exact hTnp_ge) hcNP_256 hcNP_le_Tnp
              hn_sz hP_sz_u hyC_sz hyC1_sz (by rw [← hinner_def]; exact hinner_sz_u) with
            ⟨vFin, hst2, hiff2⟩
          rw [← hu_def, ← hinner_def, ← hLy_def] at hst2
          rw [← hu_def] at hiff2
          have hst1 : EvalTimed Tnp (68 * Ly + 360) (nexpStage1Prog V c k) (wordOracle u) arg1 vFin := by
            unfold nexpStage1Prog
            apply evalTimed_mono (T₁ := 5 + (24 + (40 + (64 + (68 * Ly + 210) + 1) + 1) + 1) + 1) (by omega)
            apply evalTimed_cond (T₂ := 24 + (40 + (64 + (68 * Ly + 210) + 1) + 1) + 1) harg1_sz hlt_ncap
            simp only [hncap, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
            apply evalTimed_cond (T₂ := 40 + (64 + (68 * Ly + 210) + 1) + 1) harg1_sz hlt_Ecap
            simp only [hEcap, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
            apply evalTimed_cond (T₂ := 64 + (68 * Ly + 210) + 1) harg1_sz hlt_ycap
            simp only [hycap, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
            exact evalTimed_comp harg1_sz hpair_in_e hst2
          rcases evalTimed_comp (by simp) hpair1_e hst1 with ⟨tFin, htFin, htFin_le⟩
          refine ⟨vFin, tFin, htFin, by nlinarith only [htFin_le, hcap_hi, hLy1_sq, hTnp_ge], ?_⟩
          constructor
          · intro hv; exact (hiff2.mp hv).2.2
          · intro hex
            apply hiff2.mpr
            by_cases hcond : yLenCand + (cNP * (yLenCand + 1) ^ 2 + cNP) = u.length ∧
                (∀ i < P, u.getD (2 * n + 1 + i) false = true)
            · exact ⟨hcond.1, hcond.2, hex⟩
            · exact absurd hex (hno_pad (fun h => hcond ⟨by rw [hyC_def, hP_def, hE_def]; exact h.2.2.2.1,
                by rw [hP_def, hE_def]; exact h.2.2.2.2⟩))
        · have hst1 : EvalTimed Tnp 80 (nexpStage1Prog V c k) (wordOracle u) arg1 0 := by
            unfold nexpStage1Prog
            apply evalTimed_mono (T₁ := 5 + (24 + (40 + 1 + 1) + 1) + 1) (by omega)
            apply evalTimed_cond (T₂ := 24 + (40 + 1 + 1) + 1) harg1_sz hlt_ncap
            simp only [hncap, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
            apply evalTimed_cond (T₂ := 40 + 1 + 1) harg1_sz hlt_Ecap
            simp only [hEcap, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
            apply evalTimed_cond (T₂ := 1) harg1_sz hlt_ycap
            simp only [hycap, ↓reduceIte, ne_eq, not_true_eq_false]
            exact evalTimed_const _ arg1 0 harg1_sz (by simp)
          rcases evalTimed_comp (by simp) hpair1_e hst1 with ⟨tFin, htFin, htFin_le⟩
          refine ⟨0, tFin, htFin, by nlinarith only [htFin_le, hcap_hi, hTnp_ge], by
            simp only [ne_eq, not_true_eq_false, false_iff]
            exact hno_pad (fun h => hycap (by rw [hyC_def, hP_def, hE_def]; exact h.2.2.1))⟩
      · have hst1 : EvalTimed Tnp 40 (nexpStage1Prog V c k) (wordOracle u) arg1 0 := by
          unfold nexpStage1Prog
          apply evalTimed_mono (T₁ := 5 + (24 + 1 + 1) + 1) (by omega)
          apply evalTimed_cond (T₂ := 24 + 1 + 1) harg1_sz hlt_ncap
          simp only [hncap, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
          apply evalTimed_cond (T₂ := 1) harg1_sz hlt_Ecap
          simp only [hEcap, ↓reduceIte, ne_eq, not_true_eq_false]
          exact evalTimed_const _ arg1 0 harg1_sz (by simp)
        rcases evalTimed_comp (by simp) hpair1_e hst1 with ⟨tFin, htFin, htFin_le⟩
        refine ⟨0, tFin, htFin, by nlinarith only [htFin_le, hcap_hi, hTnp_ge], by
          simp only [ne_eq, not_true_eq_false, false_iff]
          exact hno_pad (fun h => hEcap (by rw [hE_def]; exact h.2.1))⟩
    · have hst1 : EvalTimed Tnp 7 (nexpStage1Prog V c k) (wordOracle u) arg1 0 := by
        unfold nexpStage1Prog
        apply evalTimed_mono (T₁ := 5 + 1 + 1) (by omega)
        apply evalTimed_cond (T₂ := 1) harg1_sz hlt_ncap
        simp only [hncap, ↓reduceIte, ne_eq, not_true_eq_false]
        exact evalTimed_const _ arg1 0 harg1_sz (by simp)
      have htot := evalTimed_comp (by simp) hpair1_e hst1
      rcases htot with ⟨t, ht, htle⟩
      refine ⟨0, t, ht, by omega, by
        simp only [ne_eq, not_true_eq_false, false_iff]
        exact hno_pad (fun h => hncap h.1)⟩
  refine ⟨nexpVerifierProg V c k, cNP, 2, ?_, ?_⟩
  · intro y wNP hwNP
    rcases hmain y wNP hwNP with ⟨v, t, ht, htle, _⟩
    exact ⟨v, t, ht, htle⟩
  · intro y
    constructor
    · rintro ⟨x, rfl, hLx⟩
      rcases (hIff x).mp hLx with ⟨w, hwlen, v0, t0, ht0, hv0⟩
      let Tnp := cNP * ((padFamily c k x).length + 1) ^ 2 + cNP
      let P := 2 ^ (c * (x.length + 1) ^ k + c)
      have hP_le : P ≤ Tnp := by
        have h1 : (padFamily c k x).length = 2 * x.length + 1 + P := padFamily_length c k x
        have h2 : (padFamily c k x).length + 1 ≤ ((padFamily c k x).length + 1) ^ 2 :=
          Nat.le_self_pow (by omega) _
        have h3 := Nat.le_mul_of_pos_left (((padFamily c k x).length + 1) ^ 2) (by omega : 0 < cNP)
        dsimp only [Tnp]; omega
      let wNP := w ++ List.replicate (Tnp - P) false
      have hwNP_len : wNP.length = Tnp := by simp [wNP, hwlen, P]; omega
      have htake : wNP.take P = w := by simp [wNP, hwlen, P]
      rcases hmain (padFamily c k x) wNP hwNP_len with ⟨v, t, ht, _, hiff⟩
      refine ⟨wNP, hwNP_len, v, t, ht, hiff.mpr ⟨x, rfl, v0, t0, ?_, hv0⟩⟩
      simpa [P, htake] using ht0
    · rintro ⟨wNP, hwNP_len, v, t, ht, hv⟩
      rcases hmain y wNP hwNP_len with ⟨v', t', ht', _, hiff⟩
      rw [ht] at ht'
      have hv' : v' ≠ 0 := by
        have := (Prod.mk.inj (Option.some.inj ht')).1; rwa [← this]
      rcases hiff.mp hv' with ⟨x, hy_eq, v0, t0, ht0, hv0⟩
      refine ⟨x, hy_eq, (hIff x).mpr ?_⟩
      let P := 2 ^ (c * (x.length + 1) ^ k + c)
      have hP_le : P ≤ wNP.length := by
        rw [hwNP_len, hy_eq, padFamily_length]
        have h1 : 2 * x.length + 1 + P + 1 ≤ (2 * x.length + 1 + P + 1) ^ 2 :=
          Nat.le_self_pow (by omega) _
        have h2 := Nat.le_mul_of_pos_left ((2 * x.length + 1 + P + 1) ^ 2) (by omega : 0 < cNP)
        dsimp only [P] at h1 h2 ⊢; omega
      exact ⟨wNP.take P, by simp [P, hP_le], v0, t0, ht0, hv0⟩

/-- **Flagship Theorem 2 (Generalized, Allender–Holden–Kabanets 2017):**
If `A ∈ PSPACE` satisfies `PolyOracleComplete A` and every `InNP` language reduces to
`OracleMCSP A` via `LogspaceManyOneRed`, then `InNEXP ⊆ InPSPACE`. -/
theorem ahk17_np_logspace_mcsp_any_oracle_implies_nexp_in_pspace {A : Oracle}
    (hA : InPSPACE (fun w => A w = true))
    (hComp : PolyOracleComplete A)
    (hRed : ∀ L : Word → Prop, InNP L → LogspaceManyOneRed L (OracleMCSP A)) :
    ∀ L : Word → Prop, InNEXP L → InPSPACE L := by
  intro L hL
  rcases nexp_pad_in_np hL with ⟨c, k, hPadNP⟩
  rcases hRed (paddedLang L c k) hPadNP with ⟨f, hf⟩
  let famComp : SuccinctWordFamily (fun x => f.evalWord (padFamily c k x)) :=
    ahk17_succinct_logspace_bit_pspace (padFamily_succinct c k) f
  have hCompP : InPSPACE (fun x => OracleMCSP A (f.evalWord (padFamily c k x))) :=
    ahk17_succinct_mcsp_any_pspace_oracle_in_pspace famComp hA hComp
  rcases hCompP with ⟨cP, kP, pP, hpP⟩
  refine ⟨cP, kP, pP, fun x => ?_⟩
  rcases hpP x with ⟨v, t, ht, hiff⟩
  exact ⟨v, t, ht, hiff.trans ((hf (padFamily c k x)).symm.trans (paddedLang_padFamily_iff L c k x))⟩

/-- **Flagship Theorem 2 (`ahk17_np_logspace_mcsp_qbf_implies_nexp_in_pspace`):**
If every `InNP` language reduces to `OracleMCSP qbfOracle` under logspace many-one reductions
`LogspaceManyOneRed`, then `InNEXP ⊆ InPSPACE`. -/
theorem ahk17_np_logspace_mcsp_qbf_implies_nexp_in_pspace
    (hRed : ∀ L : Word → Prop, InNP L → LogspaceManyOneRed L (OracleMCSP qbfOracle)) :
    ∀ L : Word → Prop, InNEXP L → InPSPACE L :=
  ahk17_np_logspace_mcsp_any_oracle_implies_nexp_in_pspace
    qbfOracle_in_pspace qbfOracle_polyOracleComplete hRed

/-! ## Section 2: Non-Uniform / Zero-Error Escape & Concrete `m = 2` Witnesses -/

/-- **Non-Uniform `PSPACE` Circuits via `qbfOracle` (`ahk17_pspace_in_ppoly_mcsp_qbf`):**
Every language `L` in `InPSPACE` admits a polynomial size bound `s(m) = cQ * (m + 1) ^ kQ + cQ`
such that for every input width `m`, the `m`-bit slice `z ↦ decide (L (List.ofFn z))` has a
well-formed `qbfOracle`-circuit of size at most `s(m)`, and its encoded truth table lies in
`OracleMCSP qbfOracle` at threshold `s(m)`. -/
theorem ahk17_pspace_in_ppoly_mcsp_qbf {L : Word → Prop} (hL : InPSPACE L) :
    ∃ cQ kQ : Nat, ∀ m : Nat,
      let f : (Fin m → Bool) → Bool := by
        classical
        exact fun z => decide (L (List.ofFn z))
      HasOracleCircuit qbfOracle m f (cQ * (m + 1) ^ kQ + cQ) ∧
      OracleMCSP qbfOracle (encodeMCSP m (encodeTT m f) (cQ * (m + 1) ^ kQ + cQ)) := by
  classical
  rcases hL with ⟨c, k, p, hp⟩
  let bBodyP : SpaceProg := pAdd (pMul (.const c) (pPow .inLen (.const k))) (.const c)
  let subBP : SpaceProg := pAdd (pMul (.const 4) (pAdd bBodyP .inLen)) (.const 64)
  let pStrip : SpaceProg :=
    .comp (.subInput (pSub .inLen (.const 1)) (.comp .inBit (pAdd .snd (.const 1))) p)
      (.pair subBP (.const 0))
  let cB := 16 * (c + 1) + 32 * (Nat.size c + Nat.size k + k + 8) + 256
  let kB := k + 1
  rcases qbfOracle_polyOracleComplete pStrip cB kB with ⟨cQ, kQ, hQ⟩
  refine ⟨cQ, kQ, fun m => ?_⟩
  obtain ⟨reqB, hreq_def⟩ : ∃ reqB, reqB = cB * (2 * ([] : Word).length + 1 + m + 1) ^ kB + cB := ⟨_, rfl⟩
  obtain ⟨Bbody, hBbody_def⟩ : ∃ Bbody, Bbody = c * (m + 1) ^ k + c := ⟨_, rfl⟩
  obtain ⟨subB, hsubB_def⟩ : ∃ subB, subB = 4 * (Bbody + (m + 1)) + 64 := ⟨_, rfl⟩
  have hreq_ge : 8 * Bbody + 32 * (Nat.size c + Nat.size k + k * Nat.size (m + 1) + m + 8) + 256 ≤ reqB := by
    obtain ⟨Pow, hPow_def⟩ : ∃ Pow, Pow = (m + 2) ^ (k + 1) := ⟨_, rfl⟩
    have hP1 : 1 ≤ Pow := by rw [hPow_def]; exact Nat.one_le_pow _ _ (by omega)
    have hpow1 : (m + 1) ^ k ≤ Pow := by
      rw [hPow_def]
      calc (m + 1) ^ k ≤ (m + 2) ^ k := Nat.pow_le_pow_left (by omega) k
        _ ≤ (m + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hlin : m + 2 ≤ Pow := by rw [hPow_def]; exact Nat.le_self_pow (by omega) (m + 2)
    have hm1_sz : Nat.size (m + 1) ≤ m + 1 := nat_size_le_self (m + 1)
    have hkm : k * Nat.size (m + 1) ≤ k * Pow := Nat.mul_le_mul_left k (le_trans hm1_sz (by omega))
    have hB_le : Bbody ≤ c * Pow + c := by
      have := Nat.mul_le_mul_left c hpow1; rw [hBbody_def]; omega
    have hsc : Nat.size c ≤ Nat.size c * Pow := Nat.le_mul_of_pos_right _ (by omega)
    have hsk : Nat.size k ≤ Nat.size k * Pow := Nat.le_mul_of_pos_right _ (by omega)
    have hbase : 2 * ([] : Word).length + 1 + m + 1 = m + 2 := by simp; omega
    have hreq_eq : reqB = cB * Pow + cB := by rw [hreq_def, hbase, hPow_def]
    have hcoef : 8 * c + 32 * (Nat.size c + Nat.size k + k + 8) + 256 ≤ cB := by
      dsimp only [cB]; omega
    have hmul := Nat.mul_le_mul_right Pow hcoef
    have hexp : (8 * c + 32 * (Nat.size c + Nat.size k + k + 8) + 256) * Pow =
        8 * (c * Pow) +
        32 * (Nat.size c * Pow + Nat.size k * Pow + k * Pow + 8 * Pow) + 256 * Pow := by ring
    have hc8 : 8 * c ≤ cB := by dsimp only [cB]; omega
    linarith only [hreq_eq, hmul, hexp, hB_le, hkm, hsc, hsk, hlin, hP1, hc8]
  have hQ_m := hQ [] m
  have hfn_eq : (fun z : Fin m → Bool =>
      match evalST reqB pStrip (wordOracle (encodeInputPair [] (List.ofFn z))) 0 with
      | some (v, _) => @decide (v ≠ 0) inferInstance
      | none => false) = (fun z : Fin m → Bool => decide (L (List.ofFn z))) := by
    funext z
    let x := List.ofFn z
    let w := encodeInputPair [] x
    have hx_len : x.length = m := by simp [x]
    have hw_eq : w = false :: x := by simp [w, encodeInputPair, unary]
    have hw_len : w.length = m + 1 := by simp [hw_eq, hx_len]
    have h1sz : Nat.size 1 = 1 := by decide
    have h4sz : Nat.size 4 = 3 := by decide
    have h64sz : Nat.size 64 = 7 := by decide
    have h0sz : Nat.size 0 = 0 := Nat.size_zero
    have hsub_lt : subB < reqB := by omega
    have hlen_sz : Nat.size w.length ≤ m + 1 := by rw [hw_len]; exact nat_size_le_self (m + 1)
    have hlen_e : EvalOk reqB .inLen (wordOracle w) 0 (m + 1) := by
      simpa [wordOracle_len, hw_len] using evalOk_inLen (wordOracle w) 0 (by simp)
        (by rw [wordOracle_len]; omega)
    have hbBody_e : EvalOk reqB bBodyP (wordOracle w) 0 Bbody := by
      have hpow := evalOk_pPow (by simp) hlen_e (evalOk_const _ _ k (by simp) (by omega))
        (by have := size_pair_le (m + 1) k; have := nat_size_le_self (m + 1); omega)
        (le_trans (size_pow_le (m + 1) k) (by omega))
      have hmul := evalOk_pMul (by simp) (evalOk_const _ _ c (by simp) (by omega)) hpow
        (by have := size_pair_le c ((m + 1) ^ k); have := size_pow_le (m + 1) k; omega)
        (by have := size_mul_le c ((m + 1) ^ k); have := size_pow_le (m + 1) k; omega)
      rw [hBbody_def]
      exact evalOk_pAdd (by simp) hmul (evalOk_const _ _ c (by simp) (by omega))
        (by have := size_pair_le (c * (m + 1) ^ k) c; have := size_mul_le c ((m + 1) ^ k)
            have := size_pow_le (m + 1) k; omega)
        (le_trans (nat_size_le_self _) (by rw [← hBbody_def]; omega))
    have hsubB_e : EvalOk reqB subBP (wordOracle w) 0 subB := by
      have hbm := evalOk_pAdd (by simp) hbBody_e hlen_e
        (by have := size_pair_le Bbody (m + 1); have := nat_size_le_self Bbody
            have := nat_size_le_self (m + 1); omega)
        (le_trans (nat_size_le_self _) (by omega))
      have h4 := evalOk_pMul (by simp) (evalOk_const _ _ 4 (by simp) (by omega)) hbm
        (by have := size_pair_le 4 (Bbody + (m + 1)); have := nat_size_le_self (Bbody + (m + 1)); omega)
        (le_trans (nat_size_le_self _) (by omega))
      rw [hsubB_def]
      exact evalOk_pAdd (by simp) h4 (evalOk_const _ _ 64 (by simp) (by omega))
        (by have := size_pair_le (4 * (Bbody + (m + 1))) 64
            have := nat_size_le_self (4 * (Bbody + (m + 1))); omega)
        (le_trans (nat_size_le_self _) (by rw [← hsubB_def]; omega))
    have harg_sz : Nat.size (Nat.pair subB 0) ≤ reqB := by
      have := size_pair_le subB 0; have := nat_size_le_self subB; omega
    rcases hp x with ⟨v, tV, htV, hiffV⟩
    have hBbody_le : Bbody ≤ reqB := by omega
    have hsub_ok : EvalOk reqB pStrip (wordOracle w) 0 v := by
      apply evalOk_comp (by simp)
        (evalOk_pair (by simp) hsubB_e (evalOk_const _ _ 0 (by simp) (by simp)) harg_sz)
      apply evalOk_subInput (B_body := Bbody) hBbody_le hsub_lt _ _ _ _ 0 x v harg_sz
      · have hlen_sub : EvalOk subB .inLen (wordOracle w) 0 (m + 1) := by
          simpa [wordOracle_len, hw_len] using evalOk_inLen (wordOracle w) 0 (by simp)
            (by rw [wordOracle_len]; omega)
        have hres := evalOk_pSub (by simp) hlen_sub (evalOk_const _ _ 1 (by simp) (by omega))
          (by have := size_pair_le (m + 1) 1; have := nat_size_le_self (m + 1); omega)
          (le_trans (nat_size_le_self _) (by omega))
        simpa [hx_len] using hres
      · intro j hj
        have haj : Nat.size (Nat.pair 0 j) ≤ subB := by
          have := size_pair_le 0 j; omega
        have hj_e : EvalOk subB .snd (wordOracle w) (Nat.pair 0 j) j := by
          simpa [Nat.unpair_pair] using evalOk_snd _ (Nat.pair 0 j) haj
        have hj1_sz : Nat.size (j + 1) ≤ subB := by
          have := size_add_le j 1; omega
        have hj1_e := evalOk_pAdd haj hj_e (evalOk_const _ _ 1 haj (by omega))
          (by have := size_pair_le j 1; omega) hj1_sz
        have hbit_e := evalOk_comp haj hj1_e (evalOk_inBit_word w (j + 1) hj1_sz (by omega))
        rcases hbit_e with ⟨t, ht⟩
        have hget : w.getD (j + 1) false = x.getD j false := by simp [hw_eq]
        exact ⟨_, t, ht, by rw [hget]; cases x.getD j false <;> simp⟩
      · exact ⟨tV, by rw [hBbody_def, ← hx_len]; exact htV⟩
    rcases hsub_ok with ⟨tOut, htOut⟩
    dsimp only [w, x] at htOut
    rw [htOut]
    exact Bool.eq_iff_iff.mpr (by simpa [x] using hiffV)
  have hcirc : HasOracleCircuit qbfOracle m (fun z => decide (L (List.ofFn z)))
      (cQ * (m + 1) ^ kQ + cQ) := by
    have hQ' : HasOracleCircuit qbfOracle m
        (fun z : Fin m → Bool =>
          match evalST reqB pStrip (wordOracle (encodeInputPair [] (List.ofFn z))) 0 with
          | some (v, _) => @decide (v ≠ 0) inferInstance
          | none => false)
        (cQ * (m + 1) ^ kQ + cQ) := by
      have hlen0 : (cQ * (([] : Word).length + m + 1) ^ kQ + cQ) = cQ * (m + 1) ^ kQ + cQ := by
        simp
      rw [← hlen0, hreq_def]
      convert hQ_m using 2
    rwa [hfn_eq] at hQ'
  refine ⟨hcirc, ?_⟩
  rw [oracleMCSP_encodeMCSP_iff (encodeTT_length m _), decodeTT_encodeTT]
  exact hcirc

/-- **Flagship Theorem 3 (`ahk17_pspace_reduces_non_succinct_to_mcsp_qbf`):**
Contrasts the unconditional logspace many-one non-completeness of `OracleMCSP qbfOracle` for
`InPSPACE` against its membership in `InPSPACE`, polynomial-size `qbfOracle` circuits for every
`InPSPACE` slice (`ahk17_pspace_in_ppoly_mcsp_qbf`), and single-query zero-error randomized
certification of `qbfOracle`-hard truth tables with probability at least `3/4`
(`ahk17_zpp_mcsp_qbf_certifies_hard_table`). -/
theorem ahk17_pspace_reduces_non_succinct_to_mcsp_qbf :
    InPSPACE (OracleMCSP qbfOracle) ∧
    ¬ (∀ L : Word → Prop, InPSPACE L → LogspaceManyOneRed L (OracleMCSP qbfOracle)) ∧
    (∀ L : Word → Prop, InPSPACE L → ∃ cQ kQ : Nat, ∀ m : Nat,
      let f : (Fin m → Bool) → Bool := by
        classical
        exact fun z => decide (L (List.ofFn z))
      HasOracleCircuit qbfOracle m f (cQ * (m + 1) ^ kQ + cQ) ∧
      OracleMCSP qbfOracle (encodeMCSP m (encodeTT m f) (cQ * (m + 1) ^ kQ + cQ))) ∧
    (∀ m s : Nat, 5 ≤ m → m * (3 * s + 1) + 2 ≤ 2 ^ m →
      (∀ f : (Fin m → Bool) → Bool,
        ¬ OracleMCSP qbfOracle (encodeMCSP m (encodeTT m f) s) ↔
          ¬ HasOracleCircuit qbfOracle m f s) ∧
      3 * 2 ^ (2 ^ m) ≤
        4 * (Finset.univ.filter (fun f : (Fin m → Bool) → Bool =>
          ¬ HasOracleCircuit qbfOracle m f s)).card) :=
  ⟨ahk17_mcsp_qbf_in_pspace,
   ahk17_mcsp_qbf_not_logspace_complete_for_pspace.2,
   fun _ hL => ahk17_pspace_in_ppoly_mcsp_qbf hL,
   fun _ _ hm hs => ahk17_zpp_mcsp_qbf_certifies_hard_table hm hs⟩

/-! ### Concrete `m = 2` and `XOR_2` `decide` Witnesses -/

/-- The `2`-variable Boolean exclusive-OR function `XOR_2`. -/
def xor2Fn (x : Fin 2 → Bool) : Bool := xor (x 0) (x 1)

/-- Concrete oracle answering `XOR_2` on length-`2` words and `false` elsewhere. -/
def xor2Oracle (w : Word) : Bool :=
  match w with
  | [b0, b1] => xor b0 b1
  | _ => false

/-- Explicit oracle-free DAG circuit of size `7` computing `XOR_2`:
gates `0: x_0`, `1: x_1`, `2: ¬x_0`, `3: ¬x_1`, `4: x_0 ∧ ¬x_1`, `5: ¬x_0 ∧ x_1`, `6: g_4 ∨ g_5`. -/
def xor2Circuit : OracleCircuit 2 where
  gates :=
    [ .inputGate 0
    , .inputGate 1
    , .notGate 0
    , .notGate 1
    , .andGate 0 3
    , .andGate 2 1
    , .orGate 4 5 ]
  output := 6

/-- **Concrete `XOR_2` Compression Witness (`ahk17_xor2_oracle_compression_witness`):**
Kernel-checked verification that `xor2Circuit` is oracle-free of size `7` computing `XOR_2`,
while `sliceOracleCircuit 2` computes `XOR_2` using one `xor2Oracle` gate in size `5 < 7`. -/
theorem ahk17_xor2_oracle_compression_witness :
    xor2Circuit.WellFormed ∧ xor2Circuit.isOracleFree = true ∧ xor2Circuit.size = 7 ∧
    (∀ x : Fin 2 → Bool, evalOracleCircuit emptyOracle xor2Circuit x = xor2Fn x) ∧
    (sliceOracleCircuit 2).WellFormed ∧ (sliceOracleCircuit 2).size = 5 ∧
    (∀ x : Fin 2 → Bool, evalOracleCircuit xor2Oracle (sliceOracleCircuit 2) x = xor2Fn x) ∧
    OracleMCSP emptyOracle (encodeMCSP 2 (encodeTT 2 xor2Fn) 7) ∧
    OracleMCSP xor2Oracle (encodeMCSP 2 (encodeTT 2 xor2Fn) 5) := by
  have hwf_x : xor2Circuit.WellFormed := by
    refine ⟨Or.inr (by decide), fun i hi => ?_⟩
    have hi7 : i < 7 := by simpa [xor2Circuit] using hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [xor2Circuit, OracleGate.WellFormed]
    | _ + 7 => omega
  have hof_x : xor2Circuit.isOracleFree = true := by decide
  have hsz_x : xor2Circuit.size = 7 := by decide
  have hev_x : ∀ x : Fin 2 → Bool, evalOracleCircuit emptyOracle xor2Circuit x = xor2Fn x := by
    decide
  have hwf_s : (sliceOracleCircuit 2).WellFormed := sliceOracleCircuit_wellFormed 2
  have hsz_s : (sliceOracleCircuit 2).size = 5 := sliceOracleCircuit_size 2
  have hev_s : ∀ x : Fin 2 → Bool,
      evalOracleCircuit xor2Oracle (sliceOracleCircuit 2) x = xor2Fn x := by
    decide
  refine ⟨hwf_x, hof_x, hsz_x, hev_x, hwf_s, hsz_s, hev_s, ?_, ?_⟩
  · rw [oracleMCSP_encodeMCSP_iff (encodeTT_length 2 xor2Fn), decodeTT_encodeTT]
    exact ⟨xor2Circuit, hwf_x, le_of_eq hsz_x, funext hev_x⟩
  · rw [oracleMCSP_encodeMCSP_iff (encodeTT_length 2 xor2Fn), decodeTT_encodeTT]
    exact ⟨sliceOracleCircuit 2, hwf_s, le_of_eq hsz_s, funext hev_s⟩

/-- **Exhaustive `m = 2` Triviality Witness (`ahk17_m2_exhaustive_dnf_witness`):**
All `16` two-variable Boolean functions have well-formed, oracle-free DNF circuits of size at
most `trivialSize 2 = 26`, verified exhaustively on every truth table. -/
theorem ahk17_m2_exhaustive_dnf_witness :
    Fintype.card ((Fin 2 → Bool) → Bool) = 16 ∧
    trivialSize 2 = 26 ∧
    (∀ f : (Fin 2 → Bool) → Bool,
      (dnfCircuit 2 f).WellFormed ∧
      (dnfCircuit 2 f).isOracleFree = true ∧
      (dnfCircuit 2 f).size ≤ 26 ∧
      (∀ x : Fin 2 → Bool, evalOracleCircuit emptyOracle (dnfCircuit 2 f) x = f x)) := by
  refine ⟨by decide, by decide, fun f => ?_⟩
  refine ⟨finiteSupportCircuit_wellFormed 2 _, finiteSupportCircuit_oracleFree 2 _,
    dnfCircuit_size_le 2 f, fun x => congrFun (evalOracleCircuit_dnfCircuit emptyOracle 2 f) x⟩

/-! ## Section 3: Five Public `PNP` Bridges & Unified Atlas Capstone -/

/-- **Bridge 1 (`ahk17_window_collapse_meta_complexity_bridge`):**
Connects `PNP.WindowCollapseAndMetaComplexity`'s time-bounded incompressibility of
`firstHardTable` and `NP`/`coNP` polarity barrier with the oracle-independent Shannon lower bound
for `OracleMCSP A` across all oracles `A`. -/
theorem ahk17_window_collapse_meta_complexity_bridge :
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
        (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
    (∀ (A : Oracle) (m s : Nat), 5 ≤ m → m * (3 * s + 1) < 2 ^ m →
      ∃ T : Word, T.length = 2 ^ m ∧ ¬ OracleMCSPPair A m T s ∧
        ¬ OracleMCSP A (encodeMCSP m T s)) ∧
    (∀ Comp : Word → Bool, PNP.SATCertificate.InNP Comp →
      PNP.SATCertificate.PolyPrimrecReduces Comp PNP.SATCertificate.satWord) :=
  ⟨fun _ _ hS => PNP.WindowCollapseAndMetaComplexity.firstHardTable_time_bounded_incompressible hS,
   fun A _ _ hm hs => ahk17_oracle_shannon_lower_bound A hm hs,
   PNP.WindowCollapseAndMetaComplexity.meta_complexity_np_conp_polarity_barrier.1⟩

/-- **Bridge 2 (`ahk17_self_reducible_pspace_bridge`):**
Links `PNP.SelfReduciblePSPACE`'s `TQBF` local self-reducibility and uniform collapsing-oracle
impossibility to the unconditional logspace non-completeness of `OracleMCSP qbfOracle` for
`InPSPACE`. -/
theorem ahk17_self_reducible_pspace_bridge :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (InPSPACE (OracleMCSP qbfOracle) ∧
      ¬ (∀ L : Word → Prop, InPSPACE L → LogspaceManyOneRed L (OracleMCSP qbfOracle))) :=
  ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   ahk17_mcsp_qbf_not_logspace_complete_for_pspace⟩

/-- **Bridge 3 (`ahk17_cks_aptime_pspace_bridge`):**
Connects `PNP.CKSAPTimeEqPSPACETheorem`'s `APTIME = PSPACE` path-replay simulations and `TQBF`
in `DSPACE` to `OracleMCSP qbfOracle ∈ InPSPACE` and the unconditional Space Hierarchy separation
`pspace_strict_subset_expspace`. -/
theorem ahk17_cks_aptime_pspace_bridge :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
       PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩ qs.length [] =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    InPSPACE (OracleMCSP qbfOracle) ∧
    (∃ D : Word → Prop, InEXPSPACE D ∧ ¬ InPSPACE D) :=
  ⟨⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
   ahk17_mcsp_qbf_in_pspace,
   pspace_strict_subset_expspace⟩

/-- **Bridge 4 (`ahk17_finite_automata_oracle_mcsp_bridge`):**
For every explicit finite word list `words : List Word`, width `m`, and oracle `A`, the compiled
DFA decider `PNP.FiniteAutomata.decideWord words` is regular (`list_language_regular`) and its
`m`-bit slice is computed by an oracle-free `OracleCircuit m` of size at most
`2 * m + 2 + (m + 1) * words.length` — placing its truth table inside
`OracleMCSP emptyOracle ⊆ OracleMCSP A` at a linear threshold in `m * words.length`. -/
theorem ahk17_finite_automata_oracle_mcsp_bridge (words : List Word) (m : Nat) (A : Oracle) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    HasOracleCircuit emptyOracle m
      (fun x : Fin m → Bool => PNP.FiniteAutomata.decideWord words (List.ofFn x))
      (2 * m + 2 + (m + 1) * words.length) ∧
    OracleMCSP emptyOracle
      (encodeMCSP m (encodeTT m (fun x : Fin m → Bool =>
        PNP.FiniteAutomata.decideWord words (List.ofFn x)))
        (2 * m + 2 + (m + 1) * words.length)) ∧
    OracleMCSP A
      (encodeMCSP m (encodeTT m (fun x : Fin m → Bool =>
        PNP.FiniteAutomata.decideWord words (List.ofFn x)))
        (2 * m + 2 + (m + 1) * words.length)) := by
  let as : List (Fin m → Bool) :=
    words.filterMap (fun w =>
      if h : w.length = m then some (fun i : Fin m => w[i.val]'(by omega)) else none)
  have has_len : as.length ≤ words.length := List.length_filterMap_le _ words
  have has_mem : ∀ x : Fin m → Bool, x ∈ as ↔ List.ofFn x ∈ words := by
    intro x
    simp only [as, List.mem_filterMap]
    constructor
    · rintro ⟨w, hw_mem, hw_eq⟩
      split_ifs at hw_eq with hlen
      simp only [Option.some.injEq] at hw_eq
      have hof : List.ofFn x = w := by
        apply List.ext_getElem
        · simp [hlen]
        · intro j hj1 hj2
          simp [← hw_eq]
      rwa [hof]
    · intro hx_mem
      refine ⟨List.ofFn x, hx_mem, ?_⟩
      simp only [List.length_ofFn, ↓reduceDIte, Option.some.injEq]
      funext i
      simp
  have hcirc : HasOracleCircuit emptyOracle m
      (fun x : Fin m → Bool => PNP.FiniteAutomata.decideWord words (List.ofFn x))
      (2 * m + 2 + (m + 1) * words.length) := by
    refine ⟨finiteSupportCircuit m as, finiteSupportCircuit_wellFormed m as, ?_, ?_⟩
    · rw [finiteSupportCircuit_size]
      have := Nat.mul_le_mul_left (m + 1) has_len
      omega
    · funext x
      rw [evalOracleCircuit_finiteSupportCircuit]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, has_mem x, ← PNP.FiniteAutomata.decideWord_iff words (List.ofFn x)]
  have hmcsp0 : OracleMCSP emptyOracle
      (encodeMCSP m (encodeTT m (fun x : Fin m → Bool =>
        PNP.FiniteAutomata.decideWord words (List.ofFn x)))
        (2 * m + 2 + (m + 1) * words.length)) := by
    rw [oracleMCSP_encodeMCSP_iff (encodeTT_length m _), decodeTT_encodeTT]
    exact hcirc
  exact ⟨PNP.FiniteAutomata.list_language_regular words, hcirc, hmcsp0,
    oracleMCSP_empty_subset A hmcsp0⟩

/-- **Bridge 5 (`ahk17_grand_barrier_synthesis_bridge`):**
Joins `PNP.GrandBarrierSynthesis`'s seven-way `¬ InP satWord` equivalence and four-barrier
escape-route synthesis (under `Entailment.Consistent Peano`) with the AHK17 meta-complexity
non-completeness and conditional `NEXP ⊆ PSPACE` collapse theorems. -/
theorem ahk17_grand_barrier_synthesis_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
    (InPSPACE (OracleMCSP qbfOracle) ∧
      ¬ (∀ L : Word → Prop, InPSPACE L → LogspaceManyOneRed L (OracleMCSP qbfOracle))) ∧
    ((∀ L : Word → Prop, InNP L → LogspaceManyOneRed L (OracleMCSP qbfOracle)) →
      ∀ L : Word → Prop, InNEXP L → InPSPACE L) :=
  ⟨PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
   ahk17_mcsp_qbf_not_logspace_complete_for_pspace,
   ahk17_np_logspace_mcsp_qbf_implies_nexp_in_pspace⟩

/-- **Unified Grand Atlas (`ahk17_oracle_mcsp_grand_atlas`):**
Master capstone theorem bundling all core Allender–Holden–Kabanets (2017) meta-complexity results
together with sharpness witnesses and all five live public `PNP` bridges:
1. Oracle-independent Shannon lower bound and oracle-free Lupanov large-threshold triviality;
2. Unconditional `PSPACE ⊊ EXPSPACE` hierarchy and `OracleMCSP qbfOracle ∈ InPSPACE`;
3. Flagship Theorem 1: `OracleMCSP A` is not `≤_m^L`-complete for `InPSPACE` for `qbfOracle` and
   for every `PolyOracleComplete` `A ∈ PSPACE`;
4. Flagship Theorem 2: `NP ≤_m^L OracleMCSP qbfOracle → NEXP ⊆ PSPACE`;
5. Flagship Theorem 3: Non-uniform `qbfOracle` circuits for every `InPSPACE` slice and zero-error
   single-query hard-table certification with probability `≥ 3/4`;
6. Single-oracle-gate strict separation (`m = 10, s = 21`) and `m = 2` `XOR_2` / DNF witnesses;
7. Five live bridges to `WindowCollapseAndMetaComplexity`, `SelfReduciblePSPACE`,
   `CKSAPTimeEqPSPACETheorem`, `FiniteAutomata`, and `GrandBarrierSynthesis`. -/
theorem ahk17_oracle_mcsp_grand_atlas [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Oracle-independent Shannon lower bound & large-threshold triviality:
    ((∀ (A : Oracle) (m s : Nat), 5 ≤ m → m * (3 * s + 1) < 2 ^ m →
        ∃ T : Word, T.length = 2 ^ m ∧ ¬ OracleMCSPPair A m T s ∧
          ¬ OracleMCSP A (encodeMCSP m T s)) ∧
     (∀ (A : Oracle) (m s : Nat) (T : Word), T.length = 2 ^ m → trivialSize m ≤ s →
        OracleMCSPPair A m T s ∧ OracleMCSP A (encodeMCSP m T s))) ∧
    -- (2) Unconditional `PSPACE ⊊ EXPSPACE` & `MCSP^{QBF} ∈ PSPACE`:
    ((∃ D : Word → Prop, InEXPSPACE D ∧ ¬ InPSPACE D) ∧
     InPSPACE (OracleMCSP qbfOracle)) ∧
    -- (3) Flagship Theorem 1 (generalized & `qbfOracle`):
    ((∀ A : Oracle, InPSPACE (fun w => A w = true) → PolyOracleComplete A →
        ¬ (∀ L : Word → Prop, InPSPACE L → LogspaceManyOneRed L (OracleMCSP A))) ∧
     ¬ (∀ L : Word → Prop, InPSPACE L → LogspaceManyOneRed L (OracleMCSP qbfOracle))) ∧
    -- (4) Flagship Theorem 2 (`NP ≤_m^L MCSP^{QBF} → NEXP ⊆ PSPACE`):
    ((∀ L : Word → Prop, InNP L → LogspaceManyOneRed L (OracleMCSP qbfOracle)) →
      ∀ L : Word → Prop, InNEXP L → InPSPACE L) ∧
    -- (5) Flagship Theorem 3 (`PSPACE` non-uniform circuits & `ZPP` certification):
    ((∀ L : Word → Prop, InPSPACE L → ∃ cQ kQ : Nat, ∀ m : Nat,
        let f : (Fin m → Bool) → Bool := by
          classical
          exact fun z => decide (L (List.ofFn z))
        HasOracleCircuit qbfOracle m f (cQ * (m + 1) ^ kQ + cQ) ∧
        OracleMCSP qbfOracle (encodeMCSP m (encodeTT m f) (cQ * (m + 1) ^ kQ + cQ))) ∧
     (∀ m s : Nat, 5 ≤ m → m * (3 * s + 1) + 2 ≤ 2 ^ m →
        3 * 2 ^ (2 ^ m) ≤
          4 * (Finset.univ.filter (fun f : (Fin m → Bool) → Bool =>
            ¬ HasOracleCircuit qbfOracle m f s)).card)) ∧
    -- (6) Sharpness & concrete `m = 2` witnesses:
    ((∃ (A : Oracle) (T : Word), T.length = 2 ^ 10 ∧
        (∀ w, OracleMCSP emptyOracle w → OracleMCSP A w) ∧
        OracleMCSP A (encodeMCSP 10 T 21) ∧
        ¬ OracleMCSP emptyOracle (encodeMCSP 10 T 21)) ∧
     (OracleMCSP emptyOracle (encodeMCSP 2 (encodeTT 2 xor2Fn) 7) ∧
      OracleMCSP xor2Oracle (encodeMCSP 2 (encodeTT 2 xor2Fn) 5))) ∧
    -- (7) Five live public `PNP` bridges:
    ((∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
     (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩ qs.length [] =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
     (∀ (words : List Word) (m : Nat) (A : Oracle),
        OracleMCSP A (encodeMCSP m (encodeTT m (fun x : Fin m → Bool =>
          PNP.FiniteAutomata.decideWord words (List.ofFn x)))
          (2 * m + 2 + (m + 1) * words.length))) ∧
     ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨⟨fun A _ _ hm hs => ahk17_oracle_shannon_lower_bound A hm hs,
    fun A _ _ _ hT hs => ahk17_trivial_large_threshold A hT hs⟩,
   ⟨pspace_strict_subset_expspace, ahk17_mcsp_qbf_in_pspace⟩,
   ⟨fun _ hA hC => ahk17_mcsp_any_pspace_oracle_not_logspace_complete hA hC,
    ahk17_mcsp_qbf_not_logspace_complete_for_pspace.2⟩,
   ahk17_np_logspace_mcsp_qbf_implies_nexp_in_pspace,
   ⟨fun _ hL => ahk17_pspace_in_ppoly_mcsp_qbf hL,
    fun _ _ hm hs => (ahk17_zpp_mcsp_qbf_certifies_hard_table hm hs).2⟩,
   ⟨ahk17_single_oracle_gate_strict_separation_m10,
    ⟨ahk17_xor2_oracle_compression_witness.2.2.2.2.2.2.2.1,
     ahk17_xor2_oracle_compression_witness.2.2.2.2.2.2.2.2⟩⟩,
   ⟨ahk17_window_collapse_meta_complexity_bridge.1,
    ahk17_self_reducible_pspace_bridge.1,
    ahk17_cks_aptime_pspace_bridge.2.1,
    fun words m A => (ahk17_finite_automata_oracle_mcsp_bridge words m A).2.2.2,
    ahk17_grand_barrier_synthesis_bridge.1⟩⟩

end PNP.OracleMCSPAllenderHoldenKabanets17Atlas

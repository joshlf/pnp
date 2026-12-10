/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS25CircuitDagBridgeCore
import PNP.KS25DagTrimmingCore
import PNP.KS25ConfidencePotentialCore
import PNP.KS25ConfidenceAndSimulationCore
import Mathlib.Tactic.Linarith

/-!
# KS '25 Section 4.3: Trace Extraction, `Lemma 4.11`, and Maximal Interval Decomposition

This module formalizes trace extraction (`Equations (23) & (25)`), `Lemma 4.11` (Section 4.3),
and the reusable maximal disjoint interval decomposition (`Equations (28) & (31)`) from
Yael Tauman Kalai and Raghuvansh R. Saxena, *Polynomial Size, Short-Circuit Resilient Circuits
for `NC`* (*ITCS 2025*, LIPIcs Vol. 325, Art. 90,
`https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`,
`https://eccc.weizmann.ac.il/report/2025/013/`).

## Main Contents

1. **Arithmetic Helpers & Trace Extraction (`Equations (23) & (25)`):**
   - Proves `digitSum_succ_le`, `confC_succ_sub_le_c_mul`, `zDigit_lowest_of_pow_dvd`, and
     `confC_top_sub_one_le_step`.
   - Defines `SimChainA` and `SimChainB` and proves `extractSimChainA` / `extractSimChainB`
     extracting rooted simulation chains with total Alice/Bob error budgets bounded by `Θ`.
2. **Output Correctness (`Lemma 4.11`, Section 4.3):**
   - Proves `ks25_lemma_4_11`: every pair `((x, ξA), (y, ξB)) ∈ R'_{Θ, v'}` at an output sink
     `v(v') ∈ V_O` satisfies `S x y o` (proving both Alice and Bob projections explicitly).
3. **Maximal Disjoint Interval Decomposition (`Equations (28) & (31)`):**
   - Defines `maxIntervalsAux` and `maxIntervals`, proves strict separation, endpoint maximality,
     exact `Int`-valued sum splitting (`maxIntervals_spec`), and left-endpoint error charging
     (`maxIntervals_left_sum_le`).

## References

- Yael Tauman Kalai and Raghuvansh R. Saxena (2025), *Polynomial Size, Short-Circuit Resilient
  Circuits for `NC`*, *ITCS 2025*, LIPIcs Vol. 325, Art. 90, pp. 90:1–90:18
  (`https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.KS25TraceAndIntervalCore

open Classical
open scoped BigOperators
open PNP.KS25CircuitDagBridgeCore
open PNP.KS25DagTrimmingCore
open PNP.KS25ConfidencePotentialCore
open PNP.KS25ConfidenceAndSimulationCore

/-! ## Section 1: Arithmetic Helpers, Trace Extraction (`Eqs. 23 & 25`), and `Lemma 4.11` -/

/-- Incrementing a nonnegative integer increases its base-`B` digit sum by at most `1`. -/
theorem digitSum_succ_le {B : Nat} (hb : 2 ≤ B) :
    ∀ m : Nat, digitSum B (m + 1) ≤ digitSum B m + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hq_lt : m / B < m ∨ m < B := by
      by_cases hm : m < B
      · exact Or.inr hm
      · exact Or.inl (Nat.div_lt_self (by omega) (by omega))
    have hdiv := Nat.div_add_mod m B
    have hmod_lt : m % B < B := Nat.mod_lt m (by omega)
    by_cases hr : m % B + 1 < B
    · have hm1 : m + 1 = B * (m / B) + (m % B + 1) := by omega
      have hm0 : m = B * (m / B) + m % B := by omega
      conv_lhs => rw [hm1, digitSum_mul_add hb (m / B) (m % B + 1) hr]
      conv_rhs => rw [hm0, digitSum_mul_add hb (m / B) (m % B) hmod_lt]
      omega
    · have hr_eq : m % B = B - 1 := by omega
      have hm1 : m + 1 = B * (m / B + 1) + 0 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_zero]; omega
      have hm0 : m = B * (m / B) + (B - 1) := by omega
      have hds1 : digitSum B (m + 1) = digitSum B (m / B + 1) := by
        rw [hm1, digitSum_mul_add hb (m / B + 1) 0 (by omega), Nat.zero_add]
      have hds0 : digitSum B m = digitSum B (m / B) + (B - 1) := by
        conv_lhs => rw [hm0, digitSum_mul_add hb (m / B) (B - 1) (by omega)]
        rw [Nat.add_comm]
      rcases hq_lt with hlt | hltB
      · have hih := ih (m / B) hlt
        omega
      · have hq0 : m / B = 0 := Nat.div_eq_of_lt hltB
        rw [hds1, hds0, hq0]
        have h1 : digitSum B 1 = 1 := by
          have hrew : (1 : Nat) = B * 0 + 1 := by simp
          conv_lhs => rw [hrew, digitSum_mul_add hb 0 1 (by omega), digitSum_zero]
        rw [h1, digitSum_zero]
        omega

/-- Adjacent step ratio for `confC`: for `2 ≤ B`, `2 ≤ c`, `1 ≤ z`,
`C(z + 1) - C(z) ≤ c * (C(z) - C(z - 1))`. -/
theorem confC_succ_sub_le_c_mul {B c z : Nat} (hb : 2 ≤ B) (hc : 2 ≤ c) (hz : 1 ≤ z) :
    confC B c (z + 1) - confC B c z ≤ c * (confC B c z - confC B c (z - 1)) := by
  have h1 : confC B c (z + 1) - confC B c z = c ^ (1 + digitSum B z) := confC_succ_sub B c z
  have h2 : confC B c z - confC B c (z - 1) = c ^ (1 + digitSum B (z - 1)) := by
    have hz_eq : z = (z - 1) + 1 := by omega
    conv_lhs => rw [hz_eq]
    exact confC_succ_sub B c (z - 1)
  rw [h1, h2]
  have hds : digitSum B z ≤ digitSum B (z - 1) + 1 := by
    have hz_eq : z = (z - 1) + 1 := by omega
    conv_lhs => rw [hz_eq]
    exact digitSum_succ_le hb (z - 1)
  calc
    c ^ (1 + digitSum B z) ≤ c ^ (1 + (digitSum B (z - 1) + 1)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    _ = c ^ ((1 + digitSum B (z - 1)) + 1) := by rw [Nat.add_assoc]
    _ = c * c ^ (1 + digitSum B (z - 1)) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Divisibility characterization of the lowest nonzero base-`B` digit for `ks25_lemma_4_3_le_c`:
if `B^k ∣ m` and `¬(B^(k + 1) ∣ m)`, then `zDigit B m (k + 1) ≠ 0` and all lower digits vanish. -/
theorem zDigit_lowest_of_pow_dvd {B k m : Nat} (hb : 2 ≤ B)
    (hdvd : B ^ k ∣ m) (hndvd : ¬(B ^ (k + 1) ∣ m)) :
    zDigit B m (k + 1) ≠ 0 ∧ ∀ j : Nat, 1 ≤ j → j < k + 1 → zDigit B m j = 0 := by
  obtain ⟨q, rfl⟩ := hdvd
  constructor
  · intro h0
    simp only [zDigit, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at h0
    rw [Nat.mul_div_right q (Nat.pow_pos (by omega))] at h0
    apply hndvd
    refine ⟨q / B, ?_⟩
    have hq : B * (q / B) = q := by have := Nat.div_add_mod q B; omega
    rw [Nat.pow_succ, Nat.mul_assoc, hq]
  · intro j hj1 hjk
    have hj0 : j ≠ 0 := by omega
    simp only [zDigit, hj0, ↓reduceIte]
    have hsplit : k = (j - 1) + ((k - j) + 1) := by omega
    have hrew : B ^ k * q = B ^ (j - 1) * (B * (B ^ (k - j) * q)) := by
      conv_lhs => rw [hsplit, Nat.pow_add, Nat.pow_succ]
      ring
    rw [hrew, Nat.mul_div_right _ (Nat.pow_pos (by omega)), Nat.mul_mod_right]

/-- Corollary of `Lemma 4.3` at `z = B^(c - 1) - 1` (`i* = c`):
`(c - 1)^c * C(B^(c - 1) - 1) ≤ (C(B^(c - 1)) - C(B^(c - 1) - 1)) * c^c`. -/
theorem confC_top_sub_one_le_step {B c : Nat} (hb : 2 ≤ B) (hc : 2 ≤ c) :
    (c - 1) ^ c * confC B c (B ^ (c - 1) - 1) ≤
      (confC B c (B ^ (c - 1)) - confC B c (B ^ (c - 1) - 1)) * c ^ c := by
  have hpos : 1 ≤ B ^ (c - 1) := Nat.one_le_pow _ _ (by omega)
  have hsucc : (B ^ (c - 1) - 1) + 1 = B ^ (c - 1) := by omega
  have hdvd : B ^ (c - 1) ∣ B ^ (c - 1) := dvd_refl _
  have hndvd : ¬(B ^ ((c - 1) + 1) ∣ B ^ (c - 1)) := by
    intro h
    have hle := Nat.le_of_dvd (by omega) h
    have hlt : B ^ (c - 1) < B ^ ((c - 1) + 1) :=
      Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
    omega
  have ⟨hnz, hmin⟩ := zDigit_lowest_of_pow_dvd hb hdvd hndvd
  have hc_eq : (c - 1) + 1 = c := by omega
  rw [hc_eq] at hnz hmin
  have h43 := ks25_lemma_4_3_le_c hb hc (B ^ (c - 1) - 1) (iStar := c)
    (by omega) (Nat.le_refl c) (by rw [hsucc]; exact hnz) (by rw [hsucc]; exact hmin)
  have htrunc0 : zTrunc B (B ^ (c - 1) - 1) c = 0 := by
    apply zTrunc_of_lt_pow
    have hlt : B ^ (c - 1) < B ^ c := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  rw [htrunc0, confC_zero, Nat.sub_zero, hsucc] at h43
  exact h43

/-- Rooted execution chain in `simProtocol N` extracted by iterated `Observation 3.2` for a fixed
Alice pair `(x, ξA)` (`Equations (23) & (25)`). -/
structure SimChainA {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) (Θ : Nat)
    (v' : SimVertex V c (ksNabla B c)) (x : X) (ξA : (simProtocol N).XiThetaA Θ) where
  -- Length `ℓ` of the chain `v'^(0) = rt', ..., v'^(ℓ) = v'`.
  len : Nat
  -- Chain vertices indexed by `l ∈ [0, len]`.
  seq : Nat → SimVertex V c (ksNabla B c)
  -- Root endpoint `seq 0 = rt'`.
  start_eq : seq 0 = (simProtocol N).rt
  -- Target endpoint `seq len = v'`.
  end_eq : seq len = v'
  -- Every step `(seq (l - 1), seq l)` is a directed edge in `simProtocol N`.
  step_edge : ∀ l : Nat, 1 ≤ l → l ≤ len → (seq (l - 1), seq l) ∈ (simProtocol N).edges
  -- Every prefix vertex `seq l` (`l ≤ len`) is reachable from `rt'`.
  reaches : ∀ l : Nat, l ≤ len → (simProtocol N).Reaches (simProtocol N).rt (seq l)
  -- Alice-fixed `Observation 3.2` transition witness at each step `l ∈ [1, len]`.
  step_witness : ∀ l : Nat, 1 ≤ l → l ≤ len →
    ∃ (y' : Y) (ξB' : (simProtocol N).XiThetaB Θ),
      ((x, ξA), (y', ξB')) ∈ ((simProtocol N).withTheta Θ).rect (seq (l - 1)) ∧
      ((simProtocol N).withTheta Θ).msg (seq (l - 1)) (x, ξA) (y', ξB') = seq l
  -- Total Alice-side corruptions along the chain are at most `Θ`.
  err_sum_le :
    (∑ l ∈ Finset.Icc 1 len,
      if simKind N (seq (l - 1)) = .alice ∧ (ξA.1.err (seq (l - 1))).isSome then 1 else 0) ≤ Θ

/-- Rooted execution chain in `simProtocol N` extracted by iterated `Observation 3.2` for a fixed
Bob pair `(y, ξB)` (dual of `SimChainA`). -/
structure SimChainB {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) (Θ : Nat)
    (v' : SimVertex V c (ksNabla B c)) (y : Y) (ξB : (simProtocol N).XiThetaB Θ) where
  -- Length `ℓ` of the chain `v'^(0) = rt', ..., v'^(ℓ) = v'`.
  len : Nat
  -- Chain vertices indexed by `l ∈ [0, len]`.
  seq : Nat → SimVertex V c (ksNabla B c)
  -- Root endpoint `seq 0 = rt'`.
  start_eq : seq 0 = (simProtocol N).rt
  -- Target endpoint `seq len = v'`.
  end_eq : seq len = v'
  -- Every step `(seq (l - 1), seq l)` is a directed edge in `simProtocol N`.
  step_edge : ∀ l : Nat, 1 ≤ l → l ≤ len → (seq (l - 1), seq l) ∈ (simProtocol N).edges
  -- Every prefix vertex `seq l` (`l ≤ len`) is reachable from `rt'`.
  reaches : ∀ l : Nat, l ≤ len → (simProtocol N).Reaches (simProtocol N).rt (seq l)
  -- Bob-fixed `Observation 3.2` transition witness at each step `l ∈ [1, len]`.
  step_witness : ∀ l : Nat, 1 ≤ l → l ≤ len →
    ∃ (x' : X) (ξA' : (simProtocol N).XiThetaA Θ),
      ((x', ξA'), (y, ξB)) ∈ ((simProtocol N).withTheta Θ).rect (seq (l - 1)) ∧
      ((simProtocol N).withTheta Θ).msg (seq (l - 1)) (x', ξA') (y, ξB) = seq l
  -- Total Bob-side corruptions along the chain are at most `Θ`.
  err_sum_le :
    (∑ l ∈ Finset.Icc 1 len,
      if simKind N (seq (l - 1)) = .bob ∧ (ξB.1.err (seq (l - 1))).isSome then 1 else 0) ≤ Θ

/-- Helper: counting a predicate along `(List.range len).map seq` equals the `Finset.Icc 1 len`
indicator sum. -/
theorem countP_map_range_eq_sum_Icc {α : Type} (seq : Nat → α) (p : α → Bool) :
    ∀ len : Nat,
      ((List.range len).map seq).countP p =
        ∑ l ∈ Finset.Icc 1 len, if p (seq (l - 1)) = true then 1 else 0
  | 0 => by simp
  | k + 1 => by
      rw [List.range_succ, List.map_append, List.map_singleton, List.countP_append,
        List.countP_cons, List.countP_nil, countP_map_range_eq_sum_Icc seq p k]
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      cases hpk : p (seq k)
      · simp [hpk]
      · simp [hpk]; omega

/-- Convert an indexed edge-chain `seq 0, ..., seq len` into a `List` satisfying `P.IsChain`,
`head = seq 0`, and `getLast = seq len`. -/
theorem indexed_chain_to_list {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (seq : Nat → V) :
    ∀ len : Nat,
      (∀ l : Nat, 1 ≤ l → l ≤ len → (seq (l - 1), seq l) ∈ P.edges) →
      let W := (List.range (len + 1)).map seq
      ∃ hne : W ≠ [], P.IsChain W ∧ W.head hne = seq 0 ∧ W.getLast hne = seq len
  | 0, _ => ⟨List.cons_ne_nil _ _, trivial, rfl, rfl⟩
  | k + 1, hstep => by
      have ⟨hne, hch, hhd, hlt⟩ :=
        indexed_chain_to_list P seq k (fun l hl1 hlk => hstep l hl1 (Nat.le_succ_of_le hlk))
      let Wk := (List.range (k + 1)).map seq
      have hW_eq : (List.range (k + 2)).map seq = Wk ++ [seq (k + 1)] := by
        simp [Wk, List.range_succ]
      rw [hW_eq]
      refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_, by simp⟩
      · exact P.isChain_append_cons Wk hne (seq (k + 1)) [] hch
          (hlt.symm ▸ hstep (k + 1) (by omega) (Nat.le_refl _)) trivial
      · rw [List.head_append_of_ne_nil hne]; exact hhd

/-- Iterated `Observation 3.2` chain extraction for Alice (`Equations (23) & (25)`). -/
theorem extractSimChainA {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {Θ : Nat}
    {v' : SimVertex V c (ksNabla B c)} {x : X} {ξA : (simProtocol N).XiThetaA Θ}
    (hx : (x, ξA) ∈ rectA (((simProtocol N).withTheta Θ).rect v')) :
    Nonempty (SimChainA N Θ v' x ξA) := by
  let P := simProtocol N
  have hex : ∀ u' : SimVertex V c (ksNabla B c),
      (x, ξA) ∈ rectA ((P.withTheta Θ).rect u') →
      ∃ (len : Nat) (seq : Nat → SimVertex V c (ksNabla B c)),
        seq 0 = P.rt ∧ seq len = u' ∧
        (∀ l, 1 ≤ l → l ≤ len → (seq (l - 1), seq l) ∈ P.edges) ∧
        (∀ l, 1 ≤ l → l ≤ len → ∃ (y' : Y) (ξB' : P.XiThetaB Θ),
          ((x, ξA), (y', ξB')) ∈ (P.withTheta Θ).rect (seq (l - 1)) ∧
          (P.withTheta Θ).msg (seq (l - 1)) (x, ξA) (y', ξB') = seq l) := by
    intro u'
    induction hr : P.rank u' using Nat.strong_induction_on generalizing u' with
    | h r ih =>
      intro hu'
      by_cases hrt : u' = P.rt
      · refine ⟨0, fun _ => P.rt, rfl, hrt.symm, fun l hl1 hl0 => by omega,
          fun l hl1 hl0 => by omega⟩
      · have hrt' : u' ≠ (P.withTheta Θ).rt := hrt
        obtain ⟨w', ⟨y', ξB'⟩, hwu, hmem_w, hmsg_w⟩ :=
          (P.withTheta Θ).observation_3_2_alice hrt' hu'
        have hw_edge : (w', u') ∈ P.edges := hwu
        have hr_lt : P.rank w' < r := hr ▸ P.strict_dag hw_edge
        obtain ⟨k, seq₀, h0, hk, hst, hwit⟩ := ih (P.rank w') hr_lt w' rfl ⟨(y', ξB'), hmem_w⟩
        let seq : Nat → SimVertex V c (ksNabla B c) := fun l => if l ≤ k then seq₀ l else u'
        refine ⟨k + 1, seq, by simp [seq, h0], by simp [seq], ?_, ?_⟩
        · intro l hl1 hlk1
          by_cases hle : l ≤ k
          · have hlm1 : l - 1 ≤ k := by omega
            simp only [seq, hle, hlm1, ↓reduceIte]
            exact hst l hl1 hle
          · have hl_eq : l = k + 1 := by omega
            subst hl_eq
            simp only [seq, Nat.add_sub_cancel, Nat.le_refl, ↓reduceIte,
              show ¬(k + 1 ≤ k) by omega, hk]
            exact hw_edge
        · intro l hl1 hlk1
          by_cases hle : l ≤ k
          · have hlm1 : l - 1 ≤ k := by omega
            simp only [seq, hle, hlm1, ↓reduceIte]
            exact hwit l hl1 hle
          · have hl_eq : l = k + 1 := by omega
            subst hl_eq
            simp only [seq, Nat.add_sub_cancel, Nat.le_refl, ↓reduceIte,
              show ¬(k + 1 ≤ k) by omega, hk]
            exact ⟨y', ξB', hmem_w, hmsg_w⟩
  obtain ⟨len, seq, h0, hlen, hst, hwit⟩ := hex v' hx
  have hreach : ∀ l : Nat, l ≤ len → P.Reaches P.rt (seq l) := by
    intro l hl
    have ⟨hne, hch, hhd, hlast⟩ :=
      indexed_chain_to_list P seq l (fun j hj1 hjl => hst j hj1 (Nat.le_trans hjl hl))
    exact ⟨(List.range (l + 1)).map seq, hne, hch, hhd.trans h0, hlast⟩
  have herr_le : (∑ l ∈ Finset.Icc 1 len,
      if simKind N (seq (l - 1)) = .alice ∧ (ξA.1.err (seq (l - 1))).isSome then 1 else 0) ≤ Θ := by
    have ⟨hne, hch, hhd, _⟩ := indexed_chain_to_list P seq len hst
    let W := (List.range (len + 1)).map seq
    obtain ⟨tail, hfull⟩ := P.extend_chain_to_rootToOutPath hne hch (hhd.trans h0)
    have hΘ := ξA.2 (W ++ tail) hfull
    have hsplit : W = (List.range len).map seq ++ [seq len] := by
      simp [W, List.range_succ]
    have hcnt_le : P.countErrorsA ξA.1 ((List.range len).map seq) ≤ P.countErrorsA ξA.1 (W ++ tail) := by
      unfold DagProtocol.countErrorsA
      rw [List.countP_append, hsplit, List.countP_append]
      omega
    have hpred_eq : ∀ u' : SimVertex V c (ksNabla B c),
        (((P.kind u').isAlice && (ξA.1.err u').isSome) = true) ↔
          (simKind N u' = .alice ∧ (ξA.1.err u').isSome = true) := by
      intro u'
      simp only [Bool.and_eq_true, P, simProtocol]
      cases simKind N u' <;> simp [DagNodeKind.isAlice]
    have hsum_eq : P.countErrorsA ξA.1 ((List.range len).map seq) =
        ∑ l ∈ Finset.Icc 1 len,
          if simKind N (seq (l - 1)) = .alice ∧ (ξA.1.err (seq (l - 1))).isSome then 1 else 0 := by
      unfold DagProtocol.countErrorsA
      rw [countP_map_range_eq_sum_Icc]
      apply Finset.sum_congr rfl
      intro l _
      simp [hpred_eq]
    rw [← hsum_eq]
    exact Nat.le_trans hcnt_le hΘ
  exact ⟨⟨len, seq, h0, hlen, hst, hreach, hwit, herr_le⟩⟩

/-- Iterated `Observation 3.2` chain extraction for Bob (dual of `extractSimChainA`). -/
theorem extractSimChainB {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {Θ : Nat}
    {v' : SimVertex V c (ksNabla B c)} {y : Y} {ξB : (simProtocol N).XiThetaB Θ}
    (hy : (y, ξB) ∈ rectB (((simProtocol N).withTheta Θ).rect v')) :
    Nonempty (SimChainB N Θ v' y ξB) := by
  let P := simProtocol N
  have hex : ∀ u' : SimVertex V c (ksNabla B c),
      (y, ξB) ∈ rectB ((P.withTheta Θ).rect u') →
      ∃ (len : Nat) (seq : Nat → SimVertex V c (ksNabla B c)),
        seq 0 = P.rt ∧ seq len = u' ∧
        (∀ l, 1 ≤ l → l ≤ len → (seq (l - 1), seq l) ∈ P.edges) ∧
        (∀ l, 1 ≤ l → l ≤ len → ∃ (x' : X) (ξA' : P.XiThetaA Θ),
          ((x', ξA'), (y, ξB)) ∈ (P.withTheta Θ).rect (seq (l - 1)) ∧
          (P.withTheta Θ).msg (seq (l - 1)) (x', ξA') (y, ξB) = seq l) := by
    intro u'
    induction hr : P.rank u' using Nat.strong_induction_on generalizing u' with
    | h r ih =>
      intro hu'
      by_cases hrt : u' = P.rt
      · refine ⟨0, fun _ => P.rt, rfl, hrt.symm, fun l hl1 hl0 => by omega,
          fun l hl1 hl0 => by omega⟩
      · have hrt' : u' ≠ (P.withTheta Θ).rt := hrt
        obtain ⟨w', ⟨x', ξA'⟩, hwu, hmem_w, hmsg_w⟩ :=
          (P.withTheta Θ).observation_3_2_bob hrt' hu'
        have hw_edge : (w', u') ∈ P.edges := hwu
        have hr_lt : P.rank w' < r := hr ▸ P.strict_dag hw_edge
        obtain ⟨k, seq₀, h0, hk, hst, hwit⟩ := ih (P.rank w') hr_lt w' rfl ⟨(x', ξA'), hmem_w⟩
        let seq : Nat → SimVertex V c (ksNabla B c) := fun l => if l ≤ k then seq₀ l else u'
        refine ⟨k + 1, seq, by simp [seq, h0], by simp [seq], ?_, ?_⟩
        · intro l hl1 hlk1
          by_cases hle : l ≤ k
          · have hlm1 : l - 1 ≤ k := by omega
            simp only [seq, hle, hlm1, ↓reduceIte]
            exact hst l hl1 hle
          · have hl_eq : l = k + 1 := by omega
            subst hl_eq
            simp only [seq, Nat.add_sub_cancel, Nat.le_refl, ↓reduceIte,
              show ¬(k + 1 ≤ k) by omega, hk]
            exact hw_edge
        · intro l hl1 hlk1
          by_cases hle : l ≤ k
          · have hlm1 : l - 1 ≤ k := by omega
            simp only [seq, hle, hlm1, ↓reduceIte]
            exact hwit l hl1 hle
          · have hl_eq : l = k + 1 := by omega
            subst hl_eq
            simp only [seq, Nat.add_sub_cancel, Nat.le_refl, ↓reduceIte,
              show ¬(k + 1 ≤ k) by omega, hk]
            exact ⟨x', ξA', hmem_w, hmsg_w⟩
  obtain ⟨len, seq, h0, hlen, hst, hwit⟩ := hex v' hy
  have hreach : ∀ l : Nat, l ≤ len → P.Reaches P.rt (seq l) := by
    intro l hl
    have ⟨hne, hch, hhd, hlast⟩ :=
      indexed_chain_to_list P seq l (fun j hj1 hjl => hst j hj1 (Nat.le_trans hjl hl))
    exact ⟨(List.range (l + 1)).map seq, hne, hch, hhd.trans h0, hlast⟩
  have herr_le : (∑ l ∈ Finset.Icc 1 len,
      if simKind N (seq (l - 1)) = .bob ∧ (ξB.1.err (seq (l - 1))).isSome then 1 else 0) ≤ Θ := by
    have ⟨hne, hch, hhd, _⟩ := indexed_chain_to_list P seq len hst
    let W := (List.range (len + 1)).map seq
    obtain ⟨tail, hfull⟩ := P.extend_chain_to_rootToOutPath hne hch (hhd.trans h0)
    have hΘ := ξB.2 (W ++ tail) hfull
    have hsplit : W = (List.range len).map seq ++ [seq len] := by
      simp [W, List.range_succ]
    have hcnt_le : P.countErrorsB ξB.1 ((List.range len).map seq) ≤ P.countErrorsB ξB.1 (W ++ tail) := by
      unfold DagProtocol.countErrorsB
      rw [List.countP_append, hsplit, List.countP_append]
      omega
    have hpred_eq : ∀ u' : SimVertex V c (ksNabla B c),
        (((P.kind u').isBob && (ξB.1.err u').isSome) = true) ↔
          (simKind N u' = .bob ∧ (ξB.1.err u').isSome = true) := by
      intro u'
      simp only [Bool.and_eq_true, P, simProtocol]
      cases simKind N u' <;> simp [DagNodeKind.isBob]
    have hsum_eq : P.countErrorsB ξB.1 ((List.range len).map seq) =
        ∑ l ∈ Finset.Icc 1 len,
          if simKind N (seq (l - 1)) = .bob ∧ (ξB.1.err (seq (l - 1))).isSome then 1 else 0 := by
      unfold DagProtocol.countErrorsB
      rw [countP_map_range_eq_sum_Icc]
      apply Finset.sum_congr rfl
      intro l _
      simp [hpred_eq]
    rw [← hsum_eq]
    exact Nat.le_trans hcnt_le hΘ
  exact ⟨⟨len, seq, h0, hlen, hst, hreach, hwit, herr_le⟩⟩

/-- Unfolding `((simProtocol N).withTheta Θ).msg` at an uncorrupted Alice node. -/
theorem simWithTheta_msg_alice {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {Θ : Nat}
    {u' : SimVertex V c (ksNabla B c)} (hk : simKind N u' = .alice)
    {x : X} {ξA : (simProtocol N).XiThetaA Θ} {y : Y} {ξB : (simProtocol N).XiThetaB Θ}
    (hnone : ξA.1.err u' = none) :
    ((simProtocol N).withTheta Θ).msg u' (x, ξA) (y, ξB) = (simProtocol N).msgA u' x := by
  unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg
  have hkind : (simProtocol N).kind u' = .alice := hk
  simp only [hkind, hnone]

/-- Unfolding `((simProtocol N).withTheta Θ).msg` at an uncorrupted Bob node. -/
theorem simWithTheta_msg_bob {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {Θ : Nat}
    {u' : SimVertex V c (ksNabla B c)} (hk : simKind N u' = .bob)
    {x : X} {ξA : (simProtocol N).XiThetaA Θ} {y : Y} {ξB : (simProtocol N).XiThetaB Θ}
    (hnone : ξB.1.err u' = none) :
    ((simProtocol N).withTheta Θ).msg u' (x, ξA) (y, ξB) = (simProtocol N).msgB u' y := by
  unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg
  have hkind : (simProtocol N).kind u' = .bob := hk
  simp only [hkind, hnone]

/-- Along any degree-1 outgoing edge `(u, w)` in `P`, `P.rect u ⊆ P.rect w`. -/
theorem rect_subset_of_outDeg_eq_one {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {u w : V} (huw : (u, w) ∈ P.edges)
    (hcard : (P.outNeighbors u).card = 1) :
    P.rect u ⊆ P.rect w := by
  intro ⟨x, y⟩ hxy
  have hno : (P.kind u).isOut = false := by
    cases hk : P.kind u with
    | out o => exact absurd huw (P.out_no_out hk)
    | alice => rfl
    | bob => rfl
  have hm_edge : (u, P.msg u x y) ∈ P.edges := P.msg_mem_edges hno x y
  have hw_mem : w ∈ P.outNeighbors u := (P.mem_outNeighbors).mpr huw
  have hm_mem : P.msg u x y ∈ P.outNeighbors u := (P.mem_outNeighbors).mpr hm_edge
  have huniq : P.msg u x y = w := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    rw [ha, Finset.mem_singleton] at hw_mem hm_mem
    exact hm_mem.trans hw_mem.symm
  exact P.step_mem_rect huw hxy huniq

/-- Along any chain `seq`, if `a ≤ b` and `seq` stays on layer `d_0` across `[a, b)`, then
`seq l` has the same underlying vertex `(seq a).v` for all `a ≤ l ≤ b` (Wait: on `[a, b]` when
`N.d (seq l).v = N.d (seq a).v` for all `l ∈ [a, b]`). -/
theorem simChain_same_vertex_of_const_layer {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (seq : Nat → SimVertex V c (ksNabla B c)) {len a b : Nat}
    (hst : ∀ l, 1 ≤ l → l ≤ len → (seq (l - 1), seq l) ∈ (simProtocol N).edges)
    (hreach : ∀ l, l ≤ len → (simProtocol N).Reaches (simProtocol N).rt (seq l))
    (hab : a ≤ b) (hb : b ≤ len)
    (hconst : ∀ l, a ≤ l → l ≤ b → N.d (seq l).v = N.d (seq a).v) :
    ∀ l, a ≤ l → l ≤ b → (seq l).v = (seq a).v := by
  intro l hal hlb
  induction hdiff : l - a generalizing l with
  | zero =>
      have : l = a := by omega
      subst this; rfl
  | succ k ih =>
      have hl_pos : 1 ≤ l := by omega
      have hlm1_ge : a ≤ l - 1 := by omega
      have hlm1_le : l - 1 ≤ b := by omega
      have h9 := ks25_lemma_4_9 N (hreach (l - 1) (by omega)) (hst l hl_pos (by omega))
      have hdeq : N.d (seq l).v = N.d (seq (l - 1)).v := by
        rw [hconst l hal hlb, hconst (l - 1) hlm1_ge hlm1_le]
      have hveq : (seq l).v = (seq (l - 1)).v := h9.2.2.2.2.2.1 hdeq
      rw [hveq]
      exact ih (l - 1) hlm1_ge hlm1_le (by omega)

/-- Telescoping upper bound on `cnf(b) - cnf(a)` via forward steps along any `simProtocol N` chain. -/
theorem simChain_cnf_diff_le_fwd_sum {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (seq : Nat → SimVertex V c (ksNabla B c)) {len a b : Nat}
    (hst : ∀ l, 1 ≤ l → l ≤ len → (seq (l - 1), seq l) ∈ (simProtocol N).edges)
    (hreach : ∀ l, l ≤ len → (simProtocol N).Reaches (simProtocol N).rt (seq l))
    (hab : a ≤ b) (hb : b ≤ len) :
    (seq b).cnf.val ≤ (seq a).cnf.val +
      ∑ l ∈ Finset.Ioc a b, if seq l ≠ simRewindTarget N (seq (l - 1)) then 1 else 0 := by
  induction hdiff : b - a generalizing b with
  | zero =>
      have : b = a := by omega
      subst this; simp
  | succ k ih =>
      have hb_pos : 1 ≤ b := by omega
      have hbm1_ge : a ≤ b - 1 := by omega
      have hih := ih (b := b - 1) hbm1_ge (by omega) (by omega)
      have hIoc : Finset.Ioc a b = insert b (Finset.Ioc a (b - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp; omega)]
      have hstep : (seq b).cnf.val ≤ (seq (b - 1)).cnf.val +
          (if seq b ≠ simRewindTarget N (seq (b - 1)) then 1 else 0) := by
        by_cases hrew : seq b = simRewindTarget N (seq (b - 1))
        · have h8 := ks25_lemma_4_8 N (hreach (b - 1) (by omega)) (hst b hb_pos hb) hrew
          have hcnf8 := h8.2.2.1
          rw [hrew] at hcnf8
          simp only [hrew, ne_eq, not_true_eq_false, ↓reduceIte]
          split at hcnf8 <;> omega
        · have h7 := ks25_lemma_4_7 N (hreach (b - 1) (by omega)) (hst b hb_pos hb) hrew
          simp only [hrew, ne_eq, not_false_eq_true, ↓reduceIte]
          have := h7.1.1; omega
      omega

/-- Exact `Int` telescoping identity for any `f : Nat → Int` across `Finset.Ioc a b`. -/
theorem int_sum_Ioc_sub {f : Nat → Int} {a b : Nat} (hab : a ≤ b) :
    (∑ l ∈ Finset.Ioc a b, (f l - f (l - 1))) = f b - f a := by
  induction hdiff : b - a generalizing b with
  | zero =>
      have : b = a := by omega
      subst this; simp
  | succ k ih =>
      have hb_pos : 1 ≤ b := by omega
      have hIoc : Finset.Ioc a b = insert b (Finset.Ioc a (b - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp; omega), ih (b := b - 1) (by omega) (by omega)]
      ring

/-- Helper: given a chain `seq` starting at `rt'` (`d = 0`) and ending at layer `≥ t` (`1 ≤ t`),
there exists a largest `m ∈ [1, len]` with `N.d (seq (m - 1)).v < t`, and it satisfies
`N.d (seq (m - 1)).v = t - 1`, `N.d (seq m).v = t`, and `∀ l ∈ [m, len], t ≤ N.d (seq l).v`. -/
theorem simChain_last_cross {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (seq : Nat → SimVertex V c (ksNabla B c)) {len t : Nat}
    (h0 : seq 0 = (simProtocol N).rt)
    (hst : ∀ l, 1 ≤ l → l ≤ len → (seq (l - 1), seq l) ∈ (simProtocol N).edges)
    (hreach : ∀ l, l ≤ len → (simProtocol N).Reaches (simProtocol N).rt (seq l))
    (ht_pos : 1 ≤ t) (hend : t ≤ N.d (seq len).v) :
    ∃ m : Nat, 1 ≤ m ∧ m ≤ len ∧
      N.d (seq (m - 1)).v = t - 1 ∧
      N.d (seq m).v = t ∧
      (seq m).cnf.val = confC B c t ∧
      (∀ l, m ≤ l → l ≤ len → t ≤ N.d (seq l).v) := by
  have hd0 : N.d (seq 0).v = 0 := by rw [h0]; exact N.rt_d_and_kind.1
  have hlen_pos : 1 ≤ len := by
    by_contra h0'
    have hlen0 : len = 0 := by omega
    rw [hlen0] at hend
    omega
  let S := (Finset.Icc 1 len).filter fun l => N.d (seq (l - 1)).v < t
  have h1_mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, hlen_pos⟩, by simp [hd0]; omega⟩
  let m := S.max' ⟨1, h1_mem⟩
  have hm_mem : m ∈ S := Finset.max'_mem S ⟨1, h1_mem⟩
  have hm_Icc := (Finset.mem_filter.mp hm_mem).1
  have hm_lt : N.d (seq (m - 1)).v < t := (Finset.mem_filter.mp hm_mem).2
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_Icc).1
  have hmlen : m ≤ len := (Finset.mem_Icc.mp hm_Icc).2
  have hall_ge : ∀ l, m ≤ l → l ≤ len → t ≤ N.d (seq l).v := by
    intro l hml hllen
    by_cases hlt : l < len
    · by_contra hlt_t
      have hl1_mem : l + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp; omega⟩
      have hle_m : l + 1 ≤ m := Finset.le_max' S (l + 1) hl1_mem
      omega
    · have : l = len := by omega
      subst this; exact hend
  have hdm_ge : t ≤ N.d (seq m).v := hall_ge m (le_refl m) hmlen
  have h9 := ks25_lemma_4_9 N (hreach (m - 1) (by omega)) (hst m hm1 hmlen)
  have hstep_le : N.d (seq m).v ≤ N.d (seq (m - 1)).v + 1 := h9.2.2.1
  have hd_prev : N.d (seq (m - 1)).v = t - 1 := by omega
  have hd_curr : N.d (seq m).v = t := by omega
  have hcnf_m : (seq m).cnf.val = confC B c t := by
    rw [← hd_curr]
    exact h9.2.2.2.2.1 (by omega)
  exact ⟨m, hm1, hmlen, hd_prev, hd_curr, hcnf_m, hall_ge⟩

/-- Helper: in any chain ending at layer `D = B^(c - 1)`, no vertex at index `l < len` can have
layer `D` (since `simProtocol N` has no outgoing edges from `V_O`). -/
theorem simChain_lt_top_of_lt_len {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (seq : Nat → SimVertex V c (ksNabla B c)) {len : Nat}
    (hst : ∀ l, 1 ≤ l → l ≤ len → (seq (l - 1), seq l) ∈ (simProtocol N).edges)
    {l : Nat} (hl : l < len) :
    N.d (seq l).v < B ^ (c - 1) := by
  have hle := N.d_le_top (seq l).v
  by_contra hge
  have heq : N.d (seq l).v = B ^ (c - 1) := by omega
  have hout : (N.proto.kind (seq l).v).isOut = true := (N.eq9_out _).mpr heq
  have hsim_out : (simKind N (seq l)).isOut = true := by
    unfold simKind
    cases hk : N.proto.kind (seq l).v with
    | out o => rfl
    | alice => rw [hk] at hout; exact nomatch hout
    | bob => rw [hk] at hout; exact nomatch hout
  have hed := hst (l + 1) (by omega) (by omega)
  have hno := ((mem_simProtocol_edges N).mp hed).1
  simp only [Nat.add_sub_cancel, hsim_out] at hno
  exact nomatch hno

/-- **`Lemma 4.11` (`ks25_lemma_4_11`, KS '25 Section 4.3, Page 37):**
If `N.proto` solves `S` with rectangular correctness and `v' ∈ V'` has `N.proto.kind v'.v = .out o`,
then every pair `((x, ξA), (y, ξB)) ∈ ((simProtocol N).withTheta (ksTheta B c)).rect v'` satisfies
`S x y o`. -/
theorem ks25_lemma_4_11 {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {S : SearchProblem X Y O}
    (hrc : N.proto.RectangularCorrect S)
    {v' : SimVertex V c (ksNabla B c)} {o : O}
    (hv_out : N.proto.kind v'.v = .out o)
    {x : X} {ξA : (simProtocol N).XiThetaA (ksTheta B c)}
    {y : Y} {ξB : (simProtocol N).XiThetaB (ksTheta B c)}
    (hmem : ((x, ξA), (y, ξB)) ∈ ((simProtocol N).withTheta (ksTheta B c)).rect v') :
    S x y o := by
  have hb4 := N.base_ge_four
  have hc2 := N.c_ge_two
  have ⟨hD4, hDeven⟩ := N.topLayer_ge_four_and_even
  let D := B ^ (c - 1)
  have hd_v : N.d v'.v = D := (N.eq9_out v'.v).mp (by simp [hv_out, DagNodeKind.isOut])
  have h4lt := (ks25_eq13_theta_spec hb4 hc2).2.1
  have h43 := confC_top_sub_one_le_step (B := B) (c := c) (by omega) hc2
  by_contra hnotS
  have hnot_rect : (x, y) ∉ N.proto.rect v'.v := fun hxy => hnotS (hrc v'.v o hv_out hxy)
  have hproj := ((simProtocol N).withTheta (ksTheta B c)).mem_rect_iff_proj v' (x, ξA) (y, ξB) |>.mp hmem
  by_cases hxA : x ∈ rectA (N.proto.rect v'.v)
  · -- Case 2 (Bob): `y ∉ rectB (N.proto.rect v'.v)`
    have hyB : y ∉ rectB (N.proto.rect v'.v) := fun hy =>
      hnot_rect ((N.proto.mem_rect_iff_proj v'.v x y).mpr ⟨hxA, hy⟩)
    obtain ⟨ch⟩ := extractSimChainB N hproj.2
    obtain ⟨β, hβ1, hβlen, hβ_prev, hβ_curr, hβ_cnf, hβ_ge⟩ :=
      simChain_last_cross N ch.seq ch.start_eq ch.step_edge ch.reaches (t := D - 1)
        (by omega) (by rw [ch.end_eq, hd_v]; omega)
    have hβ_lt_len : β < ch.len := by
      by_contra hge
      have hEq : β = ch.len := by omega
      rw [hEq, ch.end_eq, hd_v] at hβ_curr
      omega
    have hconst_D1 : ∀ l, β ≤ l → l ≤ ch.len - 1 → N.d (ch.seq l).v = D - 1 := by
      intro l hbl hll
      have hge := hβ_ge l hbl (by omega)
      have hlt := simChain_lt_top_of_lt_len N ch.seq ch.step_edge (l := l) (by omega)
      omega
    have hsame_v : ∀ l, β ≤ l → l ≤ ch.len - 1 → (ch.seq l).v = (ch.seq β).v :=
      simChain_same_vertex_of_const_layer N ch.seq ch.step_edge ch.reaches (by omega) (by omega)
        (fun l h1 h2 => by rw [hconst_D1 l h1 h2, hβ_curr])
    have hlast_edge_sim := ch.step_edge ch.len (by omega) (le_refl _)
    have h9_end := ks25_lemma_4_9 N (ch.reaches (ch.len - 1) (by omega)) hlast_edge_sim
    have hcnf_end : (ch.seq ch.len).cnf.val = confC B c D := by
      have hd_end : N.d (ch.seq ch.len).v = D := by rw [ch.end_eq, hd_v]
      have hd_prev : N.d (ch.seq (ch.len - 1)).v = D - 1 := hconst_D1 (ch.len - 1) (by omega) (le_refl _)
      rw [← hd_end]
      exact h9_end.2.2.2.2.1 (by omega)
    have hlast_not_rew : ch.seq ch.len ≠ simRewindTarget N (ch.seq (ch.len - 1)) := by
      intro hrew
      have h8 := ks25_lemma_4_8 N (ch.reaches (ch.len - 1) (by omega)) hlast_edge_sim hrew
      have hsub := h8.2.2.2.2
      have hv_in : (ch.seq ch.len).v ∈ simSet (ch.seq (ch.len - 1)) :=
        hsub (mem_simSet.mpr (Or.inl rfl))
      have hinv := (ks25_lemma_4_6 N (ch.reaches (ch.len - 1) (by omega))).corollaries.1
      have hle := hinv (ch.seq ch.len).v hv_in
      have hd_prev := hconst_D1 (ch.len - 1) (by omega) (le_refl _)
      rw [ch.end_eq, hd_v] at hle
      omega
    have h7_end := ks25_lemma_4_7 N (ch.reaches (ch.len - 1) (by omega)) hlast_edge_sim hlast_not_rew
    have hv_not_in : (ch.seq ch.len).v ∉ simSet (ch.seq (ch.len - 1)) := by
      intro hin
      have hle := (ks25_lemma_4_6 N (ch.reaches (ch.len - 1) (by omega))).corollaries.1 _ hin
      have hd_prev := hconst_D1 (ch.len - 1) (by omega) (le_refl _)
      rw [ch.end_eq, hd_v] at hle; omega
    have hproto_edge : ((ch.seq β).v, v'.v) ∈ N.proto.edges := by
      have he := (h7_end.2.2 hv_not_in).2.1
      rw [hsame_v (ch.len - 1) (by omega) (le_refl _), ch.end_eq] at he
      exact he
    have hrect_sub : N.proto.rect (ch.seq β).v ⊆ N.proto.rect v'.v :=
      rect_subset_of_outDeg_eq_one N.proto hproto_edge
        (N.eq10_dummy (ch.seq β).v (by omega) (Or.inr (Or.inr (by omega))))
    have hstep_err : ∀ l ∈ Finset.Ioc β ch.len,
        (if ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then 1 else 0) ≤
          (if simKind N (ch.seq (l - 1)) = .bob ∧ (ξB.1.err (ch.seq (l - 1))).isSome then 1 else 0) := by
      intro l hl
      rw [Finset.mem_Ioc] at hl
      have hdl : N.d (ch.seq (l - 1)).v = D - 1 := hconst_D1 (l - 1) (by omega) (by omega)
      have hkb_orig : N.proto.kind (ch.seq (l - 1)).v = .bob := (N.eq9_bob _).mpr (by omega)
      have hno := ((mem_simProtocol_edges N).mp (ch.step_edge l (by omega) hl.2)).1
      have hbounds := simKind_isOut_false_bounds N hno
      have hkb_sim : simKind N (ch.seq (l - 1)) = .bob :=
        (simKind_eq_bob_iff N _).mpr ⟨hkb_orig, hbounds⟩
      by_cases hfwd : ch.seq l ≠ simRewindTarget N (ch.seq (l - 1))
      · simp only [hfwd, ne_eq, not_false_eq_true, ↓reduceIte, hkb_sim, true_and]
        by_cases herr : (ξB.1.err (ch.seq (l - 1))).isSome = true
        · simp [herr]
        · exfalso
          have hnone : ξB.1.err (ch.seq (l - 1)) = none := Option.not_isSome_iff_eq_none.mp herr
          obtain ⟨x', ξA', _, hmsg⟩ := ch.step_witness l (by omega) hl.2
          have hmsg_eq : ((simProtocol N).withTheta (ksTheta B c)).msg (ch.seq (l - 1))
              (x', ξA') (y, ξB) = (simProtocol N).msgB (ch.seq (l - 1)) y :=
            simWithTheta_msg_bob N hkb_sim hnone
          rw [hmsg_eq] at hmsg
          have hcons : simBobConsistent N (ch.seq (l - 1)) y := by
            by_contra hnc
            have hrew_eq : (simProtocol N).msgB (ch.seq (l - 1)) y =
                simRewindTarget N (ch.seq (l - 1)) := by
              unfold simProtocol simRewindTarget
              simp [hnc, hkb_orig]
            exact hfwd (hmsg.symm.trans hrew_eq)
          have hy_v : y ∈ rectB (N.proto.rect (ch.seq (l - 1)).v) :=
            hcons.2 _ (mem_simSet.mpr (Or.inl rfl))
          rw [hsame_v (l - 1) (by omega) (by omega)] at hy_v
          obtain ⟨x0, hx0⟩ := hy_v
          exact hyB ⟨x0, hrect_sub hx0⟩
      · simp [hfwd]
    have hdiff := simChain_cnf_diff_le_fwd_sum N ch.seq ch.step_edge ch.reaches (by omega) (le_refl _)
    rw [hβ_cnf, hcnf_end] at hdiff
    have hsum_le : (∑ l ∈ Finset.Ioc β ch.len,
        if ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then 1 else 0) ≤ ksTheta B c :=
      calc
        _ ≤ ∑ l ∈ Finset.Ioc β ch.len,
            if simKind N (ch.seq (l - 1)) = .bob ∧ (ξB.1.err (ch.seq (l - 1))).isSome then 1 else 0 :=
          Finset.sum_le_sum hstep_err
        _ ≤ ∑ l ∈ Finset.Icc 1 ch.len,
            if simKind N (ch.seq (l - 1)) = .bob ∧ (ξB.1.err (ch.seq (l - 1))).isSome then 1 else 0 :=
          Finset.sum_le_sum_of_subset (fun l hl => by
            rw [Finset.mem_Ioc] at hl; rw [Finset.mem_Icc]; omega)
        _ ≤ ksTheta B c := ch.err_sum_le
    have hstep_le_theta : confC B c D - confC B c (D - 1) ≤ ksTheta B c := by omega
    have hcontra : ksNabla B c * (c - 1) ^ c ≤ 4 * c * c ^ c * ksTheta B c := by
      calc
        ksNabla B c * (c - 1) ^ c = 4 * ((c - 1) ^ c * confC B c (D - 1)) := by
          unfold ksNabla; ring
        _ ≤ 4 * ((confC B c D - confC B c (D - 1)) * c ^ c) := Nat.mul_le_mul_left 4 h43
        _ ≤ 4 * (ksTheta B c * c ^ c) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hstep_le_theta)
        _ = 4 * c ^ c * ksTheta B c := by ring
        _ ≤ 4 * c * c ^ c * ksTheta B c := by
            have : 4 * c ^ c ≤ 4 * c * c ^ c := by
              have h1 : 1 ≤ c := by omega
              calc
                4 * c ^ c = 4 * 1 * c ^ c := by ring
                _ ≤ 4 * c * c ^ c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h1)
            exact Nat.mul_le_mul_right _ this
    omega
  · -- Case 1 (Alice): `x ∉ rectA (N.proto.rect v'.v)`
    obtain ⟨ch⟩ := extractSimChainA N hproj.1
    obtain ⟨α, hα1, hαlen, _, hα_curr, hα_cnf, hα_ge⟩ :=
      simChain_last_cross N ch.seq ch.start_eq ch.step_edge ch.reaches (t := D - 2)
        (by omega) (by rw [ch.end_eq, hd_v]; omega)
    obtain ⟨β, hβ1, hβlen, hβ_prev, hβ_curr, hβ_cnf, hβ_ge⟩ :=
      simChain_last_cross N ch.seq ch.start_eq ch.step_edge ch.reaches (t := D - 1)
        (by omega) (by rw [ch.end_eq, hd_v]; omega)
    have hα_lt_β : α < β := by
      by_contra hge
      have h1 := hβ_ge α (by omega) hαlen
      omega
    have hβ_lt_len : β < ch.len := by
      by_contra hge
      have hEq : β = ch.len := by omega
      rw [hEq, ch.end_eq, hd_v] at hβ_curr; omega
    -- On `[α, β - 1]`, `d(v(l)) = D - 2` (since no step drops by 1 and no node reaches `D`).
    have hconst_D2 : ∀ l, α ≤ l → l ≤ β - 1 → N.d (ch.seq l).v = D - 2 := by
      intro l hαl hlβ
      have hge := hα_ge l hαl (by omega)
      by_contra hne
      have hgt : D - 2 < N.d (ch.seq l).v := by omega
      let S := (Finset.Icc α (β - 1)).filter fun k => D - 2 < N.d (ch.seq k).v
      have hl_mem : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hαl, hlβ⟩, hgt⟩
      set k := S.max' ⟨l, hl_mem⟩
      have hk_mem : k ∈ S := Finset.max'_mem S ⟨l, hl_mem⟩
      have hk_Icc := (Finset.mem_filter.mp hk_mem).1
      have hk_gt := (Finset.mem_filter.mp hk_mem).2
      have hk_lt_top := simChain_lt_top_of_lt_len N ch.seq ch.step_edge (l := k)
        (by have := (Finset.mem_Icc.mp hk_Icc).2; omega)
      have hdk : N.d (ch.seq k).v = D - 1 := by omega
      have hk_lt_β1 : k < β - 1 := by
        have hle := (Finset.mem_Icc.mp hk_Icc).2
        by_contra hnot
        have : k = β - 1 := by omega
        rw [this] at hdk; omega
      have hdk1 : N.d (ch.seq (k + 1)).v = D - 2 := by
        have hge1 := hα_ge (k + 1) (by have := (Finset.mem_Icc.mp hk_Icc).1; omega) (by omega)
        by_contra hne1
        have hk1_mem : k + 1 ∈ S :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk_Icc).1; omega, by omega⟩, by omega⟩
        have := Finset.le_max' S (k + 1) hk1_mem
        omega
      have h9 := ks25_lemma_4_9 N (ch.reaches k (by omega)) (ch.step_edge (k + 1) (by omega) (by omega))
      have hndrop := h9.2.2.2.1
      omega
    have hconst_D1 : ∀ l, β ≤ l → l ≤ ch.len - 1 → N.d (ch.seq l).v = D - 1 := by
      intro l hbl hll
      have hge := hβ_ge l hbl (by omega)
      have hlt := simChain_lt_top_of_lt_len N ch.seq ch.step_edge (l := l) (by omega)
      omega
    have hsame_D2 : ∀ l, α ≤ l → l ≤ β - 1 → (ch.seq l).v = (ch.seq (β - 1)).v := by
      have h0 := simChain_same_vertex_of_const_layer N ch.seq ch.step_edge ch.reaches
        (a := α) (b := β - 1) (by omega) (by omega) (fun l h1 h2 => by rw [hconst_D2 l h1 h2, hα_curr])
      intro l h1 h2
      rw [h0 l h1 h2, h0 (β - 1) (by omega) (le_refl _)]
    have hsame_D1 : ∀ l, β ≤ l → l ≤ ch.len - 1 → (ch.seq l).v = (ch.seq β).v :=
      simChain_same_vertex_of_const_layer N ch.seq ch.step_edge ch.reaches
        (a := β) (b := ch.len - 1) (by omega) (by omega)
        (fun l h1 h2 => by rw [hconst_D1 l h1 h2, hβ_curr])
    -- Extract the two consecutive degree-1 edges `(v^(β-1), v^(β))` and `(v^(β), v^(len))`.
    have hedge1 : ((ch.seq (β - 1)).v, (ch.seq β).v) ∈ N.proto.edges := by
      have hnot_rew : ch.seq β ≠ simRewindTarget N (ch.seq (β - 1)) := by
        intro hrew
        have hsub := (ks25_lemma_4_8 N (ch.reaches (β - 1) (by omega))
          (ch.step_edge β hβ1 hβlen) hrew).2.2.2.2
        have hle := (ks25_lemma_4_6 N (ch.reaches (β - 1) (by omega))).corollaries.1 _
          (hsub (mem_simSet.mpr (Or.inl rfl)))
        omega
      have hv_nin : (ch.seq β).v ∉ simSet (ch.seq (β - 1)) := by
        intro hin
        have hle := (ks25_lemma_4_6 N (ch.reaches (β - 1) (by omega))).corollaries.1 _ hin
        omega
      exact ((ks25_lemma_4_7 N (ch.reaches (β - 1) (by omega))
        (ch.step_edge β hβ1 hβlen) hnot_rew).2.2 hv_nin).2.1
    have hedge2 : ((ch.seq β).v, v'.v) ∈ N.proto.edges := by
      have hnot_rew : ch.seq ch.len ≠ simRewindTarget N (ch.seq (ch.len - 1)) := by
        intro hrew
        have hsub := (ks25_lemma_4_8 N (ch.reaches (ch.len - 1) (by omega))
          (ch.step_edge ch.len (by omega) (le_refl _)) hrew).2.2.2.2
        have hle := (ks25_lemma_4_6 N (ch.reaches (ch.len - 1) (by omega))).corollaries.1 _
          (hsub (mem_simSet.mpr (Or.inl rfl)))
        have hd_prev := hconst_D1 (ch.len - 1) (by omega) (le_refl _)
        rw [ch.end_eq, hd_v] at hle; omega
      have hv_nin : (ch.seq ch.len).v ∉ simSet (ch.seq (ch.len - 1)) := by
        intro hin
        have hle := (ks25_lemma_4_6 N (ch.reaches (ch.len - 1) (by omega))).corollaries.1 _ hin
        have hd_prev := hconst_D1 (ch.len - 1) (by omega) (le_refl _)
        rw [ch.end_eq, hd_v] at hle; omega
      have he := ((ks25_lemma_4_7 N (ch.reaches (ch.len - 1) (by omega))
        (ch.step_edge ch.len (by omega) (le_refl _)) hnot_rew).2.2 hv_nin).2.1
      rw [hsame_D1 (ch.len - 1) (by omega) (le_refl _), ch.end_eq] at he
      exact he
    have hrect_sub : N.proto.rect (ch.seq (β - 1)).v ⊆ N.proto.rect v'.v :=
      Set.Subset.trans
        (rect_subset_of_outDeg_eq_one N.proto hedge1
          (N.eq10_dummy (ch.seq (β - 1)).v (by omega) (Or.inr (Or.inr (by omega)))))
        (rect_subset_of_outDeg_eq_one N.proto hedge2
          (N.eq10_dummy (ch.seq β).v (by omega) (Or.inr (Or.inr (by omega)))))
    have hstep_err : ∀ l ∈ Finset.Ioc α β,
        (if ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then 1 else 0) ≤
          (if simKind N (ch.seq (l - 1)) = .alice ∧ (ξA.1.err (ch.seq (l - 1))).isSome then 1 else 0) := by
      intro l hl
      rw [Finset.mem_Ioc] at hl
      have hdl : N.d (ch.seq (l - 1)).v = D - 2 := hconst_D2 (l - 1) (by omega) (by omega)
      have hka_orig : N.proto.kind (ch.seq (l - 1)).v = .alice :=
        (N.alice_iff_even (by omega : N.d (ch.seq (l - 1)).v < D)).mpr (by omega)
      have hno := ((mem_simProtocol_edges N).mp (ch.step_edge l (by omega) (by omega))).1
      have hbounds := simKind_isOut_false_bounds N hno
      have hka_sim : simKind N (ch.seq (l - 1)) = .alice :=
        (simKind_eq_alice_iff N _).mpr ⟨hka_orig, hbounds⟩
      by_cases hfwd : ch.seq l ≠ simRewindTarget N (ch.seq (l - 1))
      · simp only [hfwd, ne_eq, not_false_eq_true, ↓reduceIte, hka_sim, true_and]
        by_cases herr : (ξA.1.err (ch.seq (l - 1))).isSome = true
        · simp [herr]
        · exfalso
          have hnone : ξA.1.err (ch.seq (l - 1)) = none := Option.not_isSome_iff_eq_none.mp herr
          obtain ⟨y', ξB', _, hmsg⟩ := ch.step_witness l (by omega) (by omega)
          have hmsg_eq : ((simProtocol N).withTheta (ksTheta B c)).msg (ch.seq (l - 1))
              (x, ξA) (y', ξB') = (simProtocol N).msgA (ch.seq (l - 1)) x :=
            simWithTheta_msg_alice N hka_sim hnone
          rw [hmsg_eq] at hmsg
          have hcons : simAliceConsistent N (ch.seq (l - 1)) x := by
            by_contra hnc
            have hnb : N.proto.kind (ch.seq (l - 1)).v ≠ .bob := by
              rw [hka_orig]; exact fun h => nomatch h
            have hrew_eq : (simProtocol N).msgA (ch.seq (l - 1)) x =
                simRewindTarget N (ch.seq (l - 1)) := by
              unfold simProtocol simRewindTarget
              simp [hnc, hnb]
            exact hfwd (hmsg.symm.trans hrew_eq)
          have hx_v : x ∈ rectA (N.proto.rect (ch.seq (l - 1)).v) :=
            hcons.2 _ (mem_simSet.mpr (Or.inl rfl))
          rw [hsame_D2 (l - 1) (by omega) (by omega)] at hx_v
          obtain ⟨y0, hy0⟩ := hx_v
          exact hxA ⟨y0, hrect_sub hy0⟩
      · simp [hfwd]
    have hdiff := simChain_cnf_diff_le_fwd_sum N ch.seq ch.step_edge ch.reaches
      (a := α) (b := β) (by omega) hβlen
    rw [hα_cnf, hβ_cnf] at hdiff
    have hsum_le : (∑ l ∈ Finset.Ioc α β,
        if ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then 1 else 0) ≤ ksTheta B c :=
      calc
        _ ≤ ∑ l ∈ Finset.Ioc α β,
            if simKind N (ch.seq (l - 1)) = .alice ∧ (ξA.1.err (ch.seq (l - 1))).isSome then 1 else 0 :=
          Finset.sum_le_sum hstep_err
        _ ≤ ∑ l ∈ Finset.Icc 1 ch.len,
            if simKind N (ch.seq (l - 1)) = .alice ∧ (ξA.1.err (ch.seq (l - 1))).isSome then 1 else 0 :=
          Finset.sum_le_sum_of_subset (fun l hl => by
            rw [Finset.mem_Ioc] at hl; rw [Finset.mem_Icc]; omega)
        _ ≤ ksTheta B c := ch.err_sum_le
    have hstep_le_theta : confC B c (D - 1) - confC B c (D - 2) ≤ ksTheta B c := by omega
    have hratio : confC B c D - confC B c (D - 1) ≤ c * (confC B c (D - 1) - confC B c (D - 2)) := by
      have h := confC_succ_sub_le_c_mul (B := B) (c := c) (z := D - 1) (by omega) hc2 (by omega)
      have hD1 : D - 1 + 1 = D := by omega
      have hD2 : D - 1 - 1 = D - 2 := by omega
      rw [hD1, hD2] at h
      exact h
    have hcontra : ksNabla B c * (c - 1) ^ c ≤ 4 * c * c ^ c * ksTheta B c := by
      calc
        ksNabla B c * (c - 1) ^ c = 4 * ((c - 1) ^ c * confC B c (D - 1)) := by
          unfold ksNabla; ring
        _ ≤ 4 * ((confC B c D - confC B c (D - 1)) * c ^ c) := Nat.mul_le_mul_left 4 h43
        _ ≤ 4 * ((c * (confC B c (D - 1) - confC B c (D - 2))) * c ^ c) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hratio)
        _ ≤ 4 * ((c * ksTheta B c) * c ^ c) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c hstep_le_theta))
        _ = 4 * c * c ^ c * ksTheta B c := by ring
    omega

/-! ## Section 2: Maximal Disjoint Interval Decomposition (`Equations (28) & (31)`) -/

/-- Constructive decomposition of `{l ∈ (a, a + n] | P l}` into maximal disjoint half-open
intervals `(α_j, β_j]` separated by at least one non-`P` index (`Equations (28) & (31)`). -/
noncomputable def maxIntervalsAux (P : Nat → Prop) (a : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 =>
      let prev := maxIntervalsAux P a n
      let x := a + n + 1
      if P x then
        match prev.reverse with
        | (α, β) :: rest =>
            if β = a + n then rest.reverse ++ [(α, x)] else prev ++ [(a + n, x)]
        | [] => [(a + n, x)]
      else
        prev

/-- Decomposition of `{l ∈ (a, b] | P l}` into maximal disjoint intervals `(α_j, β_j]`. -/
noncomputable def maxIntervals (P : Nat → Prop) (a b : Nat) : List (Nat × Nat) :=
  maxIntervalsAux P a (b - a)

/-- Structural invariant of `maxIntervalsAux P a n`: strict separation, maximality at endpoints,
exact set coverage, and exact `Int`-valued sum splitting. -/
theorem maxIntervalsAux_spec (P : Nat → Prop) (a : Nat) :
    ∀ n : Nat,
      let L := maxIntervalsAux P a n
      (∀ p ∈ L, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ a + n ∧
        (a < p.1 → ¬P p.1) ∧
        (∀ l, p.1 < l → l ≤ p.2 → P l) ∧
        (p.2 < a + n → ¬P (p.2 + 1))) ∧
      (∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → (L[i]'hi).2 < (L[j]'hj).1) ∧
      (∀ f : Nat → Int,
        (∑ l ∈ (Finset.Ioc a (a + n)).filter P, f l) =
          (L.map fun p => ∑ l ∈ Finset.Ioc p.1 p.2, f l).sum)
  | 0 => by
      dsimp only [maxIntervalsAux]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp; exact nomatch hp
      · intro _ _ hi; simp at hi
      · intro f; simp
  | n + 1 => by
      have ⟨hmem, hsep, hsum⟩ := maxIntervalsAux_spec P a n
      dsimp only [maxIntervalsAux]
      set prev := maxIntervalsAux P a n
      set x := a + n + 1
      have hIoc_succ : Finset.Ioc a (a + (n + 1)) = insert x (Finset.Ioc a (a + n)) := by
        ext l; simp only [Finset.mem_Ioc, Finset.mem_insert, x]; omega
      have hx_not_in : x ∉ Finset.Ioc a (a + n) := by simp [x]
      split
      · next hPx =>
        have hflt_succ : (Finset.Ioc a (a + (n + 1))).filter P =
            insert x ((Finset.Ioc a (a + n)).filter P) := by
          rw [hIoc_succ, Finset.filter_insert]; simp [hPx]
        cases hrev : prev.reverse with
        | nil =>
            have hprev_nil : prev = [] := List.reverse_eq_nil_iff.mp hrev
            refine ⟨?_, ?_, ?_⟩
            · intro p hp
              simp only [List.mem_singleton] at hp; subst hp
              refine ⟨by omega, by dsimp [x]; omega, by dsimp [x]; omega, ?_, ?_, ?_⟩
              · intro hgt
                by_contra hPan
                have han_mem : a + n ∈ (Finset.Ioc a (a + n)).filter P :=
                  Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, le_refl _⟩, hPan⟩
                have hs := hsum (fun l => if l = a + n then 1 else 0)
                rw [hprev_nil] at hs
                simp only [List.map_nil, List.sum_nil] at hs
                have hpos : (1 : Int) ≤ ∑ l ∈ (Finset.Ioc a (a + n)).filter P,
                    (if l = a + n then (1 : Int) else 0) := by
                  rw [Finset.sum_ite_eq']
                  simp [han_mem]
                omega
              · intro l hl1 hl2
                have : l = x := by dsimp [x] at hl2; omega
                subst this; exact hPx
              · intro hlt; dsimp [x] at hlt; omega
            · intro i j hi hj hij
              simp only [List.length_singleton] at hi hj; omega
            · intro f
              rw [hflt_succ, Finset.sum_insert (fun h => hx_not_in (Finset.mem_filter.mp h).1),
                hsum f, hprev_nil]
              have hIoc1 : Finset.Ioc (a + n) x = {x} := by
                ext l; simp only [Finset.mem_Ioc, Finset.mem_singleton, x]; omega
              simp [hIoc1]
        | cons last rest =>
            have hprev_eq : prev = rest.reverse ++ [last] := by
              have := congrArg List.reverse hrev
              simpa [List.reverse_cons] using this
            rcases last with ⟨α, β⟩
            have hlast_mem : (α, β) ∈ prev := by rw [hprev_eq]; simp
            have hlast_spec := hmem (α, β) hlast_mem
            by_cases hβ : β = a + n
            · simp only [hβ, ↓reduceIte]
              refine ⟨?_, ?_, ?_⟩
              · intro p hp
                rw [List.mem_append, List.mem_singleton] at hp
                rcases hp with hp_rest | rfl
                · have hp_prev : p ∈ prev := by rw [hprev_eq]; exact List.mem_append_left _ hp_rest
                  have hps := hmem p hp_prev
                  refine ⟨hps.1, hps.2.1, by omega, hps.2.2.2.1, hps.2.2.2.2.1, fun hlt => ?_⟩
                  have hp_lt_an : p.2 < a + n := by
                    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp_rest
                    have hidx_p : idx < prev.length := by rw [hprev_eq, List.length_append]; omega
                    have hlast_idx : rest.reverse.length < prev.length := by
                      rw [hprev_eq, List.length_append]; simp
                    have hsep_p := hsep idx rest.reverse.length hidx_p hlast_idx hidx
                    have hget1 : prev[idx]'hidx_p = p := by
                      simp only [hprev_eq, List.getElem_append_left hidx, hget]
                    have hget2 : prev[rest.reverse.length]'hlast_idx = (α, β) := by
                      simp only [hprev_eq, List.getElem_append_right (le_refl _), Nat.sub_self,
                        List.getElem_cons_zero]
                    rw [hget1, hget2] at hsep_p
                    have := hlast_spec.2.1; omega
                  exact hps.2.2.2.2.2 hp_lt_an
                · refine ⟨hlast_spec.1, by dsimp [x]; omega, by dsimp [x]; omega,
                    hlast_spec.2.2.2.1, ?_, fun hlt => by dsimp [x] at hlt; omega⟩
                  intro l hl1 hl2
                  by_cases hlx : l = x
                  · subst hlx; exact hPx
                  · exact hlast_spec.2.2.2.2.1 l hl1 (by dsimp [x] at hl2; omega)
              · intro i j hi hj hij
                let L' := rest.reverse ++ [(α, x)]
                have hlen_eq : L'.length = prev.length := by
                  rw [hprev_eq]; simp [L']
                have hi_p : i < prev.length := hlen_eq ▸ hi
                have hj_p : j < prev.length := hlen_eq ▸ hj
                have hi_rest : i < rest.reverse.length := by
                  have : j < L'.length := hj
                  dsimp only [L'] at this
                  rw [List.length_append, List.length_singleton] at this; omega
                have hget_i : L'[i]'hi = prev[i]'hi_p := by
                  simp only [L', hprev_eq, List.getElem_append_left hi_rest]
                change (L'[i]'hi).2 < (L'[j]'hj).1
                rw [hget_i]
                by_cases hj_rest : j < rest.reverse.length
                · have hget_j : L'[j]'hj = prev[j]'hj_p := by
                    simp only [L', hprev_eq, List.getElem_append_left hj_rest]
                  rw [hget_j]
                  exact hsep i j hi_p hj_p hij
                · have hj_eq : j = rest.reverse.length := by
                    have : j < L'.length := hj
                    dsimp only [L'] at this
                    rw [List.length_append, List.length_singleton] at this; omega
                  have hget_j1 : (L'[j]'hj).1 = α := by
                    simp only [L', List.getElem_append_right (by omega : rest.reverse.length ≤ j),
                      show j - rest.reverse.length = 0 by omega, List.getElem_cons_zero]
                  have hget_j2 : (prev[j]'hj_p).1 = α := by
                    simp only [hprev_eq, List.getElem_append_right (by omega : rest.reverse.length ≤ j),
                      show j - rest.reverse.length = 0 by omega, List.getElem_cons_zero]
                  rw [hget_j1, ← hget_j2]
                  exact hsep i j hi_p hj_p hij
              · intro f
                rw [hflt_succ, Finset.sum_insert (fun h => hx_not_in (Finset.mem_filter.mp h).1),
                  hsum f]
                have hIoc_ext : Finset.Ioc α x = insert x (Finset.Ioc α β) := by
                  ext l; simp only [Finset.mem_Ioc, Finset.mem_insert, x]; omega
                have hx_nin_last : x ∉ Finset.Ioc α β := by simp [x]; omega
                conv_rhs => rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
                  hIoc_ext, Finset.sum_insert hx_nin_last]
                conv_lhs => rw [hprev_eq, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton]
                ring
            · simp only [hβ, ↓reduceIte]
              have hβ_lt : β < a + n := by have := hlast_spec.2.2.1; omega
              have hnotP_an : ¬P (a + n) := by
                intro hPan
                have han_mem : a + n ∈ (Finset.Ioc a (a + n)).filter P :=
                  Finset.mem_filter.mpr
                    ⟨Finset.mem_Ioc.mpr ⟨by have := hlast_spec.1; have := hlast_spec.2.1; omega, le_refl _⟩,
                     hPan⟩
                have hs := hsum (fun l => if l = a + n then 1 else 0)
                have hpos : (1 : Int) ≤ ∑ l ∈ (Finset.Ioc a (a + n)).filter P,
                    (if l = a + n then (1 : Int) else 0) := by
                  rw [Finset.sum_ite_eq']; simp [han_mem]
                have hzero : (prev.map fun p => ∑ l ∈ Finset.Ioc p.1 p.2,
                    (if l = a + n then (1 : Int) else 0)).sum = 0 := by
                  have hall0 : ∀ p ∈ prev, (∑ l ∈ Finset.Ioc p.1 p.2,
                      (if l = a + n then (1 : Int) else 0)) = 0 := by
                    intro p hp
                    have hp_le : p.2 < a + n := by
                      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp
                      by_cases hlast_i : idx = rest.reverse.length
                      · have hpeq : p = (α, β) := by
                          rw [← hget]; simp [hprev_eq, hlast_i]
                        rw [hpeq]; exact hβ_lt
                      · have hlt_i : idx < rest.reverse.length := by
                          rw [hprev_eq, List.length_append, List.length_singleton] at hidx; omega
                        have hlast_idx : rest.reverse.length < prev.length := by
                          rw [hprev_eq, List.length_append]; simp
                        have hsep_p := hsep idx rest.reverse.length hidx hlast_idx hlt_i
                        rw [hget] at hsep_p
                        have hget2 : prev[rest.reverse.length]'hlast_idx = (α, β) := by
                          simp [hprev_eq]
                        rw [hget2] at hsep_p
                        have := hlast_spec.2.1; omega
                    apply Finset.sum_eq_zero
                    intro l hl
                    rw [Finset.mem_Ioc] at hl
                    simp [show l ≠ a + n by omega]
                  exact List.sum_eq_zero (fun y hy => by
                    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; exact hall0 p hp)
                omega
              refine ⟨?_, ?_, ?_⟩
              · intro p hp
                rw [List.mem_append, List.mem_singleton] at hp
                rcases hp with hp_prev | rfl
                · have hps := hmem p hp_prev
                  have hp_lt_an : p.2 < a + n := by
                    by_contra hge
                    have hp_eq : p.2 = a + n := by omega
                    exact hnotP_an (hps.2.2.2.2.1 (a + n) (by omega) (by omega))
                  exact ⟨hps.1, hps.2.1, by omega, hps.2.2.2.1, hps.2.2.2.2.1,
                    fun _ => hps.2.2.2.2.2 hp_lt_an⟩
                · refine ⟨by omega, by dsimp [x]; omega, by dsimp [x]; omega,
                    fun _ => hnotP_an, ?_, fun hlt => by dsimp [x] at hlt; omega⟩
                  intro l hl1 hl2
                  have : l = x := by dsimp [x] at hl2; omega
                  subst this; exact hPx
              · intro i j hi hj hij
                let L' := prev ++ [(a + n, x)]
                have hi_prev : i < prev.length := by
                  have hj' : j < L'.length := hj
                  dsimp only [L'] at hj'
                  rw [List.length_append, List.length_singleton] at hj'; omega
                change (L'[i]'hi).2 < (L'[j]'hj).1
                have hget_i : L'[i]'hi = prev[i]'hi_prev := List.getElem_append_left hi_prev
                rw [hget_i]
                by_cases hj_prev : j < prev.length
                · have hget_j : L'[j]'hj = prev[j]'hj_prev := List.getElem_append_left hj_prev
                  rw [hget_j]
                  exact hsep i j hi_prev hj_prev hij
                · have hj_eq : j = prev.length := by
                    have hj' : j < L'.length := hj
                    dsimp only [L'] at hj'
                    rw [List.length_append, List.length_singleton] at hj'; omega
                  have hget_j : (L'[j]'hj).1 = a + n := by
                    simp only [L', List.getElem_append_right (by omega : prev.length ≤ j),
                      show j - prev.length = 0 by omega, List.getElem_cons_zero]
                  rw [hget_j]
                  have hi_mem : prev[i]'hi_prev ∈ prev := List.getElem_mem hi_prev
                  have his := hmem _ hi_mem
                  by_contra hge
                  have : (prev[i]'hi_prev).2 = a + n := by omega
                  exact hnotP_an (his.2.2.2.2.1 (a + n) (by omega) (by omega))
              · intro f
                rw [hflt_succ, Finset.sum_insert (fun h => hx_not_in (Finset.mem_filter.mp h).1),
                  hsum f, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
                have hIoc1 : Finset.Ioc (a + n) x = {x} := by
                  ext l; simp only [Finset.mem_Ioc, Finset.mem_singleton, x]; omega
                simp [hIoc1]; ring
      · next hPx =>
        have hflt_succ : (Finset.Ioc a (a + (n + 1))).filter P = (Finset.Ioc a (a + n)).filter P := by
          rw [hIoc_succ, Finset.filter_insert]; simp [hPx]
        refine ⟨fun p hp => ?_, hsep, fun f => by rw [hflt_succ]; exact hsum f⟩
        have hps := hmem p hp
        refine ⟨hps.1, hps.2.1, by omega, hps.2.2.2.1, hps.2.2.2.2.1, fun hlt => ?_⟩
        by_cases hlt_n : p.2 < a + n
        · exact hps.2.2.2.2.2 hlt_n
        · have : p.2 + 1 = x := by dsimp [x]; omega
          rw [this]; exact hPx

/-- Full specification of `maxIntervals P a b` for `a ≤ b`. -/
theorem maxIntervals_spec (P : Nat → Prop) {a b : Nat} (hab : a ≤ b) :
    let L := maxIntervals P a b
    (∀ p ∈ L, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧
      (a < p.1 → ¬P p.1) ∧
      (∀ l, p.1 < l → l ≤ p.2 → P l) ∧
      (p.2 < b → ¬P (p.2 + 1))) ∧
    (∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → (L[i]'hi).2 < (L[j]'hj).1) ∧
    (∀ f : Nat → Int,
      (∑ l ∈ (Finset.Ioc a b).filter P, f l) =
        (L.map fun p => ∑ l ∈ Finset.Ioc p.1 p.2, f l).sum) := by
  have h := maxIntervalsAux_spec P a (b - a)
  have hba : a + (b - a) = b := by omega
  simpa [maxIntervals, hba] using h

/-- For a strictly increasing list of left endpoints `p.1` (implied by `maxIntervals_spec`),
mapping a nonnegative function `g` over `L` is bounded by summing `g` over `(Finset.Ioc a b).filter (¬P ·)`
whenever every `p ∈ L` satisfies `a < p.1` and `¬P p.1`. -/
theorem maxIntervals_left_sum_le {P : Nat → Prop} {a b : Nat} (hab : a ≤ b)
    (hgt : ∀ p ∈ maxIntervals P a b, a < p.1) (g : Nat → Int) (hg : ∀ l, 0 ≤ g l) :
    ((maxIntervals P a b).map fun p => g p.1).sum ≤
      ∑ l ∈ (Finset.Ioc a b).filter (fun l => ¬P l), g l := by
  have ⟨hmem, hsep, _⟩ := maxIntervals_spec P hab
  have hnd : ((maxIntervals P a b).map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at heq
    by_contra hne
    have hne' : i ≠ j := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hij | hji
    · have h1 := hsep i j hi hj hij
      have h2 := (hmem _ (List.getElem_mem hi)).2.1
      omega
    · have h1 := hsep j i hj hi hji
      have h2 := (hmem _ (List.getElem_mem hj)).2.1
      omega
  have hsub : ((maxIntervals P a b).map Prod.fst).toFinset ⊆ (Finset.Ioc a b).filter (fun l => ¬P l) := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    have hps := hmem p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hgt p hp, by omega⟩, hps.2.2.2.1 (hgt p hp)⟩
  calc
    ((maxIntervals P a b).map fun p => g p.1).sum = (((maxIntervals P a b).map Prod.fst).map g).sum := by
      rw [List.map_map]; rfl
    _ = ∑ x ∈ ((maxIntervals P a b).map Prod.fst).toFinset, g x := (List.sum_toFinset g hnd).symm
    _ ≤ ∑ l ∈ (Finset.Ioc a b).filter (fun l => ¬P l), g l :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => hg l)


end PNP.KS25TraceAndIntervalCore

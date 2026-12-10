/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS25TraceAndIntervalCore

/-!
# KS '25 Sections 4.4–4.5: `Back` Interval Analysis (`Claims 4.15–4.22`, `Lemma 4.17`, `Lemma 4.12`)

This module formalizes Sections 4.4–4.5 (`Equations (26)–(31)`, `Lemmas 4.12–4.14`, `Claim 4.15`,
`Corollary 4.16`, `Lemma 4.17`, and `Claims 4.18–4.22`) of Yael Tauman Kalai and Raghuvansh R.
Saxena, *Polynomial Size, Short-Circuit Resilient Circuits for `NC`* (*ITCS 2025*, LIPIcs
Vol. 325, Art. 90, `https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`,
`https://eccc.weizmann.ac.il/report/2025/013/`).

## Main Contents

1. **Rewind Accounting & Forward-Progress Bounds (`Equation (26)`, `Claim 4.20`):**
   - Proves `simStep_parity_change_eq_succ`, `simChain_rewA_eq_sum`, `simChain_rewB_eq_sum`,
     `ks25_claim_4_20_alice`, `ks25_claim_4_20_bob`, `gapSum_le`, and `map_sum_le_mul_gapSum`.
2. **Per-Interval Confidence Drop Charging (`Claims 4.18–4.22` & `Lemma 4.17`):**
   - Proves `ks25_claim_4_18_{alice,bob}` (entry error & confidence jump),
     `ks25_claim_4_19_{alice,bob}` (layer/confidence floor),
     `ks25_claim_4_21_{alice,bob}` (base-`B` maximal divisibility + `Lemma 4.3`),
     `ks25_claim_4_22_{alice,bob}` (opposite-player interval telescoping with downward-rewind
     recovery), and combines them into `ks25_lemma_4_17_alice` and `ks25_lemma_4_17_bob`.
3. **Rewind-Budget Exhaustion Emptiness (`Lemma 4.12`):**
   - Proves `ks25_lemma_4_12_alice`, `ks25_lemma_4_12_bob`, and `ks25_lemma_4_12`: whenever
     `max v'.rewA.val v'.rewB.val = ksNabla B c`, the corrupted rectangle
     `((simProtocol N).withTheta (ksTheta B c)).rect v'` is empty.

## References

- Yael Tauman Kalai and Raghuvansh R. Saxena (2025), *Polynomial Size, Short-Circuit Resilient
  Circuits for `NC`*, *ITCS 2025*, LIPIcs Vol. 325, Art. 90, pp. 90:1–90:18
  (`https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.KS25BackIntervalAnalysisCore

open Classical
open scoped BigOperators
open PNP.KS25CircuitDagBridgeCore
open PNP.KS25DagTrimmingCore
open PNP.KS25ConfidencePotentialCore
open PNP.KS25ConfidenceAndSimulationCore
open PNP.KS25TraceAndIntervalCore

/-! ## Section 1: Rewind Accounting & Forward-Progress Bounds (`Equation (26)`, `Claim 4.20`) -/

/-- Parity-change step lemma: along any reachable edge `(u', v')` of `simProtocol N`, if
`N.d v'.v % 2 ≠ N.d u'.v % 2`, then `N.d v'.v = N.d u'.v + 1`. -/
theorem simStep_parity_change_eq_succ {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    {u' v' : SimVertex V c (ksNabla B c)}
    (hreach : (simProtocol N).Reaches (simProtocol N).rt u')
    (hed : (u', v') ∈ (simProtocol N).edges)
    (hpar : N.d v'.v % 2 ≠ N.d u'.v % 2) :
    N.d v'.v = N.d u'.v + 1 := by
  by_cases hrew : v' = simRewindTarget N u'
  · exfalso
    subst hrew
    have hu := ks25_lemma_4_6 N hreach
    unfold simRewindTarget at hpar
    by_cases hkb : N.proto.kind u'.v = .bob
    · simp only [hkb, ↓reduceIte, simRewB] at hpar
      have hodd : N.d u'.v % 2 = 1 := (N.eq9_bob u'.v).mp hkb
      split at hpar
      · dsimp only at hpar
        have hall_A_lt : N.d (u'.memA (bobRewIdx N u')) < N.d u'.v := by
          have hev := zTrunc_succ_even N.base_even (N.d u'.v) (bobRewIdx N u').val
          have hle := zTrunc_le B (N.d u'.v) ((bobRewIdx N u').val + 1)
          rw [hu.memA_d]; omega
        have hB_eq : N.d (u'.memB (bobRewIdx N u')) = N.d (u'.memA (bobRewIdx N u')) + 1 := by
          rw [hu.memB_d]; simp [hall_A_lt]
        have hev := zTrunc_succ_even N.base_even (N.d u'.v) (bobRewIdx N u').val
        rw [hB_eq, hu.memA_d] at hpar; omega
      · split at hpar <;> exact hpar rfl
    · simp only [hkb, ↓reduceIte, simRewA] at hpar
      have hno := ((mem_simProtocol_edges N).mp hed).1
      have hka : N.proto.kind u'.v = .alice := by
        cases hk : simKind N u' with
        | alice => exact ((simKind_eq_alice_iff N u').mp hk).1
        | bob => exact absurd ((simKind_eq_bob_iff N u').mp hk).1 hkb
        | out o => rw [hk] at hno; exact nomatch hno
      have hd_lt : N.d u'.v < B ^ (c - 1) := by
        by_contra hge
        have heq : N.d u'.v = B ^ (c - 1) := by have := N.d_le_top u'.v; omega
        have ho := (N.eq9_out u'.v).mpr heq
        rw [hka] at ho; exact nomatch ho
      have hev_u : N.d u'.v % 2 = 0 := (N.alice_iff_even hd_lt).mp hka
      split at hpar
      · dsimp only at hpar
        have hev := zTrunc_succ_even N.base_even (N.d u'.v) (aliceRewIdx1 N u').val
        rw [hu.memA_d] at hpar; omega
      · split at hpar <;> exact hpar rfl
  · rcases (mem_simProtocol_edges N).mp hed with ⟨_, hbad | ⟨u, _, rfl⟩⟩
    · exact absurd hbad hrew
    · have hu := ks25_lemma_4_6 N hreach
      have hpos : 1 < c ^ (1 + digitSum B (N.d u'.v)) := by
        calc
          1 < 2 ^ 1 := by norm_num
          _ ≤ c ^ 1 := Nat.pow_le_pow_left N.c_ge_two 1
          _ ≤ c ^ (1 + digitSum B (N.d u'.v)) :=
              Nat.pow_le_pow_right (by have := N.c_ge_two; omega) (by omega)
      have hstep_C : confC B c (N.d u'.v + 1) =
          confC B c (N.d u'.v) + c ^ (1 + digitSum B (N.d u'.v)) := rfl
      unfold simFwdTarget simFwdB simFwdA at hpar ⊢
      by_cases hkb : N.proto.kind u'.v = .bob <;> simp only [hkb, ↓reduceIte] at hpar ⊢
      · split at hpar
        · exact absurd rfl hpar
        · next h1 =>
            simp only [h1, ↓reduceIte]
            split at hpar
            · next h2 =>
                simp only [h2, ↓reduceIte]
                have hne_rt : u'.nxt ≠ N.proto.rt := fun hrt => by
                  have := hu.nxt_iff_cnf.mpr hrt; omega
                exact N.eq9_step (hu.nxt_edge hne_rt)
            · exact absurd rfl hpar
      · split at hpar
        · exact absurd rfl hpar
        · next h1 =>
            simp only [h1, ↓reduceIte]
            split at hpar
            · next h2 =>
                simp only [h2, ↓reduceIte]
                have hne_rt : u'.nxt ≠ N.proto.rt := fun hrt => by
                  have := hu.nxt_iff_cnf.mpr hrt; omega
                exact N.eq9_step (hu.nxt_edge hne_rt)
            · exact absurd rfl hpar

/-- `Equation (26)` (Alice): along any rooted chain `seq`, `(seq len).rewA.val` equals the exact
count of Alice-node rewind steps along `[1, len]`. -/
theorem simChain_rewA_eq_sum {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (seq : Nat → SimVertex V c (ksNabla B c)) (len : Nat)
    (h0 : seq 0 = (simProtocol N).rt)
    (hst : ∀ l, 1 ≤ l → l ≤ len → (seq (l - 1), seq l) ∈ (simProtocol N).edges)
    (hreach : ∀ l, l ≤ len → (simProtocol N).Reaches (simProtocol N).rt (seq l)) :
    (seq len).rewA.val =
      ∑ l ∈ Finset.Icc 1 len,
        if simKind N (seq (l - 1)) = .alice ∧ seq l = simRewindTarget N (seq (l - 1)) then 1 else 0 := by
  induction len with
  | zero => simp [h0, simProtocol, simRt]
  | succ k ih =>
      have hih := ih (fun l h1 h2 => hst l h1 (Nat.le_succ_of_le h2))
        (fun l hl => hreach l (Nat.le_succ_of_le hl))
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← hih]
      simp only [Nat.add_sub_cancel]
      by_cases hrew : seq (k + 1) = simRewindTarget N (seq k)
      · have h8 := ks25_lemma_4_8 N (hreach k (Nat.le_succ k))
          (hst (k + 1) (by omega) (le_refl _)) hrew
        have hrA := h8.1
        by_cases hka : simKind N (seq k) = .alice
        · simp [hrew, hka] at hrA ⊢; omega
        · simp [hrew, hka] at hrA ⊢; omega
      · have h7 := ks25_lemma_4_7 N (hreach k (Nat.le_succ k))
          (hst (k + 1) (by omega) (le_refl _)) hrew
        simp [hrew, h7.1.2.1]

/-- `Equation (26)` (Bob): along any rooted chain `seq`, `(seq len).rewB.val` equals the exact
count of Bob-node rewind steps along `[1, len]`. -/
theorem simChain_rewB_eq_sum {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (seq : Nat → SimVertex V c (ksNabla B c)) (len : Nat)
    (h0 : seq 0 = (simProtocol N).rt)
    (hst : ∀ l, 1 ≤ l → l ≤ len → (seq (l - 1), seq l) ∈ (simProtocol N).edges)
    (hreach : ∀ l, l ≤ len → (simProtocol N).Reaches (simProtocol N).rt (seq l)) :
    (seq len).rewB.val =
      ∑ l ∈ Finset.Icc 1 len,
        if simKind N (seq (l - 1)) = .bob ∧ seq l = simRewindTarget N (seq (l - 1)) then 1 else 0 := by
  induction len with
  | zero => simp [h0, simProtocol, simRt]
  | succ k ih =>
      have hih := ih (fun l h1 h2 => hst l h1 (Nat.le_succ_of_le h2))
        (fun l hl => hreach l (Nat.le_succ_of_le hl))
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← hih]
      simp only [Nat.add_sub_cancel]
      by_cases hrew : seq (k + 1) = simRewindTarget N (seq k)
      · have h8 := ks25_lemma_4_8 N (hreach k (Nat.le_succ k))
          (hst (k + 1) (by omega) (le_refl _)) hrew
        have hrB := h8.2.1
        by_cases hkb : simKind N (seq k) = .bob
        · simp [hrew, hkb] at hrB ⊢; omega
        · simp [hrew, hkb] at hrB ⊢; omega
      · have h7 := ks25_lemma_4_7 N (hreach k (Nat.le_succ k))
          (hst (k + 1) (by omega) (le_refl _)) hrew
        simp [hrew, h7.1.2.2]

/-- **`Claim 4.20` (Alice, `ks25_claim_4_20_alice`, KS '25 Section 4.5, Page 44):**
If `l' ≤ l'' ≤ len`, `1 ≤ l''`, `d(v(l'')) = d(v(l'' - 1)) + 1` is odd, and
`cnf(l') ≤ C(d(v(l'' - 1)))`, then `C(d(v(l''))) - C(d(v(l'')) - 1)` is bounded above by the
number of Alice forward steps in `(l', l'']`. -/
theorem ks25_claim_4_20_alice {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (seq : Nat → SimVertex V c (ksNabla B c)) {len l' l'' : Nat}
    (hst : ∀ l, 1 ≤ l → l ≤ len → (seq (l - 1), seq l) ∈ (simProtocol N).edges)
    (hreach : ∀ l, l ≤ len → (simProtocol N).Reaches (simProtocol N).rt (seq l))
    (h1 : 1 ≤ l'') (hle1 : l' ≤ l'') (hle2 : l'' ≤ len)
    (hstep : N.d (seq l'').v = N.d (seq (l'' - 1)).v + 1)
    (hodd : N.d (seq l'').v % 2 = 1)
    (hcnf' : (seq l').cnf.val ≤ confC B c (N.d (seq (l'' - 1)).v)) :
    confC B c (N.d (seq l'').v) - confC B c (N.d (seq l'').v - 1) ≤
      ∑ l ∈ Finset.Ioc l' l'',
        if simKind N (seq (l - 1)) = .alice ∧ seq l ≠ simRewindTarget N (seq (l - 1)) then 1 else 0 := by
  let S := (Finset.Icc l' l'').filter fun k => (seq k).cnf.val ≤ confC B c (N.d (seq (l'' - 1)).v)
  have hl'_mem : l' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _, hle1⟩, hcnf'⟩
  set l0 := S.max' ⟨l', hl'_mem⟩
  have hl0_mem : l0 ∈ S := Finset.max'_mem S ⟨l', hl'_mem⟩
  have hl0_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hl0_mem).1
  have hl0_cnf : (seq l0).cnf.val ≤ confC B c (N.d (seq (l'' - 1)).v) :=
    (Finset.mem_filter.mp hl0_mem).2
  have h9_end := ks25_lemma_4_9 N (hreach (l'' - 1) (by omega)) (hst l'' h1 hle2)
  have hcnf_end : (seq l'').cnf.val = confC B c (N.d (seq l'').v) := h9_end.2.2.2.2.1 (by omega)
  have hlt_cnf : confC B c (N.d (seq (l'' - 1)).v) < (seq l'').cnf.val := by
    rw [hcnf_end, hstep]
    exact confC_strictMono (by have := N.c_ge_two; omega) (Nat.lt_succ_self _)
  have hl0_lt : l0 < l'' := by
    by_contra hge
    have heq : l0 = l'' := by omega
    rw [heq] at hl0_cnf; omega
  have hconst_d : ∀ k, l0 ≤ k → k ≤ l'' - 1 → N.d (seq k).v = N.d (seq (l'' - 1)).v := by
    intro k hk1 hk2
    induction hdiff : (l'' - 1) - k generalizing k with
    | zero =>
        have : k = l'' - 1 := by omega
        subst this; rfl
    | succ m ih =>
        have hk1_le : k + 1 ≤ l'' - 1 := by omega
        have hih := ih (k + 1) (by omega) hk1_le (by omega)
        by_contra hne
        have h9 := ks25_lemma_4_9 N (hreach k (by omega)) (hst (k + 1) (by omega) (by omega))
        have hcnf_k1 : (seq (k + 1)).cnf.val = confC B c (N.d (seq (k + 1)).v) :=
          h9.2.2.2.2.1 (by omega)
        rw [hih] at hcnf_k1
        have hk1_mem : k + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        have := Finset.le_max' S (k + 1) hk1_mem
        omega
  have hdiff := simChain_cnf_diff_le_fwd_sum N seq hst hreach (a := l0) (b := l'') (by omega) hle2
  have hsum_eq : (∑ l ∈ Finset.Ioc l0 l'', if seq l ≠ simRewindTarget N (seq (l - 1)) then 1 else 0) =
      ∑ l ∈ Finset.Ioc l0 l'',
        if simKind N (seq (l - 1)) = .alice ∧ seq l ≠ simRewindTarget N (seq (l - 1)) then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_Ioc] at hl
    have hdl : N.d (seq (l - 1)).v = N.d (seq (l'' - 1)).v := hconst_d (l - 1) (by omega) (by omega)
    have hlt_top := simChain_lt_top_of_lt_len N seq hst (l := l - 1) (by omega)
    have hka_orig : N.proto.kind (seq (l - 1)).v = .alice :=
      (N.alice_iff_even hlt_top).mpr (by omega)
    have hno := ((mem_simProtocol_edges N).mp (hst l (by omega) (by omega))).1
    have hka_sim : simKind N (seq (l - 1)) = .alice :=
      (simKind_eq_alice_iff N _).mpr ⟨hka_orig, simKind_isOut_false_bounds N hno⟩
    simp [hka_sim]
  have hsub : Finset.Ioc l0 l'' ⊆ Finset.Ioc l' l'' := fun l hl => by
    rw [Finset.mem_Ioc] at hl ⊢; omega
  have hsum_mono := Finset.sum_le_sum_of_subset
    (f := fun l =>
      if simKind N (seq (l - 1)) = .alice ∧ seq l ≠ simRewindTarget N (seq (l - 1)) then 1 else 0)
    hsub
  have hsub1 : N.d (seq l'').v - 1 = N.d (seq (l'' - 1)).v := by omega
  rw [hsub1]
  omega

/-- **`Claim 4.20` (Bob, `ks25_claim_4_20_bob`, KS '25 Section 4.5, Page 44):**
Dual of `ks25_claim_4_20_alice`: if `d(v(l'')) = d(v(l'' - 1)) + 1` is even and
`cnf(l') ≤ C(d(v(l'' - 1)))`, then `C(d(v(l''))) - C(d(v(l'')) - 1)` is bounded above by the
number of Bob forward steps in `(l', l'']`. -/
theorem ks25_claim_4_20_bob {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (seq : Nat → SimVertex V c (ksNabla B c)) {len l' l'' : Nat}
    (hst : ∀ l, 1 ≤ l → l ≤ len → (seq (l - 1), seq l) ∈ (simProtocol N).edges)
    (hreach : ∀ l, l ≤ len → (simProtocol N).Reaches (simProtocol N).rt (seq l))
    (h1 : 1 ≤ l'') (hle1 : l' ≤ l'') (hle2 : l'' ≤ len)
    (hstep : N.d (seq l'').v = N.d (seq (l'' - 1)).v + 1)
    (heven : N.d (seq l'').v % 2 = 0)
    (hcnf' : (seq l').cnf.val ≤ confC B c (N.d (seq (l'' - 1)).v)) :
    confC B c (N.d (seq l'').v) - confC B c (N.d (seq l'').v - 1) ≤
      ∑ l ∈ Finset.Ioc l' l'',
        if simKind N (seq (l - 1)) = .bob ∧ seq l ≠ simRewindTarget N (seq (l - 1)) then 1 else 0 := by
  let S := (Finset.Icc l' l'').filter fun k => (seq k).cnf.val ≤ confC B c (N.d (seq (l'' - 1)).v)
  have hl'_mem : l' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _, hle1⟩, hcnf'⟩
  set l0 := S.max' ⟨l', hl'_mem⟩
  have hl0_mem : l0 ∈ S := Finset.max'_mem S ⟨l', hl'_mem⟩
  have hl0_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hl0_mem).1
  have hl0_cnf : (seq l0).cnf.val ≤ confC B c (N.d (seq (l'' - 1)).v) :=
    (Finset.mem_filter.mp hl0_mem).2
  have h9_end := ks25_lemma_4_9 N (hreach (l'' - 1) (by omega)) (hst l'' h1 hle2)
  have hcnf_end : (seq l'').cnf.val = confC B c (N.d (seq l'').v) := h9_end.2.2.2.2.1 (by omega)
  have hlt_cnf : confC B c (N.d (seq (l'' - 1)).v) < (seq l'').cnf.val := by
    rw [hcnf_end, hstep]
    exact confC_strictMono (by have := N.c_ge_two; omega) (Nat.lt_succ_self _)
  have hl0_lt : l0 < l'' := by
    by_contra hge
    have heq : l0 = l'' := by omega
    rw [heq] at hl0_cnf; omega
  have hconst_d : ∀ k, l0 ≤ k → k ≤ l'' - 1 → N.d (seq k).v = N.d (seq (l'' - 1)).v := by
    intro k hk1 hk2
    induction hdiff : (l'' - 1) - k generalizing k with
    | zero =>
        have : k = l'' - 1 := by omega
        subst this; rfl
    | succ m ih =>
        have hk1_le : k + 1 ≤ l'' - 1 := by omega
        have hih := ih (k + 1) (by omega) hk1_le (by omega)
        by_contra hne
        have h9 := ks25_lemma_4_9 N (hreach k (by omega)) (hst (k + 1) (by omega) (by omega))
        have hcnf_k1 : (seq (k + 1)).cnf.val = confC B c (N.d (seq (k + 1)).v) :=
          h9.2.2.2.2.1 (by omega)
        rw [hih] at hcnf_k1
        have hk1_mem : k + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        have := Finset.le_max' S (k + 1) hk1_mem
        omega
  have hdiff := simChain_cnf_diff_le_fwd_sum N seq hst hreach (a := l0) (b := l'') (by omega) hle2
  have hsum_eq : (∑ l ∈ Finset.Ioc l0 l'', if seq l ≠ simRewindTarget N (seq (l - 1)) then 1 else 0) =
      ∑ l ∈ Finset.Ioc l0 l'',
        if simKind N (seq (l - 1)) = .bob ∧ seq l ≠ simRewindTarget N (seq (l - 1)) then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_Ioc] at hl
    have hdl : N.d (seq (l - 1)).v = N.d (seq (l'' - 1)).v := hconst_d (l - 1) (by omega) (by omega)
    have hkb_orig : N.proto.kind (seq (l - 1)).v = .bob := (N.eq9_bob _).mpr (by omega)
    have hno := ((mem_simProtocol_edges N).mp (hst l (by omega) (by omega))).1
    have hkb_sim : simKind N (seq (l - 1)) = .bob :=
      (simKind_eq_bob_iff N _).mpr ⟨hkb_orig, simKind_isOut_false_bounds N hno⟩
    simp [hkb_sim]
  have hsub : Finset.Ioc l0 l'' ⊆ Finset.Ioc l' l'' := fun l hl => by
    rw [Finset.mem_Ioc] at hl ⊢; omega
  have hsum_mono := Finset.sum_le_sum_of_subset
    (f := fun l =>
      if simKind N (seq (l - 1)) = .bob ∧ seq l ≠ simRewindTarget N (seq (l - 1)) then 1 else 0)
    hsub
  have hsub1 : N.d (seq l'').v - 1 = N.d (seq (l'' - 1)).v := by omega
  rw [hsub1]
  omega

/-- Auxiliary sum over gaps `(start, p_0.1], (p_0.2, p_1.1], ...` preceding separated intervals
`L : List (Nat × Nat)`. -/
def gapSum (f : Nat → Nat) : Nat → List (Nat × Nat) → Nat
  | _, [] => 0
  | start, p :: tl => (∑ l ∈ Finset.Ioc start p.1, f l) + gapSum f p.2 tl

/-- For strictly separated intervals `L` in `(start, β]`, `gapSum f start L` is at most
`∑_{l ∈ (start, β]} f l`. -/
theorem gapSum_le {β : Nat} (f : Nat → Nat) :
    ∀ (L : List (Nat × Nat)) (start : Nat),
      (∀ p ∈ L, start < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ β) →
      (∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → (L[i]'hi).2 < (L[j]'hj).1) →
      gapSum f start L ≤ ∑ l ∈ Finset.Ioc start β, f l := by
  intro L
  induction L with
  | nil => intro start _ _; simp [gapSum]
  | cons hd tl ih =>
      intro start hmem hsep
      have hhd := hmem hd List.mem_cons_self
      have htl_mem : ∀ p ∈ tl, hd.2 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ β := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        have hsep0 := hsep 0 (j + 1) (by simp) (by simp; omega) (by omega)
        have hp_spec := hmem _ (List.mem_cons_of_mem hd hp)
        exact ⟨hsep0, hp_spec.2.1, hp_spec.2.2⟩
      have htl_sep : ∀ i j, (hi : i < tl.length) → (hj : j < tl.length) → i < j →
          (tl[i]'hi).2 < (tl[j]'hj).1 := fun i j hi hj hij =>
        hsep (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
      have hih := ih hd.2 htl_mem htl_sep
      simp only [gapSum]
      have hdisj : Disjoint (Finset.Ioc start hd.1) (Finset.Ioc hd.2 β) :=
        Finset.disjoint_left.mpr fun l h1 h2 => by
          rw [Finset.mem_Ioc] at h1 h2; omega
      have hsub : Finset.Ioc start hd.1 ∪ Finset.Ioc hd.2 β ⊆ Finset.Ioc start β := by
        intro l hl
        rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioc] at hl
        rw [Finset.mem_Ioc]; omega
      have hunion := Finset.sum_le_sum_of_subset (f := f) hsub
      rw [Finset.sum_union hdisj] at hunion
      omega

/-- Pointwise upper bound on `(L.map g).sum` by `k * (gapSum f start L : Int)` when each
interval `p ∈ L` with preceding endpoint `prev` satisfies `g p ≤ k * ∑_{l ∈ (prev, p.1]} f l`. -/
theorem map_sum_le_mul_gapSum (k : Int) (f : Nat → Nat) (g : Nat × Nat → Int) :
    ∀ (L : List (Nat × Nat)) (start : Nat),
      (∀ p ∈ L, start < p.1) →
      (∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → (L[i]'hi).2 < (L[j]'hj).1) →
      (∀ prev p, prev < p.1 → p ∈ L → (prev = start ∨ ∃ q ∈ L, q.2 = prev) →
        g p ≤ k * ((∑ l ∈ Finset.Ioc prev p.1, f l : Nat) : Int)) →
      (L.map g).sum ≤ k * (gapSum f start L : Int) := by
  intro L
  induction L with
  | nil => intro start _ _ _; simp [gapSum]
  | cons hd tl ih =>
      intro start hgt hsep hper
      have hhd_gt := hgt hd List.mem_cons_self
      have hhd_le := hper start hd hhd_gt List.mem_cons_self (Or.inl rfl)
      have htl_gt : ∀ p ∈ tl, hd.2 < p.1 := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        exact hsep 0 (j + 1) (by simp) (by simp; omega) (by omega)
      have htl_sep : ∀ i j, (hi : i < tl.length) → (hj : j < tl.length) → i < j →
          (tl[i]'hi).2 < (tl[j]'hj).1 := fun i j hi hj hij =>
        hsep (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
      have htl_per : ∀ prev p, prev < p.1 → p ∈ tl → (prev = hd.2 ∨ ∃ q ∈ tl, q.2 = prev) →
          g p ≤ k * ((∑ l ∈ Finset.Ioc prev p.1, f l : Nat) : Int) := by
        intro prev p hlt hp hsrc
        refine hper prev p hlt (List.mem_cons_of_mem hd hp) (Or.inr ?_)
        rcases hsrc with rfl | ⟨q, hq, rfl⟩
        · exact ⟨hd, List.mem_cons_self, rfl⟩
        · exact ⟨q, List.mem_cons_of_mem hd hq, rfl⟩
      have hih := ih hd.2 htl_gt htl_sep htl_per
      simp only [List.map_cons, List.sum_cons, gapSum, Nat.cast_add, mul_add]
      linarith

/-! ## Section 2: `Claims 4.18–4.22` & `Lemma 4.17` (Alice) -/

/-- **`Claim 4.18` (Alice, `ks25_claim_4_18_alice`, KS '25 Section 4.5, Page 42):**
At the entry `α` of any maximal `Back_A` interval `(α, β]`, `1 ≤ α`, the step `α - 1 → α` is a
corrupted forward Alice step with `v(α) = v(α - 1)`, `cnf(α - 1) = C(d(v(α - 1)))`,
`cnf(α) = C(d(v(α - 1))) + 1`, `d(v(α))` even, and `d(v(α)) % B ≠ 0`. -/
theorem ks25_claim_4_18_alice {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {Θ : Nat}
    {v' : SimVertex V c (ksNabla B c)} {x : X} {ξA : (simProtocol N).XiThetaA Θ}
    (ch : SimChainA N Θ v' x ξA) (y0 : Y)
    {α β : Nat} (hα_lt : α < β) (hβ_le : β ≤ ch.len)
    (hnot_α : 0 < α → simAliceConsistent N (ch.seq (α - 1)) x)
    (hall_back : ∀ l, α < l → l ≤ β → ¬simAliceConsistent N (ch.seq (l - 1)) x) :
    1 ≤ α ∧
    ch.seq α ≠ simRewindTarget N (ch.seq (α - 1)) ∧
    (ch.seq (α - 1)).cnf.val = confC B c (N.d (ch.seq (α - 1)).v) ∧
    (ch.seq α).cnf.val = confC B c (N.d (ch.seq (α - 1)).v) + 1 ∧
    (ch.seq α).v = (ch.seq (α - 1)).v ∧
    N.proto.kind (ch.seq (α - 1)).v = .alice ∧
    simKind N (ch.seq (α - 1)) = .alice ∧
    (ξA.1.err (ch.seq (α - 1))).isSome = true ∧
    N.d (ch.seq α).v % 2 = 0 ∧
    N.d (ch.seq α).v % B ≠ 0 := by
  have hrt_rectA : x ∈ rectA (N.proto.rect N.proto.rt) := ⟨y0, by simp⟩
  have hα_pos : 1 ≤ α := by
    by_contra h0
    have hα0 : α = 0 := by omega
    have h1_back := hall_back 1 (by omega) (by omega)
    apply h1_back
    simp only [Nat.sub_self, ch.start_eq, simProtocol, simRt, simAliceConsistent]
    refine ⟨hrt_rectA, fun w hw => ?_⟩
    rcases mem_simSet.mp hw with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> exact hrt_rectA
  have hcons_prev : simAliceConsistent N (ch.seq (α - 1)) x := hnot_α hα_pos
  have hncons_curr : ¬simAliceConsistent N (ch.seq α) x := hall_back (α + 1) (by omega) (by omega)
  have h9_α := ks25_lemma_4_9 N (ch.reaches (α - 1) (by omega)) (ch.step_edge α hα_pos (by omega))
  have hS_α_ok : ∀ w ∈ simSet (ch.seq α), x ∈ rectA (N.proto.rect w) := fun w hw => by
    have hin := h9_α.2.2.2.2.2.2 hw
    rcases Finset.mem_insert.mp hin with rfl | hw'
    · exact hcons_prev.1
    · exact hcons_prev.2 w hw'
  have hnxt_bad : x ∉ rectA (N.proto.rect (ch.seq α).nxt) := fun hok =>
    hncons_curr ⟨hok, hS_α_ok⟩
  have hnxt_ne_rt : (ch.seq α).nxt ≠ N.proto.rt := fun hrt => hnxt_bad (hrt ▸ hrt_rectA)
  have hnxt_ne_prev : (ch.seq α).nxt ≠ (ch.seq (α - 1)).nxt := fun heq =>
    hnxt_bad (heq ▸ hcons_prev.1)
  have hα_not_rew : ch.seq α ≠ simRewindTarget N (ch.seq (α - 1)) := by
    intro hrew
    have h8 := ks25_lemma_4_8 N (ch.reaches (α - 1) (by omega))
      (ch.step_edge α hα_pos (by omega)) hrew
    rcases h8.2.2.2.1 with h1 | h2
    · exact hnxt_ne_prev h1
    · exact hnxt_ne_rt h2
  have hα_case1 :
      (ch.seq (α - 1)).cnf.val = confC B c (N.d (ch.seq (α - 1)).v) ∧
      (ch.seq α).cnf.val = confC B c (N.d (ch.seq (α - 1)).v) + 1 ∧
      (ch.seq α).v = (ch.seq (α - 1)).v ∧
      ((ch.seq (α - 1)).v, (ch.seq α).nxt) ∈ N.proto.edges := by
    rcases (mem_simProtocol_edges N).mp (ch.step_edge α hα_pos (by omega)) with
      ⟨hno, hrew | ⟨u, hu_e, heq_f⟩⟩
    · exact absurd hrew hα_not_rew
    · have hcnf_lt := (simKind_isOut_false_bounds N hno).2.2
      rw [heq_f] at hnxt_ne_rt hnxt_ne_prev ⊢
      unfold simFwdTarget simFwdB simFwdA at hnxt_ne_rt hnxt_ne_prev ⊢
      by_cases hkb : N.proto.kind (ch.seq (α - 1)).v = .bob <;>
        simp only [hkb, ↓reduceIte] at hnxt_ne_rt hnxt_ne_prev ⊢
      · split at hnxt_ne_rt
        · next hc1 =>
            simp only [hc1, ↓reduceIte]
            exact ⟨trivial, mkFinNabla_val_of_le (by omega), trivial, hu_e⟩
        · next hc1 =>
            split at hnxt_ne_rt
            · exact absurd rfl hnxt_ne_rt
            · next hc2 =>
                simp only [hc1, hc2, ↓reduceIte] at hnxt_ne_prev
                exact absurd rfl hnxt_ne_prev
      · split at hnxt_ne_rt
        · next hc1 =>
            simp only [hc1, ↓reduceIte]
            exact ⟨trivial, mkFinNabla_val_of_le (by omega), trivial, hu_e⟩
        · next hc1 =>
            split at hnxt_ne_rt
            · exact absurd rfl hnxt_ne_rt
            · next hc2 =>
                simp only [hc1, hc2, ↓reduceIte] at hnxt_ne_prev
                exact absurd rfl hnxt_ne_prev
  have ⟨hcnf_α1, hcnf_α, hv_α_eq, hedge_α_nxt⟩ := hα_case1
  have hka_orig : N.proto.kind (ch.seq (α - 1)).v = .alice := by
    cases hk : N.proto.kind (ch.seq (α - 1)).v with
    | alice => rfl
    | bob =>
        exfalso
        have hsub := N.eq8_bob hedge_α_nxt hk
        exact hnxt_bad (hsub (hcons_prev.2 _ (mem_simSet.mpr (Or.inl rfl))))
    | out o => exact absurd hedge_α_nxt (N.proto.out_no_out hk)
  have hno_α := ((mem_simProtocol_edges N).mp (ch.step_edge α hα_pos (by omega))).1
  have hka_sim : simKind N (ch.seq (α - 1)) = .alice :=
    (simKind_eq_alice_iff N _).mpr ⟨hka_orig, simKind_isOut_false_bounds N hno_α⟩
  have hmsgA_ok : x ∈ rectA (N.proto.rect (N.proto.msgA (ch.seq (α - 1)).v x)) := by
    obtain ⟨y1, hy1⟩ := hcons_prev.2 _ (mem_simSet.mpr (Or.inl rfl))
    have hm : N.proto.msg (ch.seq (α - 1)).v x y1 = N.proto.msgA (ch.seq (α - 1)).v x := by
      simp [DagProtocol.msg, hka_orig]
    exact ⟨y1, N.proto.step_mem_rect (N.proto.msgA_mem x hka_orig) hy1 hm⟩
  have hnxt_ne_msgA : (ch.seq α).nxt ≠ N.proto.msgA (ch.seq (α - 1)).v x := fun heq =>
    hnxt_bad (heq ▸ hmsgA_ok)
  have herr_α : (ξA.1.err (ch.seq (α - 1))).isSome = true := by
    by_contra hnot
    have hnone : ξA.1.err (ch.seq (α - 1)) = none := Option.not_isSome_iff_eq_none.mp hnot
    obtain ⟨y', ξB', _, hmsg⟩ := ch.step_witness α hα_pos (by omega)
    rw [simWithTheta_msg_alice N hka_sim hnone] at hmsg
    have hnxt_eq : (ch.seq α).nxt = N.proto.msgA (ch.seq (α - 1)).v x := by
      rw [← hmsg]
      unfold simProtocol simFwdA
      simp only [hcons_prev, ↓reduceIte, hcnf_α1]
    exact hnxt_ne_msgA hnxt_eq
  have hd_α_lt_top : N.d (ch.seq α).v < B ^ (c - 1) :=
    simChain_lt_top_of_lt_len N ch.seq ch.step_edge (l := α) (by omega)
  have hd_α_even : N.d (ch.seq α).v % 2 = 0 := by
    rw [hv_α_eq]; exact (N.alice_iff_even (hv_α_eq ▸ hd_α_lt_top)).mp hka_orig
  have hd_α_modB_ne0 : N.d (ch.seq α).v % B ≠ 0 := by
    intro hmod0
    have hcard1 := N.eq10_dummy (ch.seq (α - 1)).v (hv_α_eq ▸ hd_α_lt_top)
      (Or.inl (hv_α_eq ▸ hmod0))
    obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hcard1
    have h1 : (ch.seq α).nxt ∈ N.proto.outNeighbors (ch.seq (α - 1)).v :=
      (N.proto.mem_outNeighbors).mpr hedge_α_nxt
    have h2 : N.proto.msgA (ch.seq (α - 1)).v x ∈ N.proto.outNeighbors (ch.seq (α - 1)).v :=
      (N.proto.mem_outNeighbors).mpr (N.proto.msgA_mem x hka_orig)
    rw [hw0, Finset.mem_singleton] at h1 h2
    exact hnxt_ne_msgA (h1.trans h2.symm)
  exact ⟨hα_pos, hα_not_rew, hcnf_α1, hcnf_α, hv_α_eq, hka_orig, hka_sim, herr_α,
    hd_α_even, hd_α_modB_ne0⟩

/-- **`Claim 4.19` (Alice, `ks25_claim_4_19_alice`, KS '25 Section 4.5, Page 43):**
For every `l ∈ [α, β)` along a maximal `Back_A` interval `(α, β]`, every `w ∈ S(v(l))` at layer
`≤ d(v(α))` belongs to `S(v(α - 1))`, `d(v(α)) ≤ d(v(l))`, and equality implies
`cnf(α) ≤ cnf(l)`. -/
theorem ks25_claim_4_19_alice {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {Θ : Nat}
    {v' : SimVertex V c (ksNabla B c)} {x : X} {ξA : (simProtocol N).XiThetaA Θ}
    (ch : SimChainA N Θ v' x ξA) (y0 : Y)
    {α β : Nat} (hα_lt : α < β) (hβ_le : β ≤ ch.len)
    (hnot_α : 0 < α → simAliceConsistent N (ch.seq (α - 1)) x)
    (hall_back : ∀ l, α < l → l ≤ β → ¬simAliceConsistent N (ch.seq (l - 1)) x)
    {l : Nat} (hαl : α ≤ l) (hlβ : l < β) :
    (∀ w ∈ simSet (ch.seq l), N.d w ≤ N.d (ch.seq α).v → w ∈ simSet (ch.seq (α - 1))) ∧
    N.d (ch.seq α).v ≤ N.d (ch.seq l).v ∧
    (N.d (ch.seq α).v = N.d (ch.seq l).v → (ch.seq α).cnf.val ≤ (ch.seq l).cnf.val) := by
  have ⟨hα_pos, hα_not_rew, _, hcnf_α, hv_α_eq, _, _, _, _, _⟩ :=
    ks25_claim_4_18_alice N ch y0 hα_lt hβ_le hnot_α hall_back
  have hrt_rectA : x ∈ rectA (N.proto.rect N.proto.rt) := ⟨y0, by simp⟩
  have hcons_prev : simAliceConsistent N (ch.seq (α - 1)) x := hnot_α hα_pos
  induction hdiff : l - α generalizing l with
  | zero =>
      have hl_eq : l = α := by omega
      rw [hl_eq]
      refine ⟨fun w hw _ => ?_, le_refl _, fun _ => le_refl _⟩
      have h7 := ks25_lemma_4_7 N (ch.reaches (α - 1) (by omega))
        (ch.step_edge α hα_pos (by omega)) hα_not_rew
      by_cases hwv : w = (ch.seq α).v
      · rw [hwv, hv_α_eq]; exact mem_simSet.mpr (Or.inl rfl)
      · exact h7.2.1 w hw hwv
  | succ m ih =>
      have hl_pos : 1 ≤ l := by omega
      have ⟨ih1, ih2, _⟩ := ih (l := l - 1) (by omega) (by omega) (by omega)
      have h1 : ∀ w ∈ simSet (ch.seq l), N.d w ≤ N.d (ch.seq α).v →
          w ∈ simSet (ch.seq (α - 1)) := by
        intro w hw hdw
        by_cases hwin : w ∈ simSet (ch.seq (l - 1))
        · exact ih1 w hwin hdw
        · exfalso
          by_cases hrew : ch.seq l = simRewindTarget N (ch.seq (l - 1))
          · exact hwin ((ks25_lemma_4_8 N (ch.reaches (l - 1) (by omega))
              (ch.step_edge l hl_pos (by omega)) hrew).2.2.2.2 hw)
          · have h7 := ks25_lemma_4_7 N (ch.reaches (l - 1) (by omega))
              (ch.step_edge l hl_pos (by omega)) hrew
            have hwv : w = (ch.seq l).v := by
              by_contra hne; exact hwin (h7.2.1 w hw hne)
            subst hwv
            have hstep_d := (h7.2.2 hwin).2.2.1
            omega
      have hncons_l : ¬simAliceConsistent N (ch.seq l) x := hall_back (l + 1) (by omega) (by omega)
      have hcases : (ch.seq l).nxt ≠ N.proto.rt ∨ ¬(simSet (ch.seq l) ⊆ simSet (ch.seq (α - 1))) := by
        by_contra hboth
        push Not at hboth
        apply hncons_l
        exact ⟨hboth.1 ▸ hrt_rectA, fun w hw => hcons_prev.2 w (hboth.2 hw)⟩
      have hinv_l := ks25_lemma_4_6 N (ch.reaches l (by omega))
      rcases hcases with hnxt_ne | hnot_sub
      · have hcnf_gt : confC B c (N.d (ch.seq l).v) < (ch.seq l).cnf.val := by
          by_contra hle; exact hnxt_ne (hinv_l.nxt_iff_cnf.mp (by omega))
        have h9_l := ks25_lemma_4_9 N (ch.reaches (l - 1) (by omega))
          (ch.step_edge l hl_pos (by omega))
        have hd_eq : N.d (ch.seq l).v = N.d (ch.seq (l - 1)).v := by
          by_contra hne; have := h9_l.2.2.2.2.1 hne; omega
        refine ⟨h1, by omega, fun heq => by rw [hcnf_α, ← hv_α_eq, heq]; omega⟩
      · have hex_w : ∃ w ∈ simSet (ch.seq l), w ∉ simSet (ch.seq (α - 1)) := by
          by_contra hall; push Not at hall; exact hnot_sub hall
        obtain ⟨w, hw_in, hw_nin⟩ := hex_w
        have hdw_gt : N.d (ch.seq α).v < N.d w := by
          by_contra hle; exact hw_nin (h1 w hw_in (by omega))
        have hdw_le := hinv_l.corollaries.1 w hw_in
        exact ⟨h1, by omega, fun heq => by omega⟩

/-- **`Claim 4.21` (Alice, `ks25_claim_4_21_alice`, KS '25 Section 4.5, Page 45):**
Endpoint confidence drop bound across a maximal `Back_A` interval `(α, β]`:
`(c - 1)^c * (cnf(α) - cnf(β)) ≤ 2 * c * c^c * ∑_{l ∈ [α, β]} 1_{A ∧ fwd}`. -/
theorem ks25_claim_4_21_alice {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {Θ : Nat}
    {v' : SimVertex V c (ksNabla B c)} {x : X} {ξA : (simProtocol N).XiThetaA Θ}
    (ch : SimChainA N Θ v' x ξA) (y0 : Y)
    {α β : Nat} (hα_lt : α < β) (hβ_le : β ≤ ch.len)
    (hnot_α : 0 < α → simAliceConsistent N (ch.seq (α - 1)) x)
    (hall_back : ∀ l, α < l → l ≤ β → ¬simAliceConsistent N (ch.seq (l - 1)) x) :
    (((c - 1) ^ c : Nat) : Int) * (((ch.seq α).cnf.val : Int) - ((ch.seq β).cnf.val : Int)) ≤
      (((2 * c * c ^ c : Nat) : Int)) *
        (∑ l ∈ Finset.Icc α β,
          if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) := by
  have hb4 := N.base_ge_four
  have hc2 := N.c_ge_two
  have ⟨hα_pos, hα_not_rew, hcnf_α1, hcnf_α, hv_α_eq, _, hka_sim, _, hd_α_even, hd_α_modB_ne0⟩ :=
    ks25_claim_4_18_alice N ch y0 hα_lt hβ_le hnot_α hall_back
  have h419 := fun l h1 h2 => ks25_claim_4_19_alice N ch y0 hα_lt hβ_le hnot_α hall_back (l := l) h1 h2
  have hsum_A_ge1 : (1 : Nat) ≤ ∑ l ∈ Finset.Icc α β,
      if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
        1 else 0 := by
    have hα_in : α ∈ Finset.Icc α β := Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩
    have h1 := Finset.single_le_sum (f := fun l =>
      if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
        1 else 0)
      (fun _ _ => Nat.zero_le _) hα_in
    simp only [hka_sim, hα_not_rew, and_self, ne_eq, not_false_eq_true, ↓reduceIte] at h1
    exact h1
  have hstep_β : ((ch.seq (β - 1)).cnf.val : Int) - ((ch.seq β).cnf.val : Int) ≤ 1 := by
    by_cases hrew : ch.seq β = simRewindTarget N (ch.seq (β - 1))
    · have h8 := (ks25_lemma_4_8 N (ch.reaches (β - 1) (by omega))
        (ch.step_edge β (by omega) hβ_le) hrew).2.2.1
      split at h8 <;> omega
    · have h7 := (ks25_lemma_4_7 N (ch.reaches (β - 1) (by omega))
        (ch.step_edge β (by omega) hβ_le) hrew).1.1
      omega
  have hhalf2 : (((c - 1) ^ c : Nat) : Int) *
      (((ch.seq (β - 1)).cnf.val : Int) - ((ch.seq β).cnf.val : Int)) ≤
      (((c * c ^ c : Nat) : Int)) *
        (∑ l ∈ Finset.Icc α β,
          if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) := by
    have hpow_le : (c - 1) ^ c ≤ c * c ^ c :=
      Nat.le_trans (Nat.pow_le_pow_left (Nat.sub_le c 1) c) (Nat.le_mul_of_pos_left _ (by omega))
    have hpos_pow : (0 : Int) ≤ (((c - 1) ^ c : Nat) : Int) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hstep_β hpos_pow
    have h2 : (((c - 1) ^ c : Nat) : Int) ≤ (((c * c ^ c : Nat) : Int)) := by exact_mod_cast hpow_le
    have h3 : (1 : Int) ≤ ∑ l ∈ Finset.Icc α β,
        if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          (1 : Int) else 0 := by
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
        (Int.ofNat_le.mpr hsum_A_ge1)
    have h4 : (0 : Int) ≤ (((c * c ^ c : Nat) : Int)) := by positivity
    nlinarith
  have hhalf1 : (((c - 1) ^ c : Nat) : Int) *
      (((ch.seq α).cnf.val : Int) - ((ch.seq (β - 1)).cnf.val : Int)) ≤
      (((c * c ^ c : Nat) : Int)) *
        (∑ l ∈ Finset.Icc α β,
          if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) := by
    by_cases hle_cnf : (ch.seq α).cnf.val ≤ (ch.seq (β - 1)).cnf.val
    · have hnonpos : (((ch.seq α).cnf.val : Int) - ((ch.seq (β - 1)).cnf.val : Int)) ≤ 0 := by omega
      have hpos1 : (0 : Int) ≤ (((c - 1) ^ c : Nat) : Int) := by positivity
      have hpos2 : (0 : Int) ≤ (((c * c ^ c : Nat) : Int)) * (∑ l ∈ Finset.Icc α β,
        if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          (1 : Int) else 0) :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => by split <;> norm_num)
      nlinarith
    · have hβ1_gt_α : α < β - 1 := by
        by_contra hle; have : β - 1 = α := by omega
        rw [this] at hle_cnf; exact hle_cnf (le_refl _)
      have ⟨_, hα_le_β1, hα_eq_β1⟩ := h419 (β - 1) (by omega) (by omega)
      have hd_lt : N.d (ch.seq α).v < N.d (ch.seq (β - 1)).v := by
        by_contra hge
        have heq : N.d (ch.seq α).v = N.d (ch.seq (β - 1)).v := by omega
        exact hle_cnf (hα_eq_β1 heq)
      let Ppair : Nat × Nat → Prop := fun p =>
        α < p.1 ∧ p.1 < β ∧ p.2 < c ∧
        N.d (ch.seq p.1).v = N.d (ch.seq (p.1 - 1)).v + 1 ∧
        N.d (ch.seq p.1).v % 2 = 1 ∧
        B ^ p.2 ∣ (N.d (ch.seq (p.1 - 1)).v + 2)
      have hex_pair : ∃ p ∈ (Finset.Ioo α β) ×ˢ (Finset.range c), Ppair p := by
        let T := (Finset.Ioo α β).filter fun l => N.d (ch.seq α).v < N.d (ch.seq l).v
        have hβ1_in : β - 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hβ1_gt_α, by omega⟩, hd_lt⟩
        let l1 := T.min' ⟨β - 1, hβ1_in⟩
        have hl1_mem : l1 ∈ T := Finset.min'_mem T ⟨β - 1, hβ1_in⟩
        have hl1_Ioo := Finset.mem_Ioo.mp (Finset.mem_filter.mp hl1_mem).1
        have hl1_gt : N.d (ch.seq α).v < N.d (ch.seq l1).v := (Finset.mem_filter.mp hl1_mem).2
        have hl1_prev : N.d (ch.seq (l1 - 1)).v = N.d (ch.seq α).v := by
          have hge := (h419 (l1 - 1) (by omega) (by omega)).2.1
          by_cases hprev_α : l1 - 1 = α
          · rw [hprev_α]
          · by_contra hne
            have hprev_in : l1 - 1 ∈ T :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
            have := Finset.min'_le T (l1 - 1) hprev_in
            omega
        have h9_1 := ks25_lemma_4_9 N (ch.reaches (l1 - 1) (by omega))
          (ch.step_edge l1 (by omega) (by omega))
        have hstep1 : N.d (ch.seq l1).v = N.d (ch.seq (l1 - 1)).v + 1 := by
          have := h9_1.2.2.1; omega
        refine ⟨(l1, 0), Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr hl1_Ioo,
          Finset.mem_range.mpr (by omega)⟩, ?_⟩
        dsimp only [Ppair]
        exact ⟨hl1_Ioo.1, hl1_Ioo.2, by omega, hstep1, by omega, by simp⟩
      let Sgood := ((Finset.Ioo α β) ×ˢ (Finset.range c)).filter Ppair
      have hSgood_ne : Sgood.Nonempty := by
        obtain ⟨p, hp, hP⟩ := hex_pair
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, hP⟩⟩
      obtain ⟨⟨lStar, jStar⟩, hStar_mem, hStar_max⟩ :=
        Finset.exists_max_image Sgood Prod.snd hSgood_ne
      have hStar_P := (Finset.mem_filter.mp hStar_mem).2
      dsimp only [Ppair] at hStar_P
      rcases hStar_P with ⟨hα_lt_lS, hlS_lt_β, hjS_lt_c, hstep_lS, hodd_lS, hdvd_lS⟩
      have htrunc_const : ∀ l, α ≤ l → l ≤ β - 1 →
          zTrunc B (N.d (ch.seq l).v) (jStar + 1) = zTrunc B (N.d (ch.seq α).v) (jStar + 1) := by
        by_contra hnot_all
        push Not at hnot_all
        let Dset := (Finset.Icc α (β - 1)).filter fun l =>
          zTrunc B (N.d (ch.seq l).v) (jStar + 1) ≠ zTrunc B (N.d (ch.seq α).v) (jStar + 1)
        have hDne : Dset.Nonempty := by
          obtain ⟨l, h1, h2, hne⟩ := hnot_all
          exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hne⟩⟩
        let l := Dset.min' hDne
        have hl_mem : l ∈ Dset := Finset.min'_mem Dset hDne
        have hl_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hl_mem).1
        have hl_ne := (Finset.mem_filter.mp hl_mem).2
        have hα_lt_l : α < l := by
          by_contra hle; have hEq : l = α := by omega
          rw [hEq] at hl_ne; exact hl_ne rfl
        have hprev_eq : zTrunc B (N.d (ch.seq (l - 1)).v) (jStar + 1) =
            zTrunc B (N.d (ch.seq α).v) (jStar + 1) := by
          by_contra hne_p
          have hp_in : l - 1 ∈ Dset :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hne_p⟩
          have := Finset.min'_le Dset (l - 1) hp_in
          omega
        have hge_l := (h419 l (by omega) (by omega)).2.1
        have htrunc_le : zTrunc B (N.d (ch.seq α).v) (jStar + 1) ≤
            zTrunc B (N.d (ch.seq l).v) (jStar + 1) := by
          unfold zTrunc
          exact Nat.mul_le_mul_left _ (Nat.div_le_div_right hge_l)
        have hdiv_gt : N.d (ch.seq (l - 1)).v / B ^ (jStar + 1) <
            N.d (ch.seq l).v / B ^ (jStar + 1) := by
          rw [← hprev_eq] at hl_ne htrunc_le
          unfold zTrunc at hl_ne htrunc_le
          have hpos := Nat.pow_pos (a := B) (n := jStar + 1) (by omega)
          by_contra hle_d
          have hq_eq : N.d (ch.seq l).v / B ^ (jStar + 1) =
              N.d (ch.seq (l - 1)).v / B ^ (jStar + 1) := by
            have hle1 := Nat.le_of_mul_le_mul_left htrunc_le hpos
            omega
          exact hl_ne (by rw [hq_eq])
        have h9_l := ks25_lemma_4_9 N (ch.reaches (l - 1) (by omega))
          (ch.step_edge l (by omega) (by omega))
        have hstep_l : N.d (ch.seq l).v = N.d (ch.seq (l - 1)).v + 1 := by
          have hle_step := h9_l.2.2.1
          have hlt_d : N.d (ch.seq (l - 1)).v < N.d (ch.seq l).v := by
            by_contra hge
            have := Nat.div_le_div_right (c := B ^ (jStar + 1)) (Nat.le_of_not_lt hge)
            omega
          omega
        have hdvd_l : B ^ (jStar + 1) ∣ N.d (ch.seq l).v := by
          by_contra hndvd
          have := succ_div_eq_of_not_dvd (by omega : 1 ≤ B) (hstep_l ▸ hndvd)
          rw [← hstep_l] at this; omega
        have hdl_le_top := N.d_le_top (ch.seq l).v
        have hjS1_lt_c : jStar + 1 < c := by
          by_contra hge
          have heq : jStar + 1 = c := by omega
          rw [heq] at hdvd_l
          have hle_Bc := Nat.le_of_dvd (by omega) hdvd_l
          have hlt_Bc : B ^ (c - 1) < B ^ c := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        have hdl_even : N.d (ch.seq l).v % 2 = 0 := by
          obtain ⟨q, hq⟩ := hdvd_l
          rw [hq, Nat.pow_succ, Nat.mul_mod, Nat.mul_mod (B ^ jStar), N.base_even,
            Nat.mul_zero, Nat.zero_mod, Nat.zero_mul, Nat.zero_mod]
        have hdl_ge_α2 : N.d (ch.seq α).v + 2 ≤ N.d (ch.seq l).v := by
          have hlt_αl : N.d (ch.seq α).v < N.d (ch.seq l).v := by
            by_contra hge
            have : N.d (ch.seq l).v = N.d (ch.seq α).v := by omega
            exact hl_ne (by rw [this])
          omega
        let Cset := (Finset.Ioo α l).filter fun k => N.d (ch.seq l).v - 1 ≤ N.d (ch.seq k).v
        have hl1_in : l - 1 ∈ Cset := by
          have : α < l - 1 := by
            by_contra hle; have hEq : l - 1 = α := by omega
            rw [hEq] at hstep_l; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨this, by omega⟩, by omega⟩
        let l'' := Cset.min' ⟨l - 1, hl1_in⟩
        have hl''_mem : l'' ∈ Cset := Finset.min'_mem Cset ⟨l - 1, hl1_in⟩
        have hl''_Ioo := Finset.mem_Ioo.mp (Finset.mem_filter.mp hl''_mem).1
        have hl''_ge : N.d (ch.seq l).v - 1 ≤ N.d (ch.seq l'').v := (Finset.mem_filter.mp hl''_mem).2
        have hl''_prev_lt : N.d (ch.seq (l'' - 1)).v < N.d (ch.seq l).v - 1 := by
          by_cases hpα : l'' - 1 = α
          · rw [hpα]; omega
          · by_contra hge
            have hp_in : l'' - 1 ∈ Cset :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
            have := Finset.min'_le Cset (l'' - 1) hp_in
            omega
        have h9_'' := ks25_lemma_4_9 N (ch.reaches (l'' - 1) (by omega))
          (ch.step_edge l'' (by omega) (by omega))
        have hd_''_prev : N.d (ch.seq (l'' - 1)).v = N.d (ch.seq l).v - 2 := by
          have := h9_''.2.2.1; omega
        have hd_''_curr : N.d (ch.seq l'').v = N.d (ch.seq (l'' - 1)).v + 1 := by
          have := h9_''.2.2.1; omega
        have hnew_mem : (l'', jStar + 1) ∈ Sgood := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Ioo.mpr ⟨hl''_Ioo.1, by omega⟩, Finset.mem_range.mpr hjS1_lt_c⟩, ?_⟩
          dsimp only [Ppair]
          refine ⟨hl''_Ioo.1, by omega, hjS1_lt_c, hd_''_curr, by omega, ?_⟩
          have hadd2 : N.d (ch.seq (l'' - 1)).v + 2 = N.d (ch.seq l).v := by omega
          rw [hadd2]; exact hdvd_l
        have := hStar_max (l'', jStar + 1) hnew_mem
        dsimp only at this; omega
      have hndvd_lS1 : ¬(B ^ (jStar + 1) ∣ (N.d (ch.seq lStar).v + 1)) := by
        intro hdvd1
        by_cases hj1 : jStar + 1 < c
        · have hmem1 : (lStar, jStar + 1) ∈ Sgood := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Ioo.mpr ⟨hα_lt_lS, hlS_lt_β⟩, Finset.mem_range.mpr hj1⟩, ?_⟩
            dsimp only [Ppair]
            refine ⟨hα_lt_lS, hlS_lt_β, hj1, hstep_lS, hodd_lS, ?_⟩
            rwa [show N.d (ch.seq (lStar - 1)).v + 2 = N.d (ch.seq lStar).v + 1 by omega]
          have := hStar_max (lStar, jStar + 1) hmem1
          dsimp only at this; omega
        · have heq : jStar + 1 = c := by omega
          rw [heq] at hdvd1
          have hle_Bc := Nat.le_of_dvd (by omega) hdvd1
          have hlt_top := simChain_lt_top_of_lt_len N ch.seq ch.step_edge (l := lStar) (by omega)
          have hlt_Bc : B ^ (c - 1) < B ^ c := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
      let Z0 := zTrunc B (N.d (ch.seq α).v) (jStar + 1)
      have hZ0_β1 : N.d ((ch.seq (β - 1)).memA ⟨jStar, hjS_lt_c⟩) = Z0 := by
        rw [(ks25_lemma_4_6 N (ch.reaches (β - 1) (by omega))).memA_d ⟨jStar, hjS_lt_c⟩]
        exact htrunc_const (β - 1) (by omega) (le_refl _)
      have hZ0_lS : zTrunc B (N.d (ch.seq lStar).v) (jStar + 1) = Z0 :=
        htrunc_const lStar (by omega) (by omega)
      have hZ0_lt_α : Z0 < N.d (ch.seq α).v := by
        have hle := zTrunc_le B (N.d (ch.seq α).v) (jStar + 1)
        by_contra hge
        have heq : Z0 = N.d (ch.seq α).v := by omega
        have hdvdB : B ∣ Z0 := by
          unfold Z0 zTrunc
          exact dvd_mul_of_dvd_left (dvd_pow_self B (by omega)) _
        rw [heq] at hdvdB
        exact hd_α_modB_ne0 (Nat.mod_eq_zero_of_dvd hdvdB)
      have hcnf_β1_gt : confC B c Z0 < (ch.seq (β - 1)).cnf.val := by
        have hinv := ks25_lemma_4_6 N (ch.reaches (β - 1) (by omega))
        have h3 := hinv.cnf_gt_mem ⟨jStar, hjS_lt_c⟩
        rw [hZ0_β1] at h3
        have hlt3 : Z0 + (if N.proto.kind (ch.seq (β - 1)).v = .bob then 1 else 0) <
            N.d (ch.seq (β - 1)).v := by split <;> omega
        exact Nat.lt_of_le_of_lt (confC_mono (by split <;> omega)) (h3 hlt3)
      have hα_le_lS : N.d (ch.seq α).v ≤ N.d (ch.seq lStar).v :=
        (h419 lStar (by omega) (by omega)).2.1
      have ⟨hnz, hmin⟩ := zDigit_lowest_of_pow_dvd (B := B) (k := jStar)
        (m := N.d (ch.seq lStar).v + 1) (by omega)
        (by rwa [show N.d (ch.seq lStar).v + 1 = N.d (ch.seq (lStar - 1)).v + 2 by omega]) hndvd_lS1
      have h43 := ks25_lemma_4_3_le_c (B := B) (c := c) (by omega) hc2 (N.d (ch.seq lStar).v)
        (iStar := jStar + 1) (by omega) (by omega) hnz hmin
      rw [hZ0_lS] at h43
      have hratio := confC_succ_sub_le_c_mul (B := B) (c := c) (z := N.d (ch.seq lStar).v)
        (by omega) hc2 (by omega)
      have h420 := ks25_claim_4_20_alice N ch.seq ch.step_edge ch.reaches
        (l' := α - 1) (l'' := lStar) (by omega) (by omega) (by omega) hstep_lS hodd_lS
        (by rw [hcnf_α1, ← hv_α_eq]; exact confC_mono (h419 (lStar - 1) (by omega) (by omega)).2.1)
      have hsum_sub : (∑ l ∈ Finset.Ioc (α - 1) lStar,
          if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            1 else 0) ≤
          ∑ l ∈ Finset.Icc α β,
            if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
              1 else 0 :=
        Finset.sum_le_sum_of_subset fun l hl => by
          rw [Finset.mem_Ioc] at hl; rw [Finset.mem_Icc]; omega
      have hnat_bound : (c - 1) ^ c * ((ch.seq α).cnf.val - (ch.seq (β - 1)).cnf.val) ≤
          c * c ^ c * (∑ l ∈ Finset.Icc α β,
            if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
              1 else 0) := by
        have hsub_le : (ch.seq α).cnf.val - (ch.seq (β - 1)).cnf.val ≤
            confC B c (N.d (ch.seq lStar).v) - confC B c Z0 := by
          have hC_α_le : confC B c (N.d (ch.seq α).v) ≤ confC B c (N.d (ch.seq lStar).v) :=
            confC_mono hα_le_lS
          rw [hcnf_α, ← hv_α_eq]; omega
        calc
          (c - 1) ^ c * ((ch.seq α).cnf.val - (ch.seq (β - 1)).cnf.val)
            ≤ (c - 1) ^ c * (confC B c (N.d (ch.seq lStar).v) - confC B c Z0) :=
              Nat.mul_le_mul_left _ hsub_le
          _ ≤ (confC B c (N.d (ch.seq lStar).v + 1) - confC B c (N.d (ch.seq lStar).v)) * c ^ c := h43
          _ ≤ (c * (confC B c (N.d (ch.seq lStar).v) - confC B c (N.d (ch.seq lStar).v - 1))) * c ^ c :=
              Nat.mul_le_mul_right _ hratio
          _ = c * c ^ c * (confC B c (N.d (ch.seq lStar).v) - confC B c (N.d (ch.seq lStar).v - 1)) := by
              ring
          _ ≤ c * c ^ c * (∑ l ∈ Finset.Icc α β,
              if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
                1 else 0) :=
              Nat.mul_le_mul_left _ (Nat.le_trans h420 hsum_sub)
      have hcast : ((((c - 1) ^ c : Nat) : Int) *
            (((ch.seq α).cnf.val - (ch.seq (β - 1)).cnf.val : Nat) : Int)) ≤
          (((c * c ^ c : Nat) : Int)) * (∑ l ∈ Finset.Icc α β,
            if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
              (1 : Int) else 0) := by
        simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
          (Int.ofNat_le.mpr hnat_bound)
      have hsub_int : (((ch.seq α).cnf.val - (ch.seq (β - 1)).cnf.val : Nat) : Int) =
          ((ch.seq α).cnf.val : Int) - ((ch.seq (β - 1)).cnf.val : Int) := by omega
      rw [hsub_int] at hcast
      exact hcast
  calc
    (((c - 1) ^ c : Nat) : Int) * (((ch.seq α).cnf.val : Int) - ((ch.seq β).cnf.val : Int))
      = (((c - 1) ^ c : Nat) : Int) * (((ch.seq α).cnf.val : Int) - ((ch.seq (β - 1)).cnf.val : Int)) +
        (((c - 1) ^ c : Nat) : Int) * (((ch.seq (β - 1)).cnf.val : Int) - ((ch.seq β).cnf.val : Int)) := by
          ring
    _ ≤ (((c * c ^ c : Nat) : Int)) * (∑ l ∈ Finset.Icc α β,
          if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) +
        (((c * c ^ c : Nat) : Int)) * (∑ l ∈ Finset.Icc α β,
          if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) := add_le_add hhalf1 hhalf2
    _ = (((2 * c * c ^ c : Nat) : Int)) * (∑ l ∈ Finset.Icc α β,
          if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) := by push_cast; ring

/-- **`Claim 4.22` (Alice, `ks25_claim_4_22_alice`, KS '25 Section 4.5, Page 46):**
Opposite-player (Bob) confidence-gain bound over `(α, β]` in a maximal `Back_A` interval:
`∑_{l ∈ (α, β]} 1_{B} * (cnf(l) - cnf(l-1)) ≤ c * ∑_{l ∈ [α, β]} 1_{A ∧ fwd}`. -/
theorem ks25_claim_4_22_alice {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {Θ : Nat}
    {v' : SimVertex V c (ksNabla B c)} {x : X} {ξA : (simProtocol N).XiThetaA Θ}
    (ch : SimChainA N Θ v' x ξA) (y0 : Y)
    {α β : Nat} (hα_lt : α < β) (hβ_le : β ≤ ch.len)
    (hnot_α : 0 < α → simAliceConsistent N (ch.seq (α - 1)) x)
    (hall_back : ∀ l, α < l → l ≤ β → ¬simAliceConsistent N (ch.seq (l - 1)) x) :
    (∑ l ∈ Finset.Ioc α β,
      if simKind N (ch.seq (l - 1)) = .bob then
        ((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int)
      else 0) ≤
    (c : Int) *
      (∑ l ∈ Finset.Icc α β,
        if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          (1 : Int) else 0) := by
  have hb4 := N.base_ge_four
  have hc2 := N.c_ge_two
  have ⟨hα_pos, _, hcnf_α1, _, hv_α_eq, hka_orig, _, _, _, _⟩ :=
    ks25_claim_4_18_alice N ch y0 hα_lt hβ_le hnot_α hall_back
  let PBob : Nat → Prop := fun l => simKind N (ch.seq (l - 1)) = .bob
  let L := maxIntervals PBob α β
  have ⟨hL_mem, hL_sep, hL_sum⟩ := maxIntervals_spec PBob (by omega : α ≤ β)
  have hflt_eq : (∑ l ∈ Finset.Ioc α β,
      if simKind N (ch.seq (l - 1)) = .bob then
        ((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int)
      else 0) =
      (L.map fun p => ∑ l ∈ Finset.Ioc p.1 p.2,
        (((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int))).sum := by
    rw [← Finset.sum_filter]
    convert hL_sum (fun l => ((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int))
  rw [hflt_eq]
  have hL_gt : ∀ p ∈ L, α < p.1 := by
    intro p hp
    have hps := hL_mem p hp
    by_contra hle
    have hp1 : p.1 = α := by omega
    have hpb : simKind N (ch.seq α) = .bob := by
      have := hps.2.2.2.2.1 (α + 1) (by omega) (by omega)
      simpa [PBob] using this
    have hkb_orig := ((simKind_eq_bob_iff N _).mp hpb).1
    rw [hv_α_eq, hka_orig] at hkb_orig
    exact nomatch hkb_orig
  let gNat : Nat → Nat := fun l =>
    if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
      1 else 0
  have hper_int : ∀ prev p, prev < p.1 → p ∈ L → (prev = α - 1 ∨ ∃ q ∈ L, q.2 = prev) →
      (∑ l ∈ Finset.Ioc p.1 p.2, (((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int))) ≤
        (c : Int) * ((∑ l ∈ Finset.Ioc prev p.1, gNat l : Nat) : Int) := by
    intro prev p hprev_lt hp_mem hprev_src
    have hps := hL_mem p hp_mem
    have hα_lt_μ : α < p.1 := hL_gt p hp_mem
    have hμ_bob : simKind N (ch.seq p.1) = .bob := by
      have := hps.2.2.2.2.1 (p.1 + 1) (by omega) (by omega)
      simpa [PBob] using this
    have hμ_prev_not_bob : simKind N (ch.seq (p.1 - 1)) ≠ .bob := hps.2.2.2.1 hα_lt_μ
    have hμ_prev_alice : simKind N (ch.seq (p.1 - 1)) = .alice := by
      have hno := ((mem_simProtocol_edges N).mp (ch.step_edge p.1 (by omega) (by omega))).1
      cases hk : simKind N (ch.seq (p.1 - 1)) with
      | alice => rfl
      | bob => exact absurd hk hμ_prev_not_bob
      | out o => rw [hk] at hno; exact nomatch hno
    have hd_μ_odd : N.d (ch.seq p.1).v % 2 = 1 :=
      (N.eq9_bob _).mp ((simKind_eq_bob_iff N _).mp hμ_bob).1
    have hd_μ_prev_even : N.d (ch.seq (p.1 - 1)).v % 2 = 0 :=
      (N.alice_iff_even (simChain_lt_top_of_lt_len N ch.seq ch.step_edge (l := p.1 - 1) (by omega))).mp
        ((simKind_eq_alice_iff N _).mp hμ_prev_alice).1
    have hstep_μ : N.d (ch.seq p.1).v = N.d (ch.seq (p.1 - 1)).v + 1 :=
      simStep_parity_change_eq_succ N (ch.reaches (p.1 - 1) (by omega))
        (ch.step_edge p.1 (by omega) (by omega)) (by omega)
    have hcnf_μ : (ch.seq p.1).cnf.val = confC B c (N.d (ch.seq p.1).v) :=
      (ks25_lemma_4_9 N (ch.reaches (p.1 - 1) (by omega))
        (ch.step_edge p.1 (by omega) (by omega))).2.2.2.2.1 (by omega)
    have hd_le_μ : ∀ l, p.1 ≤ l → l ≤ p.2 - 1 → N.d (ch.seq l).v ≤ N.d (ch.seq p.1).v := by
      intro l hl1 hl2
      induction hdiff : l - p.1 generalizing l with
      | zero =>
          have hl_eq : l = p.1 := by omega
          rw [hl_eq]
      | succ m ih =>
          have hih := ih (l - 1) (by omega) (by omega) (by omega)
          have h9_l := ks25_lemma_4_9 N (ch.reaches (l - 1) (by omega))
            (ch.step_edge l (by omega) (by omega))
          have hdl_odd : N.d (ch.seq l).v % 2 = 1 := by
            have hpb := hps.2.2.2.2.1 (l + 1) (by omega) (by omega)
            exact (N.eq9_bob _).mp ((simKind_eq_bob_iff N _).mp (by simpa [PBob] using hpb)).1
          have hdl1_odd : N.d (ch.seq (l - 1)).v % 2 = 1 := by
            have hpb := hps.2.2.2.2.1 l (by omega) (by omega)
            exact (N.eq9_bob _).mp ((simKind_eq_bob_iff N _).mp (by simpa [PBob] using hpb)).1
          have := h9_l.2.2.1; omega
    have hcnf_ν_le : (ch.seq p.2).cnf.val ≤ confC B c (N.d (ch.seq p.1).v + 1) := by
      have hstep_ν : (ch.seq p.2).cnf.val ≤ (ch.seq (p.2 - 1)).cnf.val + 1 := by
        by_cases hrew : ch.seq p.2 = simRewindTarget N (ch.seq (p.2 - 1))
        · have h8 := (ks25_lemma_4_8 N (ch.reaches (p.2 - 1) (by omega))
            (ch.step_edge p.2 (by omega) (by omega)) hrew).2.2.1
          split at h8 <;> omega
        · have h7 := (ks25_lemma_4_7 N (ch.reaches (p.2 - 1) (by omega))
            (ch.step_edge p.2 (by omega) (by omega)) hrew).1.1
          omega
      have hlt_ν1 := (ks25_lemma_4_6 N (ch.reaches (p.2 - 1) (by omega))).cnf_lt
      have hle_C := confC_mono (B := B) (c := c)
        (Nat.add_le_add_right (hd_le_μ (p.2 - 1) (by omega) (le_refl _)) 1)
      omega
    have hprev_cnf_eq : (ch.seq prev).cnf.val = confC B c (N.d (ch.seq prev).v) := by
      rcases hprev_src with rfl | ⟨q, hq_mem, rfl⟩
      · exact hcnf_α1
      · have hq_spec := hL_mem q hq_mem
        have hq_lt_β : q.2 < β := by omega
        have hq_bob : simKind N (ch.seq (q.2 - 1)) = .bob :=
          hq_spec.2.2.2.2.1 q.2 hq_spec.2.1 (le_refl _)
        have hq_nbob : simKind N (ch.seq q.2) ≠ .bob := by
          have := hq_spec.2.2.2.2.2 hq_lt_β
          simpa [PBob] using this
        have hq_alice : simKind N (ch.seq q.2) = .alice := by
          have hno := ((mem_simProtocol_edges N).mp (ch.step_edge (q.2 + 1) (by omega) (by omega))).1
          cases hk : simKind N (ch.seq q.2) with
          | alice => rfl
          | bob => exact absurd hk hq_nbob
          | out o => simp only [Nat.add_sub_cancel] at hno; rw [hk] at hno; exact nomatch hno
        have hd_q1_odd : N.d (ch.seq (q.2 - 1)).v % 2 = 1 :=
          (N.eq9_bob _).mp ((simKind_eq_bob_iff N _).mp hq_bob).1
        have hd_q_even : N.d (ch.seq q.2).v % 2 = 0 :=
          (N.alice_iff_even (simChain_lt_top_of_lt_len N ch.seq ch.step_edge (l := q.2) (by omega))).mp
            ((simKind_eq_alice_iff N _).mp hq_alice).1
        exact (ks25_lemma_4_9 N (ch.reaches (q.2 - 1) (by omega))
          (ch.step_edge q.2 (by omega) (by omega))).2.2.2.2.1 (by omega)
    have hex_l' : ∃ l', prev ≤ l' ∧ l' ≤ p.1 ∧
        (ch.seq l').cnf.val ≤ confC B c (N.d (ch.seq (p.1 - 1)).v) := by
      by_cases hle_d : N.d (ch.seq prev).v ≤ N.d (ch.seq (p.1 - 1)).v
      · exact ⟨prev, le_refl _, by omega, by rw [hprev_cnf_eq]; exact confC_mono hle_d⟩
      · have hprev_ne : prev ≠ p.1 - 1 := fun heq => hle_d (by rw [heq])
        let Ddrop := (Finset.Ioc prev (p.1 - 1)).filter fun k =>
          N.d (ch.seq k).v ≤ N.d (ch.seq (p.1 - 1)).v
        have hp1_in : p.1 - 1 ∈ Ddrop :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, le_refl _⟩, le_refl _⟩
        let l' := Ddrop.min' ⟨p.1 - 1, hp1_in⟩
        have hl'_mem : l' ∈ Ddrop := Finset.min'_mem Ddrop ⟨p.1 - 1, hp1_in⟩
        have hl'_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hl'_mem).1
        have hl'_le : N.d (ch.seq l').v ≤ N.d (ch.seq (p.1 - 1)).v := (Finset.mem_filter.mp hl'_mem).2
        have hl'_prev_gt : N.d (ch.seq (p.1 - 1)).v < N.d (ch.seq (l' - 1)).v := by
          by_cases hpeq : l' - 1 = prev
          · rw [hpeq]; omega
          · by_contra hle_p
            have hp_in : l' - 1 ∈ Ddrop :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
            have := Finset.min'_le Ddrop (l' - 1) hp_in
            omega
        have hcnf_l' : (ch.seq l').cnf.val = confC B c (N.d (ch.seq l').v) :=
          (ks25_lemma_4_9 N (ch.reaches (l' - 1) (by omega))
            (ch.step_edge l' (by omega) (by omega))).2.2.2.2.1 (by omega)
        exact ⟨l', by omega, by omega, by rw [hcnf_l']; exact confC_mono hl'_le⟩
    obtain ⟨l', hl'_ge, hl'_le, hl'_cnf⟩ := hex_l'
    have h420 := ks25_claim_4_20_alice N ch.seq ch.step_edge ch.reaches
      (l' := l') (l'' := p.1) (by omega) hl'_le (by omega) hstep_μ hd_μ_odd hl'_cnf
    have hratio := confC_succ_sub_le_c_mul (B := B) (c := c) (z := N.d (ch.seq p.1).v)
      (by omega) hc2 (by omega)
    have hsub_gap : (∑ l ∈ Finset.Ioc l' p.1,
        if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          1 else 0) ≤
        ∑ l ∈ Finset.Ioc prev p.1,
          if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            1 else 0 :=
      Finset.sum_le_sum_of_subset fun l hl => by
        rw [Finset.mem_Ioc] at hl ⊢; omega
    rw [int_sum_Ioc_sub (by omega : p.1 ≤ p.2)]
    have hnat_bound : (ch.seq p.2).cnf.val - (ch.seq p.1).cnf.val ≤
        c * ∑ l ∈ Finset.Ioc prev p.1,
          if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            1 else 0 :=
      calc
        (ch.seq p.2).cnf.val - (ch.seq p.1).cnf.val
          ≤ confC B c (N.d (ch.seq p.1).v + 1) - confC B c (N.d (ch.seq p.1).v) := by
            rw [hcnf_μ]; exact Nat.sub_le_sub_right hcnf_ν_le _
        _ ≤ c * (confC B c (N.d (ch.seq p.1).v) - confC B c (N.d (ch.seq p.1).v - 1)) := hratio
        _ ≤ c * ∑ l ∈ Finset.Ioc prev p.1,
            if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
              1 else 0 :=
            Nat.mul_le_mul_left c (Nat.le_trans h420 hsub_gap)
    have hcast : (((ch.seq p.2).cnf.val - (ch.seq p.1).cnf.val : Nat) : Int) ≤
        (c : Int) * ((∑ l ∈ Finset.Ioc prev p.1, gNat l : Nat) : Int) := by
      simpa only [gNat, Nat.cast_mul] using (Int.ofNat_le.mpr hnat_bound)
    omega
  have hmap_le := map_sum_le_mul_gapSum (c : Int) gNat
    (fun p => ∑ l ∈ Finset.Ioc p.1 p.2, (((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int)))
    L (α - 1) (fun p hp => by have := hL_gt p hp; omega) hL_sep hper_int
  have hgap := gapSum_le (β := β) gNat L (α - 1)
    (fun p hp => ⟨by have := hL_gt p hp; omega, (hL_mem p hp).2.1, (hL_mem p hp).2.2.1⟩) hL_sep
  have hIoc_eq : Finset.Ioc (α - 1) β = Finset.Icc α β := by
    ext l; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc_eq] at hgap
  have hgap_int : (gapSum gNat (α - 1) L : Int) ≤
      ∑ l ∈ Finset.Icc α β,
        if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          (1 : Int) else 0 := by
    simpa only [gNat, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
      (Int.ofNat_le.mpr hgap)
  exact le_trans hmap_le (mul_le_mul_of_nonneg_left hgap_int (by positivity))

/-- **`Lemma 4.17` (Alice, `ks25_lemma_4_17_alice`, KS '25 Section 4.5, Page 41):**
For any maximal `Back_A` interval `(α, β]` along an Alice chain `ch`:
1. `1 ≤ α`, `simKind N (ch.seq (α - 1)) = .alice`, and `(ξA.1.err (ch.seq (α - 1))).isSome = true`,
2. `(((c - 1) ^ c : Nat) : Int) * ∑_{l ∈ (α, β]} 1_{A} * (cnf(l-1) - cnf(l)) ≤
   3 * c * c^c * (1 + ∑_{l ∈ (α, β]} 1_{A ∧ fwd})`. -/
theorem ks25_lemma_4_17_alice {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {Θ : Nat}
    {v' : SimVertex V c (ksNabla B c)} {x : X} {ξA : (simProtocol N).XiThetaA Θ}
    (ch : SimChainA N Θ v' x ξA) (y0 : Y)
    {α β : Nat} (hα_lt : α < β) (hβ_le : β ≤ ch.len)
    (hnot_α : 0 < α → simAliceConsistent N (ch.seq (α - 1)) x)
    (hall_back : ∀ l, α < l → l ≤ β → ¬simAliceConsistent N (ch.seq (l - 1)) x) :
    (1 ≤ α ∧ simKind N (ch.seq (α - 1)) = .alice ∧ (ξA.1.err (ch.seq (α - 1))).isSome = true) ∧
    ((((c - 1) ^ c : Nat) : Int) *
      (∑ l ∈ Finset.Ioc α β,
        if simKind N (ch.seq (l - 1)) = .alice then
          ((ch.seq (l - 1)).cnf.val : Int) - ((ch.seq l).cnf.val : Int)
        else 0) ≤
      (((3 * c * c ^ c : Nat) : Int)) *
        (1 + ∑ l ∈ Finset.Ioc α β,
          if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0)) := by
  have ⟨hα_pos, hα_not_rew, _, _, _, _, hka_sim, herr_α, _, _⟩ :=
    ks25_claim_4_18_alice N ch y0 hα_lt hβ_le hnot_α hall_back
  have h421 := ks25_claim_4_21_alice N ch y0 hα_lt hβ_le hnot_α hall_back
  have h422 := ks25_claim_4_22_alice N ch y0 hα_lt hβ_le hnot_α hall_back
  refine ⟨⟨hα_pos, hka_sim, herr_α⟩, ?_⟩
  have htele :
      (∑ l ∈ Finset.Ioc α β,
        if simKind N (ch.seq (l - 1)) = .alice then
          ((ch.seq (l - 1)).cnf.val : Int) - ((ch.seq l).cnf.val : Int)
        else 0) =
      (((ch.seq α).cnf.val : Int) - ((ch.seq β).cnf.val : Int)) +
      (∑ l ∈ Finset.Ioc α β,
        if simKind N (ch.seq (l - 1)) = .bob then
          ((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int)
        else 0) := by
    have hpt : ∀ l ∈ Finset.Ioc α β,
        (if simKind N (ch.seq (l - 1)) = .alice then
          ((ch.seq (l - 1)).cnf.val : Int) - ((ch.seq l).cnf.val : Int)
        else 0) =
        (((ch.seq (l - 1)).cnf.val : Int) - ((ch.seq l).cnf.val : Int)) +
        (if simKind N (ch.seq (l - 1)) = .bob then
          ((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int)
        else 0) := by
      intro l hl
      rw [Finset.mem_Ioc] at hl
      have hno := ((mem_simProtocol_edges N).mp (ch.step_edge l (by omega) (by omega))).1
      cases hk : simKind N (ch.seq (l - 1)) with
      | alice => simp
      | bob => simp
      | out o => rw [hk] at hno; exact nomatch hno
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    have hneg : (∑ l ∈ Finset.Ioc α β, (((ch.seq (l - 1)).cnf.val : Int) - ((ch.seq l).cnf.val : Int))) =
        -(∑ l ∈ Finset.Ioc α β, (((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro l _; ring
    rw [hneg, int_sum_Ioc_sub (by omega : α ≤ β)]; ring
  have hIcc_split : (∑ l ∈ Finset.Icc α β,
      if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
        (1 : Int) else 0) =
      1 + ∑ l ∈ Finset.Ioc α β,
        if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          (1 : Int) else 0 := by
    have hset : Finset.Icc α β = insert α (Finset.Ioc α β) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp [hka_sim, hα_not_rew]
  rw [hIcc_split] at h421 h422
  have hpow_le : (((c - 1) ^ c : Nat) : Int) ≤ (((c ^ c : Nat) : Int)) := by
    exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le c 1) c
  have hnonneg_pow : (0 : Int) ≤ (((c - 1) ^ c : Nat) : Int) := by positivity
  have hnonneg_rhs : (0 : Int) ≤ (c : Int) * (1 + ∑ l ∈ Finset.Ioc α β,
      if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
        (1 : Int) else 0) := by
    have hsum_nn : (0 : Int) ≤ ∑ l ∈ Finset.Ioc α β,
        if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          (1 : Int) else 0 := Finset.sum_nonneg fun _ _ => by split <;> norm_num
    have hc_nn : (0 : Int) ≤ (c : Int) := by positivity
    nlinarith
  have h422_mul : (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ Finset.Ioc α β,
      if simKind N (ch.seq (l - 1)) = .bob then
        ((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int) else 0) ≤
      (((c * c ^ c : Nat) : Int)) * (1 + ∑ l ∈ Finset.Ioc α β,
        if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          (1 : Int) else 0) :=
    calc
      (((c - 1) ^ c : Nat) : Int) * _
        ≤ (((c - 1) ^ c : Nat) : Int) * ((c : Int) * (1 + ∑ l ∈ Finset.Ioc α β,
            if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
              (1 : Int) else 0)) := mul_le_mul_of_nonneg_left h422 hnonneg_pow
      _ ≤ (((c ^ c : Nat) : Int)) * ((c : Int) * (1 + ∑ l ∈ Finset.Ioc α β,
            if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
              (1 : Int) else 0)) := mul_le_mul_of_nonneg_right hpow_le hnonneg_rhs
      _ = (((c * c ^ c : Nat) : Int)) * (1 + ∑ l ∈ Finset.Ioc α β,
            if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
              (1 : Int) else 0) := by push_cast; ring
  calc
    (((c - 1) ^ c : Nat) : Int) * _
      = (((c - 1) ^ c : Nat) : Int) * (((ch.seq α).cnf.val : Int) - ((ch.seq β).cnf.val : Int)) +
        (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ Finset.Ioc α β,
          if simKind N (ch.seq (l - 1)) = .bob then
            ((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int) else 0) := by
          rw [htele, mul_add]
    _ ≤ (((2 * c * c ^ c : Nat) : Int)) * (1 + ∑ l ∈ Finset.Ioc α β,
          if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) +
        (((c * c ^ c : Nat) : Int)) * (1 + ∑ l ∈ Finset.Ioc α β,
          if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) := add_le_add h421 h422_mul
    _ = (((3 * c * c ^ c : Nat) : Int)) * (1 + ∑ l ∈ Finset.Ioc α β,
          if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) := by push_cast; ring

/-! ## Section 3: `Claims 4.18–4.22` & `Lemma 4.17` (Bob) -/

/-- **`Claim 4.18` (Bob, `ks25_claim_4_18_bob`, KS '25 Section 4.5, Page 42):**
Exact Bob dual of `ks25_claim_4_18_alice`. -/
theorem ks25_claim_4_18_bob {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {Θ : Nat}
    {v' : SimVertex V c (ksNabla B c)} {y : Y} {ξB : (simProtocol N).XiThetaB Θ}
    (ch : SimChainB N Θ v' y ξB) (x0 : X)
    {α β : Nat} (hα_lt : α < β) (hβ_le : β ≤ ch.len)
    (hnot_α : 0 < α → simBobConsistent N (ch.seq (α - 1)) y)
    (hall_back : ∀ l, α < l → l ≤ β → ¬simBobConsistent N (ch.seq (l - 1)) y) :
    1 ≤ α ∧
    ch.seq α ≠ simRewindTarget N (ch.seq (α - 1)) ∧
    (ch.seq (α - 1)).cnf.val = confC B c (N.d (ch.seq (α - 1)).v) ∧
    (ch.seq α).cnf.val = confC B c (N.d (ch.seq (α - 1)).v) + 1 ∧
    (ch.seq α).v = (ch.seq (α - 1)).v ∧
    N.proto.kind (ch.seq (α - 1)).v = .bob ∧
    simKind N (ch.seq (α - 1)) = .bob ∧
    (ξB.1.err (ch.seq (α - 1))).isSome = true ∧
    N.d (ch.seq α).v % 2 = 1 := by
  have hrt_rectB : y ∈ rectB (N.proto.rect N.proto.rt) := ⟨x0, by simp⟩
  have hα_pos : 1 ≤ α := by
    by_contra h0
    have hα0 : α = 0 := by omega
    have h1_back := hall_back 1 (by omega) (by omega)
    apply h1_back
    simp only [Nat.sub_self, ch.start_eq, simProtocol, simRt, simBobConsistent]
    refine ⟨hrt_rectB, fun w hw => ?_⟩
    rcases mem_simSet.mp hw with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> exact hrt_rectB
  have hcons_prev : simBobConsistent N (ch.seq (α - 1)) y := hnot_α hα_pos
  have hncons_curr : ¬simBobConsistent N (ch.seq α) y := hall_back (α + 1) (by omega) (by omega)
  have h9_α := ks25_lemma_4_9 N (ch.reaches (α - 1) (by omega)) (ch.step_edge α hα_pos (by omega))
  have hS_α_ok : ∀ w ∈ simSet (ch.seq α), y ∈ rectB (N.proto.rect w) := fun w hw => by
    have hin := h9_α.2.2.2.2.2.2 hw
    rcases Finset.mem_insert.mp hin with rfl | hw'
    · exact hcons_prev.1
    · exact hcons_prev.2 w hw'
  have hnxt_bad : y ∉ rectB (N.proto.rect (ch.seq α).nxt) := fun hok =>
    hncons_curr ⟨hok, hS_α_ok⟩
  have hnxt_ne_rt : (ch.seq α).nxt ≠ N.proto.rt := fun hrt => hnxt_bad (hrt ▸ hrt_rectB)
  have hnxt_ne_prev : (ch.seq α).nxt ≠ (ch.seq (α - 1)).nxt := fun heq =>
    hnxt_bad (heq ▸ hcons_prev.1)
  have hα_not_rew : ch.seq α ≠ simRewindTarget N (ch.seq (α - 1)) := by
    intro hrew
    have h8 := ks25_lemma_4_8 N (ch.reaches (α - 1) (by omega))
      (ch.step_edge α hα_pos (by omega)) hrew
    rcases h8.2.2.2.1 with h1 | h2
    · exact hnxt_ne_prev h1
    · exact hnxt_ne_rt h2
  have hα_case1 :
      (ch.seq (α - 1)).cnf.val = confC B c (N.d (ch.seq (α - 1)).v) ∧
      (ch.seq α).cnf.val = confC B c (N.d (ch.seq (α - 1)).v) + 1 ∧
      (ch.seq α).v = (ch.seq (α - 1)).v ∧
      ((ch.seq (α - 1)).v, (ch.seq α).nxt) ∈ N.proto.edges := by
    rcases (mem_simProtocol_edges N).mp (ch.step_edge α hα_pos (by omega)) with
      ⟨hno, hrew | ⟨u, hu_e, heq_f⟩⟩
    · exact absurd hrew hα_not_rew
    · have hcnf_lt := (simKind_isOut_false_bounds N hno).2.2
      rw [heq_f] at hnxt_ne_rt hnxt_ne_prev ⊢
      unfold simFwdTarget simFwdB simFwdA at hnxt_ne_rt hnxt_ne_prev ⊢
      by_cases hkb : N.proto.kind (ch.seq (α - 1)).v = .bob <;>
        simp only [hkb, ↓reduceIte] at hnxt_ne_rt hnxt_ne_prev ⊢
      · split at hnxt_ne_rt
        · next hc1 =>
            simp only [hc1, ↓reduceIte]
            exact ⟨trivial, mkFinNabla_val_of_le (by omega), trivial, hu_e⟩
        · next hc1 =>
            split at hnxt_ne_rt
            · exact absurd rfl hnxt_ne_rt
            · next hc2 =>
                simp only [hc1, hc2, ↓reduceIte] at hnxt_ne_prev
                exact absurd rfl hnxt_ne_prev
      · split at hnxt_ne_rt
        · next hc1 =>
            simp only [hc1, ↓reduceIte]
            exact ⟨trivial, mkFinNabla_val_of_le (by omega), trivial, hu_e⟩
        · next hc1 =>
            split at hnxt_ne_rt
            · exact absurd rfl hnxt_ne_rt
            · next hc2 =>
                simp only [hc1, hc2, ↓reduceIte] at hnxt_ne_prev
                exact absurd rfl hnxt_ne_prev
  have ⟨hcnf_α1, hcnf_α, hv_α_eq, hedge_α_nxt⟩ := hα_case1
  have hkb_orig : N.proto.kind (ch.seq (α - 1)).v = .bob := by
    cases hk : N.proto.kind (ch.seq (α - 1)).v with
    | bob => rfl
    | alice =>
        exfalso
        have hsub := N.eq8_alice hedge_α_nxt hk
        exact hnxt_bad (hsub (hcons_prev.2 _ (mem_simSet.mpr (Or.inl rfl))))
    | out o => exact absurd hedge_α_nxt (N.proto.out_no_out hk)
  have hno_α := ((mem_simProtocol_edges N).mp (ch.step_edge α hα_pos (by omega))).1
  have hkb_sim : simKind N (ch.seq (α - 1)) = .bob :=
    (simKind_eq_bob_iff N _).mpr ⟨hkb_orig, simKind_isOut_false_bounds N hno_α⟩
  have hmsgB_ok : y ∈ rectB (N.proto.rect (N.proto.msgB (ch.seq (α - 1)).v y)) := by
    obtain ⟨x1, hx1⟩ := hcons_prev.2 _ (mem_simSet.mpr (Or.inl rfl))
    have hm : N.proto.msg (ch.seq (α - 1)).v x1 y = N.proto.msgB (ch.seq (α - 1)).v y := by
      simp [DagProtocol.msg, hkb_orig]
    exact ⟨x1, N.proto.step_mem_rect (N.proto.msgB_mem y hkb_orig) hx1 hm⟩
  have hnxt_ne_msgB : (ch.seq α).nxt ≠ N.proto.msgB (ch.seq (α - 1)).v y := fun heq =>
    hnxt_bad (heq ▸ hmsgB_ok)
  have herr_α : (ξB.1.err (ch.seq (α - 1))).isSome = true := by
    by_contra hnot
    have hnone : ξB.1.err (ch.seq (α - 1)) = none := Option.not_isSome_iff_eq_none.mp hnot
    obtain ⟨x', ξA', _, hmsg⟩ := ch.step_witness α hα_pos (by omega)
    rw [simWithTheta_msg_bob N hkb_sim hnone] at hmsg
    have hnxt_eq : (ch.seq α).nxt = N.proto.msgB (ch.seq (α - 1)).v y := by
      rw [← hmsg]
      unfold simProtocol simFwdB
      simp only [hcons_prev, ↓reduceIte, hcnf_α1]
    exact hnxt_ne_msgB hnxt_eq
  have hd_α_odd : N.d (ch.seq α).v % 2 = 1 := by
    rw [hv_α_eq]; exact (N.eq9_bob _).mp hkb_orig
  exact ⟨hα_pos, hα_not_rew, hcnf_α1, hcnf_α, hv_α_eq, hkb_orig, hkb_sim, herr_α, hd_α_odd⟩

/-- **`Claim 4.19` (Bob, `ks25_claim_4_19_bob`, KS '25 Section 4.5, Page 43):**
Exact Bob dual of `ks25_claim_4_19_alice`. -/
theorem ks25_claim_4_19_bob {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {Θ : Nat}
    {v' : SimVertex V c (ksNabla B c)} {y : Y} {ξB : (simProtocol N).XiThetaB Θ}
    (ch : SimChainB N Θ v' y ξB) (x0 : X)
    {α β : Nat} (hα_lt : α < β) (hβ_le : β ≤ ch.len)
    (hnot_α : 0 < α → simBobConsistent N (ch.seq (α - 1)) y)
    (hall_back : ∀ l, α < l → l ≤ β → ¬simBobConsistent N (ch.seq (l - 1)) y)
    {l : Nat} (hαl : α ≤ l) (hlβ : l < β) :
    (∀ w ∈ simSet (ch.seq l), N.d w ≤ N.d (ch.seq α).v → w ∈ simSet (ch.seq (α - 1))) ∧
    N.d (ch.seq α).v ≤ N.d (ch.seq l).v ∧
    (N.d (ch.seq α).v = N.d (ch.seq l).v → (ch.seq α).cnf.val ≤ (ch.seq l).cnf.val) := by
  have ⟨hα_pos, hα_not_rew, _, hcnf_α, hv_α_eq, _, _, _, _⟩ :=
    ks25_claim_4_18_bob N ch x0 hα_lt hβ_le hnot_α hall_back
  have hrt_rectB : y ∈ rectB (N.proto.rect N.proto.rt) := ⟨x0, by simp⟩
  have hcons_prev : simBobConsistent N (ch.seq (α - 1)) y := hnot_α hα_pos
  induction hdiff : l - α generalizing l with
  | zero =>
      have hl_eq : l = α := by omega
      rw [hl_eq]
      refine ⟨fun w hw _ => ?_, le_refl _, fun _ => le_refl _⟩
      have h7 := ks25_lemma_4_7 N (ch.reaches (α - 1) (by omega))
        (ch.step_edge α hα_pos (by omega)) hα_not_rew
      by_cases hwv : w = (ch.seq α).v
      · rw [hwv, hv_α_eq]; exact mem_simSet.mpr (Or.inl rfl)
      · exact h7.2.1 w hw hwv
  | succ m ih =>
      have hl_pos : 1 ≤ l := by omega
      have ⟨ih1, ih2, _⟩ := ih (l := l - 1) (by omega) (by omega) (by omega)
      have h1 : ∀ w ∈ simSet (ch.seq l), N.d w ≤ N.d (ch.seq α).v →
          w ∈ simSet (ch.seq (α - 1)) := by
        intro w hw hdw
        by_cases hwin : w ∈ simSet (ch.seq (l - 1))
        · exact ih1 w hwin hdw
        · exfalso
          by_cases hrew : ch.seq l = simRewindTarget N (ch.seq (l - 1))
          · exact hwin ((ks25_lemma_4_8 N (ch.reaches (l - 1) (by omega))
              (ch.step_edge l hl_pos (by omega)) hrew).2.2.2.2 hw)
          · have h7 := ks25_lemma_4_7 N (ch.reaches (l - 1) (by omega))
              (ch.step_edge l hl_pos (by omega)) hrew
            have hwv : w = (ch.seq l).v := by
              by_contra hne; exact hwin (h7.2.1 w hw hne)
            subst hwv
            have hstep_d := (h7.2.2 hwin).2.2.1
            omega
      have hncons_l : ¬simBobConsistent N (ch.seq l) y := hall_back (l + 1) (by omega) (by omega)
      have hcases : (ch.seq l).nxt ≠ N.proto.rt ∨ ¬(simSet (ch.seq l) ⊆ simSet (ch.seq (α - 1))) := by
        by_contra hboth
        push Not at hboth
        apply hncons_l
        exact ⟨hboth.1 ▸ hrt_rectB, fun w hw => hcons_prev.2 w (hboth.2 hw)⟩
      have hinv_l := ks25_lemma_4_6 N (ch.reaches l (by omega))
      rcases hcases with hnxt_ne | hnot_sub
      · have hcnf_gt : confC B c (N.d (ch.seq l).v) < (ch.seq l).cnf.val := by
          by_contra hle; exact hnxt_ne (hinv_l.nxt_iff_cnf.mp (by omega))
        have h9_l := ks25_lemma_4_9 N (ch.reaches (l - 1) (by omega))
          (ch.step_edge l hl_pos (by omega))
        have hd_eq : N.d (ch.seq l).v = N.d (ch.seq (l - 1)).v := by
          by_contra hne; have := h9_l.2.2.2.2.1 hne; omega
        refine ⟨h1, by omega, fun heq => by rw [hcnf_α, ← hv_α_eq, heq]; omega⟩
      · have hex_w : ∃ w ∈ simSet (ch.seq l), w ∉ simSet (ch.seq (α - 1)) := by
          by_contra hall; push Not at hall; exact hnot_sub hall
        obtain ⟨w, hw_in, hw_nin⟩ := hex_w
        have hdw_gt : N.d (ch.seq α).v < N.d w := by
          by_contra hle; exact hw_nin (h1 w hw_in (by omega))
        have hdw_le := hinv_l.corollaries.1 w hw_in
        exact ⟨h1, by omega, fun heq => by omega⟩

/-- **`Claim 4.21` (Bob, `ks25_claim_4_21_bob`, KS '25 Section 4.5, Page 45):**
Exact Bob dual of `ks25_claim_4_21_alice` (maximizing `B^{j'} ∣ d(v(l'))` at even forward steps). -/
theorem ks25_claim_4_21_bob {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {Θ : Nat}
    {v' : SimVertex V c (ksNabla B c)} {y : Y} {ξB : (simProtocol N).XiThetaB Θ}
    (ch : SimChainB N Θ v' y ξB) (x0 : X)
    {α β : Nat} (hα_lt : α < β) (hβ_le : β ≤ ch.len)
    (hnot_α : 0 < α → simBobConsistent N (ch.seq (α - 1)) y)
    (hall_back : ∀ l, α < l → l ≤ β → ¬simBobConsistent N (ch.seq (l - 1)) y) :
    (((c - 1) ^ c : Nat) : Int) * (((ch.seq α).cnf.val : Int) - ((ch.seq β).cnf.val : Int)) ≤
      (((2 * c * c ^ c : Nat) : Int)) *
        (∑ l ∈ Finset.Icc α β,
          if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) := by
  have hb4 := N.base_ge_four
  have hc2 := N.c_ge_two
  have ⟨hα_pos, hα_not_rew, hcnf_α1, hcnf_α, hv_α_eq, _, hkb_sim, _, hd_α_odd⟩ :=
    ks25_claim_4_18_bob N ch x0 hα_lt hβ_le hnot_α hall_back
  have h419 := fun l h1 h2 => ks25_claim_4_19_bob N ch x0 hα_lt hβ_le hnot_α hall_back (l := l) h1 h2
  have hsum_B_ge1 : (1 : Nat) ≤ ∑ l ∈ Finset.Icc α β,
      if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
        1 else 0 := by
    have hα_in : α ∈ Finset.Icc α β := Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩
    have h1 := Finset.single_le_sum (f := fun l =>
      if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
        1 else 0)
      (fun _ _ => Nat.zero_le _) hα_in
    simp only [hkb_sim, hα_not_rew, and_self, ne_eq, not_false_eq_true, ↓reduceIte] at h1
    exact h1
  have hstep_β : ((ch.seq (β - 1)).cnf.val : Int) - ((ch.seq β).cnf.val : Int) ≤ 1 := by
    by_cases hrew : ch.seq β = simRewindTarget N (ch.seq (β - 1))
    · have h8 := (ks25_lemma_4_8 N (ch.reaches (β - 1) (by omega))
        (ch.step_edge β (by omega) hβ_le) hrew).2.2.1
      split at h8 <;> omega
    · have h7 := (ks25_lemma_4_7 N (ch.reaches (β - 1) (by omega))
        (ch.step_edge β (by omega) hβ_le) hrew).1.1
      omega
  have hhalf2 : (((c - 1) ^ c : Nat) : Int) *
      (((ch.seq (β - 1)).cnf.val : Int) - ((ch.seq β).cnf.val : Int)) ≤
      (((c * c ^ c : Nat) : Int)) *
        (∑ l ∈ Finset.Icc α β,
          if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) := by
    have hpow_le : (c - 1) ^ c ≤ c * c ^ c :=
      Nat.le_trans (Nat.pow_le_pow_left (Nat.sub_le c 1) c) (Nat.le_mul_of_pos_left _ (by omega))
    have hpos_pow : (0 : Int) ≤ (((c - 1) ^ c : Nat) : Int) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hstep_β hpos_pow
    have h2 : (((c - 1) ^ c : Nat) : Int) ≤ (((c * c ^ c : Nat) : Int)) := by exact_mod_cast hpow_le
    have h3 : (1 : Int) ≤ ∑ l ∈ Finset.Icc α β,
        if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          (1 : Int) else 0 := by
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
        (Int.ofNat_le.mpr hsum_B_ge1)
    have h4 : (0 : Int) ≤ (((c * c ^ c : Nat) : Int)) := by positivity
    nlinarith
  have hhalf1 : (((c - 1) ^ c : Nat) : Int) *
      (((ch.seq α).cnf.val : Int) - ((ch.seq (β - 1)).cnf.val : Int)) ≤
      (((c * c ^ c : Nat) : Int)) *
        (∑ l ∈ Finset.Icc α β,
          if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) := by
    by_cases hle_cnf : (ch.seq α).cnf.val ≤ (ch.seq (β - 1)).cnf.val
    · have hnonpos : (((ch.seq α).cnf.val : Int) - ((ch.seq (β - 1)).cnf.val : Int)) ≤ 0 := by omega
      have hpos1 : (0 : Int) ≤ (((c - 1) ^ c : Nat) : Int) := by positivity
      have hpos2 : (0 : Int) ≤ (((c * c ^ c : Nat) : Int)) * (∑ l ∈ Finset.Icc α β,
        if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          (1 : Int) else 0) :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => by split <;> norm_num)
      nlinarith
    · have hβ1_gt_α : α < β - 1 := by
        by_contra hle; have : β - 1 = α := by omega
        rw [this] at hle_cnf; exact hle_cnf (le_refl _)
      have ⟨_, hα_le_β1, hα_eq_β1⟩ := h419 (β - 1) (by omega) (by omega)
      have hd_lt : N.d (ch.seq α).v < N.d (ch.seq (β - 1)).v := by
        by_contra hge
        have heq : N.d (ch.seq α).v = N.d (ch.seq (β - 1)).v := by omega
        exact hle_cnf (hα_eq_β1 heq)
      let Ppair : Nat × Nat → Prop := fun p =>
        α < p.1 ∧ p.1 < β ∧ p.2 < c ∧
        N.d (ch.seq p.1).v = N.d (ch.seq (p.1 - 1)).v + 1 ∧
        N.d (ch.seq p.1).v % 2 = 0 ∧
        B ^ p.2 ∣ N.d (ch.seq p.1).v
      have hex_pair : ∃ p ∈ (Finset.Ioo α β) ×ˢ (Finset.range c), Ppair p := by
        let T := (Finset.Ioo α β).filter fun l => N.d (ch.seq α).v < N.d (ch.seq l).v
        have hβ1_in : β - 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hβ1_gt_α, by omega⟩, hd_lt⟩
        let l1 := T.min' ⟨β - 1, hβ1_in⟩
        have hl1_mem : l1 ∈ T := Finset.min'_mem T ⟨β - 1, hβ1_in⟩
        have hl1_Ioo := Finset.mem_Ioo.mp (Finset.mem_filter.mp hl1_mem).1
        have hl1_gt : N.d (ch.seq α).v < N.d (ch.seq l1).v := (Finset.mem_filter.mp hl1_mem).2
        have hl1_prev : N.d (ch.seq (l1 - 1)).v = N.d (ch.seq α).v := by
          have hge := (h419 (l1 - 1) (by omega) (by omega)).2.1
          by_cases hprev_α : l1 - 1 = α
          · rw [hprev_α]
          · by_contra hne
            have hprev_in : l1 - 1 ∈ T :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
            have := Finset.min'_le T (l1 - 1) hprev_in
            omega
        have h9_1 := ks25_lemma_4_9 N (ch.reaches (l1 - 1) (by omega))
          (ch.step_edge l1 (by omega) (by omega))
        have hstep1 : N.d (ch.seq l1).v = N.d (ch.seq (l1 - 1)).v + 1 := by
          have := h9_1.2.2.1; omega
        refine ⟨(l1, 0), Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr hl1_Ioo,
          Finset.mem_range.mpr (by omega)⟩, ?_⟩
        dsimp only [Ppair]
        exact ⟨hl1_Ioo.1, hl1_Ioo.2, by omega, hstep1, by omega, by simp⟩
      let Sgood := ((Finset.Ioo α β) ×ˢ (Finset.range c)).filter Ppair
      have hSgood_ne : Sgood.Nonempty := by
        obtain ⟨p, hp, hP⟩ := hex_pair
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, hP⟩⟩
      obtain ⟨⟨lStar, jStar⟩, hStar_mem, hStar_max⟩ :=
        Finset.exists_max_image Sgood Prod.snd hSgood_ne
      have hStar_P := (Finset.mem_filter.mp hStar_mem).2
      dsimp only [Ppair] at hStar_P
      rcases hStar_P with ⟨hα_lt_lS, hlS_lt_β, hjS_lt_c, hstep_lS, heven_lS, hdvd_lS⟩
      have htrunc_const : ∀ l, α ≤ l → l ≤ β - 1 →
          zTrunc B (N.d (ch.seq l).v) (jStar + 1) = zTrunc B (N.d (ch.seq α).v) (jStar + 1) := by
        by_contra hnot_all
        push Not at hnot_all
        let Dset := (Finset.Icc α (β - 1)).filter fun l =>
          zTrunc B (N.d (ch.seq l).v) (jStar + 1) ≠ zTrunc B (N.d (ch.seq α).v) (jStar + 1)
        have hDne : Dset.Nonempty := by
          obtain ⟨l, h1, h2, hne⟩ := hnot_all
          exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hne⟩⟩
        let l := Dset.min' hDne
        have hl_mem : l ∈ Dset := Finset.min'_mem Dset hDne
        have hl_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hl_mem).1
        have hl_ne := (Finset.mem_filter.mp hl_mem).2
        have hα_lt_l : α < l := by
          by_contra hle; have hEq : l = α := by omega
          rw [hEq] at hl_ne; exact hl_ne rfl
        have hprev_eq : zTrunc B (N.d (ch.seq (l - 1)).v) (jStar + 1) =
            zTrunc B (N.d (ch.seq α).v) (jStar + 1) := by
          by_contra hne_p
          have hp_in : l - 1 ∈ Dset :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hne_p⟩
          have := Finset.min'_le Dset (l - 1) hp_in
          omega
        have hge_l := (h419 l (by omega) (by omega)).2.1
        have htrunc_le : zTrunc B (N.d (ch.seq α).v) (jStar + 1) ≤
            zTrunc B (N.d (ch.seq l).v) (jStar + 1) := by
          unfold zTrunc
          exact Nat.mul_le_mul_left _ (Nat.div_le_div_right hge_l)
        have hdiv_gt : N.d (ch.seq (l - 1)).v / B ^ (jStar + 1) <
            N.d (ch.seq l).v / B ^ (jStar + 1) := by
          rw [← hprev_eq] at hl_ne htrunc_le
          unfold zTrunc at hl_ne htrunc_le
          have hpos := Nat.pow_pos (a := B) (n := jStar + 1) (by omega)
          by_contra hle_d
          have hq_eq : N.d (ch.seq l).v / B ^ (jStar + 1) =
              N.d (ch.seq (l - 1)).v / B ^ (jStar + 1) := by
            have hle1 := Nat.le_of_mul_le_mul_left htrunc_le hpos
            omega
          exact hl_ne (by rw [hq_eq])
        have h9_l := ks25_lemma_4_9 N (ch.reaches (l - 1) (by omega))
          (ch.step_edge l (by omega) (by omega))
        have hstep_l : N.d (ch.seq l).v = N.d (ch.seq (l - 1)).v + 1 := by
          have hle_step := h9_l.2.2.1
          have hlt_d : N.d (ch.seq (l - 1)).v < N.d (ch.seq l).v := by
            by_contra hge
            have := Nat.div_le_div_right (c := B ^ (jStar + 1)) (Nat.le_of_not_lt hge)
            omega
          omega
        have hdvd_l : B ^ (jStar + 1) ∣ N.d (ch.seq l).v := by
          by_contra hndvd
          have := succ_div_eq_of_not_dvd (by omega : 1 ≤ B) (hstep_l ▸ hndvd)
          rw [← hstep_l] at this; omega
        have hdl_le_top := N.d_le_top (ch.seq l).v
        have hjS1_lt_c : jStar + 1 < c := by
          by_contra hge
          have heq : jStar + 1 = c := by omega
          rw [heq] at hdvd_l
          have hle_Bc := Nat.le_of_dvd (by omega) hdvd_l
          have hlt_Bc : B ^ (c - 1) < B ^ c := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        have hdl_even : N.d (ch.seq l).v % 2 = 0 := by
          obtain ⟨q, hq⟩ := hdvd_l
          rw [hq, Nat.pow_succ, Nat.mul_mod, Nat.mul_mod (B ^ jStar), N.base_even,
            Nat.mul_zero, Nat.zero_mod, Nat.zero_mul, Nat.zero_mod]
        have hnew_mem : (l, jStar + 1) ∈ Sgood := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Ioo.mpr ⟨hα_lt_l, by omega⟩, Finset.mem_range.mpr hjS1_lt_c⟩, ?_⟩
          dsimp only [Ppair]
          exact ⟨hα_lt_l, by omega, hjS1_lt_c, hstep_l, hdl_even, hdvd_l⟩
        have := hStar_max (l, jStar + 1) hnew_mem
        dsimp only at this; omega
      have hndvd_lS1 : ¬(B ^ (jStar + 1) ∣ N.d (ch.seq lStar).v) := by
        intro hdvd1
        by_cases hj1 : jStar + 1 < c
        · have hmem1 : (lStar, jStar + 1) ∈ Sgood := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Ioo.mpr ⟨hα_lt_lS, hlS_lt_β⟩, Finset.mem_range.mpr hj1⟩, ?_⟩
            dsimp only [Ppair]
            exact ⟨hα_lt_lS, hlS_lt_β, hj1, hstep_lS, heven_lS, hdvd1⟩
          have := hStar_max (lStar, jStar + 1) hmem1
          dsimp only at this; omega
        · have heq : jStar + 1 = c := by omega
          rw [heq] at hdvd1
          have hle_Bc := Nat.le_of_dvd (by omega) hdvd1
          have hlt_top := simChain_lt_top_of_lt_len N ch.seq ch.step_edge (l := lStar) (by omega)
          have hlt_Bc : B ^ (c - 1) < B ^ c := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
      let Z0 := zTrunc B (N.d (ch.seq α).v) (jStar + 1)
      have hZ0_β1 : N.d ((ch.seq (β - 1)).memA ⟨jStar, hjS_lt_c⟩) = Z0 := by
        rw [(ks25_lemma_4_6 N (ch.reaches (β - 1) (by omega))).memA_d ⟨jStar, hjS_lt_c⟩]
        exact htrunc_const (β - 1) (by omega) (le_refl _)
      have hZ0_lS_prev : zTrunc B (N.d (ch.seq (lStar - 1)).v) (jStar + 1) = Z0 :=
        htrunc_const (lStar - 1) (by omega) (by omega)
      have hZ0_lt_α : Z0 < N.d (ch.seq α).v := by
        have hle := zTrunc_le B (N.d (ch.seq α).v) (jStar + 1)
        have hev := zTrunc_succ_even N.base_even (N.d (ch.seq α).v) jStar
        omega
      have hcnf_β1_gt : confC B c Z0 < (ch.seq (β - 1)).cnf.val := by
        have hinv := ks25_lemma_4_6 N (ch.reaches (β - 1) (by omega))
        have h3 := hinv.cnf_gt_mem ⟨jStar, hjS_lt_c⟩
        rw [hZ0_β1] at h3
        have hlt3 : Z0 + (if N.proto.kind (ch.seq (β - 1)).v = .bob then 1 else 0) <
            N.d (ch.seq (β - 1)).v := by split <;> omega
        exact Nat.lt_of_le_of_lt (confC_mono (by split <;> omega)) (h3 hlt3)
      have hα_le_lS_prev : N.d (ch.seq α).v ≤ N.d (ch.seq (lStar - 1)).v :=
        (h419 (lStar - 1) (by omega) (by omega)).2.1
      have ⟨hnz, hmin⟩ := zDigit_lowest_of_pow_dvd (B := B) (k := jStar)
        (m := N.d (ch.seq lStar).v) (by omega) hdvd_lS hndvd_lS1
      have h43 := ks25_lemma_4_3_le_c (B := B) (c := c) (by omega) hc2 (N.d (ch.seq (lStar - 1)).v)
        (iStar := jStar + 1) (by omega) (by omega) (hstep_lS ▸ hnz) (hstep_lS ▸ hmin)
      rw [hZ0_lS_prev, ← hstep_lS] at h43
      have h420 := ks25_claim_4_20_bob N ch.seq ch.step_edge ch.reaches
        (l' := α - 1) (l'' := lStar) (by omega) (by omega) (by omega) hstep_lS heven_lS
        (by rw [hcnf_α1, ← hv_α_eq]; exact confC_mono hα_le_lS_prev)
      have hsum_sub : (∑ l ∈ Finset.Ioc (α - 1) lStar,
          if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            1 else 0) ≤
          ∑ l ∈ Finset.Icc α β,
            if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
              1 else 0 :=
        Finset.sum_le_sum_of_subset fun l hl => by
          rw [Finset.mem_Ioc] at hl; rw [Finset.mem_Icc]; omega
      have hnat_bound : (c - 1) ^ c * ((ch.seq α).cnf.val - (ch.seq (β - 1)).cnf.val) ≤
          c * c ^ c * (∑ l ∈ Finset.Icc α β,
            if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
              1 else 0) := by
        have hsub_le : (ch.seq α).cnf.val - (ch.seq (β - 1)).cnf.val ≤
            confC B c (N.d (ch.seq (lStar - 1)).v) - confC B c Z0 := by
          have hC_α_le : confC B c (N.d (ch.seq α).v) ≤ confC B c (N.d (ch.seq (lStar - 1)).v) :=
            confC_mono hα_le_lS_prev
          rw [hcnf_α, ← hv_α_eq]; omega
        have hsub_eq : N.d (ch.seq lStar).v - 1 = N.d (ch.seq (lStar - 1)).v := by omega
        rw [hsub_eq] at h420
        calc
          (c - 1) ^ c * ((ch.seq α).cnf.val - (ch.seq (β - 1)).cnf.val)
            ≤ (c - 1) ^ c * (confC B c (N.d (ch.seq (lStar - 1)).v) - confC B c Z0) :=
              Nat.mul_le_mul_left _ hsub_le
          _ ≤ (confC B c (N.d (ch.seq lStar).v) - confC B c (N.d (ch.seq (lStar - 1)).v)) * c ^ c := h43
          _ ≤ (∑ l ∈ Finset.Icc α β,
              if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
                1 else 0) * c ^ c :=
              Nat.mul_le_mul_right _ (Nat.le_trans h420 hsum_sub)
          _ = c ^ c * (∑ l ∈ Finset.Icc α β,
              if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
                1 else 0) := Nat.mul_comm _ _
          _ ≤ c * c ^ c * (∑ l ∈ Finset.Icc α β,
              if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
                1 else 0) :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
      have hcast : ((((c - 1) ^ c : Nat) : Int) *
            (((ch.seq α).cnf.val - (ch.seq (β - 1)).cnf.val : Nat) : Int)) ≤
          (((c * c ^ c : Nat) : Int)) * (∑ l ∈ Finset.Icc α β,
            if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
              (1 : Int) else 0) := by
        simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
          (Int.ofNat_le.mpr hnat_bound)
      have hsub_int : (((ch.seq α).cnf.val - (ch.seq (β - 1)).cnf.val : Nat) : Int) =
          ((ch.seq α).cnf.val : Int) - ((ch.seq (β - 1)).cnf.val : Int) := by omega
      rw [hsub_int] at hcast
      exact hcast
  calc
    (((c - 1) ^ c : Nat) : Int) * (((ch.seq α).cnf.val : Int) - ((ch.seq β).cnf.val : Int))
      = (((c - 1) ^ c : Nat) : Int) * (((ch.seq α).cnf.val : Int) - ((ch.seq (β - 1)).cnf.val : Int)) +
        (((c - 1) ^ c : Nat) : Int) * (((ch.seq (β - 1)).cnf.val : Int) - ((ch.seq β).cnf.val : Int)) := by
          ring
    _ ≤ (((c * c ^ c : Nat) : Int)) * (∑ l ∈ Finset.Icc α β,
          if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) +
        (((c * c ^ c : Nat) : Int)) * (∑ l ∈ Finset.Icc α β,
          if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) := add_le_add hhalf1 hhalf2
    _ = (((2 * c * c ^ c : Nat) : Int)) * (∑ l ∈ Finset.Icc α β,
          if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) := by push_cast; ring

/-- **`Claim 4.22` (Bob, `ks25_claim_4_22_bob`, KS '25 Section 4.5, Page 46):**
Exact Bob dual of `ks25_claim_4_22_alice`. -/
theorem ks25_claim_4_22_bob {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {Θ : Nat}
    {v' : SimVertex V c (ksNabla B c)} {y : Y} {ξB : (simProtocol N).XiThetaB Θ}
    (ch : SimChainB N Θ v' y ξB) (x0 : X)
    {α β : Nat} (hα_lt : α < β) (hβ_le : β ≤ ch.len)
    (hnot_α : 0 < α → simBobConsistent N (ch.seq (α - 1)) y)
    (hall_back : ∀ l, α < l → l ≤ β → ¬simBobConsistent N (ch.seq (l - 1)) y) :
    (∑ l ∈ Finset.Ioc α β,
      if simKind N (ch.seq (l - 1)) = .alice then
        ((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int)
      else 0) ≤
    (c : Int) *
      (∑ l ∈ Finset.Icc α β,
        if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          (1 : Int) else 0) := by
  have hb4 := N.base_ge_four
  have hc2 := N.c_ge_two
  have ⟨hα_pos, _, hcnf_α1, _, hv_α_eq, hkb_orig, _, _, _⟩ :=
    ks25_claim_4_18_bob N ch x0 hα_lt hβ_le hnot_α hall_back
  let PAlice : Nat → Prop := fun l => simKind N (ch.seq (l - 1)) = .alice
  let L := maxIntervals PAlice α β
  have ⟨hL_mem, hL_sep, hL_sum⟩ := maxIntervals_spec PAlice (by omega : α ≤ β)
  have hflt_eq : (∑ l ∈ Finset.Ioc α β,
      if simKind N (ch.seq (l - 1)) = .alice then
        ((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int)
      else 0) =
      (L.map fun p => ∑ l ∈ Finset.Ioc p.1 p.2,
        (((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int))).sum := by
    rw [← Finset.sum_filter]
    convert hL_sum (fun l => ((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int))
  rw [hflt_eq]
  have hL_gt : ∀ p ∈ L, α < p.1 := by
    intro p hp
    have hps := hL_mem p hp
    by_contra hle
    have hp1 : p.1 = α := by omega
    have hpa : simKind N (ch.seq α) = .alice := by
      have := hps.2.2.2.2.1 (α + 1) (by omega) (by omega)
      simpa [PAlice] using this
    have hka_orig := ((simKind_eq_alice_iff N _).mp hpa).1
    rw [hv_α_eq, hkb_orig] at hka_orig
    exact nomatch hka_orig
  let gNat : Nat → Nat := fun l =>
    if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
      1 else 0
  have hper_int : ∀ prev p, prev < p.1 → p ∈ L → (prev = α - 1 ∨ ∃ q ∈ L, q.2 = prev) →
      (∑ l ∈ Finset.Ioc p.1 p.2, (((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int))) ≤
        (c : Int) * ((∑ l ∈ Finset.Ioc prev p.1, gNat l : Nat) : Int) := by
    intro prev p hprev_lt hp_mem hprev_src
    have hps := hL_mem p hp_mem
    have hα_lt_μ : α < p.1 := hL_gt p hp_mem
    have hμ_alice : simKind N (ch.seq p.1) = .alice := by
      have := hps.2.2.2.2.1 (p.1 + 1) (by omega) (by omega)
      simpa [PAlice] using this
    have hμ_prev_not_alice : simKind N (ch.seq (p.1 - 1)) ≠ .alice := hps.2.2.2.1 hα_lt_μ
    have hμ_prev_bob : simKind N (ch.seq (p.1 - 1)) = .bob := by
      have hno := ((mem_simProtocol_edges N).mp (ch.step_edge p.1 (by omega) (by omega))).1
      cases hk : simKind N (ch.seq (p.1 - 1)) with
      | bob => rfl
      | alice => exact absurd hk hμ_prev_not_alice
      | out o => rw [hk] at hno; exact nomatch hno
    have hd_μ_even : N.d (ch.seq p.1).v % 2 = 0 :=
      (N.alice_iff_even (simChain_lt_top_of_lt_len N ch.seq ch.step_edge (l := p.1) (by omega))).mp
        ((simKind_eq_alice_iff N _).mp hμ_alice).1
    have hd_μ_prev_odd : N.d (ch.seq (p.1 - 1)).v % 2 = 1 :=
      (N.eq9_bob _).mp ((simKind_eq_bob_iff N _).mp hμ_prev_bob).1
    have hstep_μ : N.d (ch.seq p.1).v = N.d (ch.seq (p.1 - 1)).v + 1 :=
      simStep_parity_change_eq_succ N (ch.reaches (p.1 - 1) (by omega))
        (ch.step_edge p.1 (by omega) (by omega)) (by omega)
    have hcnf_μ : (ch.seq p.1).cnf.val = confC B c (N.d (ch.seq p.1).v) :=
      (ks25_lemma_4_9 N (ch.reaches (p.1 - 1) (by omega))
        (ch.step_edge p.1 (by omega) (by omega))).2.2.2.2.1 (by omega)
    have hd_le_μ : ∀ l, p.1 ≤ l → l ≤ p.2 - 1 → N.d (ch.seq l).v ≤ N.d (ch.seq p.1).v := by
      intro l hl1 hl2
      induction hdiff : l - p.1 generalizing l with
      | zero =>
          have hl_eq : l = p.1 := by omega
          rw [hl_eq]
      | succ m ih =>
          have hih := ih (l - 1) (by omega) (by omega) (by omega)
          have h9_l := ks25_lemma_4_9 N (ch.reaches (l - 1) (by omega))
            (ch.step_edge l (by omega) (by omega))
          have hdl_even : N.d (ch.seq l).v % 2 = 0 := by
            have hpa := hps.2.2.2.2.1 (l + 1) (by omega) (by omega)
            exact (N.alice_iff_even
              (simChain_lt_top_of_lt_len N ch.seq ch.step_edge (l := l) (by omega))).mp
              ((simKind_eq_alice_iff N _).mp (by simpa [PAlice] using hpa)).1
          have hdl1_even : N.d (ch.seq (l - 1)).v % 2 = 0 := by
            have hpa := hps.2.2.2.2.1 l (by omega) (by omega)
            exact (N.alice_iff_even
              (simChain_lt_top_of_lt_len N ch.seq ch.step_edge (l := l - 1) (by omega))).mp
              ((simKind_eq_alice_iff N _).mp (by simpa [PAlice] using hpa)).1
          have := h9_l.2.2.1; omega
    have hcnf_ν_le : (ch.seq p.2).cnf.val ≤ confC B c (N.d (ch.seq p.1).v + 1) := by
      have hstep_ν : (ch.seq p.2).cnf.val ≤ (ch.seq (p.2 - 1)).cnf.val + 1 := by
        by_cases hrew : ch.seq p.2 = simRewindTarget N (ch.seq (p.2 - 1))
        · have h8 := (ks25_lemma_4_8 N (ch.reaches (p.2 - 1) (by omega))
            (ch.step_edge p.2 (by omega) (by omega)) hrew).2.2.1
          split at h8 <;> omega
        · have h7 := (ks25_lemma_4_7 N (ch.reaches (p.2 - 1) (by omega))
            (ch.step_edge p.2 (by omega) (by omega)) hrew).1.1
          omega
      have hlt_ν1 := (ks25_lemma_4_6 N (ch.reaches (p.2 - 1) (by omega))).cnf_lt
      have hle_C := confC_mono (B := B) (c := c)
        (Nat.add_le_add_right (hd_le_μ (p.2 - 1) (by omega) (le_refl _)) 1)
      omega
    have hprev_cnf_eq : (ch.seq prev).cnf.val = confC B c (N.d (ch.seq prev).v) := by
      rcases hprev_src with rfl | ⟨q, hq_mem, rfl⟩
      · exact hcnf_α1
      · have hq_spec := hL_mem q hq_mem
        have hq_lt_β : q.2 < β := by omega
        have hq_alice : simKind N (ch.seq (q.2 - 1)) = .alice :=
          hq_spec.2.2.2.2.1 q.2 hq_spec.2.1 (le_refl _)
        have hq_nalice : simKind N (ch.seq q.2) ≠ .alice := by
          have := hq_spec.2.2.2.2.2 hq_lt_β
          simpa [PAlice] using this
        have hq_bob : simKind N (ch.seq q.2) = .bob := by
          have hno := ((mem_simProtocol_edges N).mp (ch.step_edge (q.2 + 1) (by omega) (by omega))).1
          cases hk : simKind N (ch.seq q.2) with
          | bob => rfl
          | alice => exact absurd hk hq_nalice
          | out o => simp only [Nat.add_sub_cancel] at hno; rw [hk] at hno; exact nomatch hno
        have hd_q1_even : N.d (ch.seq (q.2 - 1)).v % 2 = 0 :=
          (N.alice_iff_even
            (simChain_lt_top_of_lt_len N ch.seq ch.step_edge (l := q.2 - 1) (by omega))).mp
            ((simKind_eq_alice_iff N _).mp hq_alice).1
        have hd_q_odd : N.d (ch.seq q.2).v % 2 = 1 :=
          (N.eq9_bob _).mp ((simKind_eq_bob_iff N _).mp hq_bob).1
        exact (ks25_lemma_4_9 N (ch.reaches (q.2 - 1) (by omega))
          (ch.step_edge q.2 (by omega) (by omega))).2.2.2.2.1 (by omega)
    have hex_l' : ∃ l', prev ≤ l' ∧ l' ≤ p.1 ∧
        (ch.seq l').cnf.val ≤ confC B c (N.d (ch.seq (p.1 - 1)).v) := by
      by_cases hle_d : N.d (ch.seq prev).v ≤ N.d (ch.seq (p.1 - 1)).v
      · exact ⟨prev, le_refl _, by omega, by rw [hprev_cnf_eq]; exact confC_mono hle_d⟩
      · have hprev_ne : prev ≠ p.1 - 1 := fun heq => hle_d (by rw [heq])
        let Ddrop := (Finset.Ioc prev (p.1 - 1)).filter fun k =>
          N.d (ch.seq k).v ≤ N.d (ch.seq (p.1 - 1)).v
        have hp1_in : p.1 - 1 ∈ Ddrop :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, le_refl _⟩, le_refl _⟩
        let l' := Ddrop.min' ⟨p.1 - 1, hp1_in⟩
        have hl'_mem : l' ∈ Ddrop := Finset.min'_mem Ddrop ⟨p.1 - 1, hp1_in⟩
        have hl'_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hl'_mem).1
        have hl'_le : N.d (ch.seq l').v ≤ N.d (ch.seq (p.1 - 1)).v := (Finset.mem_filter.mp hl'_mem).2
        have hl'_prev_gt : N.d (ch.seq (p.1 - 1)).v < N.d (ch.seq (l' - 1)).v := by
          by_cases hpeq : l' - 1 = prev
          · rw [hpeq]; omega
          · by_contra hle_p
            have hp_in : l' - 1 ∈ Ddrop :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
            have := Finset.min'_le Ddrop (l' - 1) hp_in
            omega
        have hcnf_l' : (ch.seq l').cnf.val = confC B c (N.d (ch.seq l').v) :=
          (ks25_lemma_4_9 N (ch.reaches (l' - 1) (by omega))
            (ch.step_edge l' (by omega) (by omega))).2.2.2.2.1 (by omega)
        exact ⟨l', by omega, by omega, by rw [hcnf_l']; exact confC_mono hl'_le⟩
    obtain ⟨l', hl'_ge, hl'_le, hl'_cnf⟩ := hex_l'
    have h420 := ks25_claim_4_20_bob N ch.seq ch.step_edge ch.reaches
      (l' := l') (l'' := p.1) (by omega) hl'_le (by omega) hstep_μ hd_μ_even hl'_cnf
    have hratio := confC_succ_sub_le_c_mul (B := B) (c := c) (z := N.d (ch.seq p.1).v)
      (by omega) hc2 (by omega)
    have hsub_gap : (∑ l ∈ Finset.Ioc l' p.1,
        if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          1 else 0) ≤
        ∑ l ∈ Finset.Ioc prev p.1,
          if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            1 else 0 :=
      Finset.sum_le_sum_of_subset fun l hl => by
        rw [Finset.mem_Ioc] at hl ⊢; omega
    rw [int_sum_Ioc_sub (by omega : p.1 ≤ p.2)]
    have hnat_bound : (ch.seq p.2).cnf.val - (ch.seq p.1).cnf.val ≤
        c * ∑ l ∈ Finset.Ioc prev p.1,
          if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            1 else 0 :=
      calc
        (ch.seq p.2).cnf.val - (ch.seq p.1).cnf.val
          ≤ confC B c (N.d (ch.seq p.1).v + 1) - confC B c (N.d (ch.seq p.1).v) := by
            rw [hcnf_μ]; exact Nat.sub_le_sub_right hcnf_ν_le _
        _ ≤ c * (confC B c (N.d (ch.seq p.1).v) - confC B c (N.d (ch.seq p.1).v - 1)) := hratio
        _ ≤ c * ∑ l ∈ Finset.Ioc prev p.1,
            if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
              1 else 0 :=
            Nat.mul_le_mul_left c (Nat.le_trans h420 hsub_gap)
    have hcast : (((ch.seq p.2).cnf.val - (ch.seq p.1).cnf.val : Nat) : Int) ≤
        (c : Int) * ((∑ l ∈ Finset.Ioc prev p.1, gNat l : Nat) : Int) := by
      simpa only [gNat, Nat.cast_mul] using (Int.ofNat_le.mpr hnat_bound)
    omega
  have hmap_le := map_sum_le_mul_gapSum (c : Int) gNat
    (fun p => ∑ l ∈ Finset.Ioc p.1 p.2, (((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int)))
    L (α - 1) (fun p hp => by have := hL_gt p hp; omega) hL_sep hper_int
  have hgap := gapSum_le (β := β) gNat L (α - 1)
    (fun p hp => ⟨by have := hL_gt p hp; omega, (hL_mem p hp).2.1, (hL_mem p hp).2.2.1⟩) hL_sep
  have hIoc_eq : Finset.Ioc (α - 1) β = Finset.Icc α β := by
    ext l; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc_eq] at hgap
  have hgap_int : (gapSum gNat (α - 1) L : Int) ≤
      ∑ l ∈ Finset.Icc α β,
        if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          (1 : Int) else 0 := by
    simpa only [gNat, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
      (Int.ofNat_le.mpr hgap)
  exact le_trans hmap_le (mul_le_mul_of_nonneg_left hgap_int (by positivity))

/-- **`Lemma 4.17` (Bob, `ks25_lemma_4_17_bob`, KS '25 Section 4.5, Page 41):**
Exact Bob dual of `ks25_lemma_4_17_alice`. -/
theorem ks25_lemma_4_17_bob {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {Θ : Nat}
    {v' : SimVertex V c (ksNabla B c)} {y : Y} {ξB : (simProtocol N).XiThetaB Θ}
    (ch : SimChainB N Θ v' y ξB) (x0 : X)
    {α β : Nat} (hα_lt : α < β) (hβ_le : β ≤ ch.len)
    (hnot_α : 0 < α → simBobConsistent N (ch.seq (α - 1)) y)
    (hall_back : ∀ l, α < l → l ≤ β → ¬simBobConsistent N (ch.seq (l - 1)) y) :
    (1 ≤ α ∧ simKind N (ch.seq (α - 1)) = .bob ∧ (ξB.1.err (ch.seq (α - 1))).isSome = true) ∧
    ((((c - 1) ^ c : Nat) : Int) *
      (∑ l ∈ Finset.Ioc α β,
        if simKind N (ch.seq (l - 1)) = .bob then
          ((ch.seq (l - 1)).cnf.val : Int) - ((ch.seq l).cnf.val : Int)
        else 0) ≤
      (((3 * c * c ^ c : Nat) : Int)) *
        (1 + ∑ l ∈ Finset.Ioc α β,
          if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0)) := by
  have ⟨hα_pos, hα_not_rew, _, _, _, _, hkb_sim, herr_α, _⟩ :=
    ks25_claim_4_18_bob N ch x0 hα_lt hβ_le hnot_α hall_back
  have h421 := ks25_claim_4_21_bob N ch x0 hα_lt hβ_le hnot_α hall_back
  have h422 := ks25_claim_4_22_bob N ch x0 hα_lt hβ_le hnot_α hall_back
  refine ⟨⟨hα_pos, hkb_sim, herr_α⟩, ?_⟩
  have htele :
      (∑ l ∈ Finset.Ioc α β,
        if simKind N (ch.seq (l - 1)) = .bob then
          ((ch.seq (l - 1)).cnf.val : Int) - ((ch.seq l).cnf.val : Int)
        else 0) =
      (((ch.seq α).cnf.val : Int) - ((ch.seq β).cnf.val : Int)) +
      (∑ l ∈ Finset.Ioc α β,
        if simKind N (ch.seq (l - 1)) = .alice then
          ((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int)
        else 0) := by
    have hpt : ∀ l ∈ Finset.Ioc α β,
        (if simKind N (ch.seq (l - 1)) = .bob then
          ((ch.seq (l - 1)).cnf.val : Int) - ((ch.seq l).cnf.val : Int)
        else 0) =
        (((ch.seq (l - 1)).cnf.val : Int) - ((ch.seq l).cnf.val : Int)) +
        (if simKind N (ch.seq (l - 1)) = .alice then
          ((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int)
        else 0) := by
      intro l hl
      rw [Finset.mem_Ioc] at hl
      have hno := ((mem_simProtocol_edges N).mp (ch.step_edge l (by omega) (by omega))).1
      cases hk : simKind N (ch.seq (l - 1)) with
      | alice => simp
      | bob => simp
      | out o => rw [hk] at hno; exact nomatch hno
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    have hneg : (∑ l ∈ Finset.Ioc α β, (((ch.seq (l - 1)).cnf.val : Int) - ((ch.seq l).cnf.val : Int))) =
        -(∑ l ∈ Finset.Ioc α β, (((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro l _; ring
    rw [hneg, int_sum_Ioc_sub (by omega : α ≤ β)]; ring
  have hIcc_split : (∑ l ∈ Finset.Icc α β,
      if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
        (1 : Int) else 0) =
      1 + ∑ l ∈ Finset.Ioc α β,
        if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          (1 : Int) else 0 := by
    have hset : Finset.Icc α β = insert α (Finset.Ioc α β) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp [hkb_sim, hα_not_rew]
  rw [hIcc_split] at h421 h422
  have hpow_le : (((c - 1) ^ c : Nat) : Int) ≤ (((c ^ c : Nat) : Int)) := by
    exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le c 1) c
  have hnonneg_pow : (0 : Int) ≤ (((c - 1) ^ c : Nat) : Int) := by positivity
  have hnonneg_rhs : (0 : Int) ≤ (c : Int) * (1 + ∑ l ∈ Finset.Ioc α β,
      if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
        (1 : Int) else 0) := by
    have hsum_nn : (0 : Int) ≤ ∑ l ∈ Finset.Ioc α β,
        if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          (1 : Int) else 0 := Finset.sum_nonneg fun _ _ => by split <;> norm_num
    have hc_nn : (0 : Int) ≤ (c : Int) := by positivity
    nlinarith
  have h422_mul : (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ Finset.Ioc α β,
      if simKind N (ch.seq (l - 1)) = .alice then
        ((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int) else 0) ≤
      (((c * c ^ c : Nat) : Int)) * (1 + ∑ l ∈ Finset.Ioc α β,
        if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
          (1 : Int) else 0) :=
    calc
      (((c - 1) ^ c : Nat) : Int) * _
        ≤ (((c - 1) ^ c : Nat) : Int) * ((c : Int) * (1 + ∑ l ∈ Finset.Ioc α β,
            if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
              (1 : Int) else 0)) := mul_le_mul_of_nonneg_left h422 hnonneg_pow
      _ ≤ (((c ^ c : Nat) : Int)) * ((c : Int) * (1 + ∑ l ∈ Finset.Ioc α β,
            if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
              (1 : Int) else 0)) := mul_le_mul_of_nonneg_right hpow_le hnonneg_rhs
      _ = (((c * c ^ c : Nat) : Int)) * (1 + ∑ l ∈ Finset.Ioc α β,
            if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
              (1 : Int) else 0) := by push_cast; ring
  calc
    (((c - 1) ^ c : Nat) : Int) * _
      = (((c - 1) ^ c : Nat) : Int) * (((ch.seq α).cnf.val : Int) - ((ch.seq β).cnf.val : Int)) +
        (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ Finset.Ioc α β,
          if simKind N (ch.seq (l - 1)) = .alice then
            ((ch.seq l).cnf.val : Int) - ((ch.seq (l - 1)).cnf.val : Int) else 0) := by
          rw [htele, mul_add]
    _ ≤ (((2 * c * c ^ c : Nat) : Int)) * (1 + ∑ l ∈ Finset.Ioc α β,
          if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) +
        (((c * c ^ c : Nat) : Int)) * (1 + ∑ l ∈ Finset.Ioc α β,
          if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) := add_le_add h421 h422_mul
    _ = (((3 * c * c ^ c : Nat) : Int)) * (1 + ∑ l ∈ Finset.Ioc α β,
          if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then
            (1 : Int) else 0) := by push_cast; ring

/-! ## Section 4: Rewind-Budget Exhaustion Emptiness (`Lemma 4.12`) -/

/-- Pointwise list-sum monotonicity for `Int`-valued functions. -/
theorem list_map_sum_le {α : Type} (M : List α) (f1 f2 : α → Int)
    (hall : ∀ p ∈ M, f1 p ≤ f2 p) :
    (M.map f1).sum ≤ (M.map f2).sum := by
  induction M with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hall a List.mem_cons_self
      have h2 := ih (fun p hp => hall p (List.mem_cons_of_mem a hp))
      omega

/-- Left-distributivity of `Int` multiplication over `List.sum`. -/
theorem int_mul_list_sum (k : Int) (M : List Int) :
    k * M.sum = (M.map (k * ·)).sum := by
  induction M with
  | nil => simp
  | cons a tl ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]

/-- Alice half of `Lemma 4.12`: if `v'.rewA.val = ksNabla B c`, no pair `((x, ξA), (y, ξB))`
belongs to `((simProtocol N).withTheta (ksTheta B c)).rect v'`. -/
theorem ks25_lemma_4_12_alice {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    {v' : SimVertex V c (ksNabla B c)} (hrewA_eq : v'.rewA.val = ksNabla B c)
    {x : X} {ξA : (simProtocol N).XiThetaA (ksTheta B c)}
    {y : Y} {ξB : (simProtocol N).XiThetaB (ksTheta B c)}
    (hmem : ((x, ξA), (y, ξB)) ∈ ((simProtocol N).withTheta (ksTheta B c)).rect v') : False := by
  have hb4 := N.base_ge_four
  have hc2 := N.c_ge_two
  have h4lt := (ks25_eq13_theta_spec hb4 hc2).2.1
  have hproj := (((simProtocol N).withTheta (ksTheta B c)).mem_rect_iff_proj v' (x, ξA) (y, ξB)).mp hmem
  obtain ⟨ch⟩ := extractSimChainA N hproj.1
  let Back : Nat → Prop := fun l => ¬simAliceConsistent N (ch.seq (l - 1)) x
  have hIoc_eq : Finset.Ioc 0 ch.len = Finset.Icc 1 ch.len := by
    ext l; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  let fRew : Nat → Int := fun l =>
    if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l = simRewindTarget N (ch.seq (l - 1)) then 1 else 0
  let fFwd : Nat → Int := fun l =>
    if simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then 1 else 0
  let fErr : Nat → Int := fun l =>
    if simKind N (ch.seq (l - 1)) = .alice ∧ (ξA.1.err (ch.seq (l - 1))).isSome then 1 else 0
  let fDrop : Nat → Int := fun l =>
    if simKind N (ch.seq (l - 1)) = .alice then
      ((ch.seq (l - 1)).cnf.val : Int) - ((ch.seq l).cnf.val : Int) else 0
  have h413 : ∀ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fRew l ≤ fErr l := by
    intro l hl
    have ⟨hl_Ioc, hnb⟩ := Finset.mem_filter.mp hl
    rw [Finset.mem_Ioc] at hl_Ioc
    have hcons : simAliceConsistent N (ch.seq (l - 1)) x := not_not.mp hnb
    dsimp only [fRew, fErr]
    by_cases hcond : simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l = simRewindTarget N (ch.seq (l - 1))
    · simp only [hcond.1, hcond.2, and_self, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
      by_cases herr : (ξA.1.err (ch.seq (l - 1))).isSome = true
      · simp [herr]
      · exfalso
        have hnone : ξA.1.err (ch.seq (l - 1)) = none := Option.not_isSome_iff_eq_none.mp herr
        obtain ⟨y', ξB', _, hmsg⟩ := ch.step_witness l (by omega) hl_Ioc.2
        rw [simWithTheta_msg_alice N hcond.1 hnone] at hmsg
        have hka_orig := ((simKind_eq_alice_iff N _).mp hcond.1).1
        have hnb_orig : N.proto.kind (ch.seq (l - 1)).v ≠ .bob := by
          rw [hka_orig]; exact fun h => nomatch h
        have hfwd_eq : (simProtocol N).msgA (ch.seq (l - 1)) x =
            simFwdTarget N (ch.seq (l - 1)) (N.proto.msgA (ch.seq (l - 1)).v x) := by
          unfold simProtocol simFwdTarget; simp [hcons, hnb_orig]
        rw [hfwd_eq] at hmsg
        have hno := ((mem_simProtocol_edges N).mp (ch.step_edge l (by omega) hl_Ioc.2)).1
        exact simFwdTarget_ne_simRewindTarget N hno _ (hmsg.trans hcond.2)
    · simp only [hcond, ↓reduceIte]; split <;> norm_num
  have h414 : ∀ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l ≤ fErr l := by
    intro l hl
    have ⟨hl_Ioc, hb⟩ := Finset.mem_filter.mp hl
    rw [Finset.mem_Ioc] at hl_Ioc
    dsimp only [fFwd, fErr]
    by_cases hcond : simKind N (ch.seq (l - 1)) = .alice ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1))
    · simp only [hcond.1, hcond.2, and_self, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
      by_cases herr : (ξA.1.err (ch.seq (l - 1))).isSome = true
      · simp [herr]
      · exfalso
        have hnone : ξA.1.err (ch.seq (l - 1)) = none := Option.not_isSome_iff_eq_none.mp herr
        obtain ⟨y', ξB', _, hmsg⟩ := ch.step_witness l (by omega) hl_Ioc.2
        rw [simWithTheta_msg_alice N hcond.1 hnone] at hmsg
        have hka_orig := ((simKind_eq_alice_iff N _).mp hcond.1).1
        have hnb_orig : N.proto.kind (ch.seq (l - 1)).v ≠ .bob := by
          rw [hka_orig]; exact fun h => nomatch h
        have hrew_eq : (simProtocol N).msgA (ch.seq (l - 1)) x = simRewindTarget N (ch.seq (l - 1)) := by
          unfold simProtocol simRewindTarget
          simp [show ¬simAliceConsistent N (ch.seq (l - 1)) x from hb, hnb_orig]
        exact hcond.2 (hmsg.symm.trans hrew_eq)
    · simp only [hcond, ↓reduceIte]; split <;> norm_num
  have h416 : ∀ l ∈ (Finset.Ioc 0 ch.len).filter Back, fRew l = fFwd l + fDrop l := by
    intro l hl
    have ⟨hl_Ioc, hb⟩ := Finset.mem_filter.mp hl
    rw [Finset.mem_Ioc] at hl_Ioc
    have h415 : ¬(N.d (ch.seq (l - 1)).v < 2 ∧
        (ch.seq (l - 1)).cnf.val = confC B c (N.d (ch.seq (l - 1)).v)) := by
      rintro ⟨hd2, hcnf_eq⟩
      have hinv := ks25_lemma_4_6 N (ch.reaches (l - 1) (by omega))
      have hnxt_rt : (ch.seq (l - 1)).nxt = N.proto.rt := hinv.nxt_iff_cnf.mp (by omega)
      apply hb
      refine ⟨hnxt_rt ▸ ⟨y, by simp⟩, fun w hw => ?_⟩
      have hdw2 : N.d w < 2 := Nat.lt_of_le_of_lt (hinv.corollaries.1 w hw) hd2
      rw [N.rect_eq_univ_of_d_lt_two hdw2]
      exact ⟨y, trivial⟩
    have h9 := (ks25_lemma_4_9 N (ch.reaches (l - 1) (by omega))
      (ch.step_edge l (by omega) hl_Ioc.2)).2.1
    have hlow_f : ¬(ch.seq l = simRewindTarget N (ch.seq (l - 1)) ∧
        N.d (ch.seq (l - 1)).v < 2 ∧
        (ch.seq (l - 1)).cnf.val = confC B c (N.d (ch.seq (l - 1)).v)) := fun h => h415 h.2
    simp only [hlow_f, ↓reduceIte, Nat.add_zero] at h9
    dsimp only [fRew, fFwd, fDrop]
    by_cases hka : simKind N (ch.seq (l - 1)) = .alice
    · by_cases hrew : ch.seq l = simRewindTarget N (ch.seq (l - 1))
      · simp [hka, hrew] at h9 ⊢; omega
      · simp [hka, hrew] at h9 ⊢; omega
    · simp [hka]
  let L := maxIntervals Back 0 ch.len
  have ⟨hL_mem, _, hL_sum⟩ := maxIntervals_spec Back (Nat.zero_le ch.len)
  have hL_sum' : ∀ g : Nat → Int,
      (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, g l) =
        (L.map fun p => ∑ l ∈ Finset.Ioc p.1 p.2, g l).sum := fun g => by
    convert hL_sum g
  have hL_417 : ∀ p ∈ L,
      (1 ≤ p.1 ∧ simKind N (ch.seq (p.1 - 1)) = .alice ∧
        (ξA.1.err (ch.seq (p.1 - 1))).isSome = true) ∧
      ((((c - 1) ^ c : Nat) : Int) * (∑ l ∈ Finset.Ioc p.1 p.2, fDrop l) ≤
        (((3 * c * c ^ c : Nat) : Int)) * (1 + ∑ l ∈ Finset.Ioc p.1 p.2, fFwd l)) := by
    intro p hp
    have hps := hL_mem p hp
    exact ks25_lemma_4_17_alice N ch y hps.2.1 hps.2.2.1
      (fun hpos => not_not.mp (hps.2.2.2.1 hpos)) hps.2.2.2.2.1
  have hnabla_eq : (ksNabla B c : Int) =
      (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fRew l) +
      (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fRew l) := by
    have h26 := simChain_rewA_eq_sum N ch.seq ch.len ch.start_eq ch.step_edge ch.reaches
    rw [ch.end_eq, hrewA_eq, ← hIoc_eq] at h26
    have hcast : (ksNabla B c : Int) = ∑ l ∈ Finset.Ioc 0 ch.len, fRew l := by
      simpa only [fRew, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
        (Int.ofNat_inj.mpr h26)
    rw [hcast, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ch.len) Back]
    ring
  have hpow_le : (((c - 1) ^ c : Nat) : Int) ≤ (((c * c ^ c : Nat) : Int)) := by
    exact_mod_cast Nat.le_trans (Nat.pow_le_pow_left (Nat.sub_le c 1) c)
      (Nat.le_mul_of_pos_left _ (by omega))
  have hfwd_nn : (0 : Int) ≤ ∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l :=
    Finset.sum_nonneg fun _ _ => by dsimp only [fFwd]; split <;> norm_num
  have hterm1 : (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) ≤
      (((c * c ^ c : Nat) : Int)) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) :=
    mul_le_mul_of_nonneg_right hpow_le hfwd_nn
  have hterm2_raw : (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fDrop l) ≤
      (((3 * c * c ^ c : Nat) : Int)) *
        ((L.map fun p => fErr p.1).sum + ∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) := by
    rw [hL_sum' fDrop, hL_sum' fFwd, int_mul_list_sum, List.map_map, ← List.sum_map_add,
      int_mul_list_sum, List.map_map]
    apply list_map_sum_le
    intro p hp
    dsimp only [Function.comp_apply, fErr]
    have ⟨⟨_, hka_p, herr_p⟩, h417_p⟩ := hL_417 p hp
    simp only [hka_p, herr_p, and_self, ↓reduceIte]
    exact h417_p
  have hleft_le : (L.map fun p => fErr p.1).sum ≤
      ∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l := by
    convert maxIntervals_left_sum_le (P := Back) (a := 0) (b := ch.len) (Nat.zero_le _)
      (fun p hp => (hL_417 p hp).1.1) fErr (fun _ => by dsimp only [fErr]; split <;> norm_num)
  have h3c_nn : (0 : Int) ≤ (((3 * c * c ^ c : Nat) : Int)) := by positivity
  have hterm2 : (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fDrop l) ≤
      (((3 * c * c ^ c : Nat) : Int)) *
        ((∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) +
         ∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) :=
    le_trans hterm2_raw (mul_le_mul_of_nonneg_left (add_le_add hleft_le (le_refl _)) h3c_nn)
  have hback_bound : (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fRew l) ≤
      (((4 * c * c ^ c : Nat) : Int)) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) +
      (((3 * c * c ^ c : Nat) : Int)) *
        (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) :=
    calc
      (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fRew l)
        = (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) +
          (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fDrop l) := by
            rw [Finset.sum_congr rfl h416, Finset.sum_add_distrib, mul_add]
      _ ≤ (((c * c ^ c : Nat) : Int)) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) +
          (((3 * c * c ^ c : Nat) : Int)) *
            ((∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) +
             ∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) := add_le_add hterm1 hterm2
      _ = (((4 * c * c ^ c : Nat) : Int)) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) +
          (((3 * c * c ^ c : Nat) : Int)) *
            (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) := by push_cast; ring
  have hnotback_le : (((c - 1) ^ c : Nat) : Int) *
      (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fRew l) ≤
      (((c * c ^ c : Nat) : Int)) *
        (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) := by
    have h1 := Finset.sum_le_sum h413
    have hnn1 : (0 : Int) ≤ (((c - 1) ^ c : Nat) : Int) := by positivity
    have hnn2 : (0 : Int) ≤ ∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l :=
      Finset.sum_nonneg fun _ _ => by dsimp only [fErr]; split <;> norm_num
    exact le_trans (mul_le_mul_of_nonneg_left h1 hnn1) (mul_le_mul_of_nonneg_right hpow_le hnn2)
  have hback_err_le : (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) ≤
      ∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fErr l := Finset.sum_le_sum h414
  have h4c_nn : (0 : Int) ≤ (((4 * c * c ^ c : Nat) : Int)) := by positivity
  have htotal_err : (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) +
      (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fErr l) ≤ (ksTheta B c : Int) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not, hIoc_eq]
    simpa only [fErr, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
      (Int.ofNat_le.mpr ch.err_sum_le)
  have hcontra_int :
      (((c - 1) ^ c : Nat) : Int) * (ksNabla B c : Int) ≤
        (((4 * c * c ^ c : Nat) : Int)) * (ksTheta B c : Int) :=
    calc
      (((c - 1) ^ c : Nat) : Int) * (ksNabla B c : Int)
        = (((c - 1) ^ c : Nat) : Int) *
            (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fRew l) +
          (((c - 1) ^ c : Nat) : Int) *
            (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fRew l) := by rw [hnabla_eq, mul_add]
      _ ≤ (((c * c ^ c : Nat) : Int)) *
            (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) +
          ((((4 * c * c ^ c : Nat) : Int)) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) +
           (((3 * c * c ^ c : Nat) : Int)) *
            (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l)) :=
            add_le_add hnotback_le hback_bound
      _ = (((4 * c * c ^ c : Nat) : Int)) *
            ((∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) +
             ∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) := by push_cast; ring
      _ ≤ (((4 * c * c ^ c : Nat) : Int)) *
            ((∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) +
             ∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fErr l) :=
            mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hback_err_le) h4c_nn
      _ ≤ (((4 * c * c ^ c : Nat) : Int)) * (ksTheta B c : Int) :=
            mul_le_mul_of_nonneg_left htotal_err h4c_nn
  have h4lt_int :
      (((4 * c * c ^ c : Nat) : Int)) * (ksTheta B c : Int) <
        (ksNabla B c : Int) * (((c - 1) ^ c : Nat) : Int) := by
    exact_mod_cast h4lt
  linarith

/-- Bob half of `Lemma 4.12`: if `v'.rewB.val = ksNabla B c`, no pair `((x, ξA), (y, ξB))`
belongs to `((simProtocol N).withTheta (ksTheta B c)).rect v'`. -/
theorem ks25_lemma_4_12_bob {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    {v' : SimVertex V c (ksNabla B c)} (hrewB_eq : v'.rewB.val = ksNabla B c)
    {x : X} {ξA : (simProtocol N).XiThetaA (ksTheta B c)}
    {y : Y} {ξB : (simProtocol N).XiThetaB (ksTheta B c)}
    (hmem : ((x, ξA), (y, ξB)) ∈ ((simProtocol N).withTheta (ksTheta B c)).rect v') : False := by
  have hb4 := N.base_ge_four
  have hc2 := N.c_ge_two
  have h4lt := (ks25_eq13_theta_spec hb4 hc2).2.1
  have hproj := (((simProtocol N).withTheta (ksTheta B c)).mem_rect_iff_proj v' (x, ξA) (y, ξB)).mp hmem
  obtain ⟨ch⟩ := extractSimChainB N hproj.2
  let Back : Nat → Prop := fun l => ¬simBobConsistent N (ch.seq (l - 1)) y
  have hIoc_eq : Finset.Ioc 0 ch.len = Finset.Icc 1 ch.len := by
    ext l; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  let fRew : Nat → Int := fun l =>
    if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l = simRewindTarget N (ch.seq (l - 1)) then 1 else 0
  let fFwd : Nat → Int := fun l =>
    if simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1)) then 1 else 0
  let fErr : Nat → Int := fun l =>
    if simKind N (ch.seq (l - 1)) = .bob ∧ (ξB.1.err (ch.seq (l - 1))).isSome then 1 else 0
  let fDrop : Nat → Int := fun l =>
    if simKind N (ch.seq (l - 1)) = .bob then
      ((ch.seq (l - 1)).cnf.val : Int) - ((ch.seq l).cnf.val : Int) else 0
  have h413 : ∀ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fRew l ≤ fErr l := by
    intro l hl
    have ⟨hl_Ioc, hnb⟩ := Finset.mem_filter.mp hl
    rw [Finset.mem_Ioc] at hl_Ioc
    have hcons : simBobConsistent N (ch.seq (l - 1)) y := not_not.mp hnb
    dsimp only [fRew, fErr]
    by_cases hcond : simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l = simRewindTarget N (ch.seq (l - 1))
    · simp only [hcond.1, hcond.2, and_self, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
      by_cases herr : (ξB.1.err (ch.seq (l - 1))).isSome = true
      · simp [herr]
      · exfalso
        have hnone : ξB.1.err (ch.seq (l - 1)) = none := Option.not_isSome_iff_eq_none.mp herr
        obtain ⟨x', ξA', _, hmsg⟩ := ch.step_witness l (by omega) hl_Ioc.2
        rw [simWithTheta_msg_bob N hcond.1 hnone] at hmsg
        have hkb_orig := ((simKind_eq_bob_iff N _).mp hcond.1).1
        have hfwd_eq : (simProtocol N).msgB (ch.seq (l - 1)) y =
            simFwdTarget N (ch.seq (l - 1)) (N.proto.msgB (ch.seq (l - 1)).v y) := by
          unfold simProtocol simFwdTarget; simp [hcons, hkb_orig]
        rw [hfwd_eq] at hmsg
        have hno := ((mem_simProtocol_edges N).mp (ch.step_edge l (by omega) hl_Ioc.2)).1
        exact simFwdTarget_ne_simRewindTarget N hno _ (hmsg.trans hcond.2)
    · simp only [hcond, ↓reduceIte]; split <;> norm_num
  have h414 : ∀ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l ≤ fErr l := by
    intro l hl
    have ⟨hl_Ioc, hb⟩ := Finset.mem_filter.mp hl
    rw [Finset.mem_Ioc] at hl_Ioc
    dsimp only [fFwd, fErr]
    by_cases hcond : simKind N (ch.seq (l - 1)) = .bob ∧ ch.seq l ≠ simRewindTarget N (ch.seq (l - 1))
    · simp only [hcond.1, hcond.2, and_self, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
      by_cases herr : (ξB.1.err (ch.seq (l - 1))).isSome = true
      · simp [herr]
      · exfalso
        have hnone : ξB.1.err (ch.seq (l - 1)) = none := Option.not_isSome_iff_eq_none.mp herr
        obtain ⟨x', ξA', _, hmsg⟩ := ch.step_witness l (by omega) hl_Ioc.2
        rw [simWithTheta_msg_bob N hcond.1 hnone] at hmsg
        have hkb_orig := ((simKind_eq_bob_iff N _).mp hcond.1).1
        have hrew_eq : (simProtocol N).msgB (ch.seq (l - 1)) y = simRewindTarget N (ch.seq (l - 1)) := by
          unfold simProtocol simRewindTarget
          simp [show ¬simBobConsistent N (ch.seq (l - 1)) y from hb, hkb_orig]
        exact hcond.2 (hmsg.symm.trans hrew_eq)
    · simp only [hcond, ↓reduceIte]; split <;> norm_num
  have h416 : ∀ l ∈ (Finset.Ioc 0 ch.len).filter Back, fRew l = fFwd l + fDrop l := by
    intro l hl
    have ⟨hl_Ioc, hb⟩ := Finset.mem_filter.mp hl
    rw [Finset.mem_Ioc] at hl_Ioc
    have h415 : ¬(N.d (ch.seq (l - 1)).v < 2 ∧
        (ch.seq (l - 1)).cnf.val = confC B c (N.d (ch.seq (l - 1)).v)) := by
      rintro ⟨hd2, hcnf_eq⟩
      have hinv := ks25_lemma_4_6 N (ch.reaches (l - 1) (by omega))
      have hnxt_rt : (ch.seq (l - 1)).nxt = N.proto.rt := hinv.nxt_iff_cnf.mp (by omega)
      apply hb
      refine ⟨hnxt_rt ▸ ⟨x, by simp⟩, fun w hw => ?_⟩
      have hdw2 : N.d w < 2 := Nat.lt_of_le_of_lt (hinv.corollaries.1 w hw) hd2
      rw [N.rect_eq_univ_of_d_lt_two hdw2]
      exact ⟨x, trivial⟩
    have h9 := (ks25_lemma_4_9 N (ch.reaches (l - 1) (by omega))
      (ch.step_edge l (by omega) hl_Ioc.2)).2.1
    have hlow_f : ¬(ch.seq l = simRewindTarget N (ch.seq (l - 1)) ∧
        N.d (ch.seq (l - 1)).v < 2 ∧
        (ch.seq (l - 1)).cnf.val = confC B c (N.d (ch.seq (l - 1)).v)) := fun h => h415 h.2
    simp only [hlow_f, ↓reduceIte, Nat.add_zero] at h9
    dsimp only [fRew, fFwd, fDrop]
    by_cases hkb : simKind N (ch.seq (l - 1)) = .bob
    · by_cases hrew : ch.seq l = simRewindTarget N (ch.seq (l - 1))
      · simp [hkb, hrew] at h9 ⊢; omega
      · simp [hkb, hrew] at h9 ⊢; omega
    · simp [hkb]
  let L := maxIntervals Back 0 ch.len
  have ⟨hL_mem, _, hL_sum⟩ := maxIntervals_spec Back (Nat.zero_le ch.len)
  have hL_sum' : ∀ g : Nat → Int,
      (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, g l) =
        (L.map fun p => ∑ l ∈ Finset.Ioc p.1 p.2, g l).sum := fun g => by
    convert hL_sum g
  have hL_417 : ∀ p ∈ L,
      (1 ≤ p.1 ∧ simKind N (ch.seq (p.1 - 1)) = .bob ∧
        (ξB.1.err (ch.seq (p.1 - 1))).isSome = true) ∧
      ((((c - 1) ^ c : Nat) : Int) * (∑ l ∈ Finset.Ioc p.1 p.2, fDrop l) ≤
        (((3 * c * c ^ c : Nat) : Int)) * (1 + ∑ l ∈ Finset.Ioc p.1 p.2, fFwd l)) := by
    intro p hp
    have hps := hL_mem p hp
    exact ks25_lemma_4_17_bob N ch x hps.2.1 hps.2.2.1
      (fun hpos => not_not.mp (hps.2.2.2.1 hpos)) hps.2.2.2.2.1
  have hnabla_eq : (ksNabla B c : Int) =
      (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fRew l) +
      (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fRew l) := by
    have h26 := simChain_rewB_eq_sum N ch.seq ch.len ch.start_eq ch.step_edge ch.reaches
    rw [ch.end_eq, hrewB_eq, ← hIoc_eq] at h26
    have hcast : (ksNabla B c : Int) = ∑ l ∈ Finset.Ioc 0 ch.len, fRew l := by
      simpa only [fRew, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
        (Int.ofNat_inj.mpr h26)
    rw [hcast, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ch.len) Back]
    ring
  have hpow_le : (((c - 1) ^ c : Nat) : Int) ≤ (((c * c ^ c : Nat) : Int)) := by
    exact_mod_cast Nat.le_trans (Nat.pow_le_pow_left (Nat.sub_le c 1) c)
      (Nat.le_mul_of_pos_left _ (by omega))
  have hfwd_nn : (0 : Int) ≤ ∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l :=
    Finset.sum_nonneg fun _ _ => by dsimp only [fFwd]; split <;> norm_num
  have hterm1 : (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) ≤
      (((c * c ^ c : Nat) : Int)) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) :=
    mul_le_mul_of_nonneg_right hpow_le hfwd_nn
  have hterm2_raw : (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fDrop l) ≤
      (((3 * c * c ^ c : Nat) : Int)) *
        ((L.map fun p => fErr p.1).sum + ∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) := by
    rw [hL_sum' fDrop, hL_sum' fFwd, int_mul_list_sum, List.map_map, ← List.sum_map_add,
      int_mul_list_sum, List.map_map]
    apply list_map_sum_le
    intro p hp
    dsimp only [Function.comp_apply, fErr]
    have ⟨⟨_, hkb_p, herr_p⟩, h417_p⟩ := hL_417 p hp
    simp only [hkb_p, herr_p, and_self, ↓reduceIte]
    exact h417_p
  have hleft_le : (L.map fun p => fErr p.1).sum ≤
      ∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l := by
    convert maxIntervals_left_sum_le (P := Back) (a := 0) (b := ch.len) (Nat.zero_le _)
      (fun p hp => (hL_417 p hp).1.1) fErr (fun _ => by dsimp only [fErr]; split <;> norm_num)
  have h3c_nn : (0 : Int) ≤ (((3 * c * c ^ c : Nat) : Int)) := by positivity
  have hterm2 : (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fDrop l) ≤
      (((3 * c * c ^ c : Nat) : Int)) *
        ((∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) +
         ∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) :=
    le_trans hterm2_raw (mul_le_mul_of_nonneg_left (add_le_add hleft_le (le_refl _)) h3c_nn)
  have hback_bound : (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fRew l) ≤
      (((4 * c * c ^ c : Nat) : Int)) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) +
      (((3 * c * c ^ c : Nat) : Int)) *
        (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) :=
    calc
      (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fRew l)
        = (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) +
          (((c - 1) ^ c : Nat) : Int) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fDrop l) := by
            rw [Finset.sum_congr rfl h416, Finset.sum_add_distrib, mul_add]
      _ ≤ (((c * c ^ c : Nat) : Int)) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) +
          (((3 * c * c ^ c : Nat) : Int)) *
            ((∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) +
             ∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) := add_le_add hterm1 hterm2
      _ = (((4 * c * c ^ c : Nat) : Int)) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) +
          (((3 * c * c ^ c : Nat) : Int)) *
            (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) := by push_cast; ring
  have hnotback_le : (((c - 1) ^ c : Nat) : Int) *
      (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fRew l) ≤
      (((c * c ^ c : Nat) : Int)) *
        (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) := by
    have h1 := Finset.sum_le_sum h413
    have hnn1 : (0 : Int) ≤ (((c - 1) ^ c : Nat) : Int) := by positivity
    have hnn2 : (0 : Int) ≤ ∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l :=
      Finset.sum_nonneg fun _ _ => by dsimp only [fErr]; split <;> norm_num
    exact le_trans (mul_le_mul_of_nonneg_left h1 hnn1) (mul_le_mul_of_nonneg_right hpow_le hnn2)
  have hback_err_le : (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) ≤
      ∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fErr l := Finset.sum_le_sum h414
  have h4c_nn : (0 : Int) ≤ (((4 * c * c ^ c : Nat) : Int)) := by positivity
  have htotal_err : (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) +
      (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fErr l) ≤ (ksTheta B c : Int) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not, hIoc_eq]
    simpa only [fErr, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
      (Int.ofNat_le.mpr ch.err_sum_le)
  have hcontra_int :
      (((c - 1) ^ c : Nat) : Int) * (ksNabla B c : Int) ≤
        (((4 * c * c ^ c : Nat) : Int)) * (ksTheta B c : Int) :=
    calc
      (((c - 1) ^ c : Nat) : Int) * (ksNabla B c : Int)
        = (((c - 1) ^ c : Nat) : Int) *
            (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fRew l) +
          (((c - 1) ^ c : Nat) : Int) *
            (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fRew l) := by rw [hnabla_eq, mul_add]
      _ ≤ (((c * c ^ c : Nat) : Int)) *
            (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) +
          ((((4 * c * c ^ c : Nat) : Int)) * (∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) +
           (((3 * c * c ^ c : Nat) : Int)) *
            (∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l)) :=
            add_le_add hnotback_le hback_bound
      _ = (((4 * c * c ^ c : Nat) : Int)) *
            ((∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) +
             ∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fFwd l) := by push_cast; ring
      _ ≤ (((4 * c * c ^ c : Nat) : Int)) *
            ((∑ l ∈ (Finset.Ioc 0 ch.len).filter (fun l => ¬Back l), fErr l) +
             ∑ l ∈ (Finset.Ioc 0 ch.len).filter Back, fErr l) :=
            mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hback_err_le) h4c_nn
      _ ≤ (((4 * c * c ^ c : Nat) : Int)) * (ksTheta B c : Int) :=
            mul_le_mul_of_nonneg_left htotal_err h4c_nn
  have h4lt_int :
      (((4 * c * c ^ c : Nat) : Int)) * (ksTheta B c : Int) <
        (ksNabla B c : Int) * (((c - 1) ^ c : Nat) : Int) := by
    exact_mod_cast h4lt
  linarith

/-- **`Lemma 4.12` (`ks25_lemma_4_12`, KS '25 Section 4.4, Page 37):**
If `max v'.rewA.val v'.rewB.val = ksNabla B c`, then
`((simProtocol N).withTheta (ksTheta B c)).rect v' = ∅`. -/
theorem ks25_lemma_4_12 {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    {v' : SimVertex V c (ksNabla B c)}
    (hmax : max v'.rewA.val v'.rewB.val = ksNabla B c) :
    ((simProtocol N).withTheta (ksTheta B c)).rect v' = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨⟨x, ξA⟩, ⟨y, ξB⟩⟩ hmem
  rcases max_choice v'.rewA.val v'.rewB.val with hA | hB
  · exact ks25_lemma_4_12_alice N (hA.symm.trans hmax) hmem
  · exact ks25_lemma_4_12_bob N (hB.symm.trans hmax) hmem


end PNP.KS25BackIntervalAnalysisCore

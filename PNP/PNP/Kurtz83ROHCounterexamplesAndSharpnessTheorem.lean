/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kurtz83BiImmunityAndSplittingCore

/-!
# Kurtz (1983) Refutations of the Random Oracle Hypothesis, Immunity, and Sharpness

This module establishes the main refutation theorems and sharpness witnesses for
Stuart A. Kurtz (1983), *"On the random oracle hypothesis"*, *Information and Control*
**57**(1):40–47 (April 1983, `doi:10.1016/s0019-9958(83)80023-0`).

## Contents

1. **Measure-1 Infinitude of `L_Kurtz` and Prefix Escape (`Section 1`):**
   - Proves `hasMeasureOne_L_Kurtz_infinite` uniformly for bare random oracles (`base = none`)
     and relativized random extensions (`base = some B`).
   - Proves the exact first-escape query-trace lemma `evalTerm_first_escape` for deterministic
     `OracleTerm` evaluation.
2. **Block-Revealing Decision Trees and Exact Fiber Counting (`Section 2`):**
   - Inductive block-revealing decision trees `BlockTree n d` with exact fiber-partition
     bijections (`card_freeBlockSet_insert`), zero-free counting (`card_zeroFree_freeBlockSet`),
     hit-rate upper bound (`card_hitZero_le`), and blind-acceptance ratio
     (`card_blindValid_le_three_mul_blindLie`).
3. **Measure-1 `P`-Immunity and `NP ≠ co-NP` (`Section 3`):**
   - Compiles clocked deterministic machines on tower slice `k` into `BlockTree`, proving
     `hasMeasureOne_L_Kurtz_PImmune` via Borel–Cantelli and exact `(3/4)^r` stopping-time decay.
   - Proves `hasMeasureOne_coL_Kurtz_not_in_NP` via bipartite fooling (`(7/8)^T` decay).
4. **Flagship Theorems, Sharpness, and Executable `decide` Witnesses (`Section 4`):**
   - `kurtz83_relativized_roh_refuted_by_P_ne_NP` & `kurtz83_not_relativized_roh`.
   - `kurtz83_unrelativized_roh_refuted_finite_invariant` & `kurtz83_not_unrelativized_roh`.
   - `kurtz83_random_oracle_np_p_immune` (sparse `P^A`-immune `L_Kurtz A ∈ NP^A`, `P^{A_1}`-bi-immune
     `L_left_only A ∈ P^{A_0}`, and collapsing base-oracle contrast).
   - Sharpness witnesses (`symOracle`, cylinder density of collapsing and separating oracles,
     and executable `decide` witnesses for tower lengths and small Boolean-cube counts).
-/

set_option autoImplicit false

namespace PNP.Kurtz83ROHCounterexamplesAndSharpnessTheorem

open scoped BigOperators
open PNP.Kurtz83CantorMeasureOracleCore
open PNP.Kurtz83BiImmunityAndSplittingCore

/-!
## Section 1: Measure-1 Infinitude of `L_Kurtz` and Prefix Escape
-/

/-- With Cantor measure `1` over `A`, `L_Kurtz (oracleWith base A)` is infinite (uniformly for
both bare random oracles `base = none` and relativized extensions `base = some B`). -/
theorem hasMeasureOne_L_Kurtz_infinite (base : Option Oracle) :
    HasMeasureOne (fun A => IsInfinite (L_Kurtz (oracleWith base A))) := by
  unfold HasMeasureOne IsInfinite
  have hsub : {A : Oracle | ¬ ∀ N, ∃ x, N ≤ x.length ∧ L_Kurtz (oracleWith base A) x} ⊆
      ⋃ N₀ : Nat, {A : Oracle | ∀ k, N₀ ≤ k → ¬ L_Kurtz (oracleWith base A)
        (List.replicate (towerLen k) true)} := by
    intro A hA
    push Not at hA
    rcases hA with ⟨N₀, hN₀⟩
    refine Set.mem_iUnion.mpr ⟨N₀, fun k hk hL => ?_⟩
    have hlen : N₀ ≤ (List.replicate (towerLen k) true).length := by
      simp only [List.length_replicate]
      exact le_trans hk (le_trans (Nat.le_add_right k 4) (add_four_le_towerLen k))
    exact hN₀ (List.replicate (towerLen k) true) hlen hL
  refine hasMeasureZero_mono hsub (hasMeasureZero_iUnion (fun N₀ => ?_))
  apply hasMeasureZero_of_prefix_cubes
  intro ε hε
  obtain ⟨T, hT⟩ := exists_half_pow_lt hε
  let N : Nat := 2 ^ (towerLen (N₀ + T) + 2)
  have hcoord_lt : ∀ (k : Nat), k < N₀ + T → ∀ (y : Word) (j : Nat),
      y.length = towerLen k → j < towerLen k →
      wordToNat (blockCoordWord base y j) < N := by
    intro k hk y j hylen hj
    have hbl := (blockCoordWord_length_bounds base y j).2
    have hlen_lt : (blockCoordWord base y j).length + 1 ≤ towerLen (N₀ + T) + 2 := by
      have h1 : 2 * towerLen k + 2 ≤ towerLen (k + 1) := two_mul_towerLen_add_two_le k
      have h2 : towerLen (k + 1) ≤ towerLen (N₀ + T) := towerLen_strictMono.monotone (by omega)
      omega
    have h1 := wordToNat_add_one_lt_pow_two (blockCoordWord base y j)
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hlen_lt
    dsimp only [N]; omega
  let badSlice (k : Nat) (f : Fin N → Bool) : Bool :=
    if hk : k < N₀ + T then
      decide (∀ i : Fin (2 ^ towerLen k), ∃ j : Fin (towerLen k),
        f ⟨wordToNat (blockCoordWord base (wordOfFin (towerLen k) i) j.val),
          hcoord_lt k hk (wordOfFin (towerLen k) i) j.val (wordOfFin_length _ _) j.isLt⟩ = true)
    else true
  let prefixBad (t : Nat) (f : Fin N → Bool) : Bool :=
    decide (∀ u < t, badSlice (N₀ + u) f = true)
  have hprefix_succ : ∀ t f, prefixBad (t + 1) f = (prefixBad t f && badSlice (N₀ + t) f) := by
    intro t f
    apply Bool.eq_iff_iff.mpr
    simp only [prefixBad, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨fun u hu => h u (by omega), h t (by omega)⟩
    · rintro ⟨h1, h2⟩ u hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · exact h1 u hlt
      · exact h2
  have hprefix_indep : ∀ (t s : Nat), t ≤ s → ∀ (f₁ f₂ : Fin N → Bool),
      (∀ idx : Fin N,
        (∀ p : Fin (2 ^ towerLen (N₀ + s)) × Fin (towerLen (N₀ + s)),
          idx.val ≠ wordToNat (blockCoordWord base (wordOfFin (towerLen (N₀ + s)) p.1) p.2.val)) →
        f₁ idx = f₂ idx) →
      prefixBad t f₁ = prefixBad t f₂ := by
    intro t
    induction t with
    | zero =>
        intro _ _ _ _ _
        simp [prefixBad]
    | succ t' ih =>
        intro s hts f₁ f₂ hfg
        rw [hprefix_succ, hprefix_succ]
        have hprev : prefixBad t' f₁ = prefixBad t' f₂ := ih s (by omega) f₁ f₂ hfg
        have hbad : badSlice (N₀ + t') f₁ = badSlice (N₀ + t') f₂ := by
          dsimp only [badSlice]
          split
          · rename_i hk
            have hiff :
                (∀ i : Fin (2 ^ towerLen (N₀ + t')), ∃ j : Fin (towerLen (N₀ + t')),
                  f₁ ⟨wordToNat (blockCoordWord base (wordOfFin (towerLen (N₀ + t')) i) j.val),
                    hcoord_lt (N₀ + t') hk _ _ (wordOfFin_length _ _) j.isLt⟩ = true) ↔
                (∀ i : Fin (2 ^ towerLen (N₀ + t')), ∃ j : Fin (towerLen (N₀ + t')),
                  f₂ ⟨wordToNat (blockCoordWord base (wordOfFin (towerLen (N₀ + t')) i) j.val),
                    hcoord_lt (N₀ + t') hk _ _ (wordOfFin_length _ _) j.isLt⟩ = true) := by
              have hpt : ∀ (i : Fin (2 ^ towerLen (N₀ + t'))) (j : Fin (towerLen (N₀ + t'))),
                  f₁ ⟨wordToNat (blockCoordWord base (wordOfFin (towerLen (N₀ + t')) i) j.val),
                    hcoord_lt (N₀ + t') hk _ _ (wordOfFin_length _ _) j.isLt⟩ =
                  f₂ ⟨wordToNat (blockCoordWord base (wordOfFin (towerLen (N₀ + t')) i) j.val),
                    hcoord_lt (N₀ + t') hk _ _ (wordOfFin_length _ _) j.isLt⟩ := by
                intro i j
                apply hfg
                intro p hEq
                have hw := (blockCoordWord_injective base (wordToNat_injective hEq)).1
                have hlen := congrArg List.length hw
                simp only [wordOfFin_length] at hlen
                have hne : towerLen (N₀ + t') < towerLen (N₀ + s) :=
                  towerLen_strictMono (by omega)
                omega
              constructor <;> intro h i <;> rcases h i with ⟨j, hj⟩ <;> refine ⟨j, ?_⟩
              · rw [← hpt i j]; exact hj
              · rw [hpt i j]; exact hj
            simp [hiff]
          · rfl
        rw [hprev, hbad]
  have hcard_le : ∀ t ≤ T,
      ((Finset.univ.filter (fun f : Fin N → Bool => prefixBad t f)).card : ℚ) / (2 : ℚ) ^ N ≤
        (1 / 2 : ℚ) ^ t := by
    intro t ht
    induction t with
    | zero =>
        have hcard : (Finset.univ.filter (fun f : Fin N → Bool => prefixBad 0 f)).card = 2 ^ N := by
          simp [prefixBad, Fintype.card_bool, Fintype.card_fin]
        rw [hcard]
        simp
    | succ t' ih =>
        have hlt : N₀ + t' < N₀ + T := by omega
        let n := towerLen (N₀ + t')
        let I : Fin (2 ^ n) × Fin n ↪ Fin N :=
          ⟨fun p => ⟨wordToNat (blockCoordWord base (wordOfFin n p.1) p.2.val),
              hcoord_lt (N₀ + t') hlt _ _ (wordOfFin_length _ _) p.2.isLt⟩, by
            intro p₁ p₂ h
            have h1 := blockCoordWord_injective base (wordToNat_injective (congrArg Fin.val h))
            exact Prod.ext (wordOfFin_injective n h1.1) (Fin.ext h1.2)⟩
        have hstep := card_filter_avoid_blocks (2 ^ n) I (prefixBad t')
          (fun f₁ f₂ hfg => hprefix_indep t' t' (le_refl t') f₁ f₂ (fun idx hnot =>
            hfg idx (fun p hEq => hnot p (congrArg Fin.val hEq))))
        have hfilt : Finset.univ.filter (fun f : Fin N → Bool =>
              prefixBad t' f && decide (∀ i : Fin (2 ^ n), ∃ k : Fin n, f (I (i, k)) = true)) =
            Finset.univ.filter (fun f : Fin N → Bool => prefixBad (t' + 1) f) := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hprefix_succ, badSlice, hlt,
            ↓reduceDIte, I, n]
          rfl
        rw [hfilt] at hstep
        have hstepQ :
            ((Finset.univ.filter (fun f : Fin N → Bool => prefixBad (t' + 1) f)).card : ℚ) *
              ((2 : ℚ) ^ n) ^ (2 ^ n) =
            ((Finset.univ.filter (fun f : Fin N → Bool => prefixBad t' f)).card : ℚ) *
              ((2 : ℚ) ^ n - 1) ^ (2 ^ n) := by
          have h1 : (1 : Nat) ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
          have hcast := congrArg (fun x : Nat => (x : ℚ)) hstep
          simpa [Nat.cast_sub h1] using hcast
        have hpow_le : (((2 : ℚ) ^ n - 1) / (2 : ℚ) ^ n) ^ (2 ^ n) ≤ 1 / 2 := by
          have hm : 2 ≤ 2 ^ n := by
            have h4 : 4 ≤ n := towerLen_ge_four (N₀ + t')
            have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have h := one_sub_inv_pow_le_half (2 ^ n) hm
          simpa using h
        have h2N : (0 : ℚ) < (2 : ℚ) ^ N := by positivity
        have h2n_pos : (0 : ℚ) < ((2 : ℚ) ^ n) ^ (2 ^ n) := by positivity
        have hratio :
            ((Finset.univ.filter (fun f : Fin N → Bool => prefixBad (t' + 1) f)).card : ℚ) /
              (2 : ℚ) ^ N =
            (((Finset.univ.filter (fun f : Fin N → Bool => prefixBad t' f)).card : ℚ) /
              (2 : ℚ) ^ N) *
              (((2 : ℚ) ^ n - 1) / (2 : ℚ) ^ n) ^ (2 ^ n) := by
          rw [div_pow]
          field_simp
          nlinarith
        rw [hratio, pow_succ]
        have hih := ih (by omega)
        have hnn : 0 ≤ ((Finset.univ.filter (fun f : Fin N → Bool => prefixBad t' f)).card : ℚ) /
            (2 : ℚ) ^ N := by positivity
        calc (((Finset.univ.filter (fun f : Fin N → Bool => prefixBad t' f)).card : ℚ) /
                (2 : ℚ) ^ N) * (((2 : ℚ) ^ n - 1) / (2 : ℚ) ^ n) ^ (2 ^ n)
            ≤ (((Finset.univ.filter (fun f : Fin N → Bool => prefixBad t' f)).card : ℚ) /
                (2 : ℚ) ^ N) * (1 / 2 : ℚ) := mul_le_mul_of_nonneg_left hpow_le hnn
          _ ≤ (1 / 2 : ℚ) ^ t' * (1 / 2 : ℚ) := mul_le_mul_of_nonneg_right hih (by positivity)
  refine ⟨N, Finset.univ.filter (fun f : Fin N → Bool => prefixBad T f), ?_, ?_⟩
  · intro A hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hall : ∀ t ≤ T, prefixBad t (oraclePrefix N A) = true := by
      intro t ht
      induction t with
      | zero => simp [prefixBad]
      | succ t' ih =>
          have hprev := ih (by omega)
          have hlt : N₀ + t' < N₀ + T := by omega
          rw [hprefix_succ]
          simp only [hprev, Bool.true_and, badSlice, hlt, ↓reduceDIte, decide_eq_true_eq]
          intro i
          by_contra hnone
          push Not at hnone
          have hmem : L_Kurtz (oracleWith base A) (List.replicate (towerLen (N₀ + t')) true) := by
            refine ⟨⟨N₀ + t', rfl⟩, wordOfFin (towerLen (N₀ + t')) i, ?_, ?_⟩
            · simp [wordOfFin_length]
            · intro j hj
              have hj' : j < towerLen (N₀ + t') := by simpa using hj
              have hf := hnone ⟨j, hj'⟩
              have hval : oraclePrefix N A
                  ⟨wordToNat (blockCoordWord base (wordOfFin (towerLen (N₀ + t')) i) j),
                    hcoord_lt (N₀ + t') hlt _ _ (wordOfFin_length _ _) hj'⟩ =
                  oracleWith base A (blockQuery (wordOfFin (towerLen (N₀ + t')) i) j) := by
                rw [oracleWith_blockQuery]
                change A (natToWord (wordToNat _)) = A _
                rw [natToWord_wordToNat]
              rw [hval] at hf
              exact Bool.eq_false_iff.mpr hf
          exact hA (N₀ + t') (by omega) hmem
    exact hall T (le_refl T)
  · exact lt_of_le_of_lt (hcard_le T (le_refl T)) hT

private theorem evalIter2_trace_prefix (A : Oracle) :
    ∀ k env s1 s2 vc a1 a2 tr0 v tr r,
      evalIter2 A k env s1 s2 vc a1 a2 tr0 = some (v, tr, r) →
      ∃ suf, tr = tr0 ++ suf := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
      intro env s1 s2 vc a1 a2 tr0 v tr r hev
      cases vc with
      | nil => simp [evalIter2] at hev; exact ⟨[], by simp [← hev.2.1]⟩
      | cons ch ct =>
          cases k with
          | zero => simp [evalIter2] at hev
          | succ k' =>
              simp only [evalIter2] at hev
              cases hs1 : evalTerm A k' _ s1 with
              | none => rw [hs1] at hev; cases hev
              | some rs1 =>
                  rcases rs1 with ⟨a1', tr1', ff1⟩
                  rw [hs1] at hev; dsimp only at hev
                  cases hs2 : evalTerm A (min ff1 k') _ s2 with
                  | none => rw [hs2] at hev; cases hev
                  | some rs2 =>
                      rcases rs2 with ⟨a2', tr2', ff2⟩
                      rw [hs2] at hev; dsimp only at hev
                      have hlt : min ff2 (min ff1 k') < k' + 1 :=
                        Nat.lt_succ_of_le (le_trans (Nat.min_le_right _ _)
                          (Nat.min_le_right _ _))
                      obtain ⟨suf, hsuf⟩ := ihk _ hlt _ _ _ _ _ _ _ _ _ _ hev
                      exact ⟨tr1' ++ tr2' ++ suf, by rw [hsuf]; simp⟩

/-- Exact prefix-escape characterization for deterministic `OracleTerm` and `evalIter2`
computations: if `A` and `A'` agree on every query satisfying `P q = true`, then two terminating
evaluations either stay inside `P` with identical outputs/traces/fuel or share the exact same
first query `q` escaping `P`. -/
private theorem evalTerm_and_iter_first_escape (A A' : Oracle) (P : Word → Bool)
    (hagree : ∀ q, P q = true → A q = A' q) :
    ∀ fuel : Nat,
      (∀ env t v₁ tr₁ r₁ v₂ tr₂ r₂,
        evalTerm A fuel env t = some (v₁, tr₁, r₁) →
        evalTerm A' fuel env t = some (v₂, tr₂, r₂) →
        ((∀ q ∈ tr₁, P q = true) ∧ v₁ = v₂ ∧ tr₁ = tr₂ ∧ r₁ = r₂) ∨
        ∃ pre q suf₁ suf₂, (∀ w ∈ pre, P w = true) ∧ P q = false ∧
          tr₁ = pre ++ q :: suf₁ ∧ tr₂ = pre ++ q :: suf₂) ∧
      (∀ env s1 s2 vc a1 a2 tr0 v₁ tr₁ r₁ v₂ tr₂ r₂,
        evalIter2 A fuel env s1 s2 vc a1 a2 tr0 = some (v₁, tr₁, r₁) →
        evalIter2 A' fuel env s1 s2 vc a1 a2 tr0 = some (v₂, tr₂, r₂) →
        (∀ w ∈ tr0, P w = true) →
        ((∀ q ∈ tr₁, P q = true) ∧ v₁ = v₂ ∧ tr₁ = tr₂ ∧ r₁ = r₂) ∨
        ∃ pre q suf₁ suf₂, (∀ w ∈ pre, P w = true) ∧ P q = false ∧
          tr₁ = pre ++ q :: suf₁ ∧ tr₂ = pre ++ q :: suf₂) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      have lift_left : ∀ {pre suf₁ suf₂ tail₁ tail₂ : List Word} {q : Word},
          (∀ w ∈ pre, P w = true) → P q = false →
          (∃ pre' q' s₁ s₂, (∀ w ∈ pre', P w = true) ∧ P q' = false ∧
            (pre ++ q :: suf₁) ++ tail₁ = pre' ++ q' :: s₁ ∧
            (pre ++ q :: suf₂) ++ tail₂ = pre' ++ q' :: s₂) := by
        intro pre suf₁ suf₂ tail₁ tail₂ q hpre hq
        exact ⟨pre, q, suf₁ ++ tail₁, suf₂ ++ tail₂, hpre, hq, by simp, by simp⟩
      have lift_right : ∀ {hd pre suf₁ suf₂ : List Word} {q : Word},
          (∀ w ∈ hd, P w = true) → (∀ w ∈ pre, P w = true) → P q = false →
          (∃ pre' q' s₁ s₂, (∀ w ∈ pre', P w = true) ∧ P q' = false ∧
            hd ++ (pre ++ q :: suf₁) = pre' ++ q' :: s₁ ∧
            hd ++ (pre ++ q :: suf₂) = pre' ++ q' :: s₂) := by
        intro hd pre suf₁ suf₂ q hhd hpre hq
        refine ⟨hd ++ pre, q, suf₁, suf₂, ?_, hq, by simp, by simp⟩
        intro w hw
        rcases List.mem_append.mp hw with hw1 | hw2
        · exact hhd w hw1
        · exact hpre w hw2
      constructor
      · intro env t v₁ tr₁ r₁ v₂ tr₂ r₂ h1 h2
        cases fuel with
        | zero => simp [evalTerm] at h1
        | succ f =>
            cases t with
            | var i =>
                simp only [evalTerm, Option.some.injEq, Prod.mk.injEq] at h1 h2
                exact Or.inl ⟨by simp [← h1.2.1], by rw [← h1.1, ← h2.1],
                  by rw [← h1.2.1, ← h2.2.1], by rw [← h1.2.2, ← h2.2.2]⟩
            | constWord w =>
                simp only [evalTerm, Option.some.injEq, Prod.mk.injEq] at h1 h2
                exact Or.inl ⟨by simp [← h1.2.1], by rw [← h1.1, ← h2.1],
                  by rw [← h1.2.1, ← h2.2.1], by rw [← h1.2.2, ← h2.2.2]⟩
            | consBit b e =>
                simp only [evalTerm] at h1 h2
                cases he1 : evalTerm A f env e with
                | none => rw [he1] at h1; cases h1
                | some res1 =>
                    rcases res1 with ⟨w₁, t₁, f₁⟩
                    rw [he1] at h1; cases h1
                    cases he2 : evalTerm A' f env e with
                    | none => rw [he2] at h2; cases h2
                    | some res2 =>
                        rcases res2 with ⟨w₂, t₂, f₂⟩
                        rw [he2] at h2; cases h2
                        rcases (ih f (Nat.lt_succ_self f)).1 env e _ _ _ _ _ _ he1 he2 with
                          ⟨hP, rfl, rfl, rfl⟩ | ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
                        · exact Or.inl ⟨hP, rfl, rfl, rfl⟩
                        · exact Or.inr ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
            | tailWord e =>
                simp only [evalTerm] at h1 h2
                cases he1 : evalTerm A f env e with
                | none => rw [he1] at h1; cases h1
                | some res1 =>
                    rcases res1 with ⟨w₁, t₁, f₁⟩
                    rw [he1] at h1; cases h1
                    cases he2 : evalTerm A' f env e with
                    | none => rw [he2] at h2; cases h2
                    | some res2 =>
                        rcases res2 with ⟨w₂, t₂, f₂⟩
                        rw [he2] at h2; cases h2
                        rcases (ih f (Nat.lt_succ_self f)).1 env e _ _ _ _ _ _ he1 he2 with
                          ⟨hP, rfl, rfl, rfl⟩ | ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
                        · exact Or.inl ⟨hP, rfl, rfl, rfl⟩
                        · exact Or.inr ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
            | headWord e =>
                simp only [evalTerm] at h1 h2
                cases he1 : evalTerm A f env e with
                | none => rw [he1] at h1; cases h1
                | some res1 =>
                    rcases res1 with ⟨w₁, t₁, f₁⟩
                    rw [he1] at h1; cases h1
                    cases he2 : evalTerm A' f env e with
                    | none => rw [he2] at h2; cases h2
                    | some res2 =>
                        rcases res2 with ⟨w₂, t₂, f₂⟩
                        rw [he2] at h2; cases h2
                        rcases (ih f (Nat.lt_succ_self f)).1 env e _ _ _ _ _ _ he1 he2 with
                          ⟨hP, rfl, rfl, rfl⟩ | ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
                        · exact Or.inl ⟨hP, rfl, rfl, rfl⟩
                        · exact Or.inr ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
            | query e =>
                simp only [evalTerm] at h1 h2
                cases he1 : evalTerm A f env e with
                | none => rw [he1] at h1; cases h1
                | some res1 =>
                    rcases res1 with ⟨q₁, t₁, f₁⟩
                    rw [he1] at h1; cases h1
                    cases he2 : evalTerm A' f env e with
                    | none => rw [he2] at h2; cases h2
                    | some res2 =>
                        rcases res2 with ⟨q₂, t₂, f₂⟩
                        rw [he2] at h2; cases h2
                        rcases (ih f (Nat.lt_succ_self f)).1 env e _ _ _ _ _ _ he1 he2 with
                          ⟨hP, rfl, rfl, rfl⟩ | ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
                        · cases hPq : P q₁ with
                          | true =>
                              refine Or.inl ⟨?_, by rw [hagree q₁ hPq], rfl, rfl⟩
                              intro w hw
                              rcases List.mem_append.mp hw with hw1 | hw2
                              · exact hP w hw1
                              · rw [List.mem_singleton.mp hw2]; exact hPq
                          | false =>
                              exact Or.inr ⟨t₁, q₁, [], [], hP, hPq, rfl, rfl⟩
                        · exact Or.inr (lift_left hpre hq)
            | repFalse p e =>
                simp only [evalTerm] at h1 h2
                cases he1 : evalTerm A f env e with
                | none => rw [he1] at h1; cases h1
                | some res1 =>
                    rcases res1 with ⟨w₁, t₁, f₁⟩
                    rw [he1] at h1; dsimp only at h1
                    cases he2 : evalTerm A' f env e with
                    | none => rw [he2] at h2; cases h2
                    | some res2 =>
                        rcases res2 with ⟨w₂, t₂, f₂⟩
                        rw [he2] at h2; dsimp only at h2
                        split at h1 <;> (try cases h1)
                        split at h2 <;> (try cases h2)
                        rcases (ih f (Nat.lt_succ_self f)).1 env e _ _ _ _ _ _ he1 he2 with
                          ⟨hP, rfl, rfl, rfl⟩ | ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
                        · exact Or.inl ⟨hP, rfl, rfl, rfl⟩
                        · exact Or.inr ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
            | eqWord e₁ e₂ =>
                simp only [evalTerm] at h1 h2
                cases ha1 : evalTerm A f env e₁ with
                | none => rw [ha1] at h1; cases h1
                | some res1 =>
                    rcases res1 with ⟨w₁, t₁, f₁⟩
                    rw [ha1] at h1; dsimp only at h1
                    cases hb1 : evalTerm A (min f₁ f) env e₂ with
                    | none => rw [hb1] at h1; cases h1
                    | some res1' =>
                        rcases res1' with ⟨w₁', t₁', f₁'⟩
                        rw [hb1] at h1; cases h1
                        cases ha2 : evalTerm A' f env e₁ with
                        | none => rw [ha2] at h2; cases h2
                        | some res2 =>
                            rcases res2 with ⟨w₂, t₂, f₂⟩
                            rw [ha2] at h2; dsimp only at h2
                            cases hb2 : evalTerm A' (min f₂ f) env e₂ with
                            | none => rw [hb2] at h2; cases h2
                            | some res2' =>
                                rcases res2' with ⟨w₂', t₂', f₂'⟩
                                rw [hb2] at h2; cases h2
                                rcases (ih f (Nat.lt_succ_self f)).1 env e₁ _ _ _ _ _ _ ha1 ha2 with
                                  ⟨hPa, rfl, rfl, rfl⟩ | ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
                                · have hlt : min f₁ f < f + 1 := Nat.lt_succ_of_le (Nat.min_le_right _ _)
                                  rcases (ih _ hlt).1 env e₂ _ _ _ _ _ _ hb1 hb2 with
                                    ⟨hPb, rfl, rfl, rfl⟩ | ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
                                  · refine Or.inl ⟨fun w hw => ?_, rfl, rfl, rfl⟩
                                    rcases List.mem_append.mp hw with hw1 | hw2
                                    · exact hPa w hw1
                                    · exact hPb w hw2
                                  · exact Or.inr (lift_right hPa hpre hq)
                                · exact Or.inr (lift_left hpre hq)
            | ite c t e =>
                simp only [evalTerm] at h1 h2
                cases ha1 : evalTerm A f env c with
                | none => rw [ha1] at h1; cases h1
                | some res1 =>
                    rcases res1 with ⟨vc₁, tc₁, fc₁⟩
                    rw [ha1] at h1; dsimp only at h1
                    cases hb1 : evalTerm A (min fc₁ f) env (if vc₁.isEmpty then e else t) with
                    | none => rw [hb1] at h1; cases h1
                    | some res1' =>
                        rcases res1' with ⟨w₁', t₁', f₁'⟩
                        rw [hb1] at h1; cases h1
                        cases ha2 : evalTerm A' f env c with
                        | none => rw [ha2] at h2; cases h2
                        | some res2 =>
                            rcases res2 with ⟨vc₂, tc₂, fc₂⟩
                            rw [ha2] at h2; dsimp only at h2
                            cases hb2 : evalTerm A' (min fc₂ f) env (if vc₂.isEmpty then e else t) with
                            | none => rw [hb2] at h2; cases h2
                            | some res2' =>
                                rcases res2' with ⟨w₂', t₂', f₂'⟩
                                rw [hb2] at h2; cases h2
                                rcases (ih f (Nat.lt_succ_self f)).1 env c _ _ _ _ _ _ ha1 ha2 with
                                  ⟨hPa, rfl, rfl, rfl⟩ | ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
                                · have hlt : min fc₁ f < f + 1 := Nat.lt_succ_of_le (Nat.min_le_right _ _)
                                  rcases (ih _ hlt).1 env _ _ _ _ _ _ _ hb1 hb2 with
                                    ⟨hPb, rfl, rfl, rfl⟩ | ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
                                  · refine Or.inl ⟨fun w hw => ?_, rfl, rfl, rfl⟩
                                    rcases List.mem_append.mp hw with hw1 | hw2
                                    · exact hPa w hw1
                                    · exact hPb w hw2
                                  · exact Or.inr (lift_right hPa hpre hq)
                                · exact Or.inr (lift_left hpre hq)
            | letIn e₁ e₂ =>
                simp only [evalTerm] at h1 h2
                cases ha1 : evalTerm A f env e₁ with
                | none => rw [ha1] at h1; cases h1
                | some res1 =>
                    rcases res1 with ⟨w₁, t₁, f₁⟩
                    rw [ha1] at h1; dsimp only at h1
                    cases hb1 : evalTerm A (min f₁ f) (w₁ :: env) e₂ with
                    | none => rw [hb1] at h1; cases h1
                    | some res1' =>
                        rcases res1' with ⟨w₁', t₁', f₁'⟩
                        rw [hb1] at h1; cases h1
                        cases ha2 : evalTerm A' f env e₁ with
                        | none => rw [ha2] at h2; cases h2
                        | some res2 =>
                            rcases res2 with ⟨w₂, t₂, f₂⟩
                            rw [ha2] at h2; dsimp only at h2
                            cases hb2 : evalTerm A' (min f₂ f) (w₂ :: env) e₂ with
                            | none => rw [hb2] at h2; cases h2
                            | some res2' =>
                                rcases res2' with ⟨w₂', t₂', f₂'⟩
                                rw [hb2] at h2; cases h2
                                rcases (ih f (Nat.lt_succ_self f)).1 env e₁ _ _ _ _ _ _ ha1 ha2 with
                                  ⟨hPa, rfl, rfl, rfl⟩ | ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
                                · have hlt : min f₁ f < f + 1 := Nat.lt_succ_of_le (Nat.min_le_right _ _)
                                  rcases (ih _ hlt).1 (w₁ :: env) e₂ _ _ _ _ _ _ hb1 hb2 with
                                    ⟨hPb, rfl, rfl, rfl⟩ | ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
                                  · refine Or.inl ⟨fun w hw => ?_, rfl, rfl, rfl⟩
                                    rcases List.mem_append.mp hw with hw1 | hw2
                                    · exact hPa w hw1
                                    · exact hPb w hw2
                                  · exact Or.inr (lift_right hPa hpre hq)
                                · exact Or.inr (lift_left hpre hq)
            | call2 e₁ e₂ sub =>
                simp only [evalTerm] at h1 h2
                cases ha1 : evalTerm A f env e₁ with
                | none => rw [ha1] at h1; cases h1
                | some res1 =>
                    rcases res1 with ⟨u₁, t₁, f₁⟩
                    rw [ha1] at h1; dsimp only at h1
                    cases hb1 : evalTerm A (min f₁ f) env e₂ with
                    | none => rw [hb1] at h1; cases h1
                    | some res1' =>
                        rcases res1' with ⟨u₁', t₁', f₁'⟩
                        rw [hb1] at h1; dsimp only at h1
                        cases hc1 : evalTerm A (min f₁' (min f₁ f)) [u₁, u₁'] sub with
                        | none => rw [hc1] at h1; cases h1
                        | some res1'' =>
                            rcases res1'' with ⟨w₁, t₁'', f₁''⟩
                            rw [hc1] at h1; cases h1
                            cases ha2 : evalTerm A' f env e₁ with
                            | none => rw [ha2] at h2; cases h2
                            | some res2 =>
                                rcases res2 with ⟨u₂, t₂, f₂⟩
                                rw [ha2] at h2; dsimp only at h2
                                cases hb2 : evalTerm A' (min f₂ f) env e₂ with
                                | none => rw [hb2] at h2; cases h2
                                | some res2' =>
                                    rcases res2' with ⟨u₂', t₂', f₂'⟩
                                    rw [hb2] at h2; dsimp only at h2
                                    cases hc2 : evalTerm A' (min f₂' (min f₂ f)) [u₂, u₂'] sub with
                                    | none => rw [hc2] at h2; cases h2
                                    | some res2'' =>
                                        rcases res2'' with ⟨w₂, t₂'', f₂''⟩
                                        rw [hc2] at h2; cases h2
                                        rcases (ih f (Nat.lt_succ_self f)).1 env e₁ _ _ _ _ _ _
                                          ha1 ha2 with
                                          ⟨hPa, rfl, rfl, rfl⟩ | ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
                                        · have hlt1 : min f₁ f < f + 1 :=
                                            Nat.lt_succ_of_le (Nat.min_le_right _ _)
                                          rcases (ih _ hlt1).1 env e₂ _ _ _ _ _ _ hb1 hb2 with
                                            ⟨hPb, rfl, rfl, rfl⟩ |
                                            ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
                                          · have hlt2 : min f₁' (min f₁ f) < f + 1 :=
                                              Nat.lt_succ_of_le (le_trans (Nat.min_le_right _ _)
                                                (Nat.min_le_right _ _))
                                            have hPab : ∀ w ∈ t₁ ++ t₁', P w = true := by
                                              intro w hw
                                              rcases List.mem_append.mp hw with hw1 | hw2
                                              · exact hPa w hw1
                                              · exact hPb w hw2
                                            rcases (ih _ hlt2).1 [u₁, u₁'] sub _ _ _ _ _ _
                                              hc1 hc2 with
                                              ⟨hPc, rfl, rfl, rfl⟩ |
                                              ⟨pre, q, s₁, s₂, hpre, hq, rfl, rfl⟩
                                            · refine Or.inl ⟨fun w hw => ?_, rfl, rfl, rfl⟩
                                              rcases List.mem_append.mp hw with hw1 | hw2
                                              · exact hPab w hw1
                                              · exact hPc w hw2
                                            · exact Or.inr (lift_right hPab hpre hq)
                                          · refine Or.inr ⟨t₁ ++ pre, q, s₁ ++ t₁'', s₂ ++ t₂'',
                                              ?_, hq, by simp, by simp⟩
                                            intro w hw
                                            rcases List.mem_append.mp hw with hw1 | hw2
                                            · exact hPa w hw1
                                            · exact hpre w hw2
                                        · exact Or.inr ⟨pre, q, s₁ ++ t₁' ++ t₁'',
                                            s₂ ++ t₂' ++ t₂'', hpre, hq, by simp, by simp⟩
            | iter2 cnt i1 i2 s1 s2 =>
                simp only [evalTerm] at h1 h2
                cases ha1 : evalTerm A f env cnt with
                | none => rw [ha1] at h1; cases h1
                | some res1 =>
                    rcases res1 with ⟨vc₁, tc₁, fc₁⟩
                    rw [ha1] at h1; dsimp only at h1
                    cases hb1 : evalTerm A (min fc₁ f) env i1 with
                    | none => rw [hb1] at h1; cases h1
                    | some res1' =>
                        rcases res1' with ⟨u₁, t₁, f₁⟩
                        rw [hb1] at h1; dsimp only at h1
                        cases hc1 : evalTerm A (min f₁ (min fc₁ f)) env i2 with
                        | none => rw [hc1] at h1; cases h1
                        | some res1'' =>
                            rcases res1'' with ⟨u₁', t₁', f₁'⟩
                            rw [hc1] at h1; dsimp only at h1
                            cases ha2 : evalTerm A' f env cnt with
                            | none => rw [ha2] at h2; cases h2
                            | some res2 =>
                                rcases res2 with ⟨vc₂, tc₂, fc₂⟩
                                rw [ha2] at h2; dsimp only at h2
                                cases hb2 : evalTerm A' (min fc₂ f) env i1 with
                                | none => rw [hb2] at h2; cases h2
                                | some res2' =>
                                    rcases res2' with ⟨u₂, t₂, f₂⟩
                                    rw [hb2] at h2; dsimp only at h2
                                    cases hc2 : evalTerm A' (min f₂ (min fc₂ f)) env i2 with
                                    | none => rw [hc2] at h2; cases h2
                                    | some res2'' =>
                                        rcases res2'' with ⟨u₂', t₂', f₂'⟩
                                        rw [hc2] at h2; dsimp only at h2
                                        obtain ⟨suf1, hsuf1⟩ :=
                                          evalIter2_trace_prefix A _ _ _ _ _ _ _ _ _ _ _ h1
                                        obtain ⟨suf2, hsuf2⟩ :=
                                          evalIter2_trace_prefix A' _ _ _ _ _ _ _ _ _ _ _ h2
                                        rcases (ih f (Nat.lt_succ_self f)).1 env cnt _ _ _ _ _ _
                                          ha1 ha2 with
                                          ⟨hPa, rfl, rfl, rfl⟩ | ⟨pre, q, p₁, p₂, hpre, hq, rfl, rfl⟩
                                        · have hlt1 : min fc₁ f < f + 1 :=
                                            Nat.lt_succ_of_le (Nat.min_le_right _ _)
                                          rcases (ih _ hlt1).1 env i1 _ _ _ _ _ _ hb1 hb2 with
                                            ⟨hPb, rfl, rfl, rfl⟩ |
                                            ⟨pre, q, p₁, p₂, hpre, hq, rfl, rfl⟩
                                          · have hlt2 : min f₁ (min fc₁ f) < f + 1 :=
                                              Nat.lt_succ_of_le (le_trans (Nat.min_le_right _ _)
                                                (Nat.min_le_right _ _))
                                            rcases (ih _ hlt2).1 env i2 _ _ _ _ _ _ hc1 hc2 with
                                              ⟨hPc, rfl, rfl, rfl⟩ |
                                              ⟨pre, q, p₁, p₂, hpre, hq, rfl, rfl⟩
                                            · have hlt3 : min f₁' (min f₁ (min fc₁ f)) < f + 1 :=
                                                Nat.lt_succ_of_le (le_trans (Nat.min_le_right _ _)
                                                  (le_trans (Nat.min_le_right _ _)
                                                    (Nat.min_le_right _ _)))
                                              have hP0 : ∀ w ∈ tc₁ ++ t₁ ++ t₁', P w = true := by
                                                intro w hw
                                                rcases List.mem_append.mp hw with hw12 | hw3
                                                · rcases List.mem_append.mp hw12 with hw1 | hw2
                                                  · exact hPa w hw1
                                                  · exact hPb w hw2
                                                · exact hPc w hw3
                                              exact (ih _ hlt3).2 env s1 s2 vc₁ u₁ u₁'
                                                (tc₁ ++ t₁ ++ t₁') _ _ _ _ _ _ h1 h2 hP0
                                            · rw [hsuf1, hsuf2]
                                              have hPab : ∀ w ∈ tc₁ ++ t₁, P w = true := by
                                                intro w hw
                                                rcases List.mem_append.mp hw with hw1 | hw2
                                                · exact hPa w hw1
                                                · exact hPb w hw2
                                              refine Or.inr ⟨(tc₁ ++ t₁) ++ pre, q, p₁ ++ suf1,
                                                p₂ ++ suf2, ?_, hq, by simp, by simp⟩
                                              intro w hw
                                              rcases List.mem_append.mp hw with hw1 | hw2
                                              · exact hPab w hw1
                                              · exact hpre w hw2
                                          · rw [hsuf1, hsuf2]
                                            refine Or.inr ⟨tc₁ ++ pre, q, p₁ ++ t₁' ++ suf1,
                                              p₂ ++ t₂' ++ suf2, ?_, hq, by simp, by simp⟩
                                            intro w hw
                                            rcases List.mem_append.mp hw with hw1 | hw2
                                            · exact hPa w hw1
                                            · exact hpre w hw2
                                        · rw [hsuf1, hsuf2]
                                          exact Or.inr ⟨pre, q, p₁ ++ t₁ ++ t₁' ++ suf1,
                                            p₂ ++ t₂ ++ t₂' ++ suf2, hpre, hq, by simp, by simp⟩
      · intro env s1 s2 vc a1 a2 tr0 v₁ tr₁ r₁ v₂ tr₂ r₂ h1 h2 hP0
        cases vc with
        | nil =>
            simp only [evalIter2, Option.some.injEq, Prod.mk.injEq] at h1 h2
            exact Or.inl ⟨by rw [← h1.2.1]; exact hP0, by rw [← h1.1, ← h2.1],
              by rw [← h1.2.1, ← h2.2.1], by rw [← h1.2.2, ← h2.2.2]⟩
        | cons b vc' =>
            cases fuel with
            | zero => simp [evalIter2] at h1
            | succ f =>
                simp only [evalIter2] at h1 h2
                cases ha1 : evalTerm A f (a1 :: a2 :: (b :: vc') :: env) s1 with
                | none => rw [ha1] at h1; cases h1
                | some res1 =>
                    rcases res1 with ⟨a1', t1, f1⟩
                    rw [ha1] at h1; dsimp only at h1
                    cases hb1 : evalTerm A (min f1 f) (a1 :: a2 :: (b :: vc') :: env) s2 with
                    | none => rw [hb1] at h1; cases h1
                    | some res1' =>
                        rcases res1' with ⟨a2', t2, f2⟩
                        rw [hb1] at h1; dsimp only at h1
                        cases ha2 : evalTerm A' f (a1 :: a2 :: (b :: vc') :: env) s1 with
                        | none => rw [ha2] at h2; cases h2
                        | some res2 =>
                            rcases res2 with ⟨a1'', t1', f1'⟩
                            rw [ha2] at h2; dsimp only at h2
                            cases hb2 : evalTerm A' (min f1' f) (a1 :: a2 :: (b :: vc') :: env) s2 with
                            | none => rw [hb2] at h2; cases h2
                            | some res2' =>
                                rcases res2' with ⟨a2'', t2', f2'⟩
                                rw [hb2] at h2; dsimp only at h2
                                obtain ⟨suf1, hsuf1⟩ :=
                                  evalIter2_trace_prefix A _ _ _ _ _ _ _ _ _ _ _ h1
                                obtain ⟨suf2, hsuf2⟩ :=
                                  evalIter2_trace_prefix A' _ _ _ _ _ _ _ _ _ _ _ h2
                                rcases (ih f (Nat.lt_succ_self f)).1 _ s1 _ _ _ _ _ _ ha1 ha2 with
                                  ⟨hPa, rfl, rfl, rfl⟩ | ⟨pre, q, p₁, p₂, hpre, hq, rfl, rfl⟩
                                · have hlt1 : min f1 f < f + 1 :=
                                    Nat.lt_succ_of_le (Nat.min_le_right _ _)
                                  rcases (ih _ hlt1).1 _ s2 _ _ _ _ _ _ hb1 hb2 with
                                    ⟨hPb, rfl, rfl, rfl⟩ | ⟨pre, q, p₁, p₂, hpre, hq, rfl, rfl⟩
                                  · have hlt2 : min f2 (min f1 f) < f + 1 :=
                                      Nat.lt_succ_of_le (le_trans (Nat.min_le_right _ _)
                                        (Nat.min_le_right _ _))
                                    have hPnext : ∀ w ∈ tr0 ++ t1 ++ t2, P w = true := by
                                      intro w hw
                                      rcases List.mem_append.mp hw with hw12 | hw3
                                      · rcases List.mem_append.mp hw12 with hw1 | hw2
                                        · exact hP0 w hw1
                                        · exact hPa w hw2
                                      · exact hPb w hw3
                                    exact (ih _ hlt2).2 env s1 s2 vc' a1' a2' (tr0 ++ t1 ++ t2)
                                      _ _ _ _ _ _ h1 h2 hPnext
                                  · rw [hsuf1, hsuf2]
                                    refine Or.inr ⟨(tr0 ++ t1) ++ pre, q, p₁ ++ suf1, p₂ ++ suf2,
                                      ?_, hq, by simp, by simp⟩
                                    intro w hw
                                    rcases List.mem_append.mp hw with hw12 | hw3
                                    · rcases List.mem_append.mp hw12 with hw1 | hw2
                                      · exact hP0 w hw1
                                      · exact hPa w hw2
                                    · exact hpre w hw3
                                · rw [hsuf1, hsuf2]
                                  refine Or.inr ⟨tr0 ++ pre, q, p₁ ++ t2 ++ suf1, p₂ ++ t2' ++ suf2,
                                    ?_, hq, by simp, by simp⟩
                                  intro w hw
                                  rcases List.mem_append.mp hw with hw1 | hw2
                                  · exact hP0 w hw1
                                  · exact hpre w hw2

/-- First-escape lemma for `evalTerm`: if `A` and `A'` agree on every query where `P q = true`,
then two terminating runs either agree completely with all queries inside `P`, or share the exact
same first escaping query `q` (`P q = false`). -/
theorem evalTerm_first_escape {A A' : Oracle} {P : Word → Bool}
    (hagree : ∀ q, P q = true → A q = A' q)
    {fuel : Nat} {env : List Word} {t : OracleTerm}
    {v₁ : Word} {tr₁ : List Word} {r₁ : Nat}
    {v₂ : Word} {tr₂ : List Word} {r₂ : Nat}
    (h1 : evalTerm A fuel env t = some (v₁, tr₁, r₁))
    (h2 : evalTerm A' fuel env t = some (v₂, tr₂, r₂)) :
    ((∀ q ∈ tr₁, P q = true) ∧ v₁ = v₂ ∧ tr₁ = tr₂ ∧ r₁ = r₂) ∨
    ∃ pre q suf₁ suf₂, (∀ w ∈ pre, P w = true) ∧ P q = false ∧
      tr₁ = pre ++ q :: suf₁ ∧ tr₂ = pre ++ q :: suf₂ :=
  (evalTerm_and_iter_first_escape A A' P hagree fuel).1 env t v₁ tr₁ r₁ v₂ tr₂ r₂ h1 h2

/-!
## Section 2: Block-Revealing Decision Trees and Exact Fiber Counting
-/

/-- Truth-table assignment to all `2 ^ n` blocks of length `n` in a single tower slice. -/
abbrev BlockMap (n : Nat) : Type := Fin (2 ^ n) → Fin n → Bool

/-- Predicate asserting that a slice assignment contains at least one all-`false` block. -/
abbrev hasZeroBlock {n : Nat} (β : BlockMap n) : Prop :=
  ∃ y : Fin (2 ^ n), ∀ j : Fin n, β y j = false

/-- Decidable `Bool` test for `hasZeroBlock`. -/
def hasZeroBlockBool {n : Nat} (β : BlockMap n) : Bool :=
  decide (hasZeroBlock β)

/-- Block-revealing decision tree of depth at most `d` over `2 ^ n` blocks of `n` bits each. -/
inductive BlockTree (n : Nat) : Nat → Type where
  -- Terminal decision returning acceptance bit `accept`.
  | leaf {d : Nat} (accept : Bool) : BlockTree n d
  -- Reveal the entire `n`-bit block `y` and branch on its `n`-bit outcome.
  | branch {d : Nat} (y : Fin (2 ^ n)) (next : (Fin n → Bool) → BlockTree n d) :
      BlockTree n (d + 1)

/-- Evaluate a `BlockTree` on a slice assignment `β`. -/
def BlockTree.eval {n : Nat} : ∀ {d : Nat}, BlockTree n d → BlockMap n → Bool
  | _, .leaf b, _ => b
  | _, .branch y next, β => (next (β y)).eval β

/-- Whether a `BlockTree` reveals an all-`false` block along its execution path on `β`. -/
def BlockTree.hitZero {n : Nat} : ∀ {d : Nat}, BlockTree n d → BlockMap n → Bool
  | _, .leaf _, _ => false
  | _, .branch y next, β => decide (∀ j : Fin n, β y j = false) || (next (β y)).hitZero β

/-- Freshness invariant: every branch node reveals a block not yet in the revealed set `R`. -/
def BlockTree.Fresh {n : Nat} : ∀ {d : Nat}, Finset (Fin (2 ^ n)) → BlockTree n d → Prop
  | _, _, .leaf _ => True
  | _, R, .branch y next => y ∉ R ∧ ∀ v : Fin n → Bool, (next v).Fresh (insert y R)

/-- All slice assignments agreeing with `α` on the revealed block set `R`. -/
def freeBlockSet {n : Nat} (R : Finset (Fin (2 ^ n))) (α : BlockMap n) : Finset (BlockMap n) :=
  Finset.univ.filter (fun β => ∀ y ∈ R, β y = α y)

/-- Partitioning a filtered `freeBlockSet R α` along a fresh block `y ∉ R` sums over all
`u : Fin n → Bool` fibers. -/
theorem card_filter_freeBlockSet_split {n : Nat} {R : Finset (Fin (2 ^ n))} {α : BlockMap n}
    {y : Fin (2 ^ n)} (hy : y ∉ R) (Q : BlockMap n → Prop) [DecidablePred Q] :
    ((freeBlockSet R α).filter Q).card =
    ∑ u : Fin n → Bool, ((freeBlockSet (insert y R) (Function.update α y u)).filter Q).card := by
  have hbiUnion : (freeBlockSet R α).filter Q =
      Finset.univ.biUnion (fun u : Fin n → Bool =>
        (freeBlockSet (insert y R) (Function.update α y u)).filter Q) := by
    ext β
    simp only [freeBlockSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_insert]
    exact ⟨fun ⟨hβ, hQ⟩ => ⟨β y, ⟨fun z hz => by
        rcases hz with rfl | hzR
        · simp
        · have hzy : z ≠ y := fun h => hy (h ▸ hzR); simp [Function.update, hzy, hβ z hzR], hQ⟩⟩,
      fun ⟨_, hu, hQ⟩ => ⟨fun z hzR => by
        have hzy : z ≠ y := fun h => hy (h ▸ hzR)
        simpa [Function.update, hzy] using hu z (Or.inr hzR), hQ⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n → Bool)))
      (fun u : Fin n → Bool => (freeBlockSet (insert y R) (Function.update α y u)).filter Q) := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro β h1 h2
    simp only [freeBlockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at h1 h2
    have hu1 := h1.1 y (Or.inl rfl); have hu2 := h2.1 y (Or.inl rfl); simp at hu1 hu2
    exact hne (hu1.symm.trans hu2)
  rw [hbiUnion, Finset.card_biUnion hdisj]

/-- Partitioning `freeBlockSet R α` along a fresh block `y ∉ R` decomposes it into `2 ^ n`
disjoint fibers of equal cardinality. -/
theorem card_freeBlockSet_insert {n : Nat} {R : Finset (Fin (2 ^ n))} {α : BlockMap n}
    {y : Fin (2 ^ n)} (hy : y ∉ R) (v : Fin n → Bool) :
    (freeBlockSet (insert y R) (Function.update α y v)).card * 2 ^ n =
    (freeBlockSet R α).card := by
  have hfiber_eq : ∀ u : Fin n → Bool,
      (freeBlockSet (insert y R) (Function.update α y u)).card =
      (freeBlockSet (insert y R) (Function.update α y v)).card := fun u => by
    refine Finset.card_bij (fun β _ => Function.update β y v) ?_ ?_ ?_
    · intro β hβ
      simp only [freeBlockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hβ ⊢
      intro z hz
      rcases hz with rfl | hzR
      · simp
      · have hzy : z ≠ y := fun h => hy (h ▸ hzR)
        simpa [Function.update, hzy] using hβ z (Or.inr hzR)
    · intro β₁ hβ₁ β₂ hβ₂ heq
      simp only [freeBlockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hβ₁ hβ₂
      funext z
      by_cases hzy : z = y
      · subst hzy; have h1 := hβ₁ z (Or.inl rfl); have h2 := hβ₂ z (Or.inl rfl); simp at h1 h2; rw [h1, h2]
      · simpa [Function.update, hzy] using congrFun heq z
    · intro β hβ
      simp only [freeBlockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hβ ⊢
      refine ⟨Function.update β y u, fun z hz => ?_, funext fun z => ?_⟩
      · rcases hz with rfl | hzR
        · simp
        · have hzy : z ≠ y := fun h => hy (h ▸ hzR)
          simpa [Function.update, hzy] using hβ z (Or.inr hzR)
      · by_cases hzy : z = y
        · subst hzy; simpa using (hβ z (Or.inl rfl)).symm
        · simp [Function.update, hzy]
  have hsplit := card_filter_freeBlockSet_split (α := α) hy (fun _ => True)
  simp only [Finset.filter_true] at hsplit
  rw [hsplit, Finset.sum_congr rfl (fun u _ => hfiber_eq u), Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Exact zero-free count inside `freeBlockSet R α`: if every already-revealed block `y ∈ R`
contains at least one `true` bit, then the zero-free fraction is `((2 ^ n - 1) / 2 ^ n) ^ m`,
where `m = 2 ^ n - R.card`. -/
theorem card_zeroFree_freeBlockSet {n : Nat} :
    ∀ (m : Nat) (R : Finset (Fin (2 ^ n))) (α : BlockMap n),
      (Finset.univ \ R).card = m →
      (∀ y ∈ R, ∃ j : Fin n, α y j = true) →
      ((freeBlockSet R α).filter (fun β => ¬ hasZeroBlock β)).card * (2 ^ n) ^ m =
      (freeBlockSet R α).card * (2 ^ n - 1) ^ m := by
  intro m
  induction m with
  | zero =>
      intro R α hcard hR
      have hRuniv : R = Finset.univ := by
        have hempty : Finset.univ \ R = ∅ := Finset.card_eq_zero.mp hcard
        ext y
        simp only [Finset.mem_univ, iff_true]
        by_contra hny
        have : y ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hny⟩
        rw [hempty] at this
        exact Finset.notMem_empty y this
      have hfilt : (freeBlockSet R α).filter (fun β => ¬ hasZeroBlock β) = freeBlockSet R α := by
        rw [Finset.filter_eq_self]
        intro β hβ hzero
        rcases hzero with ⟨y, hy⟩
        have hyR : y ∈ R := by rw [hRuniv]; exact Finset.mem_univ y
        rcases hR y hyR with ⟨j, hj⟩
        have hβy : β y = α y := (Finset.mem_filter.mp hβ).2 y hyR
        have := hy j
        rw [hβy, hj] at this
        cases this
      rw [hfilt]
      simp
  | succ m' ih =>
      intro R α hcard hR
      have hne : (Finset.univ \ R).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨y, hy⟩
      have hyR : y ∉ R := (Finset.mem_sdiff.mp hy).2
      have hcard' : (Finset.univ \ insert y R).card = m' := by
        have h1 : Finset.univ \ insert y R = (Finset.univ \ R).erase y := by
          ext z; simp [Finset.mem_sdiff, Finset.mem_erase]
        rw [h1, Finset.card_erase_of_mem hy, hcard]; omega
      rw [card_filter_freeBlockSet_split hyR]
      let z0 : Fin n → Bool := fun _ => false
      have hzero_fiber : ((freeBlockSet (insert y R) (Function.update α y z0)).filter
          (fun β => ¬ hasZeroBlock β)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro β hβ hnot
        apply hnot
        refine ⟨y, fun j => ?_⟩
        have hβy := (Finset.mem_filter.mp hβ).2 y (Finset.mem_insert_self y R)
        simp [z0] at hβy
        exact congrFun hβy j
      have hsum_mul :
          (∑ u : Fin n → Bool, ((freeBlockSet (insert y R) (Function.update α y u)).filter
            (fun β => ¬ hasZeroBlock β)).card) * (2 ^ n) ^ (m' + 1) =
          (∑ u : Fin n → Bool, (((freeBlockSet (insert y R) (Function.update α y u)).filter
            (fun β => ¬ hasZeroBlock β)).card * (2 ^ n) ^ m')) * 2 ^ n := by
        rw [pow_succ, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _; ring
      rw [hsum_mul]
      have hterm : ∀ u : Fin n → Bool,
          ((freeBlockSet (insert y R) (Function.update α y u)).filter
            (fun β => ¬ hasZeroBlock β)).card * (2 ^ n) ^ m' =
          if u = z0 then 0 else
            (freeBlockSet (insert y R) (Function.update α y u)).card * (2 ^ n - 1) ^ m' := by
        intro u
        by_cases hu : u = z0
        · subst hu
          simp only [↓reduceIte]
          rw [hzero_fiber, zero_mul]
        · simp only [hu, ↓reduceIte]
          apply ih (insert y R) (Function.update α y u) hcard'
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzR
          · simp only [Function.update_self]
            by_contra hall
            push Not at hall
            apply hu
            funext j
            exact Bool.eq_false_iff.mpr (hall j)
          · have hzy : z ≠ y := fun h => hyR (h ▸ hzR)
            simp only [Function.update, hzy, ↓reduceDIte]
            exact hR z hzR
      rw [Finset.sum_congr rfl (fun u _ => hterm u)]
      have hcard_each : ∀ u : Fin n → Bool,
          (freeBlockSet (insert y R) (Function.update α y u)).card * 2 ^ n =
          (freeBlockSet R α).card := fun u => card_freeBlockSet_insert hyR u
      have hsum_step :
          (∑ u : Fin n → Bool,
            if u = z0 then 0
            else (freeBlockSet (insert y R) (Function.update α y u)).card * (2 ^ n - 1) ^ m') *
            2 ^ n =
          ∑ u : Fin n → Bool,
            if u ≠ z0 then (freeBlockSet R α).card * (2 ^ n - 1) ^ m' else 0 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : u = z0
        · simp [hu]
        · simp only [hu, ↓reduceIte, ne_eq, not_false_eq_true]
          calc (freeBlockSet (insert y R) (Function.update α y u)).card * (2 ^ n - 1) ^ m' * 2 ^ n
              = ((freeBlockSet (insert y R) (Function.update α y u)).card * 2 ^ n) *
                  (2 ^ n - 1) ^ m' := by ring
            _ = (freeBlockSet R α).card * (2 ^ n - 1) ^ m' := by rw [hcard_each u]
      rw [hsum_step, ← Finset.sum_filter]
      have hfilt_card : (Finset.univ.filter (fun u : Fin n → Bool => u ≠ z0)).card = 2 ^ n - 1 := by
        have hcompl : Finset.univ.filter (fun u : Fin n → Bool => u ≠ z0) =
            Finset.univ.erase z0 := by
          ext u; simp [Finset.mem_erase]
        rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [Finset.sum_const, hfilt_card, smul_eq_mul, pow_succ]
      ring

/-- For `n ≥ 1`, whenever every revealed block in `R` has a `true` bit, at least `1 / 4` of
`freeBlockSet R α` is zero-free. -/
theorem four_mul_card_zeroFree_ge {n : Nat} (hn : 1 ≤ n)
    (R : Finset (Fin (2 ^ n))) (α : BlockMap n)
    (hR : ∀ y ∈ R, ∃ j : Fin n, α y j = true) :
    (freeBlockSet R α).card ≤
    4 * ((freeBlockSet R α).filter (fun β => ¬ hasZeroBlock β)).card := by
  let m := (Finset.univ \ R).card
  have hm_le : m ≤ 2 ^ n := by
    have h1 : (Finset.univ \ R).card ≤ (Finset.univ : Finset (Fin (2 ^ n))).card :=
      Finset.card_le_card (Finset.sdiff_subset)
    simpa [Fintype.card_fin] using h1
  have hcnt := card_zeroFree_freeBlockSet m R α rfl hR
  have hcntQ : (((freeBlockSet R α).filter (fun β => ¬ hasZeroBlock β)).card : ℚ) *
      ((2 : ℚ) ^ n) ^ m =
      ((freeBlockSet R α).card : ℚ) * ((2 : ℚ) ^ n - 1) ^ m := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have hcast := congrArg (fun x : Nat => (x : ℚ)) hcnt
    simpa [Nat.cast_sub h1] using hcast
  have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have hbase_le : ((2 : ℚ) ^ n - 1) / (2 : ℚ) ^ n ≤ 1 := by
    rw [div_le_one h2n_pos]; linarith
  have hbase_nn : 0 ≤ ((2 : ℚ) ^ n - 1) / (2 : ℚ) ^ n := by
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ n := by exact_mod_cast (Nat.one_le_pow n 2 (by omega))
    exact div_nonneg (by linarith) (le_of_lt h2n_pos)
  have hpow_mono : (((2 : ℚ) ^ n - 1) / (2 : ℚ) ^ n) ^ (2 ^ n) ≤
      (((2 : ℚ) ^ n - 1) / (2 : ℚ) ^ n) ^ m :=
    pow_le_pow_of_le_one hbase_nn hbase_le hm_le
  have hquarter : (1 / 4 : ℚ) ≤ (((2 : ℚ) ^ n - 1) / (2 : ℚ) ^ n) ^ m :=
    le_trans (one_sub_inv_two_pow_ge_quarter n hn) hpow_mono
  have hpow_pos : (0 : ℚ) < ((2 : ℚ) ^ n) ^ m := by positivity
  have hQ : ((freeBlockSet R α).card : ℚ) ≤
      4 * (((freeBlockSet R α).filter (fun β => ¬ hasZeroBlock β)).card : ℚ) := by
    rw [div_pow] at hquarter
    have hmul : ((2 : ℚ) ^ n) ^ m ≤ 4 * ((2 : ℚ) ^ n - 1) ^ m := by
      have h1 := (le_div_iff₀ hpow_pos).mp hquarter
      linarith
    have hcard_nn : (0 : ℚ) ≤ ((freeBlockSet R α).card : ℚ) := Nat.cast_nonneg _
    have h2 : ((freeBlockSet R α).card : ℚ) * ((2 : ℚ) ^ n) ^ m ≤
        4 * (((freeBlockSet R α).card : ℚ) * ((2 : ℚ) ^ n - 1) ^ m) := by nlinarith
    rw [← hcntQ] at h2
    nlinarith
  exact_mod_cast hQ

/-- Exact hit-rate upper bound for a fresh `BlockTree n d`: at most `d / 2 ^ n` of `freeBlockSet R α`
reveals an all-`false` block. -/
theorem card_hitZero_le {n : Nat} :
    ∀ {d : Nat} (t : BlockTree n d) (R : Finset (Fin (2 ^ n))) (α : BlockMap n),
      t.Fresh R →
      ((freeBlockSet R α).filter (fun β => t.hitZero β = true)).card * 2 ^ n ≤
      d * (freeBlockSet R α).card := by
  intro d t
  induction t with
  | leaf b =>
      intro R α _
      simp [BlockTree.hitZero]
  | @branch d' y next ih =>
      intro R α ⟨hyR, hnext⟩
      rw [card_filter_freeBlockSet_split hyR]
      let z0 : Fin n → Bool := fun _ => false
      have hstep : ∀ u : Fin n → Bool,
          ((freeBlockSet (insert y R) (Function.update α y u)).filter
            (fun β => (BlockTree.branch y next).hitZero β = true)).card * 2 ^ n ≤
          if u = z0 then (freeBlockSet R α).card
          else d' * (freeBlockSet (insert y R) (Function.update α y u)).card := fun u => by
        by_cases hu : u = z0
        · subst hu; simp only [↓reduceIte]
          exact le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _)))
            (le_of_eq (card_freeBlockSet_insert hyR z0))
        · simp only [hu, ↓reduceIte]
          have hfilt : (freeBlockSet (insert y R) (Function.update α y u)).filter
                (fun β => (BlockTree.branch y next).hitZero β = true) =
              (freeBlockSet (insert y R) (Function.update α y u)).filter
                (fun β => (next u).hitZero β = true) := by
            ext β; simp only [Finset.mem_filter]
            have hnotz : ¬ ∀ j : Fin n, u j = false := fun hall => hu (funext hall)
            exact ⟨fun ⟨hβ, hhit⟩ => ⟨hβ, by
                have hβy : β y = u := by simpa using (Finset.mem_filter.mp hβ).2 y (Finset.mem_insert_self y R)
                simpa [BlockTree.hitZero, hβy, hnotz] using hhit⟩,
              fun ⟨hβ, hhit⟩ => ⟨hβ, by
                have hβy : β y = u := by simpa using (Finset.mem_filter.mp hβ).2 y (Finset.mem_insert_self y R)
                simp [BlockTree.hitZero, hβy, hhit]⟩⟩
          rw [hfilt]; exact ih u (insert y R) (Function.update α y u) (hnext u)
      have hsum :
          (∑ u : Fin n → Bool,
            ((freeBlockSet (insert y R) (Function.update α y u)).filter
              (fun β => (BlockTree.branch y next).hitZero β = true)).card) * 2 ^ n ≤
          ∑ u : Fin n → Bool,
            if u = z0 then (freeBlockSet R α).card
            else d' * (freeBlockSet (insert y R) (Function.update α y u)).card := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum (fun u _ => hstep u)
      have hsum_rhs :
          ∑ u : Fin n → Bool,
            (if u = z0 then (freeBlockSet R α).card
            else d' * (freeBlockSet (insert y R) (Function.update α y u)).card) ≤
          (d' + 1) * (freeBlockSet R α).card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]; simp only [↓reduceIte]
        have hrest : ∑ u ∈ Finset.univ.erase z0,
              (if u = z0 then (freeBlockSet R α).card
              else d' * (freeBlockSet (insert y R) (Function.update α y u)).card) ≤
            d' * (freeBlockSet R α).card := by
          calc ∑ u ∈ Finset.univ.erase z0,
                (if u = z0 then (freeBlockSet R α).card
                else d' * (freeBlockSet (insert y R) (Function.update α y u)).card)
              = ∑ u ∈ Finset.univ.erase z0,
                  d' * (freeBlockSet (insert y R) (Function.update α y u)).card :=
                Finset.sum_congr rfl (fun u hu => by simp [(Finset.mem_erase.mp hu).1])
            _ ≤ ∑ u ∈ Finset.univ, d' * (freeBlockSet (insert y R) (Function.update α y u)).card :=
                Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
            _ = d' * (freeBlockSet R α).card := by
                rw [← Finset.mul_sum]
                have h := card_filter_freeBlockSet_split (α := α) hyR (fun _ => True)
                simpa using congrArg (d' * ·) h.symm
        have hadd : (freeBlockSet R α).card + d' * (freeBlockSet R α).card =
            (d' + 1) * (freeBlockSet R α).card := by ring
        omega
      exact le_trans hsum hsum_rhs

/-- Exact blind-acceptance ratio for a fresh `BlockTree n d` (`n ≥ 1`): among assignments where
`t` accepts without revealing an all-`false` block, valid hits (`hasZeroBlock`) are at most `3`
times as numerous as false accepts (`¬ hasZeroBlock`). -/
theorem card_blindValid_le_three_mul_blindLie {n : Nat} (hn : 1 ≤ n) :
    ∀ {d : Nat} (t : BlockTree n d) (R : Finset (Fin (2 ^ n))) (α : BlockMap n),
      t.Fresh R →
      (∀ y ∈ R, ∃ j : Fin n, α y j = true) →
      ((freeBlockSet R α).filter (fun β =>
        t.eval β = true ∧ t.hitZero β = false ∧ hasZeroBlock β)).card ≤
      3 * ((freeBlockSet R α).filter (fun β =>
        t.eval β = true ∧ t.hitZero β = false ∧ ¬ hasZeroBlock β)).card := by
  intro d t
  induction t with
  | leaf b =>
      intro R α _ hR
      cases b with
      | false =>
          simp [BlockTree.eval]
      | true =>
          have h4 := four_mul_card_zeroFree_ge hn R α hR
          have hdisj : Disjoint
              ((freeBlockSet R α).filter (fun β => hasZeroBlock β))
              ((freeBlockSet R α).filter (fun β => ¬ hasZeroBlock β)) := by
            rw [Finset.disjoint_left]
            intro β h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hunion :
              ((freeBlockSet R α).filter (fun β => hasZeroBlock β)) ∪
              ((freeBlockSet R α).filter (fun β => ¬ hasZeroBlock β)) = freeBlockSet R α := by
            ext β
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h
              by_cases hz : hasZeroBlock β
              · exact Or.inl ⟨h, hz⟩
              · exact Or.inr ⟨h, hz⟩
          have hsum :
              ((freeBlockSet R α).filter (fun β => hasZeroBlock β)).card +
              ((freeBlockSet R α).filter (fun β => ¬ hasZeroBlock β)).card =
              (freeBlockSet R α).card := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          simp only [BlockTree.eval, BlockTree.hitZero, true_and]
          omega
  | branch y next ih =>
      intro R α ⟨hyR, hnext⟩ hR
      rw [card_filter_freeBlockSet_split hyR, card_filter_freeBlockSet_split hyR, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      by_cases hu : ∀ j : Fin n, u j = false
      · have hempty : ((freeBlockSet (insert y R) (Function.update α y u)).filter
            (fun β => (BlockTree.branch y next).eval β = true ∧
              (BlockTree.branch y next).hitZero β = false ∧ hasZeroBlock β)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro β hβ ⟨_, hnhit, _⟩
          have hβy : β y = u := by
            have := (Finset.mem_filter.mp hβ).2 y (Finset.mem_insert_self y R)
            simpa using this
          have htrue : (BlockTree.branch y next).hitZero β = true := by
            simp [BlockTree.hitZero, hβy, hu]
          simp [htrue] at hnhit
        rw [hempty]
        exact Nat.zero_le _
      · have hu_true : ∃ j : Fin n, u j = true := by
          push Not at hu
          rcases hu with ⟨j, hj⟩
          exact ⟨j, Bool.eq_true_of_not_eq_false hj⟩
        have hR' : ∀ z ∈ insert y R, ∃ j : Fin n, Function.update α y u z j = true := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzR
          · simpa using hu_true
          · have hzy : z ≠ y := fun h => hyR (h ▸ hzR)
            simp only [Function.update, hzy, ↓reduceDIte]
            exact hR z hzR
        have hmem_branch : ∀ β ∈ freeBlockSet (insert y R) (Function.update α y u),
            ((BlockTree.branch y next).eval β = true ↔ (next u).eval β = true) ∧
            ((BlockTree.branch y next).hitZero β = false ↔ (next u).hitZero β = false) := by
          intro β hβ
          have hβy : β y = u := by
            have := (Finset.mem_filter.mp hβ).2 y (Finset.mem_insert_self y R); simpa using this
          exact ⟨by simp [BlockTree.eval, hβy], by simp [BlockTree.hitZero, hβy, hu]⟩
        have hfilt1 :
            (freeBlockSet (insert y R) (Function.update α y u)).filter
              (fun β => (BlockTree.branch y next).eval β = true ∧
                (BlockTree.branch y next).hitZero β = false ∧ hasZeroBlock β) =
            (freeBlockSet (insert y R) (Function.update α y u)).filter
              (fun β => (next u).eval β = true ∧ (next u).hitZero β = false ∧ hasZeroBlock β) := by
          ext β; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hβ, h1, h2, h3⟩ => ⟨hβ, (hmem_branch β hβ).1.mp h1, (hmem_branch β hβ).2.mp h2, h3⟩,
            fun ⟨hβ, h1, h2, h3⟩ => ⟨hβ, (hmem_branch β hβ).1.mpr h1, (hmem_branch β hβ).2.mpr h2, h3⟩⟩
        have hfilt2 :
            (freeBlockSet (insert y R) (Function.update α y u)).filter
              (fun β => (BlockTree.branch y next).eval β = true ∧
                (BlockTree.branch y next).hitZero β = false ∧ ¬ hasZeroBlock β) =
            (freeBlockSet (insert y R) (Function.update α y u)).filter
              (fun β => (next u).eval β = true ∧ (next u).hitZero β = false ∧ ¬ hasZeroBlock β) := by
          ext β; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hβ, h1, h2, h3⟩ => ⟨hβ, (hmem_branch β hβ).1.mp h1, (hmem_branch β hβ).2.mp h2, h3⟩,
            fun ⟨hβ, h1, h2, h3⟩ => ⟨hβ, (hmem_branch β hβ).1.mpr h1, (hmem_branch β hβ).2.mpr h2, h3⟩⟩
        rw [hfilt1, hfilt2]
        exact ih u (insert y R) (Function.update α y u) (hnext u) hR'

/-!
## Section 3: Measure-1 `P`-Immunity of `L_Kurtz` and `coL_Kurtz ∉ NP`
-/

/-- Coordinate horizon strictly covering all queries and block coordinates up through slice `k`. -/
def sliceHorizon (k : Nat) : Nat := 2 ^ towerLen (k + 1)

/-- Previous-slice coordinate horizon strictly below all slice-`k` block coordinates. -/
def slicePrevHorizon (k : Nat) : Nat := 2 ^ towerLen k

/-- `sliceHorizon k = slicePrevHorizon (k + 1)`. -/
theorem sliceHorizon_eq_prev_succ (k : Nat) : sliceHorizon k = slicePrevHorizon (k + 1) := rfl

/-- `slicePrevHorizon k ≤ sliceHorizon k`. -/
theorem slicePrevHorizon_le_horizon (k : Nat) : slicePrevHorizon k ≤ sliceHorizon k :=
  Nat.pow_le_pow_right (by omega) (le_of_lt (towerLen_lt_succ k))

/-- `slicePrevHorizon` is monotone in `k`. -/
theorem slicePrevHorizon_mono {k₁ k₂ : Nat} (h : k₁ ≤ k₂) :
    slicePrevHorizon k₁ ≤ slicePrevHorizon k₂ :=
  Nat.pow_le_pow_right (by omega) (towerLen_strictMono.monotone h)

/-- Canonical coordinate index inside `Fin (sliceHorizon k)` for block `y` and bit `j` of
tower slice `k`. -/
def sliceCoord (base : Option Oracle) (k : Nat)
    (y : Fin (2 ^ towerLen k)) (j : Fin (towerLen k)) : Fin (sliceHorizon k) :=
  ⟨wordToNat (blockCoordWord base (wordOfFin (towerLen k) y) j.val), by
    have hbl := (blockCoordWord_length_bounds base (wordOfFin (towerLen k) y) j.val).2
    have hlen : (wordOfFin (towerLen k) y).length = towerLen k := wordOfFin_length _ _
    have h1 := two_mul_towerLen_add_two_le k
    have hlt := wordToNat_add_one_lt_pow_two (blockCoordWord base (wordOfFin (towerLen k) y) j.val)
    have hpow : 2 ^ ((blockCoordWord base (wordOfFin (towerLen k) y) j.val).length + 1) ≤
        2 ^ towerLen (k + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [sliceHorizon]
    omega⟩

/-- Every slice-`k` block coordinate lies at or above `slicePrevHorizon k`. -/
theorem slicePrevHorizon_le_sliceCoord (base : Option Oracle) (k : Nat)
    (y : Fin (2 ^ towerLen k)) (j : Fin (towerLen k)) :
    slicePrevHorizon k ≤ (sliceCoord base k y j).val := by
  have hlb := (blockCoordWord_length_bounds base (wordOfFin (towerLen k) y) j.val).1
  have hlen : (wordOfFin (towerLen k) y).length = towerLen k := wordOfFin_length _ _
  have hw := pow_two_sub_one_le_wordToNat (blockCoordWord base (wordOfFin (towerLen k) y) j.val)
  have hpow : 2 ^ (towerLen k + 1) ≤
      2 ^ (blockCoordWord base (wordOfFin (towerLen k) y) j.val).length :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (towerLen k + 1) = 2 * 2 ^ towerLen k := by rw [pow_succ]; ring
  have hpos : 1 ≤ 2 ^ towerLen k := Nat.one_le_pow _ _ (by omega)
  dsimp only [slicePrevHorizon, sliceCoord]
  omega

/-- `sliceCoord base k` is injective in `(y, j)`. -/
theorem sliceCoord_injective (base : Option Oracle) (k : Nat) :
    Function.Injective (fun p : Fin (2 ^ towerLen k) × Fin (towerLen k) =>
      sliceCoord base k p.1 p.2) := by
  intro p₁ p₂ h
  have h1 := blockCoordWord_injective base (wordToNat_injective (congrArg Fin.val h))
  exact Prod.ext (wordOfFin_injective (towerLen k) h1.1) (Fin.ext h1.2)

/-- Lift a finite Boolean prefix `f : Fin N → Bool` to an `Oracle` (defaulting to `false` outside
`N`). -/
def oracleOfPrefix {N : Nat} (f : Fin N → Bool) : Oracle :=
  fun w => if h : wordToNat w < N then f ⟨wordToNat w, h⟩ else false

/-- `oraclePrefix N (oracleOfPrefix f) = f`. -/
theorem oraclePrefix_oracleOfPrefix {N : Nat} (f : Fin N → Bool) :
    oraclePrefix N (oracleOfPrefix f) = f := by
  funext i
  simp [oraclePrefix, oracleOfPrefix, wordToNat_natToWord, i.isLt]

/-- If `oraclePrefix N A = f`, then `oracleWith base A` and `oracleWith base (oracleOfPrefix f)`
agree on every query `q` with `wordToNat q < N` (and for `base = some B`, every `true :: w` with
`wordToNat w < N`). -/
theorem oracleWith_agree_of_prefix {N : Nat} {base : Option Oracle} {A : Oracle}
    {f : Fin N → Bool} (hpre : oraclePrefix N A = f)
    {L : Nat} (hLN : 2 ^ (L + 1) ≤ N) :
    ∀ q : Word, q.length ≤ L →
      oracleWith base A q = oracleWith base (oracleOfPrefix f) q := by
  intro q hqL
  cases base with
  | none =>
      have hqN : wordToNat q < N := by
        have h1 := wordToNat_add_one_lt_pow_two q
        have h2 : 2 ^ (q.length + 1) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hf := congrFun hpre ⟨wordToNat q, hqN⟩
      dsimp only [oracleWith, oracleOfPrefix]
      simp only [hqN, ↓reduceDIte, ← hf]
      change A q = A (natToWord (wordToNat q))
      rw [natToWord_wordToNat]
  | some B =>
      cases q with
      | nil => rfl
      | cons b w =>
          cases b with
          | false => rfl
          | true =>
              have hwN : wordToNat w < N := by
                have h1 := wordToNat_add_one_lt_pow_two w
                have h2 : 2 ^ (w.length + 1) ≤ 2 ^ (L + 1) :=
                  Nat.pow_le_pow_right (by omega) (by simp at hqL; omega)
                omega
              have hf := congrFun hpre ⟨wordToNat w, hwN⟩
              dsimp only [oracleWith, oracleJoin, oracleOfPrefix]
              simp only [hwN, ↓reduceDIte, ← hf]
              change A w = A (natToWord (wordToNat w))
              rw [natToWord_wordToNat]

/-- All prefixes `f : Fin N₂ → Bool` extending a shorter prefix `f₁ : Fin N₁ → Bool`. -/
def extSet {N₁ N₂ : Nat} (hle : N₁ ≤ N₂) (f₁ : Fin N₁ → Bool) : Finset (Fin N₂ → Bool) :=
  Finset.univ.filter (fun f => ∀ i : Fin N₁, f ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ = f₁ i)

/-- Exact cardinality of `extSet hle f₁` is `2 ^ (N₂ - N₁)`. -/
theorem card_extSet {N₁ N₂ : Nat} (hle : N₁ ≤ N₂) (f₁ : Fin N₁ → Bool) :
    (extSet hle f₁).card = 2 ^ (N₂ - N₁) := by
  have hbij : (extSet hle f₁).card = (Finset.univ : Finset (Fin (N₂ - N₁) → Bool)).card := by
    refine Finset.card_bij
      (fun f _ i => f ⟨N₁ + i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f hf g hg heq
      have hf' := (Finset.mem_filter.mp hf).2
      have hg' := (Finset.mem_filter.mp hg).2
      funext j
      by_cases hj : j.val < N₁
      · exact (hf' ⟨j.val, hj⟩).trans (hg' ⟨j.val, hj⟩).symm
      · have hj' : j.val - N₁ < N₂ - N₁ := by have := j.isLt; omega
        have h3 := congrFun heq ⟨j.val - N₁, hj'⟩
        have hidx : (⟨N₁ + (j.val - N₁), by omega⟩ : Fin N₂) = j := Fin.ext (by dsimp only; omega)
        simpa [hidx] using h3
    · intro g _
      refine ⟨fun j => if hj : j.val < N₁ then f₁ ⟨j.val, hj⟩ else g ⟨j.val - N₁, by omega⟩,
        ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        simp [i.isLt]
      · funext i
        have hlt : ¬ (N₁ + i.val < N₁) := by omega
        simp [hlt]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Tower decomposition of filtered extension sets across `N₁ ≤ N₂ ≤ N₃`. -/
theorem card_filter_extSet_tower {N₁ N₂ N₃ : Nat} (h12 : N₁ ≤ N₂) (h23 : N₂ ≤ N₃)
    (f₁ : Fin N₁ → Bool) (Q : (Fin N₃ → Bool) → Prop) [DecidablePred Q] :
    ((extSet (le_trans h12 h23) f₁).filter Q).card =
    ∑ f₂ ∈ extSet h12 f₁, ((extSet h23 f₂).filter Q).card := by
  have hbiUnion : (extSet (le_trans h12 h23) f₁).filter Q =
      (extSet h12 f₁).biUnion (fun f₂ => (extSet h23 f₂).filter Q) := by
    ext f
    simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hf, hQ⟩
      refine ⟨fun i => f ⟨i.val, lt_of_lt_of_le i.isLt h23⟩, ?_, ?_, hQ⟩
      · intro i; exact hf i
      · intro i; rfl
    · rintro ⟨f₂, hf₂, hf, hQ⟩
      refine ⟨fun i => ?_, hQ⟩
      have h1 := hf ⟨i.val, lt_of_lt_of_le i.isLt h12⟩
      have h2 := hf₂ i
      exact h1.trans h2
  have hdisj : Set.PairwiseDisjoint (↑(extSet h12 f₁))
      (fun f₂ => (extSet h23 f₂).filter Q) := by
    intro g₁ _ g₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f h1 h2
    have hf1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have hf2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    apply hne
    funext i
    exact (hf1 i).symm.trans (hf2 i)
  rw [hbiUnion, Finset.card_biUnion hdisj]

/-- Noncomputable decoder mapping a query word `q` to its `(block, bit_index)` in slice `k`
when `q` is a slice-`k` block query. -/
noncomputable def decodeBlockQuery (n : Nat) (q : Word) : Option (Fin (2 ^ n) × Fin n) :=
  by
    classical
    exact if h : ∃ y : Fin (2 ^ n), ∃ j : Fin n, q = blockQuery (wordOfFin n y) j.val then
      let y := Classical.choose h
      let j := Classical.choose (Classical.choose_spec h)
      some (y, j)
    else none

/-- Exact specification of `decodeBlockQuery`. -/
theorem decodeBlockQuery_eq_some_iff (n : Nat) (q : Word) (y : Fin (2 ^ n)) (j : Fin n) :
    decodeBlockQuery n q = some (y, j) ↔ q = blockQuery (wordOfFin n y) j.val := by
  classical
  unfold decodeBlockQuery
  constructor
  · intro h
    split at h
    · rename_i hex
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      have hinj := Option.some.inj h
      have hpair := Prod.mk.inj hinj
      rw [← hpair.1, ← hpair.2]
      exact hspec
    · cases h
  · intro hq
    have hex : ∃ y' : Fin (2 ^ n), ∃ j' : Fin n, q = blockQuery (wordOfFin n y') j'.val :=
      ⟨y, j, hq⟩
    simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have hbi := blockQuery_injective (hspec.symm.trans hq)
    congr 1
    exact Prod.ext (wordOfFin_injective n hbi.1) (Fin.ext hbi.2)

/-- External prefix configurations on `Fin (sliceHorizon k)` zeroed on all slice-`k` block
coordinates. -/
def extSliceSet (base : Option Oracle) (k : Nat) : Finset (Fin (sliceHorizon k) → Bool) :=
  Finset.univ.filter (fun g => ∀ y j, g (sliceCoord base k y j) = false)

/-- Patch a prefix `g : Fin (sliceHorizon k) → Bool` on slice-`k` block coordinates with `β`. -/
noncomputable def patchSlice (base : Option Oracle) (k : Nat)
    (g : Fin (sliceHorizon k) → Bool) (β : BlockMap (towerLen k)) :
    Fin (sliceHorizon k) → Bool := by
  classical
  exact fun idx =>
    if h : ∃ y : Fin (2 ^ towerLen k), ∃ j : Fin (towerLen k), idx = sliceCoord base k y j then
      β (Classical.choose h) (Classical.choose (Classical.choose_spec h))
    else g idx

/-- `patchSlice` evaluates to `β y j` on every slice-`k` block coordinate. -/
theorem patchSlice_at_coord (base : Option Oracle) (k : Nat)
    (g : Fin (sliceHorizon k) → Bool) (β : BlockMap (towerLen k))
    (y : Fin (2 ^ towerLen k)) (j : Fin (towerLen k)) :
    patchSlice base k g β (sliceCoord base k y j) = β y j := by
  classical
  unfold patchSlice
  have hex : ∃ y' : Fin (2 ^ towerLen k), ∃ j' : Fin (towerLen k),
      sliceCoord base k y j = sliceCoord base k y' j' := ⟨y, j, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  have hp := Prod.mk.inj (sliceCoord_injective base k hspec.symm)
  exact congr (congrArg β hp.1) hp.2

/-- `patchSlice` agrees with `g` on every coordinate outside slice-`k` blocks. -/
theorem patchSlice_outside (base : Option Oracle) (k : Nat)
    (g : Fin (sliceHorizon k) → Bool) (β : BlockMap (towerLen k))
    (idx : Fin (sliceHorizon k))
    (hout : ∀ y j, idx ≠ sliceCoord base k y j) :
    patchSlice base k g β idx = g idx := by
  classical
  unfold patchSlice
  have hnot : ¬ ∃ y : Fin (2 ^ towerLen k), ∃ j : Fin (towerLen k),
      idx = sliceCoord base k y j := by
    rintro ⟨y, j, h⟩; exact hout y j h
  simp only [hnot, ↓reduceDIte]

/-- `patchSlice` preserves all coordinates strictly below `slicePrevHorizon k`. -/
theorem patchSlice_lt_prev (base : Option Oracle) (k : Nat)
    (g : Fin (sliceHorizon k) → Bool) (β : BlockMap (towerLen k))
    (i : Fin (slicePrevHorizon k)) :
    patchSlice base k g β ⟨i.val, lt_of_lt_of_le i.isLt (slicePrevHorizon_le_horizon k)⟩ =
    g ⟨i.val, lt_of_lt_of_le i.isLt (slicePrevHorizon_le_horizon k)⟩ := by
  apply patchSlice_outside
  intro y j hEq
  have hle := slicePrevHorizon_le_sliceCoord base k y j
  have hval : i.val = (sliceCoord base k y j).val := congrArg Fin.val hEq
  have hlt := i.isLt
  omega

/-- Exact fiber decomposition of any predicate `Q` over `extSet (slicePrevHorizon_le_horizon k) f₀`
into external slice configurations `g` and independent slice block assignments `β`. -/
theorem card_filter_slice_decomp (base : Option Oracle) (k : Nat)
    (f₀ : Fin (slicePrevHorizon k) → Bool)
    (Q : (Fin (sliceHorizon k) → Bool) → Prop) [DecidablePred Q] :
    ((extSet (slicePrevHorizon_le_horizon k) f₀).filter Q).card =
    ∑ g ∈ (extSliceSet base k).filter (fun g =>
        g ∈ extSet (slicePrevHorizon_le_horizon k) f₀),
      (Finset.univ.filter (fun β : BlockMap (towerLen k) => Q (patchSlice base k g β))).card := by
  classical
  let G := (extSliceSet base k).filter (fun g => g ∈ extSet (slicePrevHorizon_le_horizon k) f₀)
  let strip (f : Fin (sliceHorizon k) → Bool) : Fin (sliceHorizon k) → Bool :=
    fun idx => if ∃ y j, idx = sliceCoord base k y j then false else f idx
  let extract (f : Fin (sliceHorizon k) → Bool) : BlockMap (towerLen k) :=
    fun y j => f (sliceCoord base k y j)
  have hpatch_inv : ∀ f, patchSlice base k (strip f) (extract f) = f := by
    intro f
    funext idx
    by_cases hex : ∃ y j, idx = sliceCoord base k y j
    · rcases hex with ⟨y, j, rfl⟩
      exact patchSlice_at_coord base k (strip f) (extract f) y j
    · push Not at hex
      rw [patchSlice_outside _ _ _ _ _ hex]
      have hnot : ¬ ∃ y j, idx = sliceCoord base k y j := by rintro ⟨y, j, h⟩; exact hex y j h
      simp only [strip, hnot, ↓reduceIte]
  have hstrip_patch : ∀ g ∈ G, ∀ β, strip (patchSlice base k g β) = g := by
    intro g hg β
    have hg_ext := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
    funext idx
    by_cases hex : ∃ y j, idx = sliceCoord base k y j
    · rcases hex with ⟨y, j, rfl⟩
      have hyes : ∃ y' j', sliceCoord base k y j = sliceCoord base k y' j' := ⟨y, j, rfl⟩
      simp only [strip, hyes, ↓reduceIte]
      exact (hg_ext y j).symm
    · push Not at hex
      have hnot : ¬ ∃ y j, idx = sliceCoord base k y j := by rintro ⟨y, j, h⟩; exact hex y j h
      simp only [strip, hnot, ↓reduceIte]
      exact patchSlice_outside base k g β idx hex
  have hextract_patch : ∀ g β, extract (patchSlice base k g β) = β := by
    intro g β
    funext y j
    exact patchSlice_at_coord base k g β y j
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun f _ => ⟨strip f, extract f⟩) ?_ ?_ ?_
  · intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hf_ext, hfQ⟩
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y j => ?_⟩
        have hyes : ∃ y' j', sliceCoord base k y j = sliceCoord base k y' j' := ⟨y, j, rfl⟩
        simp only [strip, hyes, ↓reduceIte]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        have hnot : ¬ ∃ y j,
            (⟨i.val, lt_of_lt_of_le i.isLt (slicePrevHorizon_le_horizon k)⟩ :
              Fin (sliceHorizon k)) = sliceCoord base k y j := by
          rintro ⟨y, j, hEq⟩
          have hle := slicePrevHorizon_le_sliceCoord base k y j
          have hval : i.val = (sliceCoord base k y j).val := congrArg Fin.val hEq
          have hlt := i.isLt
          omega
        simp only [strip, hnot, ↓reduceIte]
        exact (Finset.mem_filter.mp hf_ext).2 i
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hpatch_inv]
      exact hfQ
  · intro f₁ _ f₂ _ heq
    have h1 : strip f₁ = strip f₂ := congrArg Sigma.fst heq
    have h2 : extract f₁ = extract f₂ := eq_of_heq (Sigma.mk.inj heq).2
    rw [← hpatch_inv f₁, ← hpatch_inv f₂, h1, h2]
  · intro p hp
    rcases p with ⟨g, β⟩
    rcases Finset.mem_sigma.mp hp with ⟨hgG, hβ⟩
    refine ⟨patchSlice base k g β, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hβ).2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      rw [patchSlice_lt_prev]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hgG).2).2 i
    · exact Sigma.ext (hstrip_patch g hgG β) (heq_of_eq (hextract_patch g β))

/-- `oracleWith base (oracleOfPrefix (patchSlice base k g β))` agrees with `β y j` on
`blockQuery (wordOfFin (towerLen k) y) j.val`. -/
theorem oracleWith_patchSlice_blockQuery (base : Option Oracle) (k : Nat)
    (g : Fin (sliceHorizon k) → Bool) (β : BlockMap (towerLen k))
    (y : Fin (2 ^ towerLen k)) (j : Fin (towerLen k)) :
    oracleWith base (oracleOfPrefix (patchSlice base k g β))
      (blockQuery (wordOfFin (towerLen k) y) j.val) = β y j := by
  rw [oracleWith_blockQuery]
  dsimp only [oracleOfPrefix]
  have hlt : wordToNat (blockCoordWord base (wordOfFin (towerLen k) y) j.val) < sliceHorizon k :=
    (sliceCoord base k y j).isLt
  simp only [hlt, ↓reduceDIte]
  exact patchSlice_at_coord base k g β y j

/-- Changing only `β` inside `patchSlice base k g β` agrees on every query `q` that is NOT a
slice-`k` block query for a block outside `R` (when `β₁` and `β₂` agree on `R`). -/
theorem oracleWith_patchSlice_agree_outside (base : Option Oracle) (k : Nat)
    (g : Fin (sliceHorizon k) → Bool) (R : Finset (Fin (2 ^ towerLen k)))
    (β₁ β₂ : BlockMap (towerLen k)) (hR : ∀ y ∈ R, β₁ y = β₂ y)
    (q : Word)
    (hq : match decodeBlockQuery (towerLen k) q with
      | none => True
      | some (y, _) => y ∈ R) :
    oracleWith base (oracleOfPrefix (patchSlice base k g β₁)) q =
    oracleWith base (oracleOfPrefix (patchSlice base k g β₂)) q := by
  by_cases hhit : ∃ y : Fin (2 ^ towerLen k), ∃ j : Fin (towerLen k),
      q = blockQuery (wordOfFin (towerLen k) y) j.val
  · rcases hhit with ⟨y, j, rfl⟩
    have hdec := (decodeBlockQuery_eq_some_iff (towerLen k) _ y j).mpr rfl
    rw [hdec] at hq
    rw [oracleWith_patchSlice_blockQuery, oracleWith_patchSlice_blockQuery, hR y hq]
  · push Not at hhit
    apply oracleWith_eq_of_agree_outside base _ _
      (fun w => ∃ y : Fin (2 ^ towerLen k), ∃ j : Fin (towerLen k),
        w = blockCoordWord base (wordOfFin (towerLen k) y) j.val)
    · intro w hnot
      dsimp only [oracleOfPrefix]
      split
      · rename_i hlt
        have hout : ∀ y j, (⟨wordToNat w, hlt⟩ : Fin (sliceHorizon k)) ≠ sliceCoord base k y j := by
          intro y j hEq
          exact hnot ⟨y, j, wordToNat_injective (congrArg Fin.val hEq)⟩
        rw [patchSlice_outside _ _ _ _ _ hout, patchSlice_outside _ _ _ _ _ hout]
      · rfl
    · cases base with
      | none =>
          rintro ⟨y, j, hEq⟩
          exact hhit y j hEq
      | some _ =>
          rintro w rfl ⟨y, j, hEq⟩
          apply hhit y j
          dsimp only [blockQuery, blockCoordWord] at hEq ⊢
          rw [hEq]

/-- Whether `M`'s query trace on `oracleWith base (oracleOfPrefix f)` at input `1^{towerLen k}`
queries any all-`false` block of slice `k`. -/
def detSliceHitZero (base : Option Oracle) (M : DetOracleProg) (k : Nat)
    (f : Fin (sliceHorizon k) → Bool) : Prop :=
  ∃ v tr rem,
    evalTerm (oracleWith base (oracleOfPrefix f)) (M.clock.eval (towerLen k))
      [List.replicate (towerLen k) true] M.body = some (v, tr, rem) ∧
    ∃ y : Fin (2 ^ towerLen k), ∃ j : Fin (towerLen k),
      blockQuery (wordOfFin (towerLen k) y) j.val ∈ tr ∧
      ∀ j' : Fin (towerLen k), f (sliceCoord base k y j') = false

private noncomputable def buildDetBlockTree (base : Option Oracle) (M : DetOracleProg)
    (k : Nat) (g : Fin (sliceHorizon k) → Bool) :
    ∀ (rem : Nat), Finset (Fin (2 ^ towerLen k)) → BlockMap (towerLen k) →
      BlockTree (towerLen k) rem
  | 0, R, α => by
      classical
      exact if h : ∃ β ∈ freeBlockSet R α,
          (M.run (oracleWith base (oracleOfPrefix (patchSlice base k g β)))
            (List.replicate (towerLen k) true)).isSome then
        let β₀ := Classical.choose h
        .leaf (M.accepts (oracleWith base (oracleOfPrefix (patchSlice base k g β₀)))
          (List.replicate (towerLen k) true))
      else .leaf false
  | rem + 1, R, α => by
      classical
      exact if h : ∃ β ∈ freeBlockSet R α,
          (M.run (oracleWith base (oracleOfPrefix (patchSlice base k g β)))
            (List.replicate (towerLen k) true)).isSome then
        let β₀ := Classical.choose h
        let hsome := (Classical.choose_spec h).2
        let res := Option.get _ hsome
        match res.2.1.find? (fun q =>
          match decodeBlockQuery (towerLen k) q with
          | none => false
          | some (y, _) => decide (y ∉ R)) with
        | none => .leaf (!res.1.isEmpty)
        | some q =>
            match decodeBlockQuery (towerLen k) q with
            | none => .leaf (!res.1.isEmpty)
            | some (y, _) =>
                .branch y (fun u =>
                  buildDetBlockTree base M k g rem (insert y R) (Function.update α y u))
      else .leaf false

/-- Compile any deterministic machine `M` on fixed external bits `g` of slice `k` into a
fresh `BlockTree (towerLen k) (M.clock.eval (towerLen k))` whose acceptance matches `M.accepts`,
whose `hitZero` upper-bounds `detSliceHitZero`, and whose `hitZero` matches `detSliceHitZero`
exactly on every halting run (in particular, every accepting run). -/
theorem exists_blockTree_for_det (base : Option Oracle) (M : DetOracleProg)
    (k : Nat) (g : Fin (sliceHorizon k) → Bool) :
    ∃ t : BlockTree (towerLen k) (M.clock.eval (towerLen k)),
      t.Fresh ∅ ∧
      ∀ β : BlockMap (towerLen k),
        t.eval β = M.accepts (oracleWith base (oracleOfPrefix (patchSlice base k g β)))
          (List.replicate (towerLen k) true) ∧
        (detSliceHitZero base M k (patchSlice base k g β) → t.hitZero β = true) ∧
        (M.accepts (oracleWith base (oracleOfPrefix (patchSlice base k g β)))
          (List.replicate (towerLen k) true) = true →
          t.hitZero β = true → detSliceHitZero base M k (patchSlice base k g β)) := by
  classical
  let n := towerLen k
  let x := List.replicate n true
  let runAt (β : BlockMap n) :=
    M.run (oracleWith base (oracleOfPrefix (patchSlice base k g β))) x
  have hspec : ∀ (rem : Nat) (R : Finset (Fin (2 ^ n))) (α : BlockMap n),
      M.clock.eval n ≤ R.card + rem →
      (∀ β ∈ freeBlockSet R α, ∀ v tr r, runAt β = some (v, tr, r) →
        ∀ y ∈ R, ∃ j : Fin n, blockQuery (wordOfFin n y) j.val ∈ tr) →
      (buildDetBlockTree base M k g rem R α).Fresh R ∧
      ∀ β ∈ freeBlockSet R α,
        (buildDetBlockTree base M k g rem R α).eval β =
          M.accepts (oracleWith base (oracleOfPrefix (patchSlice base k g β))) x ∧
        ((∃ v tr r, runAt β = some (v, tr, r) ∧
            ∃ y : Fin (2 ^ n), y ∉ R ∧
              (∃ j : Fin n, blockQuery (wordOfFin n y) j.val ∈ tr) ∧
              ∀ j' : Fin n, β y j' = false) → (buildDetBlockTree base M k g rem R α).hitZero β = true) ∧
        (∀ v tr r, runAt β = some (v, tr, r) → (buildDetBlockTree base M k g rem R α).hitZero β = true →
          ∃ y : Fin (2 ^ n), y ∉ R ∧
            (∃ j : Fin n, blockQuery (wordOfFin n y) j.val ∈ tr) ∧
            ∀ j' : Fin n, β y j' = false) := by
    intro rem
    induction rem with
    | zero =>
        intro R α hbud hR_queried
        dsimp only [buildDetBlockTree]
        split
        · rename_i hex
          let β₀ := Classical.choose hex
          have hβ₀_mem : β₀ ∈ freeBlockSet R α := (Classical.choose_spec hex).1
          have hβ₀_some : (runAt β₀).isSome := (Classical.choose_spec hex).2
          rcases Option.isSome_iff_exists.mp hβ₀_some with ⟨⟨v₀, tr₀, r₀⟩, hrun₀⟩
          have hno_escape : ∀ q ∈ tr₀, match decodeBlockQuery n q with
              | none => True
              | some (y, _) => y ∈ R := by
            intro q hqtr
            cases hdec : decodeBlockQuery n q with
            | none => trivial
            | some p =>
                rcases p with ⟨y, j⟩
                by_contra hyR
                have hq_eq := (decodeBlockQuery_eq_some_iff n q y j).mp hdec
                let f : Fin (2 ^ n) → Word := fun z =>
                  if hz : ∃ j' : Fin n, blockQuery (wordOfFin n z) j'.val ∈ tr₀ then
                    blockQuery (wordOfFin n z) (Classical.choose hz).val
                  else []
                have hz_ex : ∀ z ∈ insert y R,
                    ∃ j' : Fin n, blockQuery (wordOfFin n z) j'.val ∈ tr₀ := by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hzR
                  · exact ⟨j, hq_eq ▸ hqtr⟩
                  · exact hR_queried β₀ hβ₀_mem v₀ tr₀ r₀ hrun₀ z hzR
                have hinj : Set.InjOn f ↑(insert y R) := by
                  intro z₁ hz₁ z₂ hz₂ hfeq
                  have he1 := hz_ex z₁ hz₁
                  have he2 := hz_ex z₂ hz₂
                  simp only [f, he1, he2, ↓reduceDIte] at hfeq
                  exact wordOfFin_injective n (blockQuery_injective hfeq).1
                have hsub_tr : (insert y R).image f ⊆ tr₀.toFinset := by
                  intro w hw
                  rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
                  simp only [f, hz_ex z hz, ↓reduceDIte, List.mem_toFinset]
                  exact Classical.choose_spec (hz_ex z hz)
                have hcard_le : (insert y R).card ≤ tr₀.length :=
                  calc (insert y R).card = ((insert y R).image f).card :=
                        (Finset.card_image_of_injOn hinj).symm
                    _ ≤ tr₀.toFinset.card := Finset.card_le_card hsub_tr
                    _ ≤ tr₀.length := List.toFinset_card_le tr₀
                have htr_le : tr₀.length ≤ M.clock.eval n := by
                  have := evalTerm_trace_len_le hrun₀; simpa [x] using this
                rw [Finset.card_insert_of_notMem hyR] at hcard_le
                omega
          refine ⟨trivial, fun β hβ => ?_⟩
          have hagree : ∀ q ∈ tr₀,
              oracleWith base (oracleOfPrefix (patchSlice base k g β₀)) q =
              oracleWith base (oracleOfPrefix (patchSlice base k g β)) q := by
            intro q hq
            apply oracleWith_patchSlice_agree_outside base k g R β₀ β
              (fun y hy => ((Finset.mem_filter.mp hβ₀_mem).2 y hy).trans
                ((Finset.mem_filter.mp hβ).2 y hy).symm)
            have h := hno_escape q hq
            cases hdec : decodeBlockQuery (towerLen k) q with
            | none => trivial
            | some p => dsimp only [n] at h; rw [hdec] at h; exact h
          have hrunβ : runAt β = some (v₀, tr₀, r₀) := evalTerm_oracle_agree hrun₀ hagree
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [BlockTree.eval, DetOracleProg.accepts]
            change (match runAt β₀ with | some (v, _, _) => !v.isEmpty | none => false) =
              (match runAt β with | some (v, _, _) => !v.isEmpty | none => false)
            rw [hrun₀, hrunβ]
          · rintro ⟨v, tr, r, hrun', y, hyR, ⟨j, hjmem⟩, _⟩
            rw [hrunβ] at hrun'
            have htr_eq : tr₀ = tr := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hrun')).2).1
            subst htr_eq
            have hmemR := hno_escape _ hjmem
            rw [(decodeBlockQuery_eq_some_iff n _ y j).mpr rfl] at hmemR
            exact absurd hmemR hyR
          · intro _ _ _ _ hhit; simp [BlockTree.hitZero] at hhit
        · rename_i hnone
          refine ⟨trivial, fun β hβ => ?_⟩
          have hβ_none : runAt β = none := by
            cases hr : runAt β with
            | none => rfl
            | some res => exact absurd ⟨β, hβ, by simp [runAt, x, n, hr]⟩ hnone
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [BlockTree.eval, DetOracleProg.accepts]
            change false = (match runAt β with | some (v, _, _) => !v.isEmpty | none => false)
            rw [hβ_none]
          · rintro ⟨_, _, _, hrun', _⟩; rw [hβ_none] at hrun'; cases hrun'
          · intro _ _ _ _ hhit; simp [BlockTree.hitZero] at hhit
    | succ rem' ih =>
        intro R α hbud hR_queried
        dsimp only [buildDetBlockTree]
        split
        · rename_i hex
          let β₀ := Classical.choose hex
          have hβ₀_mem : β₀ ∈ freeBlockSet R α := (Classical.choose_spec hex).1
          have hβ₀_some : (runAt β₀).isSome := (Classical.choose_spec hex).2
          let res₀ := Option.get (runAt β₀) hβ₀_some
          have hrun₀ : runAt β₀ = some (res₀.1, res₀.2.1, res₀.2.2) :=
            (Option.some_get hβ₀_some).symm
          let tr₀ := res₀.2.1
          let predQ : Word → Bool := fun q =>
            match decodeBlockQuery n q with | none => true | some (y, _) => decide (y ∈ R)
          let findPred : Word → Bool := fun q =>
            match decodeBlockQuery n q with | none => false | some (y, _) => decide (y ∉ R)
          have hfind_eq_not : ∀ q, findPred q = !predQ q := by
            intro q; dsimp only [findPred, predQ]
            cases decodeBlockQuery n q with | none => rfl | some p => by_cases h : p.1 ∈ R <;> simp [h]
          have hgoal_find :
              ((M.run (oracleWith base (oracleOfPrefix (patchSlice base k g (Classical.choose hex))))
                (List.replicate (towerLen k) true)).get (Classical.choose_spec hex).2).2.1.find?
                  (fun q => match decodeBlockQuery (towerLen k) q with
                    | none => false | some (y, _) => decide (y ∉ R)) =
              tr₀.find? findPred := by
            congr 1; funext q; dsimp only [findPred, n]
            cases decodeBlockQuery (towerLen k) q with
            | none => rfl | some p => by_cases h : p.1 ∈ R <;> simp [h]
          rw [hgoal_find]
          cases hfind : tr₀.find? findPred with
          | none =>
              have hall_pred : ∀ q ∈ tr₀, predQ q = true := by
                intro q hq
                have hf := List.find?_eq_none.mp hfind q hq
                rw [hfind_eq_not q] at hf
                cases hp : predQ q <;> simp [hp] at hf ⊢
              refine ⟨trivial, fun β hβ => ?_⟩
              have hagree : ∀ q ∈ tr₀,
                  oracleWith base (oracleOfPrefix (patchSlice base k g β₀)) q =
                  oracleWith base (oracleOfPrefix (patchSlice base k g β)) q := by
                intro q hq
                apply oracleWith_patchSlice_agree_outside base k g R β₀ β
                  (fun y hy => ((Finset.mem_filter.mp hβ₀_mem).2 y hy).trans
                    ((Finset.mem_filter.mp hβ).2 y hy).symm)
                have hp := hall_pred q hq; dsimp only [predQ] at hp
                cases hdec : decodeBlockQuery (towerLen k) q with
                | none => trivial
                | some p => change _ at hp; rw [hdec] at hp; exact of_decide_eq_true hp
              have hrunβ : runAt β = some (res₀.1, tr₀, res₀.2.2) := evalTerm_oracle_agree hrun₀ hagree
              refine ⟨?_, ?_, ?_⟩
              · dsimp only [BlockTree.eval, DetOracleProg.accepts]
                change (!res₀.1.isEmpty) =
                  (match runAt β with | some (v, _, _) => !v.isEmpty | none => false)
                rw [hrunβ]
              · rintro ⟨v, tr, r, hrun', y, hyR, ⟨j, hjmem⟩, _⟩
                rw [hrunβ] at hrun'
                have htr_eq : tr₀ = tr := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hrun')).2).1
                subst htr_eq
                have hp := hall_pred _ hjmem; dsimp only [predQ] at hp
                rw [(decodeBlockQuery_eq_some_iff n _ y j).mpr rfl] at hp
                exact absurd (of_decide_eq_true hp) hyR
              · intro _ _ _ _ hhit; simp [BlockTree.hitZero] at hhit
          | some q₀ =>
              have hq₀_mem : q₀ ∈ tr₀ := List.mem_of_find?_eq_some hfind
              have hq₀_pred : findPred q₀ = true := List.find?_some hfind
              cases hdec0 : decodeBlockQuery (towerLen k) q₀ with
              | none =>
                  dsimp only [findPred, n] at hq₀_pred
                  rw [hdec0] at hq₀_pred; cases hq₀_pred
              | some p₀ =>
                  rcases p₀ with ⟨y₀, j₀⟩
                  simp only [hdec0]
                  have hy₀R : y₀ ∉ R := by
                    dsimp only [findPred, n] at hq₀_pred
                    rw [hdec0] at hq₀_pred; exact of_decide_eq_true hq₀_pred
                  have hq₀_eq : q₀ = blockQuery (wordOfFin n y₀) j₀.val :=
                    (decodeBlockQuery_eq_some_iff n q₀ y₀ j₀).mp hdec0
                  have hq₀_in_halting : ∀ β ∈ freeBlockSet R α, ∀ v tr r,
                      runAt β = some (v, tr, r) → q₀ ∈ tr := by
                    intro β hβ vβ trβ rβ hrunβ
                    have hagreeP : ∀ q, predQ q = true →
                        oracleWith base (oracleOfPrefix (patchSlice base k g β₀)) q =
                        oracleWith base (oracleOfPrefix (patchSlice base k g β)) q := by
                      intro q hp
                      apply oracleWith_patchSlice_agree_outside base k g R β₀ β
                        (fun y hy => ((Finset.mem_filter.mp hβ₀_mem).2 y hy).trans
                          ((Finset.mem_filter.mp hβ).2 y hy).symm)
                      dsimp only [predQ, n] at hp
                      cases hdec : decodeBlockQuery (towerLen k) q with
                      | none => trivial
                      | some p => rw [hdec] at hp; exact of_decide_eq_true hp
                    rcases evalTerm_first_escape hagreeP hrun₀ hrunβ with
                      ⟨hallP, _, _, _⟩ | ⟨pre, q', suf₁, suf₂, hpre, hq', htr₀_eq, htrβ_eq⟩
                    · have hp0 := hallP q₀ hq₀_mem
                      rw [hfind_eq_not q₀, hp0] at hq₀_pred; cases hq₀_pred
                    · have hfind_q' : tr₀.find? findPred = some q' := by
                        dsimp only [tr₀]; rw [htr₀_eq, List.find?_append]
                        have hpre_none : pre.find? findPred = none :=
                          List.find?_eq_none.mpr (fun w hw => by rw [hfind_eq_not w, hpre w hw]; simp)
                        rw [hpre_none]
                        have hq'_true : findPred q' = true := by rw [hfind_eq_not q', hq']; rfl
                        simp [hq'_true]
                      rw [hfind] at hfind_q'
                      rw [Option.some.inj hfind_q', htrβ_eq]
                      exact List.mem_append_right pre (List.mem_cons_self ..)
                  have hih_all := fun u : Fin n → Bool => ih (insert y₀ R) (Function.update α y₀ u)
                    (by rw [Finset.card_insert_of_notMem hy₀R]; omega) (fun β hβ v tr r hrun y hy => by
                      have hβR : β ∈ freeBlockSet R α := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => by
                        have hzy : z ≠ y₀ := fun h => hy₀R (h ▸ hz)
                        simpa [Function.update, hzy] using
                          (Finset.mem_filter.mp hβ).2 z (Finset.mem_insert_of_mem hz)⟩
                      rcases Finset.mem_insert.mp hy with rfl | hyR'
                      · exact ⟨j₀, hq₀_eq ▸ hq₀_in_halting β hβR v tr r hrun⟩
                      · exact hR_queried β hβR v tr r hrun y hyR')
                  refine ⟨⟨hy₀R, fun u => (hih_all u).1⟩, fun β hβ => ?_⟩
                  have hβ_ins : β ∈ freeBlockSet (insert y₀ R) (Function.update α y₀ (β y₀)) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => by
                      rcases Finset.mem_insert.mp hz with rfl | hzR
                      · simp
                      · have hzy : z ≠ y₀ := fun h => hy₀R (h ▸ hzR)
                        simp [Function.update, hzy, (Finset.mem_filter.mp hβ).2 z hzR]⟩
                  have hchild := (hih_all (β y₀)).2 β hβ_ins
                  refine ⟨hchild.1, ?_, ?_⟩
                  · rintro ⟨v, tr, r, hrun, y, hyR, hq, hz⟩
                    dsimp only [BlockTree.hitZero]; rw [Bool.or_eq_true, decide_eq_true_eq]
                    by_cases hyy : y = y₀
                    · subst hyy; exact Or.inl hz
                    · exact Or.inr (hchild.2.1 ⟨v, tr, r, hrun, y,
                        fun h => by rcases Finset.mem_insert.mp h with rfl | h' <;> contradiction, hq, hz⟩)
                  · intro v tr r hrun hhit
                    dsimp only [BlockTree.hitZero] at hhit; rw [Bool.or_eq_true, decide_eq_true_eq] at hhit
                    rcases hhit with hzero | hch
                    · exact ⟨y₀, hy₀R, ⟨j₀, hq₀_eq ▸ hq₀_in_halting β hβ v tr r hrun⟩, hzero⟩
                    · rcases hchild.2.2 v tr r hrun hch with ⟨y, hyins, hq, hz⟩
                      exact ⟨y, fun h => hyins (Finset.mem_insert_of_mem h), hq, hz⟩
        · rename_i hnone
          refine ⟨trivial, fun β hβ => ?_⟩
          have hβ_none : runAt β = none := by
            cases hr : runAt β with
            | none => rfl
            | some res => exact absurd ⟨β, hβ, by simp [runAt, x, n, hr]⟩ hnone
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [BlockTree.eval, DetOracleProg.accepts]
            change false = (match runAt β with | some (v, _, _) => !v.isEmpty | none => false)
            rw [hβ_none]
          · rintro ⟨_, _, _, hrun', _⟩; rw [hβ_none] at hrun'; cases hrun'
          · intro _ _ _ _ hhit; simp [BlockTree.hitZero] at hhit
  have hmain := hspec (M.clock.eval n) ∅ (fun _ _ => false) (by simp) (by simp)
  refine ⟨buildDetBlockTree base M k g (M.clock.eval n) ∅ (fun _ _ => false), hmain.1, fun β => ?_⟩
  have hβ_mem : β ∈ freeBlockSet ∅ (fun _ _ => false) := by simp [freeBlockSet]
  have hb := hmain.2 β hβ_mem
  refine ⟨hb.1, ?_, ?_⟩
  · rintro ⟨v, tr, r, hrun, y, j, hj, hzero⟩
    apply hb.2.1
    have hrun' : runAt β = some (v, tr, r) := by
      dsimp only [runAt, DetOracleProg.run, x]
      simpa using hrun
    refine ⟨v, tr, r, hrun', y, Finset.notMem_empty y, ⟨j, hj⟩, fun j' => ?_⟩
    have := hzero j'
    rwa [patchSlice_at_coord] at this
  · intro hacc hhit
    unfold DetOracleProg.accepts at hacc
    cases hrun : runAt β with
    | none =>
        have hacc' : (match runAt β with | some (v, _, _) => !v.isEmpty | none => false) = true :=
          hacc
        rw [hrun] at hacc'; cases hacc'
    | some res =>
        rcases res with ⟨v, tr, r⟩
        rcases hb.2.2 v tr r hrun hhit with ⟨y, _, ⟨j, hj⟩, hzero⟩
        have hrun' : evalTerm (oracleWith base (oracleOfPrefix (patchSlice base k g β)))
            (M.clock.eval (towerLen k)) [List.replicate (towerLen k) true] M.body = some (v, tr, r) := by
          dsimp only [runAt, DetOracleProg.run, x] at hrun
          simpa using hrun
        refine ⟨v, tr, r, hrun', y, j, hj, fun j' => ?_⟩
        rw [patchSlice_at_coord]; exact hzero j'

/-- Helper: existence of `r` with `(p / q : ℚ) ^ r < ε` whenever `0 ≤ p < q` and `0 < ε`. -/
theorem exists_ratio_pow_lt {p q : Nat} (hq : 0 < q) (hpq : p < q) {ε : ℚ} (hε : 0 < ε) :
    ∃ r : Nat, ((p : ℚ) / (q : ℚ)) ^ r < ε := by
  by_cases hp0 : p = 0
  · subst hp0; exact ⟨1, by simpa using hε⟩
  · have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Nat.pos_of_ne_zero hp0)
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
    have hqp_gt : (0 : ℚ) < ((q - p : Nat) : ℚ) / (p : ℚ) := by
      have : (0 : ℚ) < ((q - p : Nat) : ℚ) := by exact_mod_cast (by omega : 0 < q - p)
      exact div_pos this hp_pos
    have hinv_eq : (q : ℚ) / (p : ℚ) = 1 + ((q - p : Nat) : ℚ) / (p : ℚ) := by
      have hcast : ((q - p : Nat) : ℚ) = (q : ℚ) - (p : ℚ) := Nat.cast_sub (le_of_lt hpq)
      rw [hcast]; field_simp; ring
    let r : Nat := ε.den * p + 1
    refine ⟨r, ?_⟩
    have hbern := one_add_mul_le_pow (((q - p : Nat) : ℚ) / (p : ℚ)) (le_of_lt hqp_gt) r
    rw [← hinv_eq] at hbern
    have h1_lt_εinv : (1 : ℚ) / ε < 1 + (r : ℚ) * (((q - p : Nat) : ℚ) / (p : ℚ)) := by
      have hnum : (1 : ℚ) ≤ (ε.num : ℚ) := by
        have hpos : (0 : Int) < ε.num := Rat.num_pos.mpr hε
        exact_mod_cast (by omega : (1 : Int) ≤ ε.num)
      have hε_eq : ε = (ε.num : ℚ) / (ε.den : ℚ) := (Rat.num_div_den ε).symm
      have hden_pos : (0 : ℚ) < (ε.den : ℚ) := by exact_mod_cast ε.pos
      have hεinv_le : (1 : ℚ) / ε ≤ (ε.den : ℚ) := by
        conv_lhs => rw [hε_eq, one_div_div]
        exact div_le_self (le_of_lt hden_pos) hnum
      have hqp_ge1 : (1 : ℚ) ≤ ((q - p : Nat) : ℚ) := by exact_mod_cast (by omega : 1 ≤ q - p)
      have hr_ge : (ε.den : ℚ) * (p : ℚ) < (r : ℚ) := by
        dsimp only [r]; push_cast; linarith
      have hmul_gt : (ε.den : ℚ) < (r : ℚ) * (((q - p : Nat) : ℚ) / (p : ℚ)) := by
        rw [mul_div_assoc', lt_div_iff₀ hp_pos]
        have h2 : (r : ℚ) * 1 ≤ (r : ℚ) * ((q - p : Nat) : ℚ) :=
          mul_le_mul_of_nonneg_left hqp_ge1 (Nat.cast_nonneg r)
        linarith
      linarith
    have hpow_gt : (1 : ℚ) / ε < ((q : ℚ) / (p : ℚ)) ^ r := lt_of_lt_of_le h1_lt_εinv hbern
    have hpow_pos : (0 : ℚ) < ((q : ℚ) / (p : ℚ)) ^ r := by positivity
    have hprod : ((p : ℚ) / (q : ℚ)) ^ r * ((q : ℚ) / (p : ℚ)) ^ r = 1 := by
      rw [← mul_pow]
      have h1 : ((p : ℚ) / (q : ℚ)) * ((q : ℚ) / (p : ℚ)) = 1 := by field_simp
      rw [h1, one_pow]
    have hlt1 : (1 : ℚ) < ε * ((q : ℚ) / (p : ℚ)) ^ r := by
      have := mul_lt_mul_of_pos_left hpow_gt hε
      have hcancel : ε * (1 / ε) = 1 := by field_simp
      linarith
    nlinarith

private theorem sum_pair_cover_le_local (w : Nat → Nat → ℚ) (hw : ∀ a b, 0 ≤ w a b) (N : Nat) :
    (Finset.range N).sum (fun p => w (Nat.unpair p).1 (Nat.unpair p).2) ≤
      (Finset.range N).sum (fun a => (Finset.range N).sum (fun b => w a b)) := by
  have hsub : (Finset.range N).image Nat.unpair ⊆ (Finset.range N) ×ˢ (Finset.range N) := by
    intro ab hab
    rcases Finset.mem_image.mp hab with ⟨p, hp, rfl⟩
    have hpN : p < N := Finset.mem_range.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.unpair_left_le p) hpN),
      Finset.mem_range.mpr (lt_of_le_of_lt (Nat.unpair_right_le p) hpN)⟩
  have hinj : Set.InjOn Nat.unpair (Finset.range N : Set Nat) := by
    intro p₁ _ p₂ _ h
    have := congrArg (fun q => Nat.pair q.1 q.2) h
    simpa [Nat.pair_unpair] using this
  calc (Finset.range N).sum (fun p => w (Nat.unpair p).1 (Nat.unpair p).2)
      = ((Finset.range N).image Nat.unpair).sum (fun ab => w ab.1 ab.2) :=
        (Finset.sum_image (f := fun ab => w ab.1 ab.2) (fun a ha b hb h =>
          hinj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h)).symm
    _ ≤ ((Finset.range N) ×ˢ (Finset.range N)).sum (fun ab => w ab.1 ab.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ab _ _ => hw ab.1 ab.2)
    _ = (Finset.range N).sum (fun a => (Finset.range N).sum (fun b => w a b)) :=
        Finset.sum_product _ _ _

/-- Reusable stopping-time measure-zero criterion: if for every `ε > 0` there is a sequence of
prefix horizons `H_seq : Nat → Nat` and prefix families `B t` covering `S` whose partial sums of
normalized cardinalities stay strictly below `ε`, then `HasMeasureZero S`. -/
theorem hasMeasureZero_of_disjoint_prefix_stages {S : Set Oracle}
    (hcover : ∀ ε : ℚ, 0 < ε →
      ∃ (H_seq : Nat → Nat) (B : ∀ t : Nat, Finset (Fin (H_seq t) → Bool)),
        (∀ A ∈ S, ∃ t : Nat, oraclePrefix (H_seq t) A ∈ B t) ∧
        (∀ T : Nat,
          (Finset.range T).sum (fun t => ((B t).card : ℚ) / (2 : ℚ) ^ H_seq t) ≤ ε)) :
    HasMeasureZero S := by
  intro ε hε
  obtain ⟨H_seq, B, hmem, hsum_le⟩ := hcover (ε / 2) (by linarith)
  let cs (t : Nat) : List Cylinder := (B t).toList.map (prefixCylinder (H_seq t))
  have hcs_sum : ∀ t : Nat, ((cs t).map Cylinder.weight).sum =
      ((B t).card : ℚ) / (2 : ℚ) ^ H_seq t := by
    intro t
    have hmap : (cs t).map Cylinder.weight =
        List.replicate (B t).toList.length ((1 / 2 : ℚ) ^ H_seq t) := by
      apply List.ext_getElem
      · simp [cs]
      · intro i h1 h2
        simp [cs, prefixCylinder_weight]
    rw [hmap, List.sum_replicate, nsmul_eq_mul, Finset.length_toList]
    have hpow : (1 / 2 : ℚ) ^ H_seq t = ((2 : ℚ) ^ H_seq t)⁻¹ := by rw [one_div, inv_pow]
    rw [hpow, div_eq_mul_inv]
  have hstage_cov : ∀ t : Nat, ∃ cover : Nat → Cylinder,
      (∀ A : Oracle, oraclePrefix (H_seq t) A ∈ B t → ∃ i : Nat, (cover i).mem A) ∧
      (∀ M : Nat, (Finset.range M).sum (fun i => (cover i).weight) <
        ((B t).card : ℚ) / (2 : ℚ) ^ H_seq t + (ε / 2) * (1 / 2 : ℚ) ^ (t + 1)) := by
    intro t
    have hpos : 0 < ((B t).card : ℚ) / (2 : ℚ) ^ H_seq t + (ε / 2) * (1 / 2 : ℚ) ^ (t + 1) := by
      positivity
    apply exists_cover_of_finset hpos (cs t)
    · intro A hA
      exact ⟨prefixCylinder (H_seq t) (oraclePrefix (H_seq t) A),
        List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hA, rfl⟩,
        mem_prefixCylinder_oraclePrefix (H_seq t) A⟩
    · rw [hcs_sum t]
      have hterm : (0 : ℚ) < (ε / 2) * (1 / 2 : ℚ) ^ (t + 1) := by positivity
      linarith
  choose cov hcov_t hsum_t using hstage_cov
  refine ⟨fun p => cov (Nat.unpair p).1 (Nat.unpair p).2, ?_, ?_⟩
  · intro A hA
    obtain ⟨t, ht⟩ := hmem A hA
    obtain ⟨i, hi⟩ := hcov_t t A ht
    exact ⟨Nat.pair t i, by simpa [Nat.unpair_pair] using hi⟩
  · intro N
    have hle := sum_pair_cover_le_local (fun a b => (cov a b).weight)
      (fun a b => (cov a b).weight_nonneg) N
    have hrow : (Finset.range N).sum (fun a => (Finset.range N).sum (fun b => (cov a b).weight)) ≤
        (Finset.range N).sum (fun a =>
          ((B a).card : ℚ) / (2 : ℚ) ^ H_seq a + (ε / 2) * (1 / 2 : ℚ) ^ (a + 1)) :=
      Finset.sum_le_sum (fun a _ => le_of_lt (hsum_t a N))
    rw [Finset.sum_add_distrib] at hrow
    have h1 := hsum_le N
    have h2 : (Finset.range N).sum (fun a => (ε / 2) * (1 / 2 : ℚ) ^ (a + 1)) < ε / 2 := by
      rw [← Finset.mul_sum]
      have hhalf := sum_half_pow_succ_lt_one N
      nlinarith
    linarith


/-- Extract coordinates `< sliceHorizon k` from any prefix `f : Fin H → Bool` (defaulting to
`false` past `H`). -/
def sliceAt (k : Nat) {H : Nat} (f : Fin H → Bool) : Fin (sliceHorizon k) → Bool :=
  fun i => if h : i.val < H then f ⟨i.val, h⟩ else false

/-- `sliceAt k` on `oraclePrefix H A` equals `oraclePrefix (sliceHorizon k) A` when
`sliceHorizon k ≤ H`. -/
theorem sliceAt_oraclePrefix {H k : Nat} (hH : sliceHorizon k ≤ H) (A : Oracle) :
    sliceAt k (oraclePrefix H A) = oraclePrefix (sliceHorizon k) A := by
  funext i
  have hi : i.val < H := lt_of_lt_of_le i.isLt hH
  simp [sliceAt, hi, oraclePrefix]

/-- `sliceAt k` is the identity on `Fin (sliceHorizon k) → Bool`. -/
theorem sliceAt_self {k : Nat} (f : Fin (sliceHorizon k) → Bool) :
    sliceAt k f = f := by
  funext i
  simp [sliceAt, i.isLt]

/-- Nested `sliceAt` simplifies when `k₁ ≤ k₂` and `sliceHorizon k₂ ≤ H`. -/
theorem sliceAt_sliceAt {H k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (hH : sliceHorizon k₂ ≤ H)
    (f : Fin H → Bool) :
    sliceAt k₁ (sliceAt k₂ f) = sliceAt k₁ f := by
  funext i
  have h12 : sliceHorizon k₁ ≤ sliceHorizon k₂ := slicePrevHorizon_mono (Nat.succ_le_succ hk)
  have hi2 : i.val < sliceHorizon k₂ := lt_of_lt_of_le i.isLt h12
  have hiH : i.val < H := lt_of_lt_of_le hi2 hH
  simp [sliceAt, hi2, hiH]

/-- If `f ∈ extSet hle f₁` and `sliceHorizon k ≤ N₁`, then `sliceAt k f = sliceAt k f₁`. -/
theorem sliceAt_of_mem_extSet {N₁ N₂ k : Nat} {hle : N₁ ≤ N₂} {f₁ : Fin N₁ → Bool}
    {f : Fin N₂ → Bool} (hf : f ∈ extSet hle f₁) (hk : sliceHorizon k ≤ N₁) :
    sliceAt k f = sliceAt k f₁ := by
  funext i
  have hi1 : i.val < N₁ := lt_of_lt_of_le i.isLt hk
  have hi2 : i.val < N₂ := lt_of_lt_of_le hi1 hle
  simp only [sliceAt, hi1, hi2, ↓reduceDIte]
  exact (Finset.mem_filter.mp hf).2 ⟨i.val, hi1⟩

/-- `extSet (Nat.zero_le N) Fin.elim0` equals `Finset.univ`. -/
theorem extSet_zero_eq_univ (N : Nat) :
    extSet (Nat.zero_le N) Fin.elim0 = Finset.univ := by
  ext f; simp [extSet]

private theorem card_filter_univ_le_of_extSet {N₁ N₂ : Nat} (hle : N₁ ≤ N₂) (c : ℚ)
    (Q : (Fin N₂ → Bool) → Prop) [DecidablePred Q]
    (hbound : ∀ f₀ : Fin N₁ → Bool, (((extSet hle f₀).filter Q).card : ℚ) ≤ c * (2 : ℚ) ^ (N₂ - N₁)) :
    ((Finset.univ.filter Q).card : ℚ) ≤ c * (2 : ℚ) ^ N₂ := by
  have htw := card_filter_extSet_tower (Nat.zero_le N₁) hle Fin.elim0 Q
  rw [extSet_zero_eq_univ] at htw
  rw [htw, Nat.cast_sum]
  calc ∑ f₀ ∈ extSet (Nat.zero_le N₁) Fin.elim0, (((extSet hle f₀).filter Q).card : ℚ)
      ≤ ∑ _f₀ ∈ extSet (Nat.zero_le N₁) Fin.elim0, c * (2 : ℚ) ^ (N₂ - N₁) :=
        Finset.sum_le_sum (fun f₀ _ => hbound f₀)
    _ = (2 : ℚ) ^ N₁ * (c * (2 : ℚ) ^ (N₂ - N₁)) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_extSet]; simp
    _ = c * (2 : ℚ) ^ N₂ := by
        have hp : (2 : ℚ) ^ N₁ * (2 : ℚ) ^ (N₂ - N₁) = (2 : ℚ) ^ N₂ := by
          rw [← pow_add]; congr 1; omega
        rw [show (2 : ℚ) ^ N₁ * (c * (2 : ℚ) ^ (N₂ - N₁)) =
          c * ((2 : ℚ) ^ N₁ * (2 : ℚ) ^ (N₂ - N₁)) by ring, hp]

/-- Whether slice `k` of prefix `f : Fin (sliceHorizon k) → Bool` contains an all-`false` block. -/
def hasZeroSlice (base : Option Oracle) (k : Nat) (f : Fin (sliceHorizon k) → Bool) : Prop :=
  ∃ y : Fin (2 ^ towerLen k), ∀ j : Fin (towerLen k), f (sliceCoord base k y j) = false

/-- `hasZeroSlice base k (oraclePrefix (sliceHorizon k) A)` is equivalent to
`L_Kurtz (oracleWith base A) (List.replicate (towerLen k) true)`. -/
theorem hasZeroSlice_iff_L_Kurtz (base : Option Oracle) (A : Oracle) (k : Nat) :
    hasZeroSlice base k (oraclePrefix (sliceHorizon k) A) ↔
    L_Kurtz (oracleWith base A) (List.replicate (towerLen k) true) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨⟨k, rfl⟩, wordOfFin (towerLen k) y, by simp [wordOfFin_length], fun j hj => ?_⟩
    simp only [List.length_replicate] at hj
    rw [oracleWith_blockQuery]
    have hbit := hy ⟨j, hj⟩
    dsimp only [oraclePrefix, sliceCoord] at hbit
    simpa [natToWord_wordToNat] using hbit
  · rintro ⟨_, y, hylen, hy⟩
    simp only [List.length_replicate] at hylen hy
    have hex : ∃ yf : Fin (2 ^ towerLen k), wordOfFin (towerLen k) yf = y := by
      rw [← hylen]; exact exists_wordOfFin y
    obtain ⟨yf, hyf⟩ := hex
    refine ⟨yf, fun j => ?_⟩
    have hbit := hy j.val j.isLt
    rw [oracleWith_blockQuery] at hbit
    dsimp only [oraclePrefix, sliceCoord]
    rw [natToWord_wordToNat, hyf]
    exact hbit

/-- With Cantor measure `1` over `A`, `L_Kurtz (oracleWith base A)` is `P^{oracleWith base A}`-immune
(uniformly for both bare random oracles `base = none` and relativized extensions `base = some B`). -/
theorem hasMeasureOne_L_Kurtz_PImmune (base : Option Oracle) :
    HasMeasureOne (fun A => IsPImmune (oracleWith base A) (L_Kurtz (oracleWith base A))) := by
  classical
  refine hasMeasureOne_mono (fun A ⟨hinf, hno⟩ => ⟨hinf, hno⟩)
    (hasMeasureOne_and (hasMeasureOne_L_Kurtz_infinite base) ?_)
  unfold HasMeasureOne
  have hsub : {A : Oracle | ¬ ∀ L' : Word → Prop, InP (oracleWith base A) L' →
        (∀ x, L' x → L_Kurtz (oracleWith base A) x) → ¬ IsInfinite L'} ⊆
      ⋃ M : DetOracleProg, {A : Oracle |
        IsInfinite (fun x => M.accepts (oracleWith base A) x = true) ∧
        ∀ x, M.accepts (oracleWith base A) x = true → L_Kurtz (oracleWith base A) x} := by
    intro A hA
    push Not at hA
    rcases hA with ⟨L', ⟨M, hM⟩, hsubL, hinfL⟩
    refine Set.mem_iUnion.mpr ⟨M, ?_, ?_⟩
    · intro N
      obtain ⟨x, hxlen, hxL⟩ := hinfL N
      exact ⟨x, hxlen, (M.decides_iff_accepts hM x).mp hxL⟩
    · intro x hxacc
      exact hsubL x ((M.decides_iff_accepts hM x).mpr hxacc)
  refine hasMeasureZero_mono hsub (hasMeasureZero_iUnion_equiv detProgEquivNat (fun M => ?_))
  let qPoly : PolyBound := PolyBound.add (PolyBound.add ⟨1, 1⟩ (PolyBound.const (maxConstLen M.body + 2)))
    M.clock
  obtain ⟨k₁, hk₁⟩ := exists_poly_lt_towerLen qPoly
  obtain ⟨k₂, hk₂⟩ := exists_two_pow_mul_poly_le_towerLen M.clock
  let k₀ : Nat := max k₁ k₂
  have hqlen_lt : ∀ k ≥ k₀,
      max (towerLen k) (maxConstLen M.body) + M.clock.eval (towerLen k) + 1 ≤
      towerLen (k + 1) := by
    intro k hk
    have h1 := hk₁ k (le_trans (le_max_left k₁ k₂) hk)
    dsimp only [qPoly] at h1
    have h2 := PolyBound.le_add (PolyBound.add ⟨1, 1⟩ (PolyBound.const (maxConstLen M.body + 2)))
      M.clock (towerLen k)
    have h3 := PolyBound.le_add ⟨1, 1⟩ (PolyBound.const (maxConstLen M.body + 2)) (towerLen k)
    have hlin : towerLen k ≤ (⟨1, 1⟩ : PolyBound).eval (towerLen k) := by
      simp [PolyBound.eval]; omega
    have hcon : maxConstLen M.body + 2 ≤
        (PolyBound.const (maxConstLen M.body + 2)).eval (towerLen k) := by
      simp [PolyBound.const, PolyBound.eval]
    omega
  have hclock_ratio : ∀ k ≥ k₀,
      2 ^ (k + 1) * (M.clock.eval (towerLen k) + 1) ≤ 2 ^ towerLen k :=
    fun k hk => hk₂ k (le_trans (le_max_right k₁ k₂) hk)
  let sliceAcc (k : Nat) (f : Fin (sliceHorizon k) → Bool) : Bool :=
    M.accepts (oracleWith base (oracleOfPrefix f)) (List.replicate (towerLen k) true)
  let sliceHit (k : Nat) (f : Fin (sliceHorizon k) → Bool) : Prop :=
    detSliceHitZero base M k f
  let sliceBlindValid (k : Nat) (f : Fin (sliceHorizon k) → Bool) : Prop :=
    sliceAcc k f = true ∧ ¬ sliceHit k f ∧ hasZeroSlice base k f
  let sliceBlindLie (k : Nat) (f : Fin (sliceHorizon k) → Bool) : Prop :=
    sliceAcc k f = true ∧ ¬ sliceHit k f ∧ ¬ hasZeroSlice base k f
  let noBadOn (k : Nat) (f : Fin (sliceHorizon k) → Bool) : Prop :=
    ¬ sliceHit k f ∧ ¬ sliceBlindLie k f
  have hrun_prefix : ∀ k ≥ k₀, ∀ A : Oracle,
      M.run (oracleWith base A) (List.replicate (towerLen k) true) =
      M.run (oracleWith base (oracleOfPrefix (oraclePrefix (sliceHorizon k) A)))
        (List.replicate (towerLen k) true) := by
    intro k hk A
    unfold DetOracleProg.run
    apply evalTerm_oracle_agree_le_len
    intro q hq
    apply oracleWith_agree_of_prefix (N := sliceHorizon k) rfl
      (L := max (towerLen k) (maxConstLen M.body) + M.clock.eval (towerLen k))
    · exact Nat.pow_le_pow_right (by omega) (hqlen_lt k hk)
    · have hlen : maxEnvLen [List.replicate (towerLen k) true] = towerLen k := by
        simp [maxEnvLen]
      simpa [hlen] using hq
  -- Part 1: `IOHit` has measure 0 by Borel–Cantelli (`hasMeasureZero_of_tail_covers`).
  let IOHit : Set Oracle := {A : Oracle | ∀ K : Nat, ∃ k ≥ K, sliceHit k (oraclePrefix (sliceHorizon k) A)}
  have hIOHit_zero : HasMeasureZero IOHit := by
    let B_hit (k : Nat) : Finset (Fin (sliceHorizon k) → Bool) := Finset.univ.filter (sliceHit k)
    let cs (k : Nat) : List Cylinder := (B_hit k).toList.map (prefixCylinder (sliceHorizon k))
    apply hasMeasureZero_of_tail_covers k₀ cs
    · intro k _ A hA
      exact ⟨prefixCylinder (sliceHorizon k) (oraclePrefix (sliceHorizon k) A),
        List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩), rfl⟩,
        mem_prefixCylinder_oraclePrefix (sliceHorizon k) A⟩
    · intro k hk
      have hmap : (cs k).map Cylinder.weight =
          List.replicate (B_hit k).toList.length ((1 / 2 : ℚ) ^ sliceHorizon k) := by
        apply List.ext_getElem
        · simp [cs]
        · intro i h1 h2; simp [cs, prefixCylinder_weight]
      rw [hmap, List.sum_replicate, nsmul_eq_mul, Finset.length_toList]
      have hpow : (1 / 2 : ℚ) ^ sliceHorizon k = ((2 : ℚ) ^ sliceHorizon k)⁻¹ := by
        rw [one_div, inv_pow]
      rw [hpow, ← div_eq_mul_inv]
      have hcard_hit : (B_hit k).card * 2 ^ towerLen k ≤
          M.clock.eval (towerLen k) * 2 ^ sliceHorizon k := by
        have hlift := card_filter_extSet_tower (Nat.zero_le (slicePrevHorizon k))
          (slicePrevHorizon_le_horizon k) Fin.elim0 (sliceHit k)
        rw [extSet_zero_eq_univ] at hlift
        have hsum_all := card_filter_extSet_tower (Nat.zero_le (slicePrevHorizon k))
          (slicePrevHorizon_le_horizon k) Fin.elim0 (fun _ => True)
        simp only [extSet_zero_eq_univ, Finset.filter_true, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum_all
        have hper_f0 : ∀ f₀ : Fin (slicePrevHorizon k) → Bool,
            ((extSet (slicePrevHorizon_le_horizon k) f₀).filter (sliceHit k)).card * 2 ^ towerLen k ≤
            M.clock.eval (towerLen k) * (extSet (slicePrevHorizon_le_horizon k) f₀).card := by
          intro f₀
          rw [card_filter_slice_decomp base k f₀ (sliceHit k)]
          have htot := card_filter_slice_decomp base k f₀ (fun _ => True)
          simp only [Finset.filter_true] at htot
          rw [htot, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_le_sum
          intro g _
          obtain ⟨t, htFresh, htspec⟩ := exists_blockTree_for_det base M k g
          have hsub_t : Finset.univ.filter (fun β : BlockMap (towerLen k) =>
                sliceHit k (patchSlice base k g β)) ⊆
              (freeBlockSet ∅ (fun _ _ => false)).filter (fun β => t.hitZero β = true) := by
            intro β hβ
            exact Finset.mem_filter.mpr ⟨by simp [freeBlockSet], (htspec β).2.1 (Finset.mem_filter.mp hβ).2⟩
          calc (Finset.univ.filter (fun β => sliceHit k (patchSlice base k g β))).card * 2 ^ towerLen k
              ≤ ((freeBlockSet ∅ (fun _ _ => false)).filter (fun β => t.hitZero β = true)).card *
                  2 ^ towerLen k := Nat.mul_le_mul_right _ (Finset.card_le_card hsub_t)
            _ ≤ M.clock.eval (towerLen k) * (freeBlockSet ∅ (fun _ _ => false)).card :=
                card_hitZero_le t ∅ (fun _ _ => false) htFresh
            _ = M.clock.eval (towerLen k) * (Finset.univ : Finset (BlockMap (towerLen k))).card := by
                simp [freeBlockSet]
        change (Finset.univ.filter (sliceHit k)).card * 2 ^ towerLen k ≤ _
        rw [hlift, Finset.sum_mul, extSet_zero_eq_univ]
        calc ∑ f₀ : Fin (slicePrevHorizon k) → Bool,
              ((extSet (slicePrevHorizon_le_horizon k) f₀).filter (sliceHit k)).card * 2 ^ towerLen k
            ≤ ∑ f₀ : Fin (slicePrevHorizon k) → Bool,
                M.clock.eval (towerLen k) * (extSet (slicePrevHorizon_le_horizon k) f₀).card :=
              Finset.sum_le_sum (fun f₀ _ => hper_f0 f₀)
          _ = M.clock.eval (towerLen k) *
                ∑ f₀ : Fin (slicePrevHorizon k) → Bool,
                  (extSet (slicePrevHorizon_le_horizon k) f₀).card := by rw [← Finset.mul_sum]
          _ = M.clock.eval (towerLen k) * 2 ^ sliceHorizon k := by rw [← hsum_all]
      have h2H_pos : (0 : ℚ) < (2 : ℚ) ^ sliceHorizon k := by positivity
      have h2k1_pos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
      have hcardQ : ((B_hit k).card : ℚ) * (2 : ℚ) ^ towerLen k ≤
          (M.clock.eval (towerLen k) : ℚ) * (2 : ℚ) ^ sliceHorizon k := by exact_mod_cast hcard_hit
      have hratQ : (2 : ℚ) ^ (k + 1) * ((M.clock.eval (towerLen k) : ℚ) + 1) ≤
          (2 : ℚ) ^ towerLen k := by exact_mod_cast hclock_ratio k hk
      rw [div_le_iff₀ h2H_pos, one_div, inv_pow]
      have hmul : ((B_hit k).card : ℚ) * (2 : ℚ) ^ (k + 1) ≤ (2 : ℚ) ^ sliceHorizon k := by
        have h1 : ((B_hit k).card : ℚ) * (2 : ℚ) ^ (k + 1) * ((M.clock.eval (towerLen k) : ℚ) + 1) ≤
            ((B_hit k).card : ℚ) * (2 : ℚ) ^ towerLen k := by nlinarith
        have hmpos : (0 : ℚ) < (M.clock.eval (towerLen k) : ℚ) + 1 := by positivity
        nlinarith
      have hinv : ((2 : ℚ) ^ (k + 1))⁻¹ * (2 : ℚ) ^ sliceHorizon k * (2 : ℚ) ^ (k + 1) =
          (2 : ℚ) ^ sliceHorizon k := by field_simp
      nlinarith
  -- Part 2: For any `K`, `TailGood K` has measure 0 via the stopping-time `(3/4)^r` bound.
  let TailGood (K : Nat) : Set Oracle :=
    {A : Oracle |
      (∀ k ≥ K, noBadOn k (oraclePrefix (sliceHorizon k) A)) ∧
      ∀ N : Nat, ∃ k ≥ N, sliceBlindValid k (oraclePrefix (sliceHorizon k) A)}
  let goodStop (H k T r : Nat) (f : Fin H → Bool) : Prop :=
    ∃ s ≤ T, (∀ t < s, noBadOn (k + t) (sliceAt (k + t) f)) ∧
      r ≤ ((Finset.range s).filter (fun t => sliceBlindValid (k + t) (sliceAt (k + t) f))).card
  have hgoodStop_bound : ∀ (T k r H : Nat) (hH : slicePrevHorizon (k + T) ≤ H)
      (f₀ : Fin (slicePrevHorizon k) → Bool),
      (((extSet (le_trans (slicePrevHorizon_mono (Nat.le_add_right k T)) hH) f₀).filter
        (goodStop H k T r)).card : ℚ) ≤
      (3 / 4 : ℚ) ^ r * (2 : ℚ) ^ (H - slicePrevHorizon k) := by
    intro T
    induction T with
    | zero =>
        intro k r H hH f₀
        cases r with
        | zero =>
            simp only [pow_zero, one_mul]
            have hle := Finset.card_le_card (Finset.filter_subset (goodStop H k 0 0)
              (extSet (le_trans (slicePrevHorizon_mono (Nat.le_add_right k 0)) hH) f₀))
            rw [card_extSet] at hle; exact_mod_cast hle
        | succ r' =>
            have hempty : ((extSet (le_trans (slicePrevHorizon_mono (Nat.le_add_right k 0)) hH) f₀).filter
                (goodStop H k 0 (r' + 1))).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro f _ ⟨s, hs0, _, hrc⟩
              have hs : s = 0 := by omega
              subst hs; simp at hrc
            rw [hempty]; simp only [Nat.cast_zero]; positivity
    | succ T ih =>
        intro k r H hH f₀
        cases r with
        | zero =>
            simp only [pow_zero, one_mul]
            have hle := Finset.card_le_card (Finset.filter_subset (goodStop H k (T + 1) 0)
              (extSet (le_trans (slicePrevHorizon_mono (Nat.le_add_right k (T + 1))) hH) f₀))
            rw [card_extSet] at hle; exact_mod_cast hle
        | succ r' =>
            have hH' : slicePrevHorizon ((k + 1) + T) ≤ H := by
              simpa [Nat.add_assoc, Nat.add_comm 1 T] using hH
            have hstep_le : sliceHorizon k ≤ H :=
              le_trans (slicePrevHorizon_mono (by omega : k + 1 ≤ k + (T + 1))) hH
            have hsplit := card_filter_extSet_tower (slicePrevHorizon_le_horizon k) hstep_le f₀
              (goodStop H k (T + 1) (r' + 1))
            have hset_eq : extSet (le_trans (slicePrevHorizon_mono (Nat.le_add_right k (T + 1))) hH) f₀ =
                extSet (le_trans (slicePrevHorizon_le_horizon k) hstep_le) f₀ := rfl
            rw [hset_eq, hsplit]
            let E := extSet (slicePrevHorizon_le_horizon k) f₀
            have hper_f1 : ∀ f₁ ∈ E,
                (((extSet hstep_le f₁).filter (goodStop H k (T + 1) (r' + 1))).card : ℚ) ≤
                (if sliceBlindValid k f₁ then (3 / 4 : ℚ) ^ r' * (2 : ℚ) ^ (H - sliceHorizon k)
                 else if noBadOn k f₁ then (3 / 4 : ℚ) ^ (r' + 1) * (2 : ℚ) ^ (H - sliceHorizon k)
                 else 0) := by
              intro f₁ _
              have hres0 : ∀ f ∈ extSet hstep_le f₁, sliceAt k f = f₁ := fun f hf =>
                (sliceAt_of_mem_extSet hf (le_refl _)).trans (sliceAt_self f₁)
              by_cases hnb : noBadOn k f₁
              · have hshift : ∀ f ∈ extSet hstep_le f₁,
                    goodStop H k (T + 1) (r' + 1) f →
                    goodStop H (k + 1) T (if sliceBlindValid k f₁ then r' else r' + 1) f := by
                  intro f hf ⟨s, hsT, hnb_all, hcnt⟩
                  have hs_pos : 1 ≤ s := by
                    by_contra h0
                    have hs0 : s = 0 := by omega
                    subst hs0; simp at hcnt
                  refine ⟨s - 1, by omega, ?_, ?_⟩
                  · intro t ht
                    have h1 := hnb_all (t + 1) (by omega)
                    have heq : k + (t + 1) = (k + 1) + t := by omega
                    rwa [heq] at h1
                  · have hrange : Finset.range s = insert 0 ((Finset.range (s - 1)).image (· + 1)) := by
                      ext x
                      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
                      constructor
                      · intro hx; cases x with | zero => exact Or.inl rfl | succ x' => exact Or.inr ⟨x', by omega, rfl⟩
                      · rintro (rfl | ⟨x', hx', rfl⟩) <;> omega
                    have h0not : (0 : Nat) ∉ (Finset.range (s - 1)).image (· + 1) := by simp
                    have himg_card :
                        (((Finset.range (s - 1)).image (· + 1)).filter
                          (fun t => sliceBlindValid (k + t) (sliceAt (k + t) f))).card =
                        ((Finset.range (s - 1)).filter
                          (fun t => sliceBlindValid ((k + 1) + t) (sliceAt ((k + 1) + t) f))).card := by
                      refine Finset.card_bij (fun x _ => x - 1) ?_ ?_ ?_
                      · intro x hx
                        rcases Finset.mem_filter.mp hx with ⟨hximg, hxP⟩
                        rcases Finset.mem_image.mp hximg with ⟨t, ht, rfl⟩
                        have heq : k + (t + 1) = (k + 1) + t := by omega
                        refine Finset.mem_filter.mpr ⟨by simpa using ht, ?_⟩
                        rwa [heq] at hxP
                      · intro x₁ hx₁ x₂ hx₂ h
                        rcases Finset.mem_image.mp (Finset.mem_filter.mp hx₁).1 with ⟨t₁, _, rfl⟩
                        rcases Finset.mem_image.mp (Finset.mem_filter.mp hx₂).1 with ⟨t₂, _, rfl⟩
                        omega
                      · intro t ht
                        rcases Finset.mem_filter.mp ht with ⟨htr, htP⟩
                        have heq : k + (t + 1) = (k + 1) + t := by omega
                        exact ⟨t + 1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, htr, rfl⟩,
                          by rwa [heq]⟩, Nat.add_sub_cancel t 1⟩
                    rw [hrange, Finset.filter_insert] at hcnt
                    have h0_eq : sliceBlindValid (k + 0) (sliceAt (k + 0) f) ↔ sliceBlindValid k f₁ := by
                      simp only [Nat.add_zero, hres0 f hf]
                    by_cases hbv : sliceBlindValid k f₁
                    · have h0 : sliceBlindValid (k + 0) (sliceAt (k + 0) f) := h0_eq.mpr hbv
                      simp only [h0, hbv, ↓reduceIte] at hcnt ⊢
                      rw [Finset.card_insert_of_notMem (fun h => h0not (Finset.mem_filter.mp h).1),
                        himg_card] at hcnt
                      omega
                    · have h0 : ¬ sliceBlindValid (k + 0) (sliceAt (k + 0) f) := fun h => hbv (h0_eq.mp h)
                      simp only [h0, hbv, ↓reduceIte, himg_card] at hcnt ⊢
                      exact hcnt
                by_cases hbv : sliceBlindValid k f₁
                · simp only [hbv, ↓reduceIte]
                  have hsub_ih : (extSet hstep_le f₁).filter (goodStop H k (T + 1) (r' + 1)) ⊆
                      (extSet (le_trans (slicePrevHorizon_mono (Nat.le_add_right (k + 1) T)) hH') f₁).filter
                        (goodStop H (k + 1) T r') := by
                    intro f hf
                    rcases Finset.mem_filter.mp hf with ⟨hfe, hgs⟩
                    have hsh := hshift f hfe hgs
                    simp only [hbv, ↓reduceIte] at hsh
                    exact Finset.mem_filter.mpr ⟨hfe, hsh⟩
                  exact le_trans (by exact_mod_cast Finset.card_le_card hsub_ih) (ih (k + 1) r' H hH' f₁)
                · simp only [hbv, hnb, ↓reduceIte]
                  have hsub_ih : (extSet hstep_le f₁).filter (goodStop H k (T + 1) (r' + 1)) ⊆
                      (extSet (le_trans (slicePrevHorizon_mono (Nat.le_add_right (k + 1) T)) hH') f₁).filter
                        (goodStop H (k + 1) T (r' + 1)) := by
                    intro f hf
                    rcases Finset.mem_filter.mp hf with ⟨hfe, hgs⟩
                    have hsh := hshift f hfe hgs
                    simp only [hbv, ↓reduceIte] at hsh
                    exact Finset.mem_filter.mpr ⟨hfe, hsh⟩
                  exact le_trans (by exact_mod_cast Finset.card_le_card hsub_ih)
                    (ih (k + 1) (r' + 1) H hH' f₁)
              · have hbv_false : ¬ sliceBlindValid k f₁ := fun hbv => hnb ⟨hbv.2.1, fun hbl => hbl.2.2 hbv.2.2⟩
                simp only [hbv_false, hnb, ↓reduceIte]
                have hempty : ((extSet hstep_le f₁).filter (goodStop H k (T + 1) (r' + 1))).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro f hf ⟨s, _, hnb_all, hcnt⟩
                  have hs_pos : 1 ≤ s := by
                    by_contra h0
                    have hs0 : s = 0 := by omega
                    subst hs0; simp at hcnt
                  have hnb0 := hnb_all 0 (by omega)
                  simp only [Nat.add_zero, hres0 f hf] at hnb0
                  exact hnb hnb0
                rw [hempty]; simp
            let BV := E.filter (sliceBlindValid k)
            let BL := E.filter (sliceBlindLie k)
            let NE := E.filter (fun f₁ => noBadOn k f₁ ∧ ¬ sliceBlindValid k f₁)
            have hBV_le_3BL : BV.card ≤ 3 * BL.card := by
              dsimp only [BV, BL, E]
              rw [card_filter_slice_decomp base k f₀ (sliceBlindValid k),
                card_filter_slice_decomp base k f₀ (sliceBlindLie k), Finset.mul_sum]
              apply Finset.sum_le_sum
              intro g _
              obtain ⟨t, htFresh, htspec⟩ := exists_blockTree_for_det base M k g
              have hzs_iff : ∀ β : BlockMap (towerLen k),
                  hasZeroSlice base k (patchSlice base k g β) ↔ hasZeroBlock β := by
                intro β; constructor <;> rintro ⟨y, hy⟩ <;> refine ⟨y, fun j => ?_⟩
                · have := hy j; rwa [patchSlice_at_coord] at this
                · rw [patchSlice_at_coord]; exact hy j
              have hacc_hit_iff : ∀ β : BlockMap (towerLen k),
                  (sliceAcc k (patchSlice base k g β) = true ∧ ¬ sliceHit k (patchSlice base k g β)) ↔
                  (t.eval β = true ∧ t.hitZero β = false) := by
                intro β
                rcases htspec β with ⟨heval, hhit1, hhit2⟩
                dsimp only [sliceAcc, sliceHit]; rw [heval]
                constructor
                · rintro ⟨hacc, hnhit⟩
                  refine ⟨hacc, ?_⟩
                  cases hh : t.hitZero β with | false => rfl | true => exact absurd (hhit2 hacc hh) hnhit
                · rintro ⟨hacc, hnhit⟩
                  exact ⟨hacc, fun hh => by have h1 := hhit1 hh; rw [h1] at hnhit; cases hnhit⟩
              have hbv_eq : Finset.univ.filter (fun β : BlockMap (towerLen k) =>
                    sliceBlindValid k (patchSlice base k g β)) =
                  (freeBlockSet ∅ (fun _ _ => false)).filter (fun β =>
                    t.eval β = true ∧ t.hitZero β = false ∧ hasZeroBlock β) := by
                ext β
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, freeBlockSet,
                  Finset.notMem_empty, IsEmpty.forall_iff, implies_true, sliceBlindValid]
                rw [← and_assoc, hacc_hit_iff β, hzs_iff β, and_assoc]
              have hbl_eq : Finset.univ.filter (fun β : BlockMap (towerLen k) =>
                    sliceBlindLie k (patchSlice base k g β)) =
                  (freeBlockSet ∅ (fun _ _ => false)).filter (fun β =>
                    t.eval β = true ∧ t.hitZero β = false ∧ ¬ hasZeroBlock β) := by
                ext β
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, freeBlockSet,
                  Finset.notMem_empty, IsEmpty.forall_iff, implies_true, sliceBlindLie]
                rw [← and_assoc, hacc_hit_iff β, hzs_iff β, and_assoc]
              rw [hbv_eq, hbl_eq]
              have hn1 : 1 ≤ towerLen k := by have := towerLen_ge_four k; omega
              exact card_blindValid_le_three_mul_blindLie hn1 t ∅ (fun _ _ => false) htFresh (by simp)
            have hdisj_3 : BV.card + BL.card + NE.card ≤ E.card := by
              have hd12 : Disjoint BV BL := Finset.disjoint_left.mpr (fun f h1 h2 =>
                (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2.2)
              have hd12_3 : Disjoint (BV ∪ BL) NE := Finset.disjoint_left.mpr (fun f h1 h2 => by
                have hne := (Finset.mem_filter.mp h2).2
                rcases Finset.mem_union.mp h1 with hbv | hbl
                · exact hne.2 (Finset.mem_filter.mp hbv).2
                · exact hne.1.2 (Finset.mem_filter.mp hbl).2)
              have hsubE : (BV ∪ BL) ∪ NE ⊆ E := Finset.union_subset
                (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                (Finset.filter_subset _ _)
              have hc := Finset.card_le_card hsubE
              rwa [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12] at hc
            have hE_card : E.card = 2 ^ (sliceHorizon k - slicePrevHorizon k) :=
              card_extSet (slicePrevHorizon_le_horizon k) f₀
            have h43Q : (4 : ℚ) * (BV.card : ℚ) + 3 * (NE.card : ℚ) ≤
                3 * (2 : ℚ) ^ (sliceHorizon k - slicePrevHorizon k) := by
              exact_mod_cast (by omega : 4 * BV.card + 3 * NE.card ≤
                3 * 2 ^ (sliceHorizon k - slicePrevHorizon k))
            have hsum_step :
                ((∑ f₁ ∈ E,
                  ((extSet hstep_le f₁).filter (goodStop H k (T + 1) (r' + 1))).card : Nat) : ℚ) ≤
                (BV.card : ℚ) * ((3 / 4 : ℚ) ^ r' * (2 : ℚ) ^ (H - sliceHorizon k)) +
                (NE.card : ℚ) * ((3 / 4 : ℚ) ^ (r' + 1) * (2 : ℚ) ^ (H - sliceHorizon k)) := by
              rw [Nat.cast_sum]
              calc ∑ f₁ ∈ E, (((extSet hstep_le f₁).filter
                      (goodStop H k (T + 1) (r' + 1))).card : ℚ)
                  ≤ ∑ f₁ ∈ E,
                      (if sliceBlindValid k f₁ then (3 / 4 : ℚ) ^ r' * (2 : ℚ) ^ (H - sliceHorizon k)
                       else if noBadOn k f₁ then (3 / 4 : ℚ) ^ (r' + 1) * (2 : ℚ) ^ (H - sliceHorizon k)
                       else 0) := Finset.sum_le_sum hper_f1
                _ = (BV.card : ℚ) * ((3 / 4 : ℚ) ^ r' * (2 : ℚ) ^ (H - sliceHorizon k)) +
                    (NE.card : ℚ) * ((3 / 4 : ℚ) ^ (r' + 1) * (2 : ℚ) ^ (H - sliceHorizon k)) := by
                    have hrewrite : ∀ f₁ ∈ E,
                        (if sliceBlindValid k f₁ then (3 / 4 : ℚ) ^ r' * (2 : ℚ) ^ (H - sliceHorizon k)
                         else if noBadOn k f₁ then (3 / 4 : ℚ) ^ (r' + 1) * (2 : ℚ) ^ (H - sliceHorizon k)
                         else 0) =
                        (if sliceBlindValid k f₁ then (3 / 4 : ℚ) ^ r' * (2 : ℚ) ^ (H - sliceHorizon k)
                         else 0) +
                        (if noBadOn k f₁ ∧ ¬ sliceBlindValid k f₁ then
                          (3 / 4 : ℚ) ^ (r' + 1) * (2 : ℚ) ^ (H - sliceHorizon k) else 0) := by
                      intro f₁ _
                      by_cases h1 : sliceBlindValid k f₁ <;> by_cases h2 : noBadOn k f₁ <;>
                        simp [h1, h2]
                    rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib,
                      Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
                      add_zero, add_zero, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
            have hpow_comb : (2 : ℚ) ^ (sliceHorizon k - slicePrevHorizon k) *
                (2 : ℚ) ^ (H - sliceHorizon k) = (2 : ℚ) ^ (H - slicePrevHorizon k) := by
              rw [← pow_add]; congr 1; have := slicePrevHorizon_le_horizon k; omega
            have hcoeff_nn : (0 : ℚ) ≤ (3 / 4 : ℚ) ^ r' * (2 : ℚ) ^ (H - sliceHorizon k) := by positivity
            calc ((∑ f₁ ∈ E,
                    ((extSet hstep_le f₁).filter (goodStop H k (T + 1) (r' + 1))).card : Nat) : ℚ)
                ≤ (BV.card : ℚ) * ((3 / 4 : ℚ) ^ r' * (2 : ℚ) ^ (H - sliceHorizon k)) +
                  (NE.card : ℚ) * ((3 / 4 : ℚ) ^ (r' + 1) * (2 : ℚ) ^ (H - sliceHorizon k)) := hsum_step
              _ = ((4 * (BV.card : ℚ) + 3 * (NE.card : ℚ)) / 4) *
                    ((3 / 4 : ℚ) ^ r' * (2 : ℚ) ^ (H - sliceHorizon k)) := by rw [pow_succ]; ring
              _ ≤ (3 * (2 : ℚ) ^ (sliceHorizon k - slicePrevHorizon k) / 4) *
                    ((3 / 4 : ℚ) ^ r' * (2 : ℚ) ^ (H - sliceHorizon k)) :=
                  mul_le_mul_of_nonneg_right (by linarith) hcoeff_nn
              _ = (3 / 4 : ℚ) ^ (r' + 1) * (2 : ℚ) ^ (H - slicePrevHorizon k) := by
                  rw [pow_succ, ← hpow_comb]; ring
  have hTailGood_zero : ∀ K : Nat, HasMeasureZero (TailGood K) := by
    intro K
    apply hasMeasureZero_of_disjoint_prefix_stages
    intro ε hε
    obtain ⟨r, hr⟩ := exists_ratio_pow_lt (p := 3) (q := 4) (by omega) (by omega) hε
    let r₀ : Nat := r + 1
    have hr₀_lt : (3 / 4 : ℚ) ^ r₀ ≤ ε := by
      have h1 : (3 / 4 : ℚ) ^ (r + 1) ≤ (3 / 4 : ℚ) ^ r := by
        rw [pow_succ]
        have hp : (0 : ℚ) ≤ (3 / 4 : ℚ) ^ r := by positivity
        linarith
      exact le_trans h1 (le_of_lt hr)
    let H_seq (t : Nat) : Nat := sliceHorizon (K + t)
    let B (t : Nat) : Finset (Fin (H_seq t) → Bool) :=
      Finset.univ.filter (fun f =>
        (∀ j < t + 1, noBadOn (K + j) (sliceAt (K + j) f)) ∧
        sliceBlindValid (K + t) f ∧
        ((Finset.range (t + 1)).filter (fun j => sliceBlindValid (K + j) (sliceAt (K + j) f))).card = r₀)
    refine ⟨H_seq, B, ?_, ?_⟩
    · intro A ⟨hnbA, hinfA⟩
      let hitA (j : Nat) : Prop := sliceBlindValid (K + j) (oraclePrefix (H_seq j) A)
      let cnt (t : Nat) : Nat := ((Finset.range (t + 1)).filter hitA).card
      have hex_cnt : ∃ t : Nat, r₀ ≤ cnt t := by
        have hstep_cnt : ∀ m : Nat, ∃ t : Nat, m ≤ cnt t := by
          intro m
          induction m with
          | zero => exact ⟨0, Nat.zero_le _⟩
          | succ m ihm =>
              rcases ihm with ⟨t₁, ht₁⟩
              obtain ⟨k, hk, hbv⟩ := hinfA (K + t₁ + 1)
              refine ⟨k - K, ?_⟩
              have hsub_r : (Finset.range (t₁ + 1)).filter hitA ⊆
                  (Finset.range (k - K + 1)).filter hitA := by
                intro j hj
                rcases Finset.mem_filter.mp hj with ⟨hjr, hjh⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
                  have := Finset.mem_range.mp hjr; omega), hjh⟩
              have hmem_new : k - K ∈ (Finset.range (k - K + 1)).filter hitA := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
                change sliceBlindValid (K + (k - K)) (oraclePrefix (sliceHorizon (K + (k - K))) A)
                have hkeq : K + (k - K) = k := by omega
                rwa [hkeq]
              have hnot_old : k - K ∉ (Finset.range (t₁ + 1)).filter hitA := fun hmem => by
                have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1; omega
              have hlt : ((Finset.range (t₁ + 1)).filter hitA).card <
                  ((Finset.range (k - K + 1)).filter hitA).card :=
                Finset.card_lt_card ⟨hsub_r, fun h => hnot_old (h hmem_new)⟩
              dsimp only [cnt] at ht₁ ⊢
              omega
        exact hstep_cnt r₀
      let t := Nat.find hex_cnt
      have ht_ge : r₀ ≤ cnt t := Nat.find_spec hex_cnt
      have ht_min : ∀ s < t, cnt s < r₀ := fun s hs => Nat.lt_of_not_ge (Nat.find_min hex_cnt hs)
      have hcnt_succ : ∀ s, cnt (s + 1) = cnt s + if hitA (s + 1) then 1 else 0 := by
        intro s; dsimp only [cnt]
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hh : hitA (s + 1)
        · simp only [hh, ↓reduceIte]
          rw [Finset.card_insert_of_notMem (by simp)]
        · simp [hh]
      have ht_hit : hitA t := by
        rcases Nat.eq_zero_or_pos t with ht0 | htpos
        · rw [ht0] at ht_ge ⊢
          by_contra hnh
          have h0 : cnt 0 = 0 := by
            dsimp only [cnt]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j hj hh; have hj0 : j = 0 := by have := Finset.mem_range.mp hj; omega
            subst hj0; exact hnh hh
          omega
        · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp htpos)
          rw [Nat.succ_eq_add_one] at hs
          have hlt := ht_min s (by rw [hs]; omega)
          have hsc := hcnt_succ s
          rw [hs] at ht_ge ⊢
          by_contra hnh; simp only [hnh, ↓reduceIte, Nat.add_zero] at hsc; omega
      have ht_eq : cnt t = r₀ := by
        rcases Nat.eq_zero_or_pos t with ht0 | htpos
        · rw [ht0] at ht_ge ⊢
          have hle1 : cnt 0 ≤ 1 :=
            le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
          omega
        · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp htpos)
          rw [Nat.succ_eq_add_one] at hs
          have hlt := ht_min s (by rw [hs]; omega)
          have hsc := hcnt_succ s
          rw [hs] at ht_ge ⊢
          by_cases hh : hitA (s + 1) <;> simp only [hh, ↓reduceIte] at hsc <;> omega
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ht_hit, ?_⟩⟩
      · intro j hj
        have hle : sliceHorizon (K + j) ≤ H_seq t := slicePrevHorizon_mono (by omega : K + j + 1 ≤ K + t + 1)
        rw [sliceAt_oraclePrefix hle A]
        exact hnbA (K + j) (by omega)
      · have hfilt_eq : (Finset.range (t + 1)).filter
            (fun j => sliceBlindValid (K + j) (sliceAt (K + j) (oraclePrefix (H_seq t) A))) =
            (Finset.range (t + 1)).filter hitA := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor <;> rintro ⟨hj, h⟩ <;> refine ⟨hj, ?_⟩
          · have hle : sliceHorizon (K + j) ≤ H_seq t :=
              slicePrevHorizon_mono (by omega : K + j + 1 ≤ K + t + 1)
            rwa [sliceAt_oraclePrefix hle A] at h
          · have hle : sliceHorizon (K + j) ≤ H_seq t :=
              slicePrevHorizon_mono (by omega : K + j + 1 ≤ K + t + 1)
            rwa [sliceAt_oraclePrefix hle A]
        rw [hfilt_eq]; exact ht_eq
    · intro T
      let H := slicePrevHorizon (K + T)
      let L (t : Nat) : Finset (Fin H → Bool) :=
        if _ : t < T then Finset.univ.filter (fun f => sliceAt (K + t) f ∈ B t) else ∅
      have hL_card : ∀ t ∈ Finset.range T, (L t).card = (B t).card * 2 ^ (H - H_seq t) := by
        intro t ht
        have htT : t < T := Finset.mem_range.mp ht
        have hle_t : H_seq t ≤ H := slicePrevHorizon_mono (by omega : K + t + 1 ≤ K + T)
        simp only [L, htT, ↓reduceDIte]
        have htw := card_filter_extSet_tower (Nat.zero_le (H_seq t)) hle_t Fin.elim0
          (fun f => sliceAt (K + t) f ∈ B t)
        rw [extSet_zero_eq_univ, extSet_zero_eq_univ] at htw
        rw [htw]
        have hsum_eq : ∑ f₂ : Fin (H_seq t) → Bool,
            ((extSet hle_t f₂).filter (fun f => sliceAt (K + t) f ∈ B t)).card =
            ∑ f₂ ∈ B t, (extSet hle_t f₂).card := by
          rw [← Finset.sum_subset (Finset.subset_univ (B t))]
          · apply Finset.sum_congr rfl
            intro f₂ hf₂
            have hfilt_all : (extSet hle_t f₂).filter (fun f => sliceAt (K + t) f ∈ B t) =
                extSet hle_t f₂ := by
              rw [Finset.filter_eq_self]
              intro f hf
              have hres : sliceAt (K + t) f = f₂ :=
                (sliceAt_of_mem_extSet hf (le_refl _)).trans (sliceAt_self f₂)
              rwa [hres]
            rw [hfilt_all]
          · intro f₂ _ hf₂
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro f hf hmem
            have hres : sliceAt (K + t) f = f₂ :=
              (sliceAt_of_mem_extSet hf (le_refl _)).trans (sliceAt_self f₂)
            rw [hres] at hmem; exact hf₂ hmem
        rw [hsum_eq]; simp [card_extSet]
      have hcnt_lift : ∀ (t : Nat) (ht : t < T) (f : Fin H → Bool),
          (Finset.range (t + 1)).filter
            (fun j => sliceBlindValid (K + j) (sliceAt (K + j) (sliceAt (K + t) f))) =
          (Finset.range (t + 1)).filter
            (fun j => sliceBlindValid (K + j) (sliceAt (K + j) f)) := by
        intro t ht f; ext j; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨hj, h⟩ => ⟨hj, by rwa [sliceAt_sliceAt (by omega : K + j ≤ K + t)
            (slicePrevHorizon_mono (by omega : K + t + 1 ≤ K + T)) f] at h⟩,
          fun ⟨hj, h⟩ => ⟨hj, by rwa [sliceAt_sliceAt (by omega : K + j ≤ K + t)
            (slicePrevHorizon_mono (by omega : K + t + 1 ≤ K + T)) f]⟩⟩
      have hL_disj : Set.PairwiseDisjoint (Finset.range T : Set Nat) L := by
        intro t₁ ht₁ t₂ ht₂ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro f hf₁ hf₂
        have ht₁T : t₁ < T := Finset.mem_range.mp ht₁
        have ht₂T : t₂ < T := Finset.mem_range.mp ht₂
        simp only [L, ht₁T, ht₂T, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
        have hlt_contra : ∀ a b : Nat, a < b → b < T →
            sliceAt (K + a) f ∈ B a → sliceAt (K + b) f ∈ B b → False := by
          intro a b hab hbT hfa hfb
          rcases (Finset.mem_filter.mp hfa).2 with ⟨_, _, hcnta⟩
          rcases (Finset.mem_filter.mp hfb).2 with ⟨_, hbvb, hcntb⟩
          rw [hcnt_lift a (by omega) f] at hcnta
          rw [hcnt_lift b hbT f] at hcntb
          have hsub_ab : (Finset.range (a + 1)).filter
                (fun j => sliceBlindValid (K + j) (sliceAt (K + j) f)) ⊆
              (Finset.range (b + 1)).filter
                (fun j => sliceBlindValid (K + j) (sliceAt (K + j) f)) := fun j hj => by
            rcases Finset.mem_filter.mp hj with ⟨hjr, hjP⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hjr; omega), hjP⟩
          have hb_in : b ∈ (Finset.range (b + 1)).filter
              (fun j => sliceBlindValid (K + j) (sliceAt (K + j) f)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbvb⟩
          have hb_not : b ∉ (Finset.range (a + 1)).filter
              (fun j => sliceBlindValid (K + j) (sliceAt (K + j) f)) := fun hm => by
            have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega
          have hlt := Finset.card_lt_card ⟨hsub_ab, fun h => hb_not (h hb_in)⟩
          omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt_contra t₁ t₂ hlt ht₂T hf₁ hf₂
        · exact hlt_contra t₂ t₁ hgt ht₁T hf₂ hf₁
      have hL_sub_gs : (Finset.range T).biUnion L ⊆ Finset.univ.filter (goodStop H K T r₀) := by
        intro f hf
        rcases Finset.mem_biUnion.mp hf with ⟨t, ht, hft⟩
        have htT : t < T := Finset.mem_range.mp ht
        simp only [L, htT, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hft
        rcases (Finset.mem_filter.mp hft).2 with ⟨hnb_t, _, hcnt_t⟩
        rw [hcnt_lift t htT f] at hcnt_t
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, t + 1, by omega, ?_, by omega⟩
        intro j hj
        have h1 := hnb_t j hj
        rwa [sliceAt_sliceAt (by omega : K + j ≤ K + t)
          (slicePrevHorizon_mono (by omega : K + t + 1 ≤ K + T)) f] at h1
      have hgs_tot : ((Finset.univ.filter (goodStop H K T r₀)).card : ℚ) ≤
          (3 / 4 : ℚ) ^ r₀ * (2 : ℚ) ^ H :=
        card_filter_univ_le_of_extSet (slicePrevHorizon_mono (Nat.le_add_right K T))
          ((3 / 4 : ℚ) ^ r₀) (goodStop H K T r₀) (fun f₀ => hgoodStop_bound T K r₀ H (le_refl H) f₀)
      have hsum_L_le : (((Finset.range T).sum (fun t => (L t).card) : Nat) : ℚ) ≤
          (3 / 4 : ℚ) ^ r₀ * (2 : ℚ) ^ H := by
        have h1 : (Finset.range T).sum (fun t => (L t).card) ≤
            (Finset.univ.filter (goodStop H K T r₀)).card := by
          rw [← Finset.card_biUnion hL_disj]; exact Finset.card_le_card hL_sub_gs
        exact le_trans (by exact_mod_cast h1) hgs_tot
      have h2H_pos : (0 : ℚ) < (2 : ℚ) ^ H := by positivity
      have hsum_eq : (Finset.range T).sum (fun t => ((B t).card : ℚ) / (2 : ℚ) ^ H_seq t) =
          (((Finset.range T).sum (fun t => (L t).card) : Nat) : ℚ) / (2 : ℚ) ^ H := by
        rw [Nat.cast_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro t ht
        rw [hL_card t ht]
        have htT : t < T := Finset.mem_range.mp ht
        have hle_t : H_seq t ≤ H := slicePrevHorizon_mono (by omega : K + t + 1 ≤ K + T)
        have hp : (2 : ℚ) ^ H_seq t * (2 : ℚ) ^ (H - H_seq t) = (2 : ℚ) ^ H := by
          rw [← pow_add]; congr 1; omega
        push_cast
        have h2t_pos : (0 : ℚ) < (2 : ℚ) ^ H_seq t := by positivity
        rw [← hp]; field_simp
      rw [hsum_eq, div_le_iff₀ h2H_pos]
      exact le_trans hsum_L_le (mul_le_mul_of_nonneg_right hr₀_lt (le_of_lt h2H_pos))
  -- Part 3: Every oracle in the bad set lies in `IOHit ∪ ⋃ K : Nat, TailGood (k₀ + K)`.
  have hcover_bad : {A : Oracle |
        IsInfinite (fun x => M.accepts (oracleWith base A) x = true) ∧
        ∀ x, M.accepts (oracleWith base A) x = true → L_Kurtz (oracleWith base A) x} ⊆
      IOHit ∪ ⋃ K : Nat, TailGood (k₀ + K) := by
    intro A ⟨hinfA, hsubA⟩
    by_cases hio : A ∈ IOHit
    · exact Or.inl hio
    · right
      change ¬ ∀ K : Nat, ∃ k ≥ K, sliceHit k (oraclePrefix (sliceHorizon k) A) at hio
      push Not at hio
      rcases hio with ⟨K₁, hK₁⟩
      refine Set.mem_iUnion.mpr ⟨K₁, ?_, ?_⟩
      · intro k hk
        refine ⟨hK₁ k (by omega), ?_⟩
        rintro ⟨hacc, _, hnz⟩
        have haccA : M.accepts (oracleWith base A) (List.replicate (towerLen k) true) = true := by
          unfold DetOracleProg.accepts at hacc ⊢
          rwa [hrun_prefix k (by omega) A]
        exact hnz ((hasZeroSlice_iff_L_Kurtz base A k).mpr (hsubA _ haccA))
      · intro N
        obtain ⟨x, hxlen, hxacc⟩ := hinfA (towerLen (max (k₀ + K₁) N))
        have hLK := hsubA x hxacc
        rcases hLK with ⟨⟨k, rfl⟩, y, hylen, hy⟩
        have hk_ge : max (k₀ + K₁) N ≤ k := by
          by_contra hlt
          have h1 := towerLen_strictMono (show k < max (k₀ + K₁) N by omega)
          simp at hxlen; omega
        refine ⟨k, by omega, ?_, hK₁ k (by omega), ?_⟩
        · dsimp only [sliceAcc, DetOracleProg.accepts]
          rw [← hrun_prefix k (by omega) A]; exact hxacc
        · exact (hasZeroSlice_iff_L_Kurtz base A k).mpr ⟨⟨k, rfl⟩, y, hylen, hy⟩
  exact hasMeasureZero_mono hcover_bad
    (hasMeasureZero_union hIOHit_zero (hasMeasureZero_iUnion (fun K => hTailGood_zero (k₀ + K))))

/-- With Cantor measure `1` over `A`, `coL_Kurtz (oracleWith base A) ∉ NP^{oracleWith base A}`
(uniformly for both bare random oracles `base = none` and relativized extensions `base = some B`). -/
theorem hasMeasureOne_coL_Kurtz_not_in_NP (base : Option Oracle) :
    HasMeasureOne (fun A => ¬ InNP (oracleWith base A) (coL_Kurtz (oracleWith base A))) := by
  classical
  unfold HasMeasureOne
  have hsub : {A : Oracle | ¬ ¬ InNP (oracleWith base A) (coL_Kurtz (oracleWith base A))} ⊆
      ⋃ M : NPOracleProg, {A : Oracle | M.decides (oracleWith base A) (coL_Kurtz (oracleWith base A))} := by
    intro A hA
    change ¬ ¬ InNP (oracleWith base A) (coL_Kurtz (oracleWith base A)) at hA
    rw [not_not] at hA
    rcases hA with ⟨M, hM⟩
    exact Set.mem_iUnion.mpr ⟨M, hM⟩
  refine hasMeasureZero_mono hsub (hasMeasureZero_iUnion_equiv npProgEquivNat (fun M => ?_))
  let qPoly : PolyBound := PolyBound.add
    (PolyBound.add (PolyBound.add ⟨1, 1⟩ M.witBound) (PolyBound.const (maxConstLen M.body + 2)))
    M.clock
  obtain ⟨k₁, hk₁⟩ := exists_poly_lt_towerLen qPoly
  obtain ⟨k₂, hk₂⟩ := exists_two_pow_mul_poly_le_towerLen M.clock
  let k₀ : Nat := max k₁ k₂
  have hqlen_lt : ∀ k ≥ k₀,
      max (max (towerLen k) (M.witBound.eval (towerLen k))) (maxConstLen M.body) +
        M.clock.eval (towerLen k) + 1 ≤ towerLen (k + 1) := by
    intro k hk
    have h1 := hk₁ k (le_trans (le_max_left k₁ k₂) hk)
    dsimp only [qPoly] at h1
    have h2 := PolyBound.le_add
      (PolyBound.add (PolyBound.add ⟨1, 1⟩ M.witBound) (PolyBound.const (maxConstLen M.body + 2)))
      M.clock (towerLen k)
    have h3 := PolyBound.le_add (PolyBound.add ⟨1, 1⟩ M.witBound)
      (PolyBound.const (maxConstLen M.body + 2)) (towerLen k)
    have h4 := PolyBound.le_add ⟨1, 1⟩ M.witBound (towerLen k)
    have hlin : towerLen k ≤ (⟨1, 1⟩ : PolyBound).eval (towerLen k) := by
      simp [PolyBound.eval]; omega
    have hcon : maxConstLen M.body + 2 ≤
        (PolyBound.const (maxConstLen M.body + 2)).eval (towerLen k) := by
      simp [PolyBound.const, PolyBound.eval]
    omega
  have hclock_half : ∀ k ≥ k₀, 2 * M.clock.eval (towerLen k) ≤ 2 ^ towerLen k := by
    intro k hk
    have h := hk₂ k (le_trans (le_max_right k₁ k₂) hk)
    have h2ge : 2 ≤ 2 ^ (k + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    exact le_trans (le_trans (by omega : 2 * M.clock.eval (towerLen k) ≤
      2 * (M.clock.eval (towerLen k) + 1)) (Nat.mul_le_mul_right _ h2ge)) h
  let sliceCorrect (k : Nat) (f : Fin (sliceHorizon k) → Bool) : Prop :=
    ¬ hasZeroSlice base k f ↔
      M.accepts (oracleWith base (oracleOfPrefix f)) (List.replicate (towerLen k) true)
  have hacc_prefix : ∀ k ≥ k₀, ∀ A : Oracle,
      M.accepts (oracleWith base A) (List.replicate (towerLen k) true) ↔
      M.accepts (oracleWith base (oracleOfPrefix (oraclePrefix (sliceHorizon k) A)))
        (List.replicate (towerLen k) true) := by
    intro k hk A
    apply exists_congr; intro w; apply and_congr_right; intro hw
    unfold NPOracleProg.verify
    have hev : evalTerm (oracleWith base A) (M.clock.eval (towerLen k))
          [List.replicate (towerLen k) true, w] M.body =
        evalTerm (oracleWith base (oracleOfPrefix (oraclePrefix (sliceHorizon k) A)))
          (M.clock.eval (towerLen k)) [List.replicate (towerLen k) true, w] M.body := by
      apply evalTerm_oracle_agree_le_len
      intro q hq
      apply oracleWith_agree_of_prefix (N := sliceHorizon k) rfl
        (L := max (max (towerLen k) (M.witBound.eval (towerLen k))) (maxConstLen M.body) +
          M.clock.eval (towerLen k))
      · exact Nat.pow_le_pow_right (by omega) (hqlen_lt k hk)
      · have hlen : maxEnvLen [List.replicate (towerLen k) true, w] = max (towerLen k) w.length := by
          simp [maxEnvLen]
        rw [hlen] at hq; simp only [List.length_replicate] at hw; omega
    simp only [List.length_replicate] at hev ⊢
    rw [hev]
  have hslice_7_8 : ∀ k ≥ k₀, ∀ g : Fin (sliceHorizon k) → Bool,
      8 * (Finset.univ.filter (fun β : BlockMap (towerLen k) =>
        sliceCorrect k (patchSlice base k g β))).card ≤
      7 * (Finset.univ : Finset (BlockMap (towerLen k))).card := by
    intro k hk g
    let n := towerLen k
    let x := List.replicate n true
    let accAt (β : BlockMap n) : Prop :=
      M.accepts (oracleWith base (oracleOfPrefix (patchSlice base k g β))) x
    let Corr (β : BlockMap n) : Prop := ¬ hasZeroBlock β ↔ accAt β
    have hcorr_iff : ∀ β : BlockMap n, sliceCorrect k (patchSlice base k g β) ↔ Corr β := by
      intro β
      have hzs : hasZeroSlice base k (patchSlice base k g β) ↔ hasZeroBlock β := by
        constructor <;> rintro ⟨y, hy⟩ <;> refine ⟨y, fun j => ?_⟩
        · have := hy j; rwa [patchSlice_at_coord] at this
        · rw [patchSlice_at_coord]; exact hy j
      dsimp only [sliceCorrect, Corr, accAt]; rw [hzs]
    let ZF := Finset.univ.filter (fun β : BlockMap n => ¬ hasZeroBlock β)
    let ZF_good := Finset.univ.filter (fun β : BlockMap n => ¬ hasZeroBlock β ∧ accAt β)
    let ZF_bad := Finset.univ.filter (fun β : BlockMap n => ¬ hasZeroBlock β ∧ ¬ accAt β)
    let Wrong_uniq := Finset.univ.filter (fun β : BlockMap n =>
      (∃! y : Fin (2 ^ n), ∀ j : Fin n, β y j = false) ∧ accAt β)
    let Wrong := Finset.univ.filter (fun β : BlockMap n => ¬ Corr β)
    let E : Finset (BlockMap n × BlockMap n) :=
      (ZF_good ×ˢ Wrong_uniq).filter (fun p =>
        ∃ y : Fin (2 ^ n), p.2 = Function.update p.1 y (fun _ => false))
    have hE_lower : ZF_good.card * (2 ^ n - M.clock.eval n) ≤ E.card := by
      have hfib : E.card = ∑ β ∈ ZF_good,
          (Wrong_uniq.filter (fun β' =>
            ∃ y : Fin (2 ^ n), β' = Function.update β y (fun _ => false))).card := by
        dsimp only [E]
        rw [Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl (fun β _ => (Finset.card_filter _ _).symm)
      rw [hfib]
      calc ZF_good.card * (2 ^ n - M.clock.eval n)
          = ∑ _β ∈ ZF_good, (2 ^ n - M.clock.eval n) := by simp
        _ ≤ ∑ β ∈ ZF_good,
              (Wrong_uniq.filter (fun β' =>
                ∃ y : Fin (2 ^ n), β' = Function.update β y (fun _ => false))).card := by
            apply Finset.sum_le_sum
            intro β hβ
            rcases (Finset.mem_filter.mp hβ).2 with ⟨hnz, ⟨w, hwlen, hvw⟩⟩
            unfold NPOracleProg.verify at hvw
            cases hev : evalTerm (oracleWith base (oracleOfPrefix (patchSlice base k g β)))
                (M.clock.eval x.length) [x, w] M.body with
            | none => rw [hev] at hvw; cases hvw
            | some res =>
                rcases res with ⟨v, tr, rem⟩
                rw [hev] at hvw
                let fBlk (q : Word) : Finset (Fin (2 ^ n)) :=
                  match decodeBlockQuery n q with | none => ∅ | some (y, _) => {y}
                let Q_blocks : Finset (Fin (2 ^ n)) := tr.toFinset.biUnion fBlk
                have hQ_card : Q_blocks.card ≤ M.clock.eval n := by
                  calc Q_blocks.card
                      ≤ ∑ q ∈ tr.toFinset, (fBlk q).card := Finset.card_biUnion_le
                    _ ≤ ∑ _q ∈ tr.toFinset, 1 := Finset.sum_le_sum (fun q _ => by
                          dsimp only [fBlk]; cases decodeBlockQuery n q <;> simp)
                    _ = tr.toFinset.card := by simp
                    _ ≤ tr.length := List.toFinset_card_le tr
                    _ ≤ M.clock.eval n := by have := evalTerm_trace_len_le hev; simpa [x] using this
                let Untouched := Finset.univ \ Q_blocks
                have hU_card : 2 ^ n - M.clock.eval n ≤ Untouched.card := by
                  have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q_blocks)
                  rw [Finset.card_univ, Fintype.card_fin] at hadd
                  change Untouched.card + Q_blocks.card = 2 ^ n at hadd; omega
                have hU_inj : Set.InjOn (fun y : Fin (2 ^ n) => Function.update β y (fun _ => false))
                    (Untouched : Set (Fin (2 ^ n))) := by
                  intro y₁ _ y₂ _ hupd
                  by_contra hne
                  have h1 : Function.update β y₁ (fun _ => false) y₁ =
                      Function.update β y₂ (fun _ => false) y₁ := congrFun hupd y₁
                  simp only [Function.update_self, Function.update_of_ne hne] at h1
                  exact hnz ⟨y₁, fun j => (congrFun h1 j).symm⟩
                have hU_sub : Untouched.image (fun y => Function.update β y (fun _ => false)) ⊆
                    Wrong_uniq.filter (fun β' =>
                      ∃ y : Fin (2 ^ n), β' = Function.update β y (fun _ => false)) := by
                  intro β' hβ'
                  rcases Finset.mem_image.mp hβ' with ⟨y, hyU, rfl⟩
                  have hyQ : y ∉ Q_blocks := (Finset.mem_sdiff.mp hyU).2
                  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
                    ⟨y, rfl⟩⟩
                  · refine ⟨y, fun j => by simp, fun z hz => ?_⟩
                    by_contra hzy
                    exact hnz ⟨z, fun j => by simpa [Function.update, hzy] using hz j⟩
                  · refine ⟨w, hwlen, ?_⟩
                    have hagree : ∀ q ∈ tr,
                        oracleWith base (oracleOfPrefix (patchSlice base k g β)) q =
                        oracleWith base (oracleOfPrefix (patchSlice base k g
                          (Function.update β y (fun _ => false)))) q := by
                      intro q hqtr
                      apply oracleWith_patchSlice_agree_outside base k g (Finset.univ.erase y)
                      · intro z hz
                        have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
                        simp [Function.update, hzy]
                      · cases hdec : decodeBlockQuery n q with
                        | none => trivial
                        | some p =>
                            rcases p with ⟨y', j'⟩
                            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
                            intro hpy; subst hpy
                            apply hyQ
                            refine Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hqtr, ?_⟩
                            dsimp only [fBlk]; rw [hdec]; simp
                    have hev' := evalTerm_oracle_agree hev hagree
                    unfold NPOracleProg.verify; rw [hev']; exact hvw
                calc 2 ^ n - M.clock.eval n ≤ Untouched.card := hU_card
                  _ = (Untouched.image (fun y => Function.update β y (fun _ => false))).card :=
                      (Finset.card_image_of_injOn hU_inj).symm
                  _ ≤ (Wrong_uniq.filter (fun β' =>
                        ∃ y : Fin (2 ^ n), β' = Function.update β y (fun _ => false))).card :=
                      Finset.card_le_card hU_sub
    have hE_upper : E.card ≤ Wrong_uniq.card * 2 ^ n := by
      have hfib : E.card = ∑ β' ∈ Wrong_uniq,
          (ZF_good.filter (fun β =>
            ∃ y : Fin (2 ^ n), β' = Function.update β y (fun _ => false))).card := by
        dsimp only [E]
        rw [Finset.card_filter, Finset.sum_product_right]
        exact Finset.sum_congr rfl (fun β' _ => (Finset.card_filter _ _).symm)
      rw [hfib]
      calc ∑ β' ∈ Wrong_uniq,
              (ZF_good.filter (fun β =>
                ∃ y : Fin (2 ^ n), β' = Function.update β y (fun _ => false))).card
          ≤ ∑ _β' ∈ Wrong_uniq, 2 ^ n := by
            apply Finset.sum_le_sum
            intro β' hβ'
            rcases (Finset.mem_filter.mp hβ').2 with ⟨⟨y₀, _, hy₀_uniq⟩, _⟩
            have hinj : Set.InjOn (fun β : BlockMap n => β y₀)
                ↑(ZF_good.filter (fun β =>
                  ∃ y : Fin (2 ^ n), β' = Function.update β y (fun _ => false))) := by
              intro β₁ h1 β₂ h2 hval
              rcases (Finset.mem_filter.mp h1).2 with ⟨y₁, hy₁⟩
              rcases (Finset.mem_filter.mp h2).2 with ⟨y₂, hy₂⟩
              have hy₁eq : y₁ = y₀ := hy₀_uniq y₁ (fun j => by rw [hy₁]; simp)
              have hy₂eq : y₂ = y₀ := hy₀_uniq y₂ (fun j => by rw [hy₂]; simp)
              rw [hy₁eq] at hy₁; rw [hy₂eq] at hy₂
              funext z
              by_cases hz : z = y₀
              · subst hz; exact hval
              · have h1z : β' z = β₁ z := by rw [hy₁, Function.update_of_ne hz]
                have h2z : β' z = β₂ z := by rw [hy₂, Function.update_of_ne hz]
                exact h1z.symm.trans h2z
            calc (ZF_good.filter (fun β =>
                    ∃ y : Fin (2 ^ n), β' = Function.update β y (fun _ => false))).card
                = ((ZF_good.filter (fun β =>
                    ∃ y : Fin (2 ^ n), β' = Function.update β y (fun _ => false))).image
                    (fun β => β y₀)).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
              _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        _ = Wrong_uniq.card * 2 ^ n := by simp
    have hZFG_le : ZF_good.card ≤ 2 * Wrong_uniq.card := by
      have hhalf : 2 * M.clock.eval n ≤ 2 ^ n := hclock_half k hk
      have h2n_pos : 0 < 2 ^ n := Nat.two_pow_pos n
      have h1 : ZF_good.card * 2 ^ n ≤ ZF_good.card * (2 * (2 ^ n - M.clock.eval n)) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : ZF_good.card * (2 * (2 ^ n - M.clock.eval n)) =
          2 * (ZF_good.card * (2 ^ n - M.clock.eval n)) := by ring
      have h3 : 2 * (ZF_good.card * (2 ^ n - M.clock.eval n)) ≤ 2 * (Wrong_uniq.card * 2 ^ n) :=
        Nat.mul_le_mul_left 2 (le_trans hE_lower hE_upper)
      have h4 : ZF_good.card * 2 ^ n ≤ (2 * Wrong_uniq.card) * 2 ^ n := by
        calc ZF_good.card * 2 ^ n ≤ 2 * (Wrong_uniq.card * 2 ^ n) := by omega
          _ = (2 * Wrong_uniq.card) * 2 ^ n := by ring
      exact Nat.le_of_mul_le_mul_right h4 h2n_pos
    have hZF_split : ZF.card = ZF_good.card + ZF_bad.card := by
      have hd : Disjoint ZF_good ZF_bad := Finset.disjoint_left.mpr (fun β h1 h2 =>
        (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2)
      have hu : ZF_good ∪ ZF_bad = ZF := by
        ext β; simp only [ZF_good, ZF_bad, ZF, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]; tauto
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hWrong_ge : Wrong_uniq.card + ZF_bad.card ≤ Wrong.card := by
      have hd : Disjoint Wrong_uniq ZF_bad := Finset.disjoint_left.mpr (fun β h1 h2 => by
        rcases (Finset.mem_filter.mp h1).2.1 with ⟨y, hy, _⟩
        exact (Finset.mem_filter.mp h2).2.1 ⟨y, hy⟩)
      have hsubW : Wrong_uniq ∪ ZF_bad ⊆ Wrong := by
        intro β hβ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hβ with h1 | h2
        · rcases (Finset.mem_filter.mp h1).2 with ⟨⟨y, hy, _⟩, hacc⟩
          intro hiff; exact (hiff.mpr hacc) ⟨y, hy⟩
        · rcases (Finset.mem_filter.mp h2).2 with ⟨hnz, hnacc⟩
          intro hiff; exact hnacc (hiff.mp hnz)
      have hc := Finset.card_le_card hsubW
      rwa [Finset.card_union_of_disjoint hd] at hc
    have hZF_4 : (Finset.univ : Finset (BlockMap n)).card ≤ 4 * ZF.card := by
      have hn1 : 1 ≤ n := by have := towerLen_ge_four k; omega
      simpa [freeBlockSet, ZF] using four_mul_card_zeroFree_ge hn1 ∅ (fun _ _ => false) (by simp)
    have hCorr_Wrong : (Finset.univ.filter (fun β : BlockMap n =>
        sliceCorrect k (patchSlice base k g β))).card + Wrong.card =
        (Finset.univ : Finset (BlockMap n)).card := by
      have heqC : Finset.univ.filter (fun β : BlockMap n =>
            sliceCorrect k (patchSlice base k g β)) = Finset.univ.filter Corr := by
        ext β; simp [hcorr_iff]
      rw [heqC]
      have hd : Disjoint (Finset.univ.filter Corr) Wrong := Finset.disjoint_left.mpr (fun β h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
      have hu : Finset.univ.filter Corr ∪ Wrong = Finset.univ := by
        ext β; simp only [Wrong, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact em (Corr β)
      rw [← Finset.card_union_of_disjoint hd, hu]
    change 8 * (Finset.univ.filter (fun β : BlockMap n =>
      sliceCorrect k (patchSlice base k g β))).card ≤ 7 * (Finset.univ : Finset (BlockMap n)).card
    omega
  let allCorrect (H k T : Nat) (f : Fin H → Bool) : Prop :=
    ∀ t < T, sliceCorrect (k + t) (sliceAt (k + t) f)
  have hallCorrect_bound : ∀ (T k H : Nat), k₀ ≤ k → (hH : slicePrevHorizon (k + T) ≤ H) →
      ∀ f₀ : Fin (slicePrevHorizon k) → Bool,
      (((extSet (le_trans (slicePrevHorizon_mono (Nat.le_add_right k T)) hH) f₀).filter
        (allCorrect H k T)).card : ℚ) ≤
      (7 / 8 : ℚ) ^ T * (2 : ℚ) ^ (H - slicePrevHorizon k) := by
    intro T
    induction T with
    | zero =>
        intro k H _ hH f₀
        simp only [pow_zero, one_mul]
        have hle := Finset.card_le_card (Finset.filter_subset (allCorrect H k 0)
          (extSet (le_trans (slicePrevHorizon_mono (Nat.le_add_right k 0)) hH) f₀))
        rw [card_extSet] at hle; exact_mod_cast hle
    | succ T ih =>
        intro k H hk hH f₀
        have hH' : slicePrevHorizon ((k + 1) + T) ≤ H := by
          simpa [Nat.add_assoc, Nat.add_comm 1 T] using hH
        have hstep_le : sliceHorizon k ≤ H :=
          le_trans (slicePrevHorizon_mono (by omega : k + 1 ≤ k + (T + 1))) hH
        have hsplit := card_filter_extSet_tower (slicePrevHorizon_le_horizon k) hstep_le f₀
          (allCorrect H k (T + 1))
        have hset_eq : extSet (le_trans (slicePrevHorizon_mono (Nat.le_add_right k (T + 1))) hH) f₀ =
            extSet (le_trans (slicePrevHorizon_le_horizon k) hstep_le) f₀ := rfl
        rw [hset_eq, hsplit, Nat.cast_sum]
        let E := extSet (slicePrevHorizon_le_horizon k) f₀
        let C := E.filter (sliceCorrect k)
        have hper_f1 : ∀ f₁ ∈ E,
            (((extSet hstep_le f₁).filter (allCorrect H k (T + 1))).card : ℚ) ≤
            if sliceCorrect k f₁ then (7 / 8 : ℚ) ^ T * (2 : ℚ) ^ (H - sliceHorizon k) else 0 := by
          intro f₁ _
          have hres0 : ∀ f ∈ extSet hstep_le f₁, sliceAt k f = f₁ := fun f hf =>
            (sliceAt_of_mem_extSet hf (le_refl _)).trans (sliceAt_self f₁)
          by_cases hc : sliceCorrect k f₁
          · simp only [hc, ↓reduceIte]
            have hsub_ih : (extSet hstep_le f₁).filter (allCorrect H k (T + 1)) ⊆
                (extSet (le_trans (slicePrevHorizon_mono (Nat.le_add_right (k + 1) T)) hH') f₁).filter
                  (allCorrect H (k + 1) T) := by
              intro f hf
              rcases Finset.mem_filter.mp hf with ⟨hfe, hall⟩
              refine Finset.mem_filter.mpr ⟨hfe, fun t ht => ?_⟩
              have h1 := hall (t + 1) (by omega)
              have heq : k + (t + 1) = (k + 1) + t := by omega
              rwa [heq] at h1
            exact le_trans (by exact_mod_cast Finset.card_le_card hsub_ih)
              (ih (k + 1) H (by omega) hH' f₁)
          · simp only [hc, ↓reduceIte]
            have hempty : ((extSet hstep_le f₁).filter (allCorrect H k (T + 1))).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro f hf hall
              have h0 := hall 0 (by omega)
              simp only [Nat.add_zero, hres0 f hf] at h0; exact hc h0
            rw [hempty]; simp
        have hC_bound : 8 * C.card ≤ 7 * 2 ^ (sliceHorizon k - slicePrevHorizon k) := by
          dsimp only [C, E]
          rw [card_filter_slice_decomp base k f₀ (sliceCorrect k), Finset.mul_sum]
          have htot := card_filter_slice_decomp base k f₀ (fun _ => True)
          simp only [Finset.filter_true] at htot
          rw [← card_extSet (slicePrevHorizon_le_horizon k) f₀, htot, Finset.mul_sum]
          exact Finset.sum_le_sum (fun g _ => hslice_7_8 k hk g)
        have hC_Q : (C.card : ℚ) ≤ (7 / 8 : ℚ) * (2 : ℚ) ^ (sliceHorizon k - slicePrevHorizon k) := by
          have h1 : (8 : ℚ) * (C.card : ℚ) ≤
              7 * (2 : ℚ) ^ (sliceHorizon k - slicePrevHorizon k) := by exact_mod_cast hC_bound
          linarith
        have hpow_comb : (2 : ℚ) ^ (sliceHorizon k - slicePrevHorizon k) *
            (2 : ℚ) ^ (H - sliceHorizon k) = (2 : ℚ) ^ (H - slicePrevHorizon k) := by
          rw [← pow_add]; congr 1; have := slicePrevHorizon_le_horizon k; omega
        calc ∑ f₁ ∈ E, (((extSet hstep_le f₁).filter (allCorrect H k (T + 1))).card : ℚ)
            ≤ ∑ f₁ ∈ E, (if sliceCorrect k f₁ then
                (7 / 8 : ℚ) ^ T * (2 : ℚ) ^ (H - sliceHorizon k) else 0) :=
              Finset.sum_le_sum hper_f1
          _ = (C.card : ℚ) * ((7 / 8 : ℚ) ^ T * (2 : ℚ) ^ (H - sliceHorizon k)) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((7 / 8 : ℚ) * (2 : ℚ) ^ (sliceHorizon k - slicePrevHorizon k)) *
                ((7 / 8 : ℚ) ^ T * (2 : ℚ) ^ (H - sliceHorizon k)) :=
              mul_le_mul_of_nonneg_right hC_Q (by positivity)
          _ = (7 / 8 : ℚ) ^ (T + 1) * (2 : ℚ) ^ (H - slicePrevHorizon k) := by
              rw [pow_succ, ← hpow_comb]; ring
  apply hasMeasureZero_of_prefix_cubes
  intro ε hε
  obtain ⟨T, hT⟩ := exists_ratio_pow_lt (p := 7) (q := 8) (by omega) (by omega) hε
  let H := slicePrevHorizon (k₀ + T)
  refine ⟨H, Finset.univ.filter (allCorrect H k₀ T), ?_, ?_⟩
  · intro A hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩
    have hle : sliceHorizon (k₀ + t) ≤ H := slicePrevHorizon_mono (by omega : k₀ + t + 1 ≤ k₀ + T)
    rw [sliceAt_oraclePrefix hle A]
    have hiff := hA.2 (List.replicate (towerLen (k₀ + t)) true)
    dsimp only [coL_Kurtz] at hiff
    rw [← hasZeroSlice_iff_L_Kurtz base A (k₀ + t), hacc_prefix (k₀ + t) (by omega) A] at hiff
    exact hiff
  · have h2H_pos : (0 : ℚ) < (2 : ℚ) ^ H := by positivity
    rw [div_lt_iff₀ h2H_pos]
    have hsum_le := card_filter_univ_le_of_extSet (slicePrevHorizon_mono (Nat.le_add_right k₀ T))
      ((7 / 8 : ℚ) ^ T) (allCorrect H k₀ T) (fun f₀ => hallCorrect_bound T k₀ H (le_refl k₀) (le_refl H) f₀)
    exact lt_of_le_of_lt hsum_le (mul_lt_mul_of_pos_right hT h2H_pos)

/-!
## Section 4: Flagship Refutation Theorems, Sharpness, and Executable `decide` Witnesses
-/

/-- **Flagship Theorem 1 (`kurtz83_relativized_roh_refuted_by_P_ne_NP`)**:
There exists a concrete computable base oracle `B` (`collapseOracle`) such that
`P^B = NP^B = co-NP^B = PSPACE^B` (and `NP^B` has zero `P^B`-immune languages), yet relative to
`B ⊕ A` for a Cantor measure-1 set of random oracles `A`, `L_Kurtz (B ⊕ A) ∈ NP^{B ⊕ A}` is
sparse and `P^{B ⊕ A}`-immune, `P^{B ⊕ A} ≠ NP^{B ⊕ A}`, and `NP^{B ⊕ A} ≠ co-NP^{B ⊕ A}`. -/
theorem kurtz83_relativized_roh_refuted_by_P_ne_NP :
    ∃ B : Oracle,
      (∀ L : Word → Prop, InP B L ↔ InNP B L) ∧
      (∀ L : Word → Prop, InNP B L ↔ InCoNP B L) ∧
      (∀ L : Word → Prop, InP B L ↔ InPSPACE B L) ∧
      (¬ ∃ L : Word → Prop, InNP B L ∧ IsPImmune B L) ∧
      HasMeasureOne (fun A =>
        (∃ L : Word → Prop, InNP (oracleJoin B A) L ∧ IsSparse L ∧ IsPImmune (oracleJoin B A) L) ∧
        (∃ L : Word → Prop, InNP (oracleJoin B A) L ∧ ¬ InP (oracleJoin B A) L) ∧
        (∃ L : Word → Prop, InCoNP (oracleJoin B A) L ∧ ¬ InNP (oracleJoin B A) L)) := by
  refine ⟨collapseOracle, collapseOracle_P_eq_NP, collapseOracle_NP_eq_coNP,
    collapseOracle_P_eq_PSPACE, collapseOracle_no_PImmune_in_NP, ?_⟩
  refine hasMeasureOne_mono (fun A ⟨himm, hnotnp⟩ => ?_)
    (hasMeasureOne_and (hasMeasureOne_L_Kurtz_PImmune (some collapseOracle))
      (hasMeasureOne_coL_Kurtz_not_in_NP (some collapseOracle)))
  exact ⟨⟨L_Kurtz (oracleJoin collapseOracle A), L_Kurtz_in_NP _, L_Kurtz_isSparse _, himm⟩,
    ⟨L_Kurtz (oracleJoin collapseOracle A), L_Kurtz_in_NP _, isPImmune_not_inP himm⟩,
    ⟨coL_Kurtz (oracleJoin collapseOracle A), coL_Kurtz_in_CoNP _, hnotnp⟩⟩

/-- **Refutation of the Relativized Random Oracle Hypothesis**: `¬ RelativizedROH`, witnessed by
the canonical acceptable statement `Φ(X) := (P^X ≠ NP^X)`. -/
theorem kurtz83_not_relativized_roh : ¬ RelativizedROH := by
  intro hroh
  obtain ⟨B, hPeqNP, _, _, _, hmeas⟩ := kurtz83_relativized_roh_refuted_by_P_ne_NP
  have hsep : HasMeasureOne (fun A => ¬ ∀ L : Word → Prop,
      InP (oracleJoin B A) L ↔ InNP (oracleJoin B A) L) :=
    hasMeasureOne_mono (fun A h hall => by
      rcases h.2.1 with ⟨L, hnp, hnotp⟩; exact hnotp ((hall L).mpr hnp)) hmeas
  exact hroh (fun X => ¬ ∀ L : Word → Prop, InP X L ↔ InNP X L) acceptable_P_ne_NP B hsep hPeqNP

/-- **Flagship Theorem 2 (`kurtz83_unrelativized_roh_refuted_finite_invariant`)**:
The finite-perturbation-invariant complexity statements `P^{A_0} ≠ P^{A_1}` and
`NP^{A_0} ≠ NP^{A_1}` are both unconditionally FALSE at `emptyOracle`, yet hold with Cantor
measure `1` over random oracles `A` (and `L_left_only A ∈ P^{A_0}` is `P^{A_1}`-bi-immune with
measure `1`). -/
theorem kurtz83_unrelativized_roh_refuted_finite_invariant :
    IsAcceptableRelativization (fun A => ¬ ∀ L : Word → Prop, InP (leftHalf A) L ↔ InP (rightHalf A) L) ∧
    IsAcceptableRelativization (fun A => ¬ ∀ L : Word → Prop, InNP (leftHalf A) L ↔ InNP (rightHalf A) L) ∧
    (∀ L : Word → Prop, InP (leftHalf emptyOracle) L ↔ InP (rightHalf emptyOracle) L) ∧
    (∀ L : Word → Prop, InNP (leftHalf emptyOracle) L ↔ InNP (rightHalf emptyOracle) L) ∧
    HasMeasureOne (fun A =>
      (¬ ∀ L : Word → Prop, InP (leftHalf A) L ↔ InP (rightHalf A) L) ∧
      (¬ ∀ L : Word → Prop, InNP (leftHalf A) L ↔ InNP (rightHalf A) L) ∧
      IsPBiImmune (rightHalf A) (L_left_only A)) := by
  have heq_halves : leftHalf emptyOracle = rightHalf emptyOracle := rfl
  refine ⟨acceptable_P_halves_ne, acceptable_NP_halves_ne,
    fun L => by rw [heq_halves], fun L => by rw [heq_halves], ?_⟩
  exact hasMeasureOne_mono (fun A ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩)
    (hasMeasureOne_and (hasMeasureOne_and hasMeasureOne_P_halves_ne hasMeasureOne_NP_halves_ne)
      hasMeasureOne_L_left_only_PBiImmune_right)

/-- **Refutation of the Unrelativized Random Oracle Hypothesis (Finite-Perturbation Invariant)**:
`¬ UnrelativizedROH`, witnessed by `Φ(A) := (P^{A_0} ≠ P^{A_1})`. -/
theorem kurtz83_not_unrelativized_roh : ¬ UnrelativizedROH := by
  intro hroh
  obtain ⟨hacc, _, hEqEmpty, _, hmeas⟩ := kurtz83_unrelativized_roh_refuted_finite_invariant
  have h1 : HasMeasureOne (fun A => ¬ ∀ L : Word → Prop, InP (leftHalf A) L ↔ InP (rightHalf A) L) :=
    hasMeasureOne_mono (fun A h => h.1) hmeas
  exact hroh _ hacc h1 hEqEmpty

/-- **Flagship Theorem 3 (`kurtz83_random_oracle_np_p_immune`)**:
With Cantor measure `1` over bare random oracles `A`, `NP^A` contains the sparse `P^A`-immune
language `L_Kurtz A` (hence `P^A ≠ NP^A`), `coL_Kurtz A ∈ co-NP^A \ NP^A` (hence
`NP^A ≠ co-NP^A`), and `L_left_only A ∈ P^{A_0}` is `P^{A_1}`-bi-immune, contrasting with zero
`P^B`-immune languages in `NP^B` at `B = collapseOracle`. -/
theorem kurtz83_random_oracle_np_p_immune :
    HasMeasureOne (fun A =>
      (InNP A (L_Kurtz A) ∧ IsSparse (L_Kurtz A) ∧ IsPImmune A (L_Kurtz A)) ∧
      (∃ L : Word → Prop, InNP A L ∧ ¬ InP A L) ∧
      (∃ L : Word → Prop, InCoNP A L ∧ ¬ InNP A L) ∧
      (InP (leftHalf A) (L_left_only A) ∧ IsPBiImmune (rightHalf A) (L_left_only A))) ∧
    (¬ ∃ L : Word → Prop, InNP collapseOracle L ∧ IsPImmune collapseOracle L) := by
  refine ⟨?_, collapseOracle_no_PImmune_in_NP⟩
  refine hasMeasureOne_mono (fun A ⟨⟨himm, hnotnp⟩, hbi⟩ => ?_)
    (hasMeasureOne_and (hasMeasureOne_and (hasMeasureOne_L_Kurtz_PImmune none)
      (hasMeasureOne_coL_Kurtz_not_in_NP none)) hasMeasureOne_L_left_only_PBiImmune_right)
  exact ⟨⟨L_Kurtz_in_NP A, L_Kurtz_isSparse A, himm⟩,
    ⟨L_Kurtz A, L_Kurtz_in_NP A, isPImmune_not_inP himm⟩,
    ⟨coL_Kurtz A, coL_Kurtz_in_CoNP A, hnotnp⟩,
    ⟨L_left_only_in_P_left A, hbi⟩⟩

/-- Symmetric non-empty recursive oracle `symOracle`: answers `true` on every non-empty word
(`symOracle ≠ emptyOracle`, yet `leftHalf symOracle = rightHalf symOracle`). -/
def symOracle : Oracle :=
  fun w => match w with
    | [] => false
    | _ :: _ => true

/-- **Sharpness 1 (Measure-0 Exception Oracle)**: `symOracle` is a non-empty computable oracle
where `leftHalf symOracle = rightHalf symOracle`, hence `P^{A_0} = P^{A_1}` and
`NP^{A_0} = NP^{A_1}` despite `symOracle ≠ emptyOracle`. -/
theorem symOracle_sharpness :
    symOracle ≠ emptyOracle ∧
    leftHalf symOracle = rightHalf symOracle ∧
    (∀ L : Word → Prop, InP (leftHalf symOracle) L ↔ InP (rightHalf symOracle) L) ∧
    (∀ L : Word → Prop, InNP (leftHalf symOracle) L ↔ InNP (rightHalf symOracle) L) := by
  have hne : symOracle ≠ emptyOracle := fun h => by
    have := congrFun h [true]; simp [symOracle, emptyOracle] at this
  have heq : leftHalf symOracle = rightHalf symOracle := by
    funext w; simp [leftHalf, rightHalf, symOracle]
  exact ⟨hne, heq, fun L => by rw [heq], fun L => by rw [heq]⟩

/-- Patch an arbitrary oracle `B` onto the finite constraint list of a dyadic cylinder `c`. -/
def patchCylinder (c : Cylinder) (B : Oracle) : Oracle :=
  fun w =>
    match c.constraints.find? (fun kv => kv.1 == wordToNat w) with
    | some kv => kv.2
    | none => B w

/-- `patchCylinder c B` always belongs to the cylinder `c`. -/
theorem mem_patchCylinder (c : Cylinder) (B : Oracle) : c.mem (patchCylinder c B) := by
  intro kv hkv
  dsimp only [patchCylinder]
  have hfind : c.constraints.find? (fun p => p.1 == wordToNat (natToWord kv.1)) = some kv := by
    rw [wordToNat_natToWord]
    have hnd := c.nodup_keys
    generalize hl : c.constraints = l at hkv hnd ⊢
    clear hl
    induction l with
    | nil => cases hkv
    | cons hd tl ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [List.find?_cons]
        rcases List.mem_cons.mp hkv with rfl | htl
        · simp
        · have hne : hd.1 ≠ kv.1 := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨kv, htl, rfl⟩)
          have hbeq : (hd.1 == kv.1) = false := beq_false_of_ne hne
          rw [hbeq]
          exact ih htl hnd.2
  rw [hfind]

/-- `patchCylinder c B` is a finite perturbation of `B`. -/
theorem finitePerturb_patchCylinder (c : Cylinder) (B : Oracle) :
    FinitePerturb B (patchCylinder c B) := by
  refine ⟨(c.constraints.map (fun kv => natToWord kv.1)).toFinset, fun w hw => ?_⟩
  dsimp only [patchCylinder]
  cases hf : c.constraints.find? (fun kv => kv.1 == wordToNat w) with
  | none => rfl
  | some kv =>
      exfalso
      apply hw
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      have heq : kv.1 = wordToNat w := eq_of_beq hpred
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨kv, hmem, by rw [heq, natToWord_wordToNat]⟩

/-- **Sharpness 2 (Cylinder Density of Both Collapsing and Separating Oracles)**:
Every finite dyadic cylinder `c` contains:
1. a collapsing oracle `A_col ∈ c` with `P^{A_col} = NP^{A_col} = co-NP^{A_col}` and zero
   `P^{A_col}`-immune sets in `NP^{A_col}`,
2. a split-collapsing oracle `A_sym ∈ c` with `P^{A_0} = P^{A_1}` and `NP^{A_0} = NP^{A_1}`, and
3. a full random-oracle witness `A_sep ∈ c` exhibiting sparse `P^{A_sep}`-immunity in `NP^{A_sep}`,
   `P^{A_sep} ≠ NP^{A_sep} ≠ co-NP^{A_sep}`, and `P^{A_0} ≠ P^{A_1}`. -/
theorem kurtz83_cylinder_density_sharpness (c : Cylinder) :
    (∃ A_col : Oracle, c.mem A_col ∧
      (∀ L : Word → Prop, InP A_col L ↔ InNP A_col L) ∧
      (∀ L : Word → Prop, InNP A_col L ↔ InCoNP A_col L) ∧
      (¬ ∃ L : Word → Prop, InNP A_col L ∧ IsPImmune A_col L)) ∧
    (∃ A_sym : Oracle, c.mem A_sym ∧
      (∀ L : Word → Prop, InP (leftHalf A_sym) L ↔ InP (rightHalf A_sym) L) ∧
      (∀ L : Word → Prop, InNP (leftHalf A_sym) L ↔ InNP (rightHalf A_sym) L)) ∧
    (∃ A_sep : Oracle, c.mem A_sep ∧
      (InNP A_sep (L_Kurtz A_sep) ∧ IsSparse (L_Kurtz A_sep) ∧ IsPImmune A_sep (L_Kurtz A_sep)) ∧
      (∃ L : Word → Prop, InCoNP A_sep L ∧ ¬ InNP A_sep L) ∧
      (¬ ∀ L : Word → Prop, InP (leftHalf A_sep) L ↔ InP (rightHalf A_sep) L)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hp := finitePerturb_patchCylinder c collapseOracle
    exact ⟨patchCylinder c collapseOracle, mem_patchCylinder c collapseOracle,
      fun L => by
        rw [← inP_iff_of_finitePerturb hp L, ← inNP_iff_of_finitePerturb hp L]
        exact collapseOracle_P_eq_NP L,
      fun L => by
        rw [← inNP_iff_of_finitePerturb hp L, ← inCoNP_iff_of_finitePerturb hp L]
        exact collapseOracle_NP_eq_coNP L,
      fun ⟨L, hnp, himm⟩ => collapseOracle_no_PImmune_in_NP
        ⟨L, (inNP_iff_of_finitePerturb hp L).mpr hnp, (isPImmune_iff_of_finitePerturb hp L).mpr himm⟩⟩
  · have hp := finitePerturb_patchCylinder c symOracle
    have hpl := finitePerturb_leftHalf hp; have hpr := finitePerturb_rightHalf hp
    exact ⟨patchCylinder c symOracle, mem_patchCylinder c symOracle,
      fun L => by
        rw [← inP_iff_of_finitePerturb hpl L, ← inP_iff_of_finitePerturb hpr L]
        exact symOracle_sharpness.2.2.1 L,
      fun L => by
        rw [← inNP_iff_of_finitePerturb hpl L, ← inNP_iff_of_finitePerturb hpr L]
        exact symOracle_sharpness.2.2.2 L⟩
  · exact exists_in_cylinder_of_hasMeasureOne c
      (hasMeasureOne_mono (fun A ⟨h1, h2⟩ => ⟨h1.1, h1.2.2.1, h2⟩)
        (hasMeasureOne_and kurtz83_random_oracle_np_p_immune.1 hasMeasureOne_P_halves_ne))

/-- Executable `decide` and exact finite-combinatorics witnesses for Kurtz's tower schedule
(`towerLen 0 = 4`, `towerLen 1 = 16`), exact `n = 2` zero-free (`81 / 256`) and unique-zero
(`108 / 256`) block-slice counts, and exact `n = 2, 3` dyadic split-oracle collision counts
(`1 / 4` and `1 / 8`). -/
theorem kurtz83_decide_witnesses :
    towerLen 0 = 4 ∧
    towerLen 1 = 16 ∧
    (Finset.univ.filter (fun β : BlockMap 2 => ¬ hasZeroBlock β)).card = 81 ∧
    (Finset.univ.filter (fun β : BlockMap 2 =>
      ∃ y : Fin (2 ^ 2), (∀ j : Fin 2, β y j = false) ∧
        ∀ z : Fin (2 ^ 2), (∀ j : Fin 2, β z j = false) → z = y)).card = 108 ∧
    (Finset.univ.filter (fun p : (Fin 2 → Bool) × (Fin 2 → Bool) => p.1 = p.2)).card = 4 ∧
    (Finset.univ.filter (fun p : (Fin 3 → Bool) × (Fin 3 → Bool) => p.1 = p.2)).card = 8 := by
  have hdec : towerLen 0 = 4 ∧ towerLen 1 = 16 ∧
      (Finset.univ.filter (fun p : (Fin 2 → Bool) × (Fin 2 → Bool) => p.1 = p.2)).card = 4 ∧
      (Finset.univ.filter (fun p : (Fin 3 → Bool) × (Fin 3 → Bool) => p.1 = p.2)).card = 8 := by
    decide
  have hcard_univ2 : (Finset.univ : Finset (BlockMap 2)).card = 256 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin]; rfl
  have hfree_empty : ∀ α : BlockMap 2, freeBlockSet ∅ α = Finset.univ := fun α => by
    ext β; simp [freeBlockSet]
  have h81 : (Finset.univ.filter (fun β : BlockMap 2 => ¬ hasZeroBlock β)).card = 81 := by
    have h4 : (Finset.univ \ (∅ : Finset (Fin (2 ^ 2)))).card = 4 := by
      rw [Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin]; rfl
    have h := card_zeroFree_freeBlockSet (n := 2) 4 ∅ (fun _ _ => false) h4 (by simp)
    have hnum1 : (2 ^ 2) ^ 4 = 256 := rfl
    have hnum2 : 256 * (2 ^ 2 - 1) ^ 4 = 81 * 256 := rfl
    rw [hfree_empty, hcard_univ2, hnum1, hnum2] at h
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 256) h
  have h108 : (Finset.univ.filter (fun β : BlockMap 2 =>
      ∃ y : Fin (2 ^ 2), (∀ j : Fin 2, β y j = false) ∧
        ∀ z : Fin (2 ^ 2), (∀ j : Fin 2, β z j = false) → z = y)).card = 108 := by
    let F (y : Fin (2 ^ 2)) : Finset (BlockMap 2) :=
      (freeBlockSet {y} (fun _ _ => false)).filter (fun β =>
        ∀ z : Fin (2 ^ 2), z ≠ y → ∃ j : Fin 2, β z j = true)
    have hbi : Finset.univ.filter (fun β : BlockMap 2 =>
          ∃ y : Fin (2 ^ 2), (∀ j : Fin 2, β y j = false) ∧
            ∀ z : Fin (2 ^ 2), (∀ j : Fin 2, β z j = false) → z = y) =
        (Finset.univ : Finset (Fin (2 ^ 2))).biUnion F := by
      ext β
      simp only [F, freeBlockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_singleton]
      exact ⟨fun ⟨y, hy, huniq⟩ => ⟨y, fun z hz => by subst hz; funext j; exact hy j,
          fun z hzy => by
            by_contra hall; push Not at hall
            exact hzy (huniq z (fun j => Bool.eq_false_iff.mpr (hall j)))⟩,
        fun ⟨y, hy, hrest⟩ => ⟨y, fun j => congrFun (hy y rfl) j, fun z hz => by
          by_contra hzy; rcases hrest z hzy with ⟨j, hj⟩; rw [hz j] at hj; cases hj⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (2 ^ 2))) : Set (Fin (2 ^ 2))) F :=
      fun y₁ _ y₂ _ hne => by
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro β h1 h2
        have h1z := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 y₁ (Finset.mem_singleton_self _)
        rcases (Finset.mem_filter.mp h2).2 y₁ hne with ⟨j, hj⟩
        have := congrFun h1z j; rw [hj] at this; cases this
    have hcardF : ∀ y : Fin (2 ^ 2), (F y).card = 27 := fun y => by
      have hbij : (F y).card = ((freeBlockSet {y} (fun _ _ => true)).filter
          (fun β => ¬ hasZeroBlock β)).card := by
        refine Finset.card_bij (fun β _ => Function.update β y (fun _ => true)) ?_ ?_ ?_
        · intro β hβ
          rcases Finset.mem_filter.mp hβ with ⟨_, hrest⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => by
            rw [Finset.mem_singleton.mp hz]; simp⟩, fun ⟨z, hz⟩ => ?_⟩
          by_cases hzy : z = y
          · subst hzy; have := hz ⟨0, by omega⟩; simp at this
          · rcases hrest z hzy with ⟨j, hj⟩; have := hz j; simp [Function.update, hzy, hj] at this
        · intro β₁ h1 β₂ h2 heq
          funext z
          by_cases hzy : z = y
          · subst hzy
            exact ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 z (Finset.mem_singleton_self _)).trans
              ((Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 z (Finset.mem_singleton_self _)).symm
          · simpa [Function.update, hzy] using congrFun heq z
        · intro β' hβ'
          rcases Finset.mem_filter.mp hβ' with ⟨hmem', hnz'⟩
          refine ⟨Function.update β' y (fun _ => false),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => by
              rw [Finset.mem_singleton.mp hz]; simp⟩, fun z hzy => by
                by_contra hall; push Not at hall
                exact hnz' ⟨z, fun j => by simpa [Function.update, hzy] using Bool.eq_false_iff.mpr (hall j)⟩⟩,
            funext fun z => by
              by_cases hzy : z = y
              · subst hzy; simpa using ((Finset.mem_filter.mp hmem').2 z (Finset.mem_singleton_self _)).symm
              · simp [Function.update, hzy]⟩
      rw [hbij]
      have h3 : (Finset.univ \ ({y} : Finset (Fin (2 ^ 2)))).card = 3 := by
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({y} : Finset (Fin (2 ^ 2))))
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hadd; omega
      have h := card_zeroFree_freeBlockSet (n := 2) 3 {y} (fun _ _ => true) h3
        (fun _ _ => ⟨⟨0, by omega⟩, rfl⟩)
      have hcard_ins := card_freeBlockSet_insert (n := 2) (R := ∅) (α := fun _ _ => true)
        (y := y) (by simp) (fun _ => true)
      have h64 : (freeBlockSet {y} (fun _ _ => true)).card = 64 := by
        have hupd : Function.update (fun (_ : Fin (2 ^ 2)) (_ : Fin 2) => true) y (fun _ => true) =
            (fun _ _ => true) := by funext z j; by_cases hz : z = y <;> simp [Function.update, hz]
        have hins : insert y (∅ : Finset (Fin (2 ^ 2))) = {y} := rfl
        rw [hins, hupd, hfree_empty, hcard_univ2] at hcard_ins; omega
      rw [h64] at h; omega
    rw [hbi, Finset.card_biUnion hdisj]; simp [hcardF]
  exact ⟨hdec.1, hdec.2.1, h81, h108, hdec.2.2.1, hdec.2.2.2⟩

end PNP.Kurtz83ROHCounterexamplesAndSharpnessTheorem

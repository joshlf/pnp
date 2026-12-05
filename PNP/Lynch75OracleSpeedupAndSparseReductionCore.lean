/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lynch75OracleCostAndBiImmunityCore
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lynch (1975): `a.e.` Complex Oracle Speedup, Complexity Cores, and Sparse Obstructions

This module proves the core theorems of Nancy A. Lynch (1975),
*"On Reducibility to Complex or Sparse Sets"*, *Journal of the ACM* **22**(3):341–345
(`doi:10.1145/321892.321895`), over the concrete clocked `OracleWordProg` machine model from
`PNP.Lynch75OracleCostAndBiImmunityCore`.

## Main Results

1. **Flagship Theorem 1 — Helpfulness of Almost-Everywhere Complex Oracles
   (`lynch75_xor_mask_to_ae_complex`, `lynch75_every_lang_reduces_to_ae_complex`):**
   For **every** language `A : Lang` (decidable or arbitrary) and **every** time-bound function
   `f : ℕ → ℕ`, an explicit zero-injury priority diagonalization builds an oracle
   `B := maskedComplexOracle A f` with `B (false :: x) = R x` and
   `B (true :: x) = xor (R x) (A x)` such that:
   - `A` reduces to `B` via `2` non-adaptive linear-time XOR queries (`TwoTTXorReduces A B`,
     `KTTReduces 2 A B`, `BoundedTTReduces A B`, and `InPRel B A`);
   - `B` is almost-everywhere `DTIME(f)`-complex (`IsWholeDomainCore f B`, `IsDTIMEHardAE f B`),
     `IsWholeDomainCore (fun n => f n + 2) B`, and `DTIME(f)`-bi-immune (`IsBiImmuneDTIME f B`);
   - `B` is exponentially dense and co-dense (`¬ IsSparse B ∧ ¬ IsSparse (complLang B)`).
2. **Double-Exponential `a.e.` Hardness & `P`-Bi-Immunity (`doubleExp_dominates_poly`,
   `maskedComplexOracle_doubleExp_isPBiImmune`):**
   Instantiating `f` with `doubleExp n := 2 ^ (2 ^ n)` yields an `a.e.` `DTIME(2^{2^n})`-complex,
   `P`-bi-immune, whole-domain partial `P`-core oracle `B ∉ InP` to which every language `A`
   `≤_{2-tt}^{lin}`-reduces.
3. **Lynch's Complexity Core Existence Theorem (`lynch75_every_non_P_has_partial_pCore`):**
   Every language `L ∉ InP` possesses an infinite partial `P`-complexity core `C` on which every
   polynomial-time partial decider `(H, V)` consistent with `L` halts on only finitely many inputs.
4. **Sparse Reducibility & Fiber Obstructions (`lynch75_p_bi_immune_fiber_finite`,
   `lynch75_poly_fiber_manyOne_sparse_implies_sparse`, `lynch75_non_sparse_not_oneOne_sparse`,
   `lynch75_dense_manyOne_sparse_superpoly_fiber`,
   `lynch75_master_oracle_speedup_and_sparse_separation`):**
   - Every `≤_m^p` reduction from a `P`-bi-immune language has finite preimage fibers and cannot
     target any finite or cofinite set;
   - Any polynomial-fiber (in particular injective `≤_1^p`) reduction into a sparse set forces
     the source language to be sparse, so every dense language — and in particular
     `maskedComplexOracle A f` — is `≰_1^p S` for every sparse `S`, and any `≤_m^p` reduction from
     a non-sparse language to a sparse set forces superpolynomial fiber concentration.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Lynch75

/-! ## Section 1: Priority-Queue Diagonalization for `maskedComplexOracle` -/

/-- Find the least natural number `r < bound` satisfying `p r = true`, if one exists. -/
def firstReady (p : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | m + 1 =>
      match firstReady p m with
      | some r => some r
      | none => if p m then some m else none

/-- Specification of `firstReady` when it returns `some r`: `r < m`, `p r = true`, and `r` is
strictly minimal among satisfying indices. -/
theorem firstReady_eq_some {p : ℕ → Bool} {m r : ℕ} (h : firstReady p m = some r) :
    r < m ∧ p r = true ∧ ∀ j < r, p j = false := by
  induction m with
  | zero => cases h
  | succ m ih =>
      unfold firstReady at h
      cases hprev : firstReady p m with
      | some r₀ =>
          rw [hprev] at h
          have heq : r₀ = r := Option.some.inj h
          subst heq
          obtain ⟨hlt, hp, hmin⟩ := ih hprev
          exact ⟨Nat.lt_succ_of_lt hlt, hp, hmin⟩
      | none =>
          rw [hprev] at h
          split_ifs at h with hpm
          · have heq : m = r := Option.some.inj h
            subst heq
            refine ⟨Nat.lt_succ_self m, hpm, fun j hj => ?_⟩
            by_contra hne
            have hpt : p j = true := Bool.eq_true_of_not_eq_false hne
            have hex : ∃ r', firstReady p m = some r' := by
              clear h hpm hprev ih
              induction m with
              | zero => omega
              | succ k ihk =>
                  unfold firstReady
                  cases hk : firstReady p k with
                  | some r' => exact ⟨r', rfl⟩
                  | none =>
                      by_cases hjk : j < k
                      · obtain ⟨r', hr'⟩ := ihk hjk
                        rw [hk] at hr'; cases hr'
                      · have hjeq : j = k := by omega
                        subst hjeq
                        simp [hpt]
            obtain ⟨r', hr'⟩ := hex
            rw [hprev] at hr'; cases hr'

/-- If `r < m` and `p r = true`, then `firstReady p m` returns `some r'` for some `r' ≤ r`. -/
theorem firstReady_some_le {p : ℕ → Bool} {m r : ℕ} (hlt : r < m) (hp : p r = true) :
    ∃ r' ≤ r, firstReady p m = some r' := by
  induction m with
  | zero => omega
  | succ m ih =>
      unfold firstReady
      cases hprev : firstReady p m with
      | some r₀ =>
          obtain ⟨_, _, hmin⟩ := firstReady_eq_some hprev
          by_cases hle : r₀ ≤ r
          · exact ⟨r₀, hle, rfl⟩
          · have hfalse := hmin r (by omega)
            rw [hp] at hfalse; cases hfalse
      | none =>
          by_cases hrm : r < m
          · obtain ⟨r', _, hr'⟩ := ih hrm
            rw [hprev] at hr'; cases hr'
          · have heq : r = m := by omega
            subst heq
            exact ⟨r, le_refl r, by simp [hp]⟩

/-- Requirement readiness at stage `n` (encoding word `x = natToWord n`).
Gating by `2 ^ (r + 2) ≤ n` guarantees that across all stages `< 2 ^ (m + 2)` at most `m`
requirements can ever fire, keeping both `B` and `Bᶜ` exponentially dense:
- `r % 4 = 0`: defeat `decodeDetProg (r / 4)` on `false :: x` at budget `f(|x| + 1)`;
- `r % 4 = 1`: defeat `decodeDetProg (r / 4)` on `true :: x` at budget `f(|x| + 1)`;
- `r % 4 = 2`: defeat `decodeDetProg (r / 4)` on `false :: x` at budget `f(|x| + 1) + 2`;
- `r % 4 = 3`: defeat `decodeDetProg (r / 4)` on `true :: x` at budget `f(|x| + 1) + 2`. -/
def reqReady (f : ℕ → ℕ) (n r : ℕ) : Bool :=
  if 2 ^ (r + 2) ≤ n then
    let x := natToWord n
    match r % 4 with
    | 0 => (evalOracleProg (decodeDetProg (r / 4)) emptyOracle (false :: x) (f (x.length + 1))).isSome
    | 1 => (evalOracleProg (decodeDetProg (r / 4)) emptyOracle (true :: x) (f (x.length + 1))).isSome
    | 2 =>
        (evalOracleProg (decodeDetProg (r / 4)) emptyOracle (false :: x)
          (f (x.length + 1) + 2)).isSome
    | _ =>
        (evalOracleProg (decodeDetProg (r / 4)) emptyOracle (true :: x)
          (f (x.length + 1) + 2)).isSome
  else false

/-- List of requirements already canceled strictly before stage `n`. -/
def diagCanceled (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
      let prev := diagCanceled f n
      match firstReady (fun r => decide (r ∉ prev) && reqReady f n r) (n + 1) with
      | none => prev
      | some r => r :: prev

/-- Requirement selected (if any) at stage `n`. -/
def diagPick (f : ℕ → ℕ) (n : ℕ) : Option ℕ :=
  firstReady (fun r => decide (r ∉ diagCanceled f n) && reqReady f n r) (n + 1)

/-- Step identity relating `diagCanceled f (n + 1)` to `diagPick f n`. -/
theorem diagCanceled_succ (f : ℕ → ℕ) (n : ℕ) :
    diagCanceled f (n + 1) =
      match diagPick f n with
      | none => diagCanceled f n
      | some r => r :: diagCanceled f n := rfl

/-- `diagCanceled` grows monotonically with the stage index. -/
theorem diagCanceled_mono (f : ℕ → ℕ) {m n : ℕ} (hle : m ≤ n) {r : ℕ}
    (hr : r ∈ diagCanceled f m) : r ∈ diagCanceled f n := by
  induction hle with
  | refl => exact hr
  | step _ ih =>
      rw [diagCanceled_succ]
      cases diagPick f _ with
      | none => exact ih
      | some r' => exact List.mem_cons_of_mem r' ih

/-- Every requirement `r` is picked at most once across all stages `n : ℕ`. -/
theorem diagPick_unique (f : ℕ → ℕ) {n₁ n₂ r : ℕ}
    (h₁ : diagPick f n₁ = some r) (h₂ : diagPick f n₂ = some r) : n₁ = n₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hmem1 : r ∈ diagCanceled f (n₁ + 1) := by
      rw [diagCanceled_succ, h₁]; exact List.mem_cons_self
    have hmem2 : r ∈ diagCanceled f n₂ := diagCanceled_mono f hlt hmem1
    have hp := (firstReady_eq_some h₂).2.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1 hmem2
  · have hmem2 : r ∈ diagCanceled f (n₂ + 1) := by
      rw [diagCanceled_succ, h₂]; exact List.mem_cons_self
    have hmem1 : r ∈ diagCanceled f n₁ := diagCanceled_mono f hgt hmem2
    have hp := (firstReady_eq_some h₁).2.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1 hmem1

/-- If `r ∈ diagCanceled f n`, then `r` was picked at some earlier stage `k < n`. -/
theorem exists_pick_of_mem_diagCanceled (f : ℕ → ℕ) {n r : ℕ} (hr : r ∈ diagCanceled f n) :
    ∃ k < n, diagPick f k = some r := by
  induction n with
  | zero => cases hr
  | succ m ih =>
      rw [diagCanceled_succ] at hr
      cases hp : diagPick f m with
      | none =>
          rw [hp] at hr
          obtain ⟨k, hk, hpk⟩ := ih hr
          exact ⟨k, Nat.lt_succ_of_lt hk, hpk⟩
      | some r' =>
          rw [hp] at hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | htl
          · exact ⟨m, Nat.lt_succ_self m, hp⟩
          · obtain ⟨k, hk, hpk⟩ := ih htl
            exact ⟨k, Nat.lt_succ_of_lt hk, hpk⟩

/-- If `diagPick f n = some r`, then `2 ^ (r + 2) ≤ n`. -/
theorem pow_le_of_diagPick_some (f : ℕ → ℕ) {n r : ℕ} (h : diagPick f n = some r) :
    2 ^ (r + 2) ≤ n := by
  have hp := (firstReady_eq_some h).2.1
  simp only [Bool.and_eq_true] at hp
  have hr := hp.2
  unfold reqReady at hr
  split_ifs at hr with hle
  · exact hle

/-- Priority injury finiteness: for every `r : ℕ`, there is a stage threshold `N` after which no
higher-priority requirement `r' < r` is ever picked again. -/
theorem diagPick_lt_eventually_none (f : ℕ → ℕ) (r : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ r' < r, diagPick f n ≠ some r' := by
  induction r with
  | zero => exact ⟨0, fun _ _ _ hr' => by omega⟩
  | succ r ih =>
      obtain ⟨N₀, hN₀⟩ := ih
      by_cases hex : ∃ k : ℕ, diagPick f k = some r
      · obtain ⟨k, hk⟩ := hex
        refine ⟨max N₀ (k + 1), fun n hn r' hr' hpick => ?_⟩
        by_cases hlt : r' < r
        · exact hN₀ n (le_trans (le_max_left _ _) hn) r' hlt hpick
        · have heq : r' = r := by omega
          subst heq
          have hnk : n = k := diagPick_unique f hpick hk
          have : k + 1 ≤ n := le_trans (le_max_right _ _) hn
          omega
      · refine ⟨N₀, fun n hn r' hr' hpick => ?_⟩
        by_cases hlt : r' < r
        · exact hN₀ n hn r' hlt hpick
        · have heq : r' = r := by omega
          subst heq
          exact hex ⟨n, hpick⟩

/-- Diagonal bit assigned to `R (natToWord n)` at stage `n`. At uncanceled stages we alternate
`decide (n % 2 = 0)` so that both `B` and `Bᶜ` remain exponentially dense at every length. -/
def diagBit (A : Lang) (f : ℕ → ℕ) (n : ℕ) : Bool :=
  let x := natToWord n
  match diagPick f n with
  | none => decide (n % 2 = 0)
  | some r =>
      match r % 4 with
      | 0 =>
          match evalOracleProg (decodeDetProg (r / 4)) emptyOracle (false :: x)
              (f (x.length + 1)) with
          | some b => !b
          | none => false
      | 1 =>
          match evalOracleProg (decodeDetProg (r / 4)) emptyOracle (true :: x)
              (f (x.length + 1)) with
          | some b => xor (!b) (A x)
          | none => false
      | 2 =>
          match evalOracleProg (decodeDetProg (r / 4)) emptyOracle (false :: x)
              (f (x.length + 1) + 2) with
          | some b => !b
          | none => false
      | _ =>
          match evalOracleProg (decodeDetProg (r / 4)) emptyOracle (true :: x)
              (f (x.length + 1) + 2) with
          | some b => xor (!b) (A x)
          | none => false

/-- Underlying diagonalized masking language `R x := diagBit A f (wordToNat x)`. -/
def maskLang (A : Lang) (f : ℕ → ℕ) : Lang :=
  fun x => diagBit A f (wordToNat x)

/-- **Lynch (1975) XOR-Masked `a.e.` Complex Oracle `B`:**
`B [] = false`, `B (false :: x) = R x`, and `B (true :: x) = xor (R x) (A x)`. -/
def maskedComplexOracle (A : Lang) (f : ℕ → ℕ) : Lang
  | [] => false
  | false :: x => maskLang A f x
  | true :: x => xor (maskLang A f x) (A x)

/-- Exact 2-query XOR masking recovery: `A x = xor (B (false :: x)) (B (true :: x))`. -/
theorem maskedComplexOracle_twoTTXor (A : Lang) (f : ℕ → ℕ) :
    TwoTTXorReduces A (maskedComplexOracle A f) := by
  intro x
  simp only [maskedComplexOracle]
  cases maskLang A f x <;> cases A x <;> rfl

/-- `A` reduces to `maskedComplexOracle A f` via `2` non-adaptive linear-time queries,
`BoundedTTReduces`, and `InPRel`. -/
theorem maskedComplexOracle_reductions (A : Lang) (f : ℕ → ℕ) :
    TwoTTXorReduces A (maskedComplexOracle A f) ∧
    KTTReduces 2 A (maskedComplexOracle A f) ∧
    BoundedTTReduces A (maskedComplexOracle A f) ∧
    InPRel (maskedComplexOracle A f) A :=
  let h2 := maskedComplexOracle_twoTTXor A f
  let hrest := twoTTXorReduces_implies_twoTT_and_inPRel h2
  ⟨h2, hrest.1, hrest.2.1, hrest.2.2⟩

private theorem pow_add_two_gt (r : ℕ) : r < 2 ^ (r + 2) := by
  induction r with
  | zero => decide
  | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
      omega

private theorem maskedComplexOracle_core_aux (A : Lang) (f : ℕ → ℕ) (usePlus2 : Bool) :
    let g : ℕ → ℕ := if usePlus2 then (fun n => f n + 2) else f
    IsWholeDomainCore g (maskedComplexOracle A f) := by
  intro g
  refine ⟨set_univ_word_infinite, fun prog hcons => ?_⟩
  let e := encodeProg prog
  have hdec : decodeDetProg e = prog := decodeDetProg_encodeProg hcons.1
  let r0 := if usePlus2 then 4 * e + 2 else 4 * e
  let r1 := if usePlus2 then 4 * e + 3 else 4 * e + 1
  have hmod0 : r0 % 4 = if usePlus2 then 2 else 0 := by cases usePlus2 <;> simp [r0]
  have hdiv0 : r0 / 4 = e := by cases usePlus2 <;> (simp only [r0, Bool.false_eq_true, ↓reduceIte]; omega)
  have hmod1 : r1 % 4 = if usePlus2 then 3 else 1 := by cases usePlus2 <;> simp [r1]
  have hdiv1 : r1 / 4 = e := by cases usePlus2 <;> (simp only [r1, Bool.false_eq_true, ↓reduceIte]; omega)
  have hnever0 : ∀ n : ℕ, diagPick f n ≠ some r0 := by
    intro n hpick
    have hp := (firstReady_eq_some hpick).2.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hready := hp.2
    unfold reqReady at hready
    split_ifs at hready with hpow
    · cases usePlus2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hmod0
        simp only [hmod0, hdiv0, hdec] at hready
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hready
        have hB : maskedComplexOracle A f (false :: natToWord n) = !b := by
          simp only [maskedComplexOracle, maskLang, wordToNat_natToWord, diagBit, hpick,
            hmod0, hdiv0, hdec, hb]
        have hagree := hcons.2 (false :: natToWord n) b
          (by simpa [g, List.length_cons] using hb)
        rw [hB] at hagree; cases b <;> cases hagree
      · simp only [↓reduceIte] at hmod0
        simp only [hmod0, hdiv0, hdec] at hready
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hready
        have hB : maskedComplexOracle A f (false :: natToWord n) = !b := by
          simp only [maskedComplexOracle, maskLang, wordToNat_natToWord, diagBit, hpick,
            hmod0, hdiv0, hdec, hb]
        have hagree := hcons.2 (false :: natToWord n) b
          (by simpa [g, List.length_cons] using hb)
        rw [hB] at hagree; cases b <;> cases hagree
  have hnever1 : ∀ n : ℕ, diagPick f n ≠ some r1 := by
    intro n hpick
    have hp := (firstReady_eq_some hpick).2.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hready := hp.2
    unfold reqReady at hready
    split_ifs at hready with hpow
    · cases usePlus2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hmod1
        simp only [hmod1, hdiv1, hdec] at hready
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hready
        have hR : maskLang A f (natToWord n) = xor (!b) (A (natToWord n)) := by
          simp only [maskLang, wordToNat_natToWord, diagBit, hpick, hmod1, hdiv1, hdec, hb]
        have hB : maskedComplexOracle A f (true :: natToWord n) = !b := by
          simp only [maskedComplexOracle, hR]
          cases b <;> cases A (natToWord n) <;> rfl
        have hagree := hcons.2 (true :: natToWord n) b
          (by simpa [g, List.length_cons] using hb)
        rw [hB] at hagree; cases b <;> cases hagree
      · simp only [↓reduceIte] at hmod1
        simp only [hmod1, hdiv1, hdec] at hready
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hready
        have hR : maskLang A f (natToWord n) = xor (!b) (A (natToWord n)) := by
          simp only [maskLang, wordToNat_natToWord, diagBit, hpick, hmod1, hdiv1, hdec, hb]
        have hB : maskedComplexOracle A f (true :: natToWord n) = !b := by
          simp only [maskedComplexOracle, hR]
          cases b <;> cases A (natToWord n) <;> rfl
        have hagree := hcons.2 (true :: natToWord n) b
          (by simpa [g, List.length_cons] using hb)
        rw [hB] at hagree; cases b <;> cases hagree
  have hnot0 : ∀ n : ℕ, r0 ∉ diagCanceled f n := fun n hm =>
    let ⟨k, _, hk⟩ := exists_pick_of_mem_diagCanceled f hm
    hnever0 k hk
  have hnot1 : ∀ n : ℕ, r1 ∉ diagCanceled f n := fun n hm =>
    let ⟨k, _, hk⟩ := exists_pick_of_mem_diagCanceled f hm
    hnever1 k hk
  obtain ⟨N₀, hN₀⟩ := diagPick_lt_eventually_none f r0
  obtain ⟨N₁, hN₁⟩ := diagPick_lt_eventually_none f r1
  let M := max (max N₀ (2 ^ (r0 + 2))) (max N₁ (2 ^ (r1 + 2)))
  have hbound : ∀ w : Word,
      (evalOracleProg prog emptyOracle w (g w.length)).isSome →
      w = [] ∨ ∃ b x, w = b :: x ∧ wordToNat x < M := by
    intro w hsome
    cases w with
    | nil => exact Or.inl rfl
    | cons b x =>
        right
        refine ⟨b, x, rfl, ?_⟩
        by_contra hge
        have hn_ge : M ≤ wordToNat x := by omega
        set n := wordToNat x
        have hnw : natToWord n = x := natToWord_wordToNat x
        cases b
        · have hpow : 2 ^ (r0 + 2) ≤ n :=
            le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
          have hready : reqReady f n r0 = true := by
            unfold reqReady
            simp only [hpow, ↓reduceIte, hnw]
            cases usePlus2
            · simp only [Bool.false_eq_true, ↓reduceIte] at hmod0
              simp only [hmod0, hdiv0, hdec]
              simpa [g, List.length_cons] using hsome
            · simp only [↓reduceIte] at hmod0
              simp only [hmod0, hdiv0, hdec]
              simpa [g, List.length_cons] using hsome
          have hlt_n : r0 < n + 1 := by have := pow_add_two_gt r0; omega
          have hp : (decide (r0 ∉ diagCanceled f n) && reqReady f n r0) = true := by
            simp [hnot0 n, hready]
          obtain ⟨r', hr'le, hpick⟩ := firstReady_some_le
            (p := fun r => decide (r ∉ diagCanceled f n) && reqReady f n r) hlt_n hp
          rcases Nat.lt_or_eq_of_le hr'le with hlt | rfl
          · exact hN₀ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge) r' hlt hpick
          · exact hnever0 n hpick
        · have hpow : 2 ^ (r1 + 2) ≤ n :=
            le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
          have hready : reqReady f n r1 = true := by
            unfold reqReady
            simp only [hpow, ↓reduceIte, hnw]
            cases usePlus2
            · simp only [Bool.false_eq_true, ↓reduceIte] at hmod1
              simp only [hmod1, hdiv1, hdec]
              simpa [g, List.length_cons] using hsome
            · simp only [↓reduceIte] at hmod1
              simp only [hmod1, hdiv1, hdec]
              simpa [g, List.length_cons] using hsome
          have hlt_n : r1 < n + 1 := by have := pow_add_two_gt r1; omega
          have hp : (decide (r1 ∉ diagCanceled f n) && reqReady f n r1) = true := by
            simp [hnot1 n, hready]
          obtain ⟨r', hr'le, hpick⟩ := firstReady_some_le
            (p := fun r => decide (r ∉ diagCanceled f n) && reqReady f n r) hlt_n hp
          rcases Nat.lt_or_eq_of_le hr'le with hlt | rfl
          · exact hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge) r' hlt hpick
          · exact hnever1 n hpick
  rw [set_finite_iff_exists_length_bound]
  refine ⟨M + 2, fun w hw => ?_⟩
  rcases hbound w hw.2 with rfl | ⟨b, x, rfl, hxM⟩
  · simp
  · have hlen : x.length ≤ M := by
      by_contra hgt
      have hge : M + 1 ≤ x.length := by omega
      have hpow : M + 1 ≤ 2 ^ (M + 1) - 1 := by
        clear hgt hge hxM hbound hw b x
        induction M with
        | zero => decide
        | succ k ih =>
            rw [Nat.pow_succ]
            have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
            omega
      have hcode : 2 ^ (M + 1) - 1 ≤ wordToNat x := by
        unfold wordToNat
        have h2 : 2 ^ (M + 1) ≤ 2 ^ x.length := Nat.pow_le_pow_right (by decide) hge
        omega
      omega
    simp; omega

/-- `maskedComplexOracle A f` has the entire domain `Set.univ` as a clocked `DTIME(f)` core. -/
theorem maskedComplexOracle_isWholeDomainCore (A : Lang) (f : ℕ → ℕ) :
    IsWholeDomainCore f (maskedComplexOracle A f) :=
  maskedComplexOracle_core_aux A f false

/-- `maskedComplexOracle A f` also has `Set.univ` as a clocked `DTIME(fun n => f n + 2)` core. -/
theorem maskedComplexOracle_isWholeDomainCore_plus2 (A : Lang) (f : ℕ → ℕ) :
    IsWholeDomainCore (fun n => f n + 2) (maskedComplexOracle A f) :=
  maskedComplexOracle_core_aux A f true

/-- `maskedComplexOracle A f` is almost-everywhere `DTIME(f)`-hard (`IsDTIMEHardAE f`). -/
theorem maskedComplexOracle_isDTIMEHardAE (A : Lang) (f : ℕ → ℕ) :
    IsDTIMEHardAE f (maskedComplexOracle A f) :=
  (isWholeDomainCore_iff_isDTIMEHardAE f _).mp (maskedComplexOracle_isWholeDomainCore A f)

/-! ## Section 2: Exponential Density, Co-Density, and Bi-Immunity of `maskedComplexOracle` -/

private theorem list_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun a => !p a)).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons]
      cases p a <;> simp <;> omega

private theorem list_nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ a ∈ l₁, a ∈ l₂) : l₁.length ≤ l₂.length := by
  have h1 : l₁.toFinset.card = l₁.length := List.toFinset_card_of_nodup hnd
  have h2 : l₂.toFinset.card ≤ l₂.length := List.toFinset_card_le l₂
  have hs : l₁.toFinset ⊆ l₂.toFinset := fun a ha =>
    List.mem_toFinset.mpr (hsub a (List.mem_toFinset.mp ha))
  exact h1 ▸ le_trans (Finset.card_le_card hs) h2

/-- Number of stages `< 2 ^ (m + 2)` at which any requirement fires is at most `m`. -/
theorem canceled_stages_lt_bound (f : ℕ → ℕ) (m : ℕ) :
    ((List.range (2 ^ (m + 2))).filter (fun n => (diagPick f n).isSome)).length ≤ m := by
  let S := (List.range (2 ^ (m + 2))).filter (fun n => (diagPick f n).isSome)
  have hnodup : S.Nodup := (List.nodup_range).filter _
  let proj : ℕ → ℕ := fun n => (diagPick f n).getD 0
  have hsub : ∀ r ∈ S.map proj, r ∈ List.range m := by
    intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨n, hn, rfl⟩ := hr
    simp only [S, List.mem_filter, List.mem_range] at hn
    obtain ⟨r₀, hr₀⟩ := Option.isSome_iff_exists.mp hn.2
    have hpow := pow_le_of_diagPick_some f hr₀
    have hrm : r₀ < m := by
      by_contra hge
      have h2 : 2 ^ (m + 2) ≤ 2 ^ (r₀ + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp [proj, hr₀, List.mem_range, hrm]
  have hinj : ∀ n₁ ∈ S, ∀ n₂ ∈ S, proj n₁ = proj n₂ → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ heq
    simp only [S, List.mem_filter] at hn₁ hn₂
    obtain ⟨r₁, hr₁⟩ := Option.isSome_iff_exists.mp hn₁.2
    obtain ⟨r₂, hr₂⟩ := Option.isSome_iff_exists.mp hn₂.2
    simp only [proj, hr₁, hr₂, Option.getD_some] at heq
    subst heq
    exact diagPick_unique f hr₁ hr₂
  have hmap_nodup : (S.map proj).Nodup := List.Nodup.map_on hinj hnodup
  have hle := list_nodup_length_le_of_subset hmap_nodup hsub
  simpa using hle

/-- Exponential density lower bound on both `B` and `Bᶜ`: at every length `m + 2`,
both `((wordsOfLen (m + 2)).filter B).length` and `((wordsOfLen (m + 2)).filter (complLang B)).length`
are at least `2 ^ m - m`. -/
theorem maskedComplexOracle_exponential_density (A : Lang) (f : ℕ → ℕ) (m : ℕ) :
    2 ^ m - m ≤ ((wordsOfLen (m + 2)).filter (maskedComplexOracle A f)).length ∧
    2 ^ m - m ≤ ((wordsOfLen (m + 2)).filter (complLang (maskedComplexOracle A f))).length := by
  have hgen : ∀ (parity : ℕ) (hp : parity < 2) (wantTrue : Bool),
      (parity = 0 ↔ wantTrue = true) →
      2 ^ m - m ≤ ((wordsOfLen (m + 2)).filter
        (fun w => maskedComplexOracle A f w == wantTrue)).length := by
    intro parity hp wantTrue hpar
    -- Build `2 ^ m` distinct words of length `m + 1` with `wordToNat x = 2^(m+1) - 1 + (2*j + parity)`.
    -- Wait: `2^(m+1) - 1` is odd, so `(2^(m+1) - 1 + k) % 2` depends on `k % 2`.
    -- Simply pick `k ∈ [0, 2^(m+1))` of the exact parity that makes `(2^(m+1) - 1 + k) % 2 = parity`!
    let base := 2 ^ (m + 1) - 1
    let off : ℕ := if (base % 2 == parity) then 0 else 1
    let mkStage : ℕ → ℕ := fun j => base + (2 * j + off)
    let stages : List ℕ := (List.range (2 ^ m)).map mkStage
    have hstage_lt : ∀ j < 2 ^ m, mkStage j < 2 ^ (m + 2) := by
      intro j hj
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ]; ring
      have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
      have hoff : off ≤ 1 := by simp [off]; split_ifs <;> omega
      dsimp only [mkStage, base]
      omega
    have hstage_len : ∀ j < 2 ^ m, (natToWord (mkStage j)).length = m + 1 := by
      intro j hj
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
      have hoff : off ≤ 1 := by simp [off]; split_ifs <;> omega
      have hge : 2 ^ (m + 1) - 1 ≤ wordToNat (natToWord (mkStage j)) := by
        rw [wordToNat_natToWord]; dsimp only [mkStage, base]; omega
      have hlt : wordToNat (natToWord (mkStage j)) < 2 ^ (m + 2) - 1 := by
        rw [wordToNat_natToWord]
        have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ]; ring
        dsimp only [mkStage, base]; omega
      have hlo := length_ge_of_wordToNat_ge hge
      have hhi : (natToWord (mkStage j)).length ≤ m + 1 := by
        by_contra hgt
        have hge2 : m + 2 ≤ (natToWord (mkStage j)).length := by omega
        have hpow : 2 ^ (m + 2) ≤ 2 ^ (natToWord (mkStage j)).length :=
          Nat.pow_le_pow_right (by decide) hge2
        unfold wordToNat at hlt
        omega
      omega
    have hstage_par : ∀ j, mkStage j % 2 = parity := by
      intro j
      dsimp only [mkStage, off]
      split_ifs with hb
      · simp only [beq_iff_eq] at hb; omega
      · simp only [beq_iff_eq] at hb; omega
    let goodStages := stages.filter (fun n => !(diagPick f n).isSome)
    let badStages := stages.filter (fun n => (diagPick f n).isSome)
    have hstages_nodup : stages.Nodup := by
      refine List.Nodup.map (fun j₁ j₂ h => ?_) List.nodup_range
      dsimp only [mkStage] at h; omega
    have hsplit : stages.length = goodStages.length + badStages.length := by
      have hpart := list_filter_add_not stages (fun n => (diagPick f n).isSome)
      dsimp only [goodStages, badStages]
      omega
    have hbad_le : badStages.length ≤ m := by
      have hsub : ∀ n ∈ badStages,
          n ∈ (List.range (2 ^ (m + 2))).filter (fun n => (diagPick f n).isSome) := by
        intro n hn
        simp only [badStages, stages, List.mem_filter, List.mem_map, List.mem_range] at hn ⊢
        obtain ⟨⟨j, hj, rfl⟩, hsome⟩ := hn
        exact ⟨hstage_lt j hj, hsome⟩
      exact le_trans (list_nodup_length_le_of_subset (hstages_nodup.filter _) hsub)
        (canceled_stages_lt_bound f m)
    have hgood_ge : 2 ^ m - m ≤ goodStages.length := by
      have hslen : stages.length = 2 ^ m := by simp [stages]
      omega
    let toWord : ℕ → Word := fun n => false :: natToWord n
    have hinj : Function.Injective toWord := fun n₁ n₂ h => by
      have htl : natToWord n₁ = natToWord n₂ := (List.cons.inj h).2
      have := congrArg wordToNat htl
      simpa using this
    have hgood_sub : ∀ w ∈ goodStages.map toWord,
        w ∈ (wordsOfLen (m + 2)).filter
          (fun w => maskedComplexOracle A f w == wantTrue) := by
      intro w hw
      simp only [List.mem_map] at hw
      obtain ⟨n, hn, rfl⟩ := hw
      simp only [goodStages, stages, List.mem_filter, List.mem_map, List.mem_range,
        Bool.not_eq_true'] at hn
      obtain ⟨⟨j, hj, rfl⟩, hnone_is⟩ := hn
      have hnone : diagPick f (mkStage j) = none :=
        Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hnone_is)
      simp only [List.mem_filter, mem_wordsOfLen_iff, beq_iff_eq]
      refine ⟨by dsimp only [toWord]; simp [hstage_len j hj], ?_⟩
      simp only [toWord, maskedComplexOracle, maskLang, wordToNat_natToWord, diagBit, hnone]
      rw [hstage_par j]
      cases wantTrue
      · simp only [decide_eq_false_iff_not]
        intro h0
        have := hpar.mp h0
        cases this
      · simp only [decide_eq_true_eq]
        exact hpar.mpr rfl
    have hmap_nodup : (goodStages.map toWord).Nodup := (hstages_nodup.filter _).map hinj
    have hle : goodStages.length ≤ ((wordsOfLen (m + 2)).filter
        (fun w => maskedComplexOracle A f w == wantTrue)).length := by
      simpa only [List.length_map] using list_nodup_length_le_of_subset hmap_nodup hgood_sub
    exact le_trans hgood_ge hle
  constructor
  · have h := hgen 0 (by decide) true (by simp)
    have hfn : (fun w => maskedComplexOracle A f w == true) = maskedComplexOracle A f := by
      funext w; cases maskedComplexOracle A f w <;> rfl
    rwa [hfn] at h
  · have h := hgen 1 (by decide) false (by simp)
    have hfn : (fun w => maskedComplexOracle A f w == false) =
        complLang (maskedComplexOracle A f) := by
      funext w; cases hB : maskedComplexOracle A f w <;> simp [complLang, hB]
    rwa [hfn] at h

private theorem add_two_le_two_pow {q : ℕ} (hq : 2 ≤ q) : q + 2 ≤ 2 ^ q := by
  induction q with
  | zero => omega
  | succ k ih =>
      by_cases hk : 2 ≤ k
      · have h1 := ih hk
        rw [Nat.pow_succ]; omega
      · have hkeq : k = 1 := by omega
        subst hkeq; decide

private theorem lt_two_pow_self (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

/-- Exponential dominance: for every polynomial `c * (n + 1) ^ k`, `2 ^ n` eventually strictly
exceeds it. -/
theorem two_pow_dominates_poly (c k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, c * (n + 1) ^ k < 2 ^ n := by
  let B := max 2 (c * (k + 1) ^ k + 1)
  refine ⟨(k + 1) * B, fun n hn => ?_⟩
  let q := n / (k + 1)
  have hkpos : 0 < k + 1 := Nat.succ_pos k
  have hqB : B ≤ q := (Nat.le_div_iff_mul_le hkpos).mpr (by simpa [Nat.mul_comm] using hn)
  have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hqB
  have hq_c : c * (k + 1) ^ k < 2 ^ q :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_trans (Nat.le_succ _) (le_max_right 2 _))
      (lt_of_le_of_lt hqB (lt_two_pow_self q))) (le_refl _)
  have hdiv_bound : n + 1 ≤ (k + 1) * (q + 2) := by
    have h1 : (k + 1) * q + n % (k + 1) = n := Nat.div_add_mod n (k + 1)
    have h2 : n % (k + 1) < k + 1 := Nat.mod_lt n hkpos
    nlinarith
  have hstep1 : n + 1 ≤ (k + 1) * 2 ^ q :=
    le_trans hdiv_bound (Nat.mul_le_mul_left (k + 1) (add_two_le_two_pow hq2))
  have hstep2 : (n + 1) ^ k ≤ (k + 1) ^ k * (2 ^ q) ^ k := by
    simpa [Nat.mul_pow] using Nat.pow_le_pow_left hstep1 k
  have hpow_pos : 0 < (2 ^ q) ^ k := Nat.pos_of_ne_zero (by positivity)
  have hstep3 : c * (n + 1) ^ k < 2 ^ q * (2 ^ q) ^ k := by
    calc c * (n + 1) ^ k
        ≤ c * ((k + 1) ^ k * (2 ^ q) ^ k) := Nat.mul_le_mul_left c hstep2
      _ = (c * (k + 1) ^ k) * (2 ^ q) ^ k := by ring
      _ < 2 ^ q * (2 ^ q) ^ k := Nat.mul_lt_mul_of_pos_right hq_c hpow_pos
  have hqmul : q * (k + 1) ≤ n := by
    simpa [Nat.mul_comm] using Nat.mul_div_le n (k + 1)
  have hpow_eq : 2 ^ q * (2 ^ q) ^ k = 2 ^ (q * (k + 1)) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, show q + q * k = q * (k + 1) by ring]
  exact lt_of_lt_of_le (hpow_eq ▸ hstep3) (Nat.pow_le_pow_right (by decide) hqmul)

/-- `maskedComplexOracle A f` is neither sparse nor co-sparse. -/
theorem maskedComplexOracle_not_sparse (A : Lang) (f : ℕ → ℕ) :
    ¬ IsSparse (maskedComplexOracle A f) ∧ ¬ IsSparse (complLang (maskedComplexOracle A f)) := by
  have hgen : ∀ (L : Lang),
      (∀ m : ℕ, 2 ^ m - m ≤ ((wordsOfLen (m + 2)).filter L).length) → ¬ IsSparse L := by
    intro L hdens ⟨c, d, hsp⟩
    obtain ⟨N, hN⟩ := two_pow_dominates_poly (c * 3 ^ d + 1) (max d 1)
    let m := max N 4
    have hmN : N ≤ m := le_max_left _ _
    have hdom := hN m hmN
    have hle1 : m + 3 ≤ 3 * (m + 1) := by omega
    have hle2 : (m + 3) ^ d ≤ 3 ^ d * (m + 1) ^ d := by
      simpa [Nat.mul_pow] using Nat.pow_le_pow_left hle1 d
    have hpow_d : (m + 1) ^ d ≤ (m + 1) ^ max d 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left d 1)
    have hpow_1 : m + 1 ≤ (m + 1) ^ max d 1 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_right d 1)
    have hupper : c * (m + 3) ^ d + m < 2 ^ m := by
      have h1 : c * (m + 3) ^ d ≤ c * 3 ^ d * (m + 1) ^ max d 1 := by
        calc c * (m + 3) ^ d
            ≤ c * (3 ^ d * (m + 1) ^ d) := Nat.mul_le_mul_left c hle2
          _ = c * 3 ^ d * (m + 1) ^ d := by ring
          _ ≤ c * 3 ^ d * (m + 1) ^ max d 1 := Nat.mul_le_mul_left _ hpow_d
      nlinarith
    have hlow := hdens m
    have hmid := wordsOfLen_filter_le_wordsUpTo_filter L (m + 2)
    have hhi := hsp (m + 2)
    have hsum : 2 ^ m - m ≤ c * (m + 3) ^ d := le_trans hlow (le_trans hmid (by simpa using hhi))
    omega
  exact ⟨hgen _ (fun m => (maskedComplexOracle_exponential_density A f m).1),
    hgen _ (fun m => (maskedComplexOracle_exponential_density A f m).2)⟩

/-- Both `{w | B w = true}` and `{w | B w = false}` are infinite for `B = maskedComplexOracle A f`. -/
theorem maskedComplexOracle_inf_and_coinf (A : Lang) (f : ℕ → ℕ) :
    {w : Word | maskedComplexOracle A f w = true}.Infinite ∧
    {w : Word | maskedComplexOracle A f w = false}.Infinite := by
  have hgen : ∀ (L : Lang),
      (∀ m : ℕ, 2 ^ m - m ≤ ((wordsOfLen (m + 2)).filter L).length) →
      {w : Word | L w = true}.Infinite := by
    intro L hdens
    rw [set_infinite_iff_forall_exists_ge]
    intro N
    let m := max N 2
    have hpow : m < 2 ^ m := lt_two_pow_self m
    have hpos : 0 < ((wordsOfLen (m + 2)).filter L).length := by
      have := hdens m; omega
    obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hpos
    simp only [List.mem_filter, mem_wordsOfLen_iff] at hw
    exact ⟨w, hw.2, by omega⟩
  refine ⟨hgen _ (fun m => (maskedComplexOracle_exponential_density A f m).1), ?_⟩
  have hc := hgen _ (fun m => (maskedComplexOracle_exponential_density A f m).2)
  convert hc using 1
  ext w; simp [complLang]

/-- `maskedComplexOracle A f` is `DTIME(f)`-bi-immune for every `A` and every `f`. -/
theorem maskedComplexOracle_isBiImmuneDTIME (A : Lang) (f : ℕ → ℕ) :
    IsBiImmuneDTIME f (maskedComplexOracle A f) := by
  have hinf := maskedComplexOracle_inf_and_coinf A f
  have hmono := isWholeDomainCore_implies_monochromatic_finite
    (maskedComplexOracle_isWholeDomainCore_plus2 A f)
  exact ⟨hinf.1, hinf.2, hmono.1, hmono.2⟩

/-- **Flagship Theorem 1 (Lynch 1975 — XOR-Masking to `a.e.` Complex Oracles):**
For every language `A : Lang` and every time bound `f : ℕ → ℕ`, `B := maskedComplexOracle A f`
decides `A` via `2` non-adaptive linear-time XOR queries (`A(x) = B(0x) ⊕ B(1x)`), is `a.e.`
`DTIME(f)`-complex (`IsWholeDomainCore f B` and `IsDTIMEHardAE f B`), is `DTIME(f)`-bi-immune,
and is neither sparse nor co-sparse. -/
theorem lynch75_xor_mask_to_ae_complex (A : Lang) (f : ℕ → ℕ) :
    let B := maskedComplexOracle A f
    TwoTTXorReduces A B ∧
    KTTReduces 2 A B ∧
    BoundedTTReduces A B ∧
    InPRel B A ∧
    IsWholeDomainCore f B ∧
    IsDTIMEHardAE f B ∧
    IsBiImmuneDTIME f B ∧
    ¬ IsSparse B ∧
    ¬ IsSparse (complLang B) := by
  have hred := maskedComplexOracle_reductions A f
  have hns := maskedComplexOracle_not_sparse A f
  exact ⟨hred.1, hred.2.1, hred.2.2.1, hred.2.2.2,
    maskedComplexOracle_isWholeDomainCore A f,
    maskedComplexOracle_isDTIMEHardAE A f,
    maskedComplexOracle_isBiImmuneDTIME A f,
    hns.1, hns.2⟩

/-- Existential packaging of Flagship Theorem 1: every language `A` reduces in `2` non-adaptive
linear-time queries (`A ∈ P^B`) to an `a.e.` `DTIME(f)`-complex, `DTIME(f)`-bi-immune, non-sparse
oracle `B`. -/
theorem lynch75_every_lang_reduces_to_ae_complex (A : Lang) (f : ℕ → ℕ) :
    ∃ B : Lang,
      TwoTTXorReduces A B ∧
      KTTReduces 2 A B ∧
      InPRel B A ∧
      IsWholeDomainCore f B ∧
      IsBiImmuneDTIME f B ∧
      ¬ IsSparse B :=
  let h := lynch75_xor_mask_to_ae_complex A f
  ⟨maskedComplexOracle A f, h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1⟩

/-- Double-exponential time bound `2 ^ (2 ^ n)`. -/
def doubleExp (n : ℕ) : ℕ := 2 ^ (2 ^ n)

/-- `doubleExp n = 2 ^ (2 ^ n)` eventually dominates every `c * (n + 1) ^ k + 2`. -/
theorem doubleExp_dominates_poly (c k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, c * (n + 1) ^ k + 2 ≤ doubleExp n := by
  obtain ⟨N, hN⟩ := two_pow_dominates_poly (c + 2) k
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have hpow1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
  have h2 : c * (n + 1) ^ k + 2 ≤ (c + 2) * (n + 1) ^ k := by nlinarith
  have h3 : n ≤ 2 ^ n := Nat.le_of_lt (lt_two_pow_self n)
  have h4 : 2 ^ n ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) h3
  exact le_trans h2 (le_trans (Nat.le_of_lt h1) h4)

/-- Whenever `f` eventually dominates every `c * (n + 1) ^ k + 2`, `maskedComplexOracle A f` is
`P`-bi-immune, has `Set.univ` as a partial `P`-complexity core, and lies outside `InP`. -/
theorem maskedComplexOracle_isPBiImmune (A : Lang) {f : ℕ → ℕ}
    (hdom : ∀ c k : ℕ, ∃ N : ℕ, ∀ n ≥ N, c * (n + 1) ^ k + 2 ≤ f n) :
    IsPBiImmune (maskedComplexOracle A f) ∧
    IsWholeDomainPartialPCore (maskedComplexOracle A f) ∧
    ¬ InP (maskedComplexOracle A f) := by
  have hinf := maskedComplexOracle_inf_and_coinf A f
  have hbi := isWholeDomainCore_implies_isPBiImmune hdom hinf.1 hinf.2
    (maskedComplexOracle_isWholeDomainCore A f)
  exact ⟨hbi, (isWholeDomainPartialPCore_iff_isPBiImmune _).mpr hbi, isPBiImmune_not_inP hbi⟩

/-- Concrete double-exponential instantiation: every `A : Lang` reduces via `2` non-adaptive XOR
queries to a `P`-bi-immune, `a.e.` `DTIME(2^{2^n})`-complex oracle `B ∉ InP`. -/
theorem maskedComplexOracle_doubleExp_isPBiImmune (A : Lang) :
    IsPBiImmune (maskedComplexOracle A doubleExp) ∧
    IsWholeDomainPartialPCore (maskedComplexOracle A doubleExp) ∧
    ¬ InP (maskedComplexOracle A doubleExp) :=
  maskedComplexOracle_isPBiImmune A doubleExp_dominates_poly

/-! ## Section 3: Lynch (1975) Lemma 1 — Existence of Polynomial Complexity Cores -/

/-- Decode a natural number index into a 4-tuple `(eH, eV, c, k)` enumerating all pairs of
oracle-free polynomial-time programs and shared polynomial clock `(c, k)`. -/
def decodeQuad (idx : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (eH, r1) := unpairNat idx
  let (eV, r2) := unpairNat r1
  let (c, k) := unpairNat r2
  (eH, eV, c, k)

/-- Encode a 4-tuple `(eH, eV, c, k)` into `ℕ`. -/
def encodeQuad (eH eV c k : ℕ) : ℕ :=
  pairNat eH (pairNat eV (pairNat c k))

/-- Exact round-trip law for `decodeQuad ∘ encodeQuad`. -/
@[simp] theorem decodeQuad_encodeQuad (eH eV c k : ℕ) :
    decodeQuad (encodeQuad eH eV c k) = (eH, eV, c, k) := by
  simp [decodeQuad, encodeQuad]

/-- Halting predicate of the `idx`-th enumerated polynomial-time partial decider. -/
def quadH (idx : ℕ) : Lang :=
  let (eH, _, c, k) := decodeQuad idx
  fun x => (evalOracleProg (decodeDetProg eH) emptyOracle x (c * (x.length + 1) ^ k)).getD false

/-- Output-value predicate of the `idx`-th enumerated polynomial-time partial decider. -/
def quadV (idx : ℕ) : Lang :=
  let (_, eV, c, k) := decodeQuad idx
  fun x => (evalOracleProg (decodeDetProg eV) emptyOracle x (c * (x.length + 1) ^ k)).getD false

/-- Validity predicate: the `idx`-th pair `(quadH idx, quadV idx)` halts everywhere within its
clocked polynomial budget and is consistent with `L` wherever `quadH idx x = true`. -/
def IsValidPartialQuad (L : Lang) (idx : ℕ) : Prop :=
  let (eH, eV, c, k) := decodeQuad idx
  (∀ x : Word,
    (evalOracleProg (decodeDetProg eH) emptyOracle x (c * (x.length + 1) ^ k)).isSome) ∧
  (∀ x : Word,
    (evalOracleProg (decodeDetProg eV) emptyOracle x (c * (x.length + 1) ^ k)).isSome) ∧
  (∀ x : Word, quadH idx x = true → quadV idx x = L x)

private theorem quad_inP_of_valid {L : Lang} {idx : ℕ} (hv : IsValidPartialQuad L idx) :
    InP (quadH idx) ∧ InP (quadV idx) := by
  rcases hq : decodeQuad idx with ⟨eH, eV, c, k⟩
  rw [IsValidPartialQuad, hq] at hv
  obtain ⟨hH, hV, _⟩ := hv
  refine ⟨⟨c, k, decodeDetProg eH, isOracleFree_decodeDetProg eH, fun x => ?_⟩,
    ⟨c, k, decodeDetProg eV, isOracleFree_decodeDetProg eV, fun x => ?_⟩⟩
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hH x)
    simp only [quadH, hq, hb, Option.getD_some]
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hV x)
    simp only [quadV, hq, hb, Option.getD_some]

/-- Combine a finite list of partial decider indices into a single total `Lang` returning the first
halting partial decider's output (defaulting to `false`). -/
def combineQuads : List ℕ → Lang
  | [] => fun _ => false
  | i :: rest => fun x => if quadH i x then quadV i x else combineQuads rest x

private theorem combineQuads_inP {L : Lang} (idxs : List ℕ)
    (hvalid : ∀ i ∈ idxs, IsValidPartialQuad L i) : InP (combineQuads idxs) := by
  induction idxs with
  | nil => exact inP_const false
  | cons i rest ih =>
      have hi := quad_inP_of_valid (hvalid i List.mem_cons_self)
      have hrest := ih (fun j hj => hvalid j (List.mem_cons_of_mem i hj))
      have heq : combineQuads (i :: rest) =
          fun x => (quadH i x && quadV i x) || (!quadH i x && combineQuads rest x) := by
        funext x
        simp only [combineQuads]
        cases quadH i x <;> simp
      rw [heq]
      exact inP_or (inP_and hi.1 hi.2) (inP_and (inP_compl hi.1) hrest)

private theorem combineQuads_agrees {L : Lang} (idxs : List ℕ)
    (hvalid : ∀ i ∈ idxs, IsValidPartialQuad L i) (x : Word)
    (hcov : ∃ i ∈ idxs, quadH i x = true) : combineQuads idxs x = L x := by
  induction idxs with
  | nil => obtain ⟨_, hm, _⟩ := hcov; cases hm
  | cons i rest ih =>
      simp only [combineQuads]
      cases hHi : quadH i x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply ih (fun j hj => hvalid j (List.mem_cons_of_mem i hj))
        obtain ⟨j, hj, hHj⟩ := hcov
        simp only [List.mem_cons] at hj
        rcases hj with rfl | htl
        · rw [hHi] at hHj; cases hHj
        · exact ⟨j, htl, hHj⟩
      · simp only [↓reduceIte]
        have hvi := hvalid i List.mem_cons_self
        rcases hq : decodeQuad i with ⟨eH, eV, c, k⟩
        rw [IsValidPartialQuad, hq] at hvi
        exact hvi.2.2 x hHi

/-- **Lynch (1975) Lemma 1 (`lynch75_every_non_P_has_partial_pCore`):**
Every language `L ∉ InP` possesses an infinite partial `P`-complexity core `C : Set Word` on
which every polynomial-time partial decider `(H, V)` consistent with `L` halts on only finitely
many inputs. -/
theorem lynch75_every_non_P_has_partial_pCore {L : Lang} (hnotP : ¬ InP L) :
    ∃ C : Set Word, IsPartialPCore L C := by
  classical
  have hstage : ∀ s : ℕ, ∃ w : Word,
      s ≤ w.length ∧ ∀ i ≤ s, IsValidPartialQuad L i → quadH i w = false := by
    intro s
    let active : List ℕ := (List.range (s + 1)).filter (fun i => decide (IsValidPartialQuad L i))
    have hvalid : ∀ i ∈ active, IsValidPartialQuad L i := by
      intro i hi
      simp only [active, List.mem_filter, decide_eq_true_eq] at hi
      exact hi.2
    have hinf : {w : Word | ∀ i ∈ active, quadH i w = false}.Infinite := by
      intro hfin
      have hdiff : {w : Word | combineQuads active w ≠ L w}.Finite := by
        refine hfin.subset (fun w hw => ?_)
        intro i hi
        by_contra hne
        have htrue : quadH i w = true := Bool.eq_true_of_not_eq_false hne
        exact hw (combineQuads_agrees active hvalid w ⟨i, hi, htrue⟩)
      exact hnotP (inP_finite_diff (combineQuads_inP active hvalid) hdiff)
    rw [set_infinite_iff_forall_exists_ge] at hinf
    obtain ⟨w, hw, hlen⟩ := hinf s
    refine ⟨w, hlen, fun i his hvi => hw i ?_⟩
    simp only [active, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hvi⟩
  let pick : ℕ → Word := fun s => Classical.choose (hstage s)
  have hpick_spec : ∀ s : ℕ,
      s ≤ (pick s).length ∧ ∀ i ≤ s, IsValidPartialQuad L i → quadH i (pick s) = false :=
    fun s => Classical.choose_spec (hstage s)
  refine ⟨Set.range pick, ?_, ?_⟩
  · rw [set_infinite_iff_forall_exists_ge]
    intro N
    exact ⟨pick N, ⟨N, rfl⟩, (hpick_spec N).1⟩
  · intro H V ⟨cH, kH, pH, hfH, hdH⟩ ⟨cV, kV, pV, hfV, hdV⟩ hcons
    let c := max cH cV
    let k := max kH kV
    let idx := encodeQuad (encodeProg pH) (encodeProg pV) c k
    have hH_eq : ∀ x, evalOracleProg pH emptyOracle x (c * (x.length + 1) ^ k) = some (H x) := by
      intro x
      refine evalOracleProg_mono ?_ (hdH x)
      exact Nat.mul_le_mul (le_max_left _ _)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
    have hV_eq : ∀ x, evalOracleProg pV emptyOracle x (c * (x.length + 1) ^ k) = some (V x) := by
      intro x
      refine evalOracleProg_mono ?_ (hdV x)
      exact Nat.mul_le_mul (le_max_right _ _)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    have hqH : quadH idx = H := by
      funext x
      simp only [quadH, idx, decodeQuad_encodeQuad, decodeDetProg_encodeProg hfH, hH_eq x,
        Option.getD_some]
    have hqV : quadV idx = V := by
      funext x
      simp only [quadV, idx, decodeQuad_encodeQuad, decodeDetProg_encodeProg hfV, hV_eq x,
        Option.getD_some]
    have hval : IsValidPartialQuad L idx := by
      simp only [IsValidPartialQuad, idx, decodeQuad_encodeQuad, decodeDetProg_encodeProg hfH,
        decodeDetProg_encodeProg hfV]
      refine ⟨fun x => by rw [hH_eq x]; rfl, fun x => by rw [hV_eq x]; rfl, fun x hx => ?_⟩
      rw [hqH] at hx; rw [hqV]; exact hcons x hx
    have hsub : {x : Word | x ∈ Set.range pick ∧ H x = true} ⊆
        {x : Word | x ∈ (List.range idx).map pick} := by
      rintro x ⟨⟨s, rfl⟩, hHs⟩
      simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_range]
      refine ⟨s, ?_, rfl⟩
      by_contra hge
      have hle : idx ≤ s := by omega
      have hfalse := (hpick_spec s).2 idx hle hval
      rw [hqH] at hfalse
      rw [hHs] at hfalse
      cases hfalse
    exact (List.finite_toSet ((List.range idx).map pick)).subset hsub

/-! ## Section 4: Sparse Reducibility, Fiber Bounds, and `k-tt` Information Bounds -/

/-- **Preimage Fiber Finiteness for `P`-Bi-Immune Languages:**
If `L` is `P`-bi-immune and `L ≤_m^p S` via `g : PolyTimeFn`, then every single preimage fiber
`{x | g.fn x = y}` is finite. -/
theorem lynch75_p_bi_immune_fiber_finite {L S : Lang} (hbi : IsPBiImmune L)
    (g : PolyTimeFn) (hred : ∀ x : Word, L x = S (g.fn x)) (y : Word) :
    {x : Word | g.fn x = y}.Finite := by
  have hP : InP (fun x => g.fn x == y) := inP_fiber_of_polyTimeFn g y
  have heq : {x : Word | g.fn x = y} = {x : Word | (g.fn x == y) = true} := by
    ext x; simp
  rw [heq]
  cases hSy : S y
  · exact hbi.2.2.2 (fun x => g.fn x == y) hP (fun x hx => by
      simp only [beq_iff_eq] at hx
      rw [hred x, hx, hSy])
  · exact hbi.2.2.1 (fun x => g.fn x == y) hP (fun x hx => by
      simp only [beq_iff_eq] at hx
      rw [hred x, hx, hSy])

/-- No `P`-bi-immune language is `≤_m^p`-reducible to any finite or cofinite language. -/
theorem lynch75_p_bi_immune_not_manyOne_finite_or_cofinite {L S : Lang} (hbi : IsPBiImmune L)
    (hred : ManyOneReduces L S) :
    {y : Word | S y = true}.Infinite ∧ {y : Word | S y = false}.Infinite := by
  refine ⟨fun hfin => isPBiImmune_not_inP hbi (inP_of_manyOneReduces hred (inP_of_finite hfin)),
    fun hfin => isPBiImmune_not_inP hbi (inP_of_manyOneReduces hred (inP_of_cofinite hfin))⟩

private theorem list_filter_filter_le {α : Type} (l : List α) (p q : α → Bool) :
    ((l.filter p).filter q).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
      cases hp : p a <;> cases hq : q a <;>
        simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
        omega

private theorem list_filter_card_le_sum_fibers {α β : Type} [BEq β] [LawfulBEq β]
    (xs : List α) (f : α → β) (ys : List β) (B : ℕ)
    (himg : ∀ x ∈ xs, f x ∈ ys)
    (hfib : ∀ y ∈ ys, (xs.filter (fun x => f x == y)).length ≤ B) :
    xs.length ≤ ys.length * B := by
  induction ys generalizing xs with
  | nil =>
      cases xs with
      | nil => simp
      | cons a _ => exact absurd (himg a List.mem_cons_self) (by simp)
  | cons y ys ih =>
      let hit := xs.filter (fun x => f x == y)
      let rest := xs.filter (fun x => !(f x == y))
      have hpart : xs.length = hit.length + rest.length := by
        have h := list_filter_add_not xs (fun x => f x == y)
        dsimp only [hit, rest]
        omega
      have hhit : hit.length ≤ B := hfib y List.mem_cons_self
      have hrest_img : ∀ x ∈ rest, f x ∈ ys := by
        intro x hx
        simp only [rest, List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne] at hx
        have hm := himg x hx.1
        simp only [List.mem_cons] at hm
        exact hm.resolve_left hx.2
      have hrest_fib : ∀ z ∈ ys, (rest.filter (fun x => f x == z)).length ≤ B := fun z hz =>
        le_trans (list_filter_filter_le xs (fun x => !(f x == y)) (fun x => f x == z))
          (hfib z (List.mem_cons_of_mem y hz))
      have hrest_le := ih rest hrest_img hrest_fib
      simp only [List.length_cons]
      nlinarith

/-- **Polynomial-Fiber Sparse Preservation Theorem:**
If `L ≤_m^p S` via `g : PolyTimeFn` into a sparse language `S` and every preimage fiber inside
`wordsUpTo n` has polynomially bounded size `≤ a * (n + 1) ^ b`, then `L` itself must be sparse. -/
theorem lynch75_poly_fiber_manyOne_sparse_implies_sparse {L S : Lang}
    (hS : IsSparse S) (g : PolyTimeFn) (hred : ∀ x : Word, L x = S (g.fn x))
    (hfib : ∃ a b : ℕ, ∀ (n : ℕ) (y : Word),
      ((wordsUpTo n).filter (fun x => g.fn x == y)).length ≤ a * (n + 1) ^ b) :
    IsSparse L := by
  obtain ⟨cS, dS, hSp⟩ := hS
  obtain ⟨cL, kL, hlenG⟩ := polyTimeFn_length_bound g
  obtain ⟨a, b, hFb⟩ := hfib
  let D := kL * dS + b
  let C := cS * (cL + 1) ^ dS * a
  refine ⟨C, D, fun n => ?_⟩
  let m := cL * (n + 1) ^ kL
  let xs := (wordsUpTo n).filter L
  let ys := (wordsUpTo m).filter S
  have himg : ∀ x ∈ xs, g.fn x ∈ ys := by
    intro x hx
    simp only [xs, ys, List.mem_filter, mem_wordsUpTo_iff] at hx ⊢
    refine ⟨?_, ?_⟩
    · have h1 := hlenG x
      have h2 : (x.length + 1) ^ kL ≤ (n + 1) ^ kL :=
        Nat.pow_le_pow_left (Nat.succ_le_succ hx.1) kL
      exact le_trans h1 (Nat.mul_le_mul_left cL h2)
    · rw [← hred x]; exact hx.2
  have hfib_xs : ∀ y ∈ ys, (xs.filter (fun x => g.fn x == y)).length ≤ a * (n + 1) ^ b := fun y _ =>
    le_trans (list_filter_filter_le (wordsUpTo n) L (fun x => g.fn x == y)) (hFb n y)
  have hcard := list_filter_card_le_sum_fibers xs g.fn ys (a * (n + 1) ^ b) himg hfib_xs
  have hys_le : ys.length ≤ cS * (m + 1) ^ dS := hSp m
  have hm1 : m + 1 ≤ (cL + 1) * (n + 1) ^ kL := by
    have h1 : 1 ≤ (n + 1) ^ kL := Nat.one_le_pow kL (n + 1) (Nat.succ_pos n)
    dsimp only [m]; nlinarith
  have hmpow : (m + 1) ^ dS ≤ (cL + 1) ^ dS * (n + 1) ^ (kL * dS) := by
    have h := Nat.pow_le_pow_left hm1 dS
    simpa [Nat.mul_pow, Nat.pow_mul] using h
  calc xs.length
      ≤ ys.length * (a * (n + 1) ^ b) := hcard
    _ ≤ (cS * (m + 1) ^ dS) * (a * (n + 1) ^ b) := Nat.mul_le_mul_right _ hys_le
    _ ≤ (cS * ((cL + 1) ^ dS * (n + 1) ^ (kL * dS))) * (a * (n + 1) ^ b) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left cS hmpow)
    _ = C * (n + 1) ^ D := by
        dsimp only [C, D]
        rw [Nat.pow_add]
        ring

/-- **One-One Sparse Obstruction (`lynch75_non_sparse_not_oneOne_sparse`):**
No non-sparse language `L` is `≤_1^p`-reducible to any sparse language `S`. -/
theorem lynch75_non_sparse_not_oneOne_sparse {L S : Lang}
    (hns : ¬ IsSparse L) (hS : IsSparse S) : ¬ OneOneReduces L S := by
  rintro ⟨g, hinj, hred⟩
  apply hns
  apply lynch75_poly_fiber_manyOne_sparse_implies_sparse hS g hred
  refine ⟨1, 0, fun n y => ?_⟩
  simp only [Nat.pow_zero, Nat.mul_one]
  have hnd : ((wordsUpTo n).filter (fun x => g.fn x == y)).Nodup :=
    (wordsUpTo_nodup n).filter _
  cases h : (wordsUpTo n).filter (fun x => g.fn x == y) with
  | nil => simp
  | cons a rest =>
      cases rest with
      | nil => simp
      | cons b tl =>
          exfalso
          have ha : a ∈ (wordsUpTo n).filter (fun x => g.fn x == y) := by
            rw [h]; exact List.mem_cons_self
          have hb : b ∈ (wordsUpTo n).filter (fun x => g.fn x == y) := by
            rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
          simp only [List.mem_filter, beq_iff_eq] at ha hb
          have hab : a = b := hinj (ha.2.trans hb.2.symm)
          rw [h] at hnd
          exact (List.nodup_cons.mp hnd).1 (hab ▸ List.mem_cons_self)

/-- **Superpolynomial Fiber Concentration Theorem (`lynch75_dense_manyOne_sparse_superpoly_fiber`):**
Whenever a non-sparse language `L` reduces via `ManyOneReduces L S` (`g : PolyTimeFn`) to a sparse
language `S`, for every polynomial bound `(a, b)` there exist `n : ℕ` and `y : Word` whose
preimage fiber in `wordsUpTo n` strictly exceeds `a * (n + 1) ^ b`. -/
theorem lynch75_dense_manyOne_sparse_superpoly_fiber {L S : Lang}
    (hns : ¬ IsSparse L) (hS : IsSparse S) (g : PolyTimeFn)
    (hred : ∀ x : Word, L x = S (g.fn x)) (a b : ℕ) :
    ∃ (n : ℕ) (y : Word), a * (n + 1) ^ b < ((wordsUpTo n).filter (fun x => g.fn x == y)).length := by
  by_contra hall
  push Not at hall
  exact hns (lynch75_poly_fiber_manyOne_sparse_implies_sparse hS g hred ⟨a, b, hall⟩)

/-- Every `maskedComplexOracle A f` is `≰_1^p`-reducible to any sparse language `S`. -/
theorem lynch75_maskedComplexOracle_not_oneOne_sparse (A : Lang) (f : ℕ → ℕ)
    {S : Lang} (hS : IsSparse S) : ¬ OneOneReduces (maskedComplexOracle A f) S :=
  lynch75_non_sparse_not_oneOne_sparse (maskedComplexOracle_not_sparse A f).1 hS

/-- **Bounded-Query Sparse Information Bound (`lynch75_sparse_ktt_hit_signature_bound`):**
Under any non-adaptive `k`-truth-table reduction to a sparse set `S`, the positive-hit signature
`(queryLog x).filter S` of every word `x ∈ wordsUpTo n` is a list of length `≤ k` drawn from the
polynomially sized pool `(wordsUpTo (c * (n + 1) ^ d)).filter S`. -/
theorem lynch75_sparse_ktt_hit_signature_bound {k : ℕ} {S : Lang}
    (hS : IsSparse S) (prog : OracleWordProg) (c d : ℕ)
    (hqueries : ∀ x : Word, queriesOracleProg prog S x (c * (x.length + 1) ^ d) ≤ k) :
    ∃ cS dS : ℕ, ∀ (n : ℕ) (x : Word), x.length ≤ n →
      let qlog := queryLogOracleProg prog S x (c * (x.length + 1) ^ d)
      (qlog.filter S).length ≤ k ∧
      (∀ q ∈ qlog.filter S, q ∈ (wordsUpTo (c * (n + 1) ^ d)).filter S) ∧
      ((wordsUpTo (c * (n + 1) ^ d)).filter S).length ≤ cS * (c * (n + 1) ^ d + 1) ^ dS := by
  obtain ⟨cS, dS, hSp⟩ := hS
  refine ⟨cS, dS, fun n x hxn => ?_⟩
  have hres := runOracleProg_resource_bounds prog S x (c * (x.length + 1) ^ d)
  have hqlen : (queryLogOracleProg prog S x (c * (x.length + 1) ^ d)).length =
      queriesOracleProg prog S x (c * (x.length + 1) ^ d) := by
    have hinv := runOracleProgAux_invariants prog S (c * (x.length + 1) ^ d) (initState x)
      ⟨rfl, fun _ hq => by cases hq⟩
    exact hinv.2.1.symm
  refine ⟨le_trans (List.length_filter_le S _) (hqlen ▸ hqueries x), fun q hq => ?_,
    hSp (c * (n + 1) ^ d)⟩
  simp only [List.mem_filter, mem_wordsUpTo_iff] at hq ⊢
  refine ⟨?_, hq.2⟩
  have h1 := hres.2.2.2 q hq.1
  have h2 : (x.length + 1) ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (Nat.succ_le_succ hxn) d
  exact le_trans h1 (Nat.mul_le_mul_left c h2)

/-- **Master Lynch (1975) Oracle Speedup & Sparse Separation Theorem:**
For every language `A : Lang` (including every `A ∈ InP`), there exists an oracle `B` such that:
1. `A` reduces to `B` via `2` non-adaptive linear-time XOR queries (`TwoTTXorReduces A B`,
   `KTTReduces 2 A B`, `InPRel B A`);
2. `B` is almost-everywhere `DTIME(2 ^ (2 ^ n))`-complex (`IsWholeDomainCore doubleExp B`,
   `IsBiImmuneDTIME doubleExp B`), `P`-bi-immune (`IsPBiImmune B`), has `Set.univ` as a partial
   `P`-complexity core, and `¬ InP B`;
3. `B` is exponentially dense and co-dense (`¬ IsSparse B ∧ ¬ IsSparse (complLang B)`);
4. `B` is `≰_1^p`-reducible to any sparse language `S`, and any `≤_m^p`-reduction from `B` to a
   sparse `S` has every individual preimage fiber finite yet superpolynomial fiber growth. -/
theorem lynch75_master_oracle_speedup_and_sparse_separation (A : Lang) :
    ∃ B : Lang,
      TwoTTXorReduces A B ∧
      KTTReduces 2 A B ∧
      InPRel B A ∧
      IsWholeDomainCore doubleExp B ∧
      IsBiImmuneDTIME doubleExp B ∧
      IsPBiImmune B ∧
      IsWholeDomainPartialPCore B ∧
      ¬ InP B ∧
      ¬ IsSparse B ∧
      ¬ IsSparse (complLang B) ∧
      (∀ S : Lang, IsSparse S → ¬ OneOneReduces B S) ∧
      (∀ (S : Lang) (g : PolyTimeFn), (∀ x, B x = S (g.fn x)) →
        (∀ y, {x : Word | g.fn x = y}.Finite) ∧
        (IsSparse S → ∀ a b : ℕ, ∃ n y,
          a * (n + 1) ^ b < ((wordsUpTo n).filter (fun x => g.fn x == y)).length)) := by
  let B := maskedComplexOracle A doubleExp
  have h1 := lynch75_xor_mask_to_ae_complex A doubleExp
  have h2 := maskedComplexOracle_doubleExp_isPBiImmune A
  exact ⟨B, h1.1, h1.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2.1,
    h2.1, h2.2.1, h2.2.2, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2,
    fun S hS => lynch75_maskedComplexOracle_not_oneOne_sparse A doubleExp hS,
    fun S g hred => ⟨lynch75_p_bi_immune_fiber_finite h2.1 g hred,
      fun hS a b => lynch75_dense_manyOne_sparse_superpoly_fiber h1.2.2.2.2.2.2.2.1 hS g hred a b⟩⟩

end PNP.Lynch75

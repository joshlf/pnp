/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rack78VectorAddSysCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Init

/-!
# Rackoff's `i`-Bounded Covering Induction and Doubly-Exponential Witness Bounds

This module formalizes the core inductive length theorems of Charles Rackoff,
*The covering and boundedness problems for vector addition systems*,
Theoretical Computer Science 6(2):223–231 (1978), `doi:10.1016/0304-3975(78)90036-1`.

## Main Definitions and Theorems

1. **Rackoff's Covering Length Recurrence (`rackoffBound`):**
   - `rackoffBound R M 0 = 1` and `rackoffBound R M (i + 1) = (M + R * f(i))^{i + 1} + f(i)`.
   - Unconditional upper bounds `rackoffBound_le_pow_factorial` (`≤ (R + M + 2)^{(3i)!}`) and
     `rackoffBound_le_doubly_exp` (`≤ (R + M + 2)^{2^{4 i log₂(i + 2)}}`), establishing that step
     counters and coordinates fit in `2^{O(k log k)} · log(R + M + 2)` bits (`EXPSPACE`).
2. **Short Covering Path Theorem (`rack78_i_cover_short_path_bound`, `rack78_cover_short_path_bound`):**
   - Proves by subset cardinality induction (`S : Finset (Fin k)`) that `Covers W v₀ t` holds if
     and only if there is a valid covering path of length `≤ rackoffBound R M k`.
3. **Elementary Rational Nullspace, Steinitz Reordering & Integer Cone Reduction:**
   - Self-contained rational nullspace lemma (`rat_nullspace_exists`), Steinitz partial-sum
     reordering (`steinitz_rearrange_int`), and pigeonhole integer vector reduction
     (`integer_cone_bounded_sol`) used for bounding self-covering loop multiplicities.
4. **Short Unboundedness Witness Theorem (`rack78_unbounded_short_witness`):**
   - Decomposes any `B`-bounded self-covering loop into a skeleton path visiting all `S`-states
     plus elementary `S`-cycles (`extractLoops`, `spliceList`), combines with cyclic rotation on
     large-coordinate exits and Steinitz multiplicity reduction, and bounds the shortest
     self-covering witness `v₀ →* u →+ u'` (`u < u'`) by `rackoffSelfCoverBound k R k`
     (`≤ (R + k + 2)^{2^{8 (k + 1) log₂(k + 2)}}`).
-/

namespace PNP.Rack78CoveringInductionCore

open PNP.Rack78VectorAddSysCore

/-! ## Section 1: Rackoff's Covering Length Recurrence and Asymptotic Bounds -/

/-- Rackoff's recursive path-length bound `f(i)` for `i`-coordinate coverability with step
magnitude bound `R` and target entry bound `M`. -/
def rackoffBound (R M : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => (M + R * rackoffBound R M i) ^ (i + 1) + rackoffBound R M i

/-- `rackoffBound` is always at least `1`. -/
theorem rackoffBound_pos (R M i : ℕ) : 1 ≤ rackoffBound R M i := by
  induction i with
  | zero => exact le_refl 1
  | succ i ih =>
      simp only [rackoffBound]
      omega

/-- Monotonicity of `rackoffBound` in `R` and `M`. -/
theorem rackoffBound_mono_RM {R₁ R₂ M₁ M₂ : ℕ} (hR : R₁ ≤ R₂) (hM : M₁ ≤ M₂) (i : ℕ) :
    rackoffBound R₁ M₁ i ≤ rackoffBound R₂ M₂ i := by
  induction i with
  | zero => exact le_refl 1
  | succ i ih =>
      simp only [rackoffBound]
      have hmul : R₁ * rackoffBound R₁ M₁ i ≤ R₂ * rackoffBound R₂ M₂ i :=
        Nat.mul_le_mul hR ih
      have hbase : M₁ + R₁ * rackoffBound R₁ M₁ i ≤ M₂ + R₂ * rackoffBound R₂ M₂ i :=
        Nat.add_le_add hM hmul
      exact Nat.add_le_add (Nat.pow_le_pow_left hbase (i + 1)) ih

private def rackExp : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | i + 2 => (i + 2) * (rackExp (i + 1) + 1)

private theorem rackExp_pos (i : ℕ) : 1 ≤ rackExp i := by
  cases i with
  | zero => exact le_refl 1
  | succ n =>
      cases n with
      | zero => exact le_refl 1
      | succ m =>
          simp only [rackExp]
          exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

private theorem rackExp_step_eq (i : ℕ) (hi : 1 ≤ i) :
    rackExp (i + 1) = (i + 1) * (rackExp i + 1) := by
  cases i with
  | zero => omega
  | succ m => rfl

private theorem rackoffBound_le_pow_rackExp (R M i : ℕ) :
    rackoffBound R M i ≤ (R + M + 2) ^ rackExp i := by
  let A := R + M + 2
  have hA2 : 2 ≤ A := by omega
  induction i with
  | zero =>
      simp only [rackoffBound, rackExp, Nat.pow_one]
      omega
  | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp only [rackoffBound, rackExp, Nat.zero_add, pow_one, mul_one]
        omega
      · rw [rackExp_step_eq i hi]
        have he_ge : 1 ≤ rackExp i := rackExp_pos i
        have hstep_base : M + R * rackoffBound R M i ≤ (R + M) * A ^ rackExp i := by
          calc M + R * rackoffBound R M i
              ≤ M * A ^ rackExp i + R * A ^ rackExp i := by
                refine Nat.add_le_add ?_ (Nat.mul_le_mul_left R ih)
                exact Nat.le_mul_of_pos_right M (Nat.pow_pos (by omega))
            _ = (R + M) * A ^ rackExp i := by ring
        have hlt_pow : (R + M) ^ (i + 1) < A ^ (i + 1) :=
          Nat.pow_lt_pow_left (by omega) (Nat.succ_ne_zero i)
        have hadd_le : (R + M) ^ (i + 1) + 1 ≤ A ^ (i + 1) := hlt_pow
        have hpow_le : A ^ rackExp i ≤ A ^ ((i + 1) * rackExp i) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left (rackExp i) (Nat.succ_pos i))
        calc rackoffBound R M (i + 1)
            = (M + R * rackoffBound R M i) ^ (i + 1) + rackoffBound R M i := rfl
          _ ≤ ((R + M) * A ^ rackExp i) ^ (i + 1) + A ^ rackExp i :=
              Nat.add_le_add (Nat.pow_le_pow_left hstep_base (i + 1)) ih
          _ = (R + M) ^ (i + 1) * (A ^ rackExp i) ^ (i + 1) + A ^ rackExp i := by rw [Nat.mul_pow]
          _ = (R + M) ^ (i + 1) * A ^ ((i + 1) * rackExp i) + A ^ rackExp i := by
              rw [← Nat.pow_mul, Nat.mul_comm (rackExp i) (i + 1)]
          _ ≤ (R + M) ^ (i + 1) * A ^ ((i + 1) * rackExp i) +
                A ^ ((i + 1) * rackExp i) := Nat.add_le_add_left hpow_le _
          _ = ((R + M) ^ (i + 1) + 1) * A ^ ((i + 1) * rackExp i) := by ring
          _ ≤ A ^ (i + 1) * A ^ ((i + 1) * rackExp i) :=
              Nat.mul_le_mul_right _ hadd_le
          _ = A ^ ((i + 1) * (rackExp i + 1)) := by
              rw [← Nat.pow_add]; congr 1; ring

private theorem rackExp_le_three_mul_fact (i : ℕ) (hi : 1 ≤ i) :
    rackExp i ≤ 3 * Nat.factorial i - 2 := by
  induction i with
  | zero => omega
  | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · decide
      · have ih' := ih hi'
        have hfact : 1 ≤ Nat.factorial i := Nat.factorial_pos i
        rw [rackExp_step_eq i hi', Nat.factorial_succ]
        have h1 : rackExp i + 1 ≤ 3 * Nat.factorial i - 1 := by omega
        calc (i + 1) * (rackExp i + 1)
            ≤ (i + 1) * (3 * Nat.factorial i - 1) := Nat.mul_le_mul_left _ h1
          _ = (i + 1) * (3 * Nat.factorial i) - (i + 1) := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          _ = 3 * ((i + 1) * Nat.factorial i) - (i + 1) := by ring_nf
          _ ≤ 3 * ((i + 1) * Nat.factorial i) - 2 := Nat.sub_le_sub_left (by omega) _

private theorem rackExp_le_three_fact (i : ℕ) : rackExp i ≤ Nat.factorial (3 * i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · decide
  · have h1 : rackExp i ≤ 3 * Nat.factorial i :=
      le_trans (rackExp_le_three_mul_fact i hi) (Nat.sub_le _ _)
    rcases Nat.eq_or_lt_of_le hi with rfl | hi2
    · exact le_trans h1 (by decide)
    · have hfact_mono : Nat.factorial i ≤ Nat.factorial (3 * i - 1) :=
        Nat.factorial_le (by omega)
      have hpos3 : 0 < 3 * i := by omega
      have hstep : Nat.factorial (3 * i) = (3 * i) * Nat.factorial (3 * i - 1) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 3 * i ≠ 0)
        rw [hm, Nat.factorial_succ]; simp
      have hle_mul : 3 * Nat.factorial i ≤ (3 * i) * Nat.factorial (3 * i - 1) :=
        Nat.mul_le_mul (by omega) hfact_mono
      rw [← hstep] at hle_mul
      exact le_trans h1 hle_mul

private theorem factorial_le_pow_add_two (i : ℕ) : Nat.factorial i ≤ (i + 2) ^ i := by
  induction i with
  | zero => decide
  | succ i ih =>
      rw [Nat.factorial_succ]
      have hpow : (i + 2) ^ i ≤ (i + 3) ^ i := Nat.pow_le_pow_left (by omega) i
      calc (i + 1) * Nat.factorial i
          ≤ (i + 3) * (i + 2) ^ i := Nat.mul_le_mul (by omega) ih
        _ ≤ (i + 3) * (i + 3) ^ i := Nat.mul_le_mul_left _ hpow
        _ = (i + 3) ^ (i + 1) := by rw [Nat.pow_succ']

/-- Exponential-factorial upper bound `rackoffBound R M i ≤ (R + M + 2)^{(3i)!}`. -/
theorem rackoffBound_le_pow_factorial (R M i : ℕ) :
    rackoffBound R M i ≤ (R + M + 2) ^ Nat.factorial (3 * i) :=
  le_trans (rackoffBound_le_pow_rackExp R M i)
    (Nat.pow_le_pow_right (by omega) (rackExp_le_three_fact i))

/-- Sharp doubly-exponential upper bound matching Rackoff (1978)'s `EXPSPACE` bit-length:
`rackoffBound R M i ≤ (R + M + 2) ^ (2 ^ (4 * i * Nat.log 2 (i + 2)))`. -/
theorem rackoffBound_le_doubly_exp (R M i : ℕ) :
    rackoffBound R M i ≤ (R + M + 2) ^ (2 ^ (4 * i * Nat.log 2 (i + 2))) := by
  refine le_trans (rackoffBound_le_pow_rackExp R M i) (Nat.pow_le_pow_right (by omega) ?_)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · decide
  · have he1 : rackExp i ≤ 3 * Nat.factorial i :=
      le_trans (rackExp_le_three_mul_fact i hi) (Nat.sub_le _ _)
    have he2 : 3 * Nat.factorial i ≤ 4 * (i + 2) ^ i :=
      Nat.mul_le_mul (by omega) (factorial_le_pow_add_two i)
    have hlog : i + 2 < 2 ^ (Nat.log 2 (i + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (i + 2)
    have hpow_log : (i + 2) ^ i ≤ (2 ^ (Nat.log 2 (i + 2) + 1)) ^ i :=
      Nat.pow_le_pow_left (le_of_lt hlog) i
    have hlog1 : 1 ≤ Nat.log 2 (i + 2) := by
      have hge3 : 3 ≤ i + 2 := by omega
      exact le_trans (by decide : 1 ≤ Nat.log 2 3) (Nat.log_mono_right hge3)
    have hexp_le : 2 + i * (Nat.log 2 (i + 2) + 1) ≤ 4 * i * Nat.log 2 (i + 2) := by
      have hmul1 : i * (Nat.log 2 (i + 2) + 1) ≤ i * (2 * Nat.log 2 (i + 2)) :=
        Nat.mul_le_mul_left i (by omega)
      have h2 : 2 ≤ 2 * (i * Nat.log 2 (i + 2)) := by
        have : 1 ≤ i * Nat.log 2 (i + 2) := Nat.mul_pos hi hlog1
        omega
      linarith
    calc rackExp i
        ≤ 4 * (i + 2) ^ i := le_trans he1 he2
      _ ≤ 2 ^ 2 * 2 ^ (i * (Nat.log 2 (i + 2) + 1)) := by
          refine Nat.mul_le_mul (by decide) ?_
          calc (i + 2) ^ i ≤ (2 ^ (Nat.log 2 (i + 2) + 1)) ^ i := hpow_log
            _ = 2 ^ (i * (Nat.log 2 (i + 2) + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ = 2 ^ (2 + i * (Nat.log 2 (i + 2) + 1)) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ (4 * i * Nat.log 2 (i + 2)) := Nat.pow_le_pow_right (by omega) hexp_le

/-! ## Section 2: Rackoff's `i`-Coordinate Coverability Induction -/

/-- Subset-parameterized Rackoff Coverability Lemma: if `S` has cardinality `i`, `R ≥ max(1, maxStep W)`,
`M` dominates `t` on `S`, and `x₀` is non-negative on `S`, then any `S`-valid `S`-covering path from
`x₀` can be shortened to an `S`-valid `S`-covering path of length `≤ rackoffBound R M i`. -/
theorem coverOn_short_path_of_validOn {k : ℕ} (W : Finset (IntVec k)) {R M : ℕ}
    (hR1 : 1 ≤ R) (hR : maxStep W ≤ R) (t : NatVec k) :
    ∀ (i : ℕ) (S : Finset (Fin k)), S.card = i → (∀ j ∈ S, t j ≤ M) →
      ∀ (x₀ : IntVec k), (∀ j ∈ S, 0 ≤ x₀ j) →
      ∀ (p : List (IntVec k)), ValidOn S W x₀ p → CoversOn S (toIntVec t) (execInt x₀ p) →
        ∃ p' : List (IntVec k), p'.length ≤ rackoffBound R M i ∧
          ValidOn S W x₀ p' ∧ CoversOn S (toIntVec t) (execInt x₀ p') := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      cases i with
      | zero =>
          intro S hS _ x₀ _ _ _ _
          have hSempty : S = ∅ := Finset.card_eq_zero.mp hS
          subst hSempty
          refine ⟨[], Nat.le_of_lt (by simp [rackoffBound]), ?_, ?_⟩
          · intro j hj; cases hj
          · intro j hj; cases hj
      | succ i =>
          intro S hS hM x₀ hx₀ p hp hcov
          let B : ℕ := M + R * rackoffBound R M i
          have hB : 1 ≤ B := by
            have := rackoffBound_pos R M i
            have : 1 ≤ R * rackoffBound R M i := Nat.mul_pos hR1 this
            omega
          by_cases hhit : ∃ r : ℕ, r ≤ p.length ∧ ∃ j ∈ S,
              (B : ℤ) ≤ execInt x₀ (p.take r) j
          · let r0 := Nat.find hhit
            have hr0_spec := Nat.find_spec hhit
            have hr0_le : r0 ≤ p.length := hr0_spec.1
            obtain ⟨j₀, hj₀, hB_j₀⟩ := hr0_spec.2
            have hstrict : ∀ r < r0, ∀ j ∈ S, execInt x₀ (p.take r) j < (B : ℤ) := by
              intro r hr j hj
              by_contra hnot
              push Not at hnot
              exact Nat.find_min hhit hr ⟨le_trans (le_of_lt hr) hr0_le, j, hj, hnot⟩
            have hsplit_p : p = p.take r0 ++ p.drop r0 := (List.take_append_drop r0 p).symm
            obtain ⟨hp₁, hp₂⟩ := validOn_append_iff.mp (hsplit_p ▸ hp)
            have hstrict₁ : ∀ r < (p.take r0).length, ∀ j ∈ S,
                execInt x₀ ((p.take r0).take r) j < (B : ℤ) := by
              intro r hr j hj
              have hr_lt : r < r0 := by
                have := List.length_take_le r0 p
                omega
              have htake_r : (p.take r0).take r = p.take r := by
                rw [List.take_take, min_eq_left (le_of_lt hr_lt)]
              simpa [htake_r] using hstrict r hr_lt j hj
            obtain ⟨p₁', hp₁'len, hp₁'val, hp₁'end⟩ :=
              shorten_prefix_until_threshold hB hp₁ hstrict₁
            let u := execInt x₀ p₁'
            have hu_eq : ∀ j ∈ S, u j = execInt x₀ (p.take r0) j := hp₁'end
            have hp₂_val_u : ValidOn S W u (p.drop r0) := (validOn_congr_on hu_eq).mpr hp₂
            have hcov_u : CoversOn S (toIntVec t) (execInt u (p.drop r0)) := by
              intro j hj
              rw [execInt_coord_eq_of_eq (hu_eq j hj), ← execInt_append, ← hsplit_p]
              exact hcov j hj
            let S' := S.erase j₀
            have hS'sub : S' ⊆ S := Finset.erase_subset j₀ S
            have hS'card : S'.card = i := by
              rw [Finset.card_erase_of_mem hj₀, hS]; rfl
            have hM' : ∀ j ∈ S', t j ≤ M := fun j hj => hM j (hS'sub hj)
            have hu_nonneg' : ∀ j ∈ S', 0 ≤ u j := fun j hj => by
              cases hdrop : p.drop r0 with
              | nil => exact (hdrop ▸ hp₂_val_u) j (hS'sub hj)
              | cons w ws => exact (hdrop ▸ hp₂_val_u).1 j (hS'sub hj)
            obtain ⟨p₂', hp₂'len, hp₂'val, hp₂'cov⟩ :=
              ih i (Nat.lt_succ_self i) S' hS'card hM' u hu_nonneg' (p.drop r0)
                (validOn_subset hS'sub hp₂_val_u) (coversOn_subset hS'sub hcov_u)
            have hp₂'_inW : ∀ w ∈ p₂', w ∈ W := fun w hw => mem_W_of_validOn hp₂'val hw
            have hj₀_stay : ∀ r ≤ p₂'.length, (M : ℤ) ≤ execInt u (p₂'.take r) j₀ := by
              intro r hr
              have hmem_take : ∀ w ∈ p₂'.take r, w ∈ W := fun w hw =>
                hp₂'_inW w (List.mem_of_mem_take hw)
              have hlow := (execInt_step_bounds hR u hmem_take j₀).1
              have hlen_le : ((p₂'.take r).length : ℤ) ≤ (rackoffBound R M i : ℤ) := by
                have htake_le : (p₂'.take r).length ≤ p₂'.length := by
                  rw [List.length_take]; exact Nat.min_le_right _ _
                exact Int.ofNat_le.mpr (le_trans htake_le hp₂'len)
              have hmul_le : (R : ℤ) * ((p₂'.take r).length : ℤ) ≤
                  (R : ℤ) * (rackoffBound R M i : ℤ) :=
                mul_le_mul_of_nonneg_left hlen_le (Int.natCast_nonneg R)
              have hu_B : (M : ℤ) + (R : ℤ) * (rackoffBound R M i : ℤ) ≤ u j₀ := by
                rw [hu_eq j₀ hj₀]
                simpa [B, Nat.cast_add, Nat.cast_mul] using hB_j₀
              linarith
            have hp₂'_full_val : ValidOn S W u p₂' := by
              rw [validOn_iff_forall_prefix]
              refine ⟨hp₂'_inW, fun r hr j hj => ?_⟩
              by_cases hjj₀ : j = j₀
              · subst hjj₀
                exact le_trans (Int.natCast_nonneg M) (hj₀_stay r hr)
              · have hjS' : j ∈ S' := Finset.mem_erase.mpr ⟨hjj₀, hj⟩
                exact ((validOn_iff_forall_prefix S' W u p₂').mp hp₂'val).2 r hr j hjS'
            have hp₂'_full_cov : CoversOn S (toIntVec t) (execInt u p₂') := by
              intro j hj
              by_cases hjj₀ : j = j₀
              · subst hjj₀
                have htake_all : p₂'.take p₂'.length = p₂' :=
                  List.take_of_length_le (le_refl _)
                have hM_end : (M : ℤ) ≤ execInt u p₂' j :=
                  htake_all ▸ hj₀_stay p₂'.length (le_refl _)
                exact le_trans (Int.ofNat_le.mpr (hM j hj)) hM_end
              · exact hp₂'cov j (Finset.mem_erase.mpr ⟨hjj₀, hj⟩)
            refine ⟨p₁' ++ p₂', ?_, validOn_append_iff.mpr ⟨hp₁'val, hp₂'_full_val⟩, ?_⟩
            · rw [List.length_append]
              simp only [rackoffBound]
              rw [← hS]
              exact Nat.add_le_add hp₁'len hp₂'len
            · simpa [execInt_append, u] using hp₂'_full_cov
          · push Not at hhit
            have hp_pref := (validOn_iff_forall_prefix S W x₀ p).mp hp
            have hbd : BoundedOn S (B : ℤ) W x₀ p := by
              rw [boundedOn_iff_forall_prefix]
              refine ⟨hp_pref.1, fun r hr j hj => ⟨hp_pref.2 r hr j hj, hhit r hr j hj⟩⟩
            obtain ⟨p', hp'len, hp'bd, hp'end⟩ := shorten_boundedOn hB hbd
            refine ⟨p', ?_, validOn_of_boundedOn hp'bd, fun j hj => ?_⟩
            · simp only [rackoffBound]
              rw [← hS]
              exact Nat.le_trans (Nat.le_of_lt hp'len) (Nat.le_add_right _ _)
            · rw [hp'end j hj]
              exact hcov j hj

/-- **Rackoff's `i`-Coordinate Coverability Short-Path Theorem:**
for any `i ≤ k`, `CoversI i W v₀ t` holds if and only if there is an `i`-valid `i`-covering
path of length `≤ rackoffBound (max 1 (maxStep W)) (maxEntry t) i`. -/
theorem rack78_i_cover_short_path_bound {k i : ℕ} (hi : i ≤ k) (W : Finset (IntVec k))
    (v₀ t : NatVec k) :
    CoversI i W v₀ t ↔
      ∃ p : List (IntVec k), p.length ≤ rackoffBound (max 1 (maxStep W)) (maxEntry t) i ∧
        IsIValid i W (toIntVec v₀) p ∧
        CoversOn (prefixCoords i) (toIntVec t) (execInt (toIntVec v₀) p) := by
  constructor
  · rintro ⟨p, hp, hcov⟩
    exact coverOn_short_path_of_validOn W (le_max_left 1 _) (le_max_right 1 _) t i
      (prefixCoords i) (prefixCoords_card hi) (fun j _ => le_maxEntry t j) (toIntVec v₀)
      (fun j _ => Int.natCast_nonneg _) p hp hcov
  · rintro ⟨p, _, hp, hcov⟩
    exact ⟨p, hp, hcov⟩

/-- **Rackoff's Full Coverability Short-Path Theorem (`rack78_cover_short_path_bound`):**
for every `k`-dimensional VAS `(W, v₀)` with `R = max 1 (maxStep W)` and `M = maxEntry t`,
`Covers W v₀ t` holds iff there is a valid covering path of length `≤ rackoffBound R M k`
(hence `≤ (R + M + 2)^{(3k)!}` and `≤ (R + M + 2)^{2^{4 k log₂(k + 2)}}`). -/
theorem rack78_cover_short_path_bound {k : ℕ} (W : Finset (IntVec k)) (v₀ t : NatVec k) :
    Covers W v₀ t ↔
      ∃ p : List (IntVec k),
        p.length ≤ rackoffBound (max 1 (maxStep W)) (maxEntry t) k ∧
        p.length ≤ (max 1 (maxStep W) + maxEntry t + 2) ^ Nat.factorial (3 * k) ∧
        p.length ≤ (max 1 (maxStep W) + maxEntry t + 2) ^ (2 ^ (4 * k * Nat.log 2 (k + 2))) ∧
        ValidFrom W v₀ p ∧
        CoversOn Finset.univ (toIntVec t) (execInt (toIntVec v₀) p) := by
  rw [← coversI_k_iff_covers, rack78_i_cover_short_path_bound (le_refl k)]
  constructor
  · rintro ⟨p, hlen, hval, hcov⟩
    refine ⟨p, hlen, le_trans hlen (rackoffBound_le_pow_factorial _ _ _),
      le_trans hlen (rackoffBound_le_doubly_exp _ _ _),
      (isIValid_k_iff_validFrom v₀ p).mp hval, ?_⟩
    simpa [prefixCoords_ge (le_refl k)] using hcov
  · rintro ⟨p, hlen, _, _, hval, hcov⟩
    refine ⟨p, hlen, (isIValid_k_iff_validFrom v₀ p).mpr hval, ?_⟩
    simpa [prefixCoords_ge (le_refl k)] using hcov

/-! ## Section 3: Elementary Rational Nullspace, Steinitz Reordering, and Cone Reduction -/

/-- Elementary rational nullspace existence: any `d × m` rational matrix with `d < m` has a
nonzero right kernel vector. -/
theorem rat_nullspace_exists :
    ∀ {d m : ℕ}, d < m → (A : Fin d → Fin m → ℚ) →
      ∃ v : Fin m → ℚ, v ≠ 0 ∧ ∀ i : Fin d, ∑ j : Fin m, A i j * v j = 0
  | 0, m, hm, _ =>
      let j₀ : Fin m := ⟨0, hm⟩
      ⟨fun j => if j = j₀ then 1 else 0,
       fun h => (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [j₀] using congrFun h j₀),
       fun i => Fin.elim0 i⟩
  | d + 1, m, hm, A => by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hd_lt : d < m' := by omega
      by_cases hrow0 : ∀ j : Fin (m' + 1), A 0 j = 0
      · let A' : Fin d → Fin m' → ℚ := fun i j => A i.succ j.castSucc
        obtain ⟨v', hv'ne, hv'sum⟩ := rat_nullspace_exists hd_lt A'
        let v : Fin (m' + 1) → ℚ := Fin.snoc v' 0
        refine ⟨v, ?_, fun i => ?_⟩
        · intro hv0
          apply hv'ne
          funext j
          have h := congrFun hv0 j.castSucc
          simpa [v, Fin.snoc_castSucc] using h
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · simp [hrow0]
          · rw [Fin.sum_univ_castSucc]
            have hlast : v (Fin.last m') = 0 := by simp [v]
            simp only [v, Fin.snoc_castSucc, hlast, mul_zero, add_zero]
            exact hv'sum i'
      · push Not at hrow0
        obtain ⟨j₀, hj₀⟩ := hrow0
        let A' : Fin d → Fin m' → ℚ := fun i r =>
          A i.succ (j₀.succAbove r) -
            (A i.succ j₀ / A 0 j₀) * A 0 (j₀.succAbove r)
        obtain ⟨v', hv'ne, hv'sum⟩ := rat_nullspace_exists hd_lt A'
        let c : ℚ := -(∑ r : Fin m', A 0 (j₀.succAbove r) * v' r) / A 0 j₀
        let v : Fin (m' + 1) → ℚ := Fin.insertNth j₀ c v'
        have hvj₀ : v j₀ = c := by simp [v]
        have hvsucc : ∀ r : Fin m', v (j₀.succAbove r) = v' r := fun r => by simp [v]
        refine ⟨v, ?_, fun i => ?_⟩
        · intro hv0
          apply hv'ne
          funext r
          have h := congrFun hv0 (j₀.succAbove r)
          simpa [hvsucc r] using h
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · rw [Fin.sum_univ_succAbove _ j₀, hvj₀]
            simp only [hvsucc, c]
            rw [mul_div_cancel₀ _ hj₀]
            ring
          · rw [Fin.sum_univ_succAbove _ j₀, hvj₀]
            simp only [hvsucc]
            have hcomb : ∑ r : Fin m', A i'.succ (j₀.succAbove r) * v' r =
                ∑ r : Fin m', (A' i' r * v' r +
                  (A i'.succ j₀ / A 0 j₀) * (A 0 (j₀.succAbove r) * v' r)) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              dsimp only [A']; ring
            rw [Finset.sum_add_distrib] at hcomb
            rw [hcomb, hv'sum i', zero_add, ← Finset.mul_sum]
            dsimp only [c]
            have hmul : A i'.succ j₀ * (-(∑ r : Fin m', A 0 (j₀.succAbove r) * v' r) / A 0 j₀) +
                A i'.succ j₀ / A 0 j₀ * ∑ r : Fin m', A 0 (j₀.succAbove r) * v' r = 0 := by
              ring
            exact hmul

private theorem list_nodup_sum_map {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {l : List α} (hl : l.Nodup) (f : α → β) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha : a ∉ l := (List.nodup_cons.mp hl).1
      have hl' : l.Nodup := (List.nodup_cons.mp hl).2
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (fun h => ha (List.mem_toFinset.mp h)), ih hl']

private theorem rat_abs_mul (x y : ℚ) : |x * y| = |x| * |y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx hy)]
    ring
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx hy)]
    ring
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hx hy)]
    ring

private theorem finset_sum_le_sum {α : Type*} [DecidableEq α] {s : Finset α}
    {f g : α → ℚ} (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact add_le_add (h a (Finset.mem_insert_self a s))
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private theorem finset_single_le_sum {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → ℚ} (hf : ∀ x ∈ s, 0 ≤ f x) {a : α} (ha : a ∈ s) : f a ≤ ∑ x ∈ s, f x := by
  rw [← Finset.add_sum_erase s f ha]
  have hrest : 0 ≤ ∑ x ∈ s.erase a, f x := by
    have h0 : ∑ _ ∈ s.erase a, (0 : ℚ) = 0 := by simp
    rw [← h0]
    exact finset_sum_le_sum fun x hx => hf x (Finset.erase_subset a s hx)
  linarith

private theorem finset_abs_sum_le_sum_abs {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℚ) : |∑ x ∈ s, f x| ≤ ∑ x ∈ s, |f x| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 : |f a + ∑ x ∈ s, f x| ≤ |f a| + |∑ x ∈ s, f x| := abs_add_le (f a) (∑ x ∈ s, f x)
      linarith

/-- **Steinitz's Partial-Sum Reordering Lemma (over `ℚ`, then `ℤ`):**
any finite family of `L` integer vectors in `ℤ^d` with `‖a r‖_∞ ≤ M` and total sum `b` admits a
reordering `π : List (Fin L)` (`π.Nodup ∧ π.length = L`) whose every prefix sum satisfies
`‖∑_{r ∈ π.take m} a r‖_∞ ≤ d * M + ‖b‖_∞`. -/
theorem steinitz_rearrange_int {d L M : ℕ} (a : Fin L → Fin d → ℤ)
    (ha : ∀ r i, |a r i| ≤ (M : ℤ)) (b : Fin d → ℤ)
    (hb : ∀ i, (∑ r : Fin L, a r i) = b i) :
    ∃ π : List (Fin L), π.Nodup ∧ π.length = L ∧
      ∀ m ≤ L, ∀ i : Fin d, |((π.take m).map (fun r => a r i)).sum| ≤ (d * M : ℤ) + |b i| := by
  classical
  by_cases hLd : L ≤ d
  · refine ⟨List.finRange L, List.nodup_finRange L, List.length_finRange, fun m _ i => ?_⟩
    have hlen : ((List.finRange L).take m).length ≤ d := by
      have h1 : ((List.finRange L).take m).length ≤ (List.finRange L).length := by
        rw [List.length_take]; exact Nat.min_le_right _ _
      exact le_trans h1 (by simpa using hLd)
    have hsum_le : |(((List.finRange L).take m).map (fun r => a r i)).sum| ≤
        ((((List.finRange L).take m).length : ℤ) * (M : ℤ)) := by
      clear hlen
      induction ((List.finRange L).take m) with
      | nil => simp
      | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
          have := ha r i
          have htri := abs_add_le (a r i) (rs.map (fun r => a r i)).sum
          nlinarith
    have hmul : ((((List.finRange L).take m).length : ℤ) * (M : ℤ)) ≤ (d : ℤ) * (M : ℤ) :=
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hlen) (Int.natCast_nonneg M)
    have habs : (0 : ℤ) ≤ |b i| := abs_nonneg _
    linarith
  · have hdL : d < L := Nat.lt_of_not_ge hLd
    have hLpos : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le d) hdL)
    let qa : Fin L → Fin d → ℚ := fun r i => (a r i : ℚ)
    let qb : Fin d → ℚ := fun i => (b i : ℚ)
    have hqb : ∀ i, (∑ r : Fin L, qa r i) = qb i := fun i => by
      simp only [qa, qb, ← Int.cast_sum, hb i]
    let Inv (m : ℕ) (S : Finset (Fin L)) (lam : Fin L → ℚ) : Prop :=
      S.card = m ∧ (∀ r, 0 ≤ lam r ∧ lam r ≤ 1) ∧ (∀ r ∉ S, lam r = 0) ∧
        (∑ r ∈ S, lam r = (m : ℚ) - (d : ℚ)) ∧
        (∀ i : Fin d, ∑ r ∈ S, lam r * qa r i = (((m : ℚ) - (d : ℚ)) / (L : ℚ)) * qb i)
    have hbase : Inv L Finset.univ (fun _ => ((L : ℚ) - (d : ℚ)) / (L : ℚ)) := by
      refine ⟨Finset.card_fin L, fun _ => ⟨?_, ?_⟩, fun _ h => absurd (Finset.mem_univ _) h,
        ?_, fun i => ?_⟩
      · exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt hdL))) (le_of_lt hLpos)
      · exact (div_le_iff₀ hLpos).mpr (by linarith [show (0 : ℚ) ≤ (d : ℚ) from Nat.cast_nonneg d])
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ _ (ne_of_gt hLpos)
      · rw [← Finset.mul_sum, hqb i]
    have hstep_drop : ∀ m, d ≤ m → m < L → ∀ S lam, Inv (m + 1) S lam →
        ∃ r₀ ∈ S, ∃ lam', Inv m (S.erase r₀) lam' := by
      intro m hm _ S lam hInv
      rcases hInv with ⟨hScard, hlam01, hlamOut, hlamSum, hlamVec⟩
      have hden_pos : (0 : ℚ) < (m + 1 : ℚ) - (d : ℚ) := by
        have : (d : ℚ) ≤ (m : ℚ) := Nat.cast_le.mpr hm
        linarith
      let c : ℚ := ((m : ℚ) - (d : ℚ)) / ((m + 1 : ℚ) - (d : ℚ))
      have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm)) (le_of_lt hden_pos)
      have hc1 : c ≤ 1 := (div_le_iff₀ hden_pos).mpr (by linarith)
      let Inv0 (μ : Fin L → ℚ) : Prop :=
        (∀ r, 0 ≤ μ r ∧ μ r ≤ 1) ∧ (∀ r ∉ S, μ r = 0) ∧
          (∑ r ∈ S, μ r = (m : ℚ) - (d : ℚ)) ∧
          (∀ i : Fin d, ∑ r ∈ S, μ r * qa r i = (((m : ℚ) - (d : ℚ)) / (L : ℚ)) * qb i)
      have hμ0 : Inv0 (fun r => c * lam r) := by
        refine ⟨fun r => ⟨mul_nonneg hc0 (hlam01 r).1, ?_⟩, fun r hr => ?_, ?_, fun i => ?_⟩
        · calc c * lam r ≤ 1 * 1 := mul_le_mul hc1 (hlam01 r).2 (hlam01 r).1 zero_le_one
            _ = 1 := one_mul 1
        · dsimp only; rw [hlamOut r hr, mul_zero]
        · rw [← Finset.mul_sum, hlamSum]
          dsimp only [c]
          have h1 : (↑(m + 1) : ℚ) - (d : ℚ) = (m : ℚ) + 1 - (d : ℚ) := by push_cast; rfl
          rw [h1]
          exact div_mul_cancel₀ _ (ne_of_gt hden_pos)
        · have hterm : ∀ r ∈ S, (c * lam r) * qa r i = c * (lam r * qa r i) := fun r _ => by ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hlamVec i]
          dsimp only [c]
          have hden_ne : (m : ℚ) + 1 - (d : ℚ) ≠ 0 := by linarith
          calc (((m : ℚ) - (d : ℚ)) / ((m + 1 : ℚ) - (d : ℚ))) *
                ((((↑(m + 1) : ℚ) - (d : ℚ)) / (L : ℚ)) * qb i)
              = (((m : ℚ) - (d : ℚ)) / ((m + 1 : ℚ) - (d : ℚ))) *
                  ((((m + 1 : ℚ) - (d : ℚ)) / (L : ℚ)) * qb i) := by push_cast; rfl
            _ = (((m : ℚ) - (d : ℚ)) / (L : ℚ)) * qb i := by
                rw [← mul_assoc, div_mul_div_cancel₀ hden_ne]
      have hreduce : ∀ n : ℕ, ∀ μ : Fin L → ℚ, Inv0 μ →
          (S.filter (fun r => 0 < μ r ∧ μ r < 1)).card = n →
          ∃ μ' : Fin L → ℚ, Inv0 μ' ∧
            (S.filter (fun r => 0 < μ' r ∧ μ' r < 1)).card ≤ d + 1 := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ihn =>
            intro μ hμ hn
            let F := S.filter (fun r => 0 < μ r ∧ μ r < 1)
            by_cases hle : F.card ≤ d + 1
            · exact ⟨μ, hμ, hn ▸ hle⟩
            · have hd1_lt : d + 1 < Fintype.card F := by
                rw [Fintype.card_coe]; exact Nat.lt_of_not_ge (hn ▸ hle)
              let e := (Fintype.equivFin F).symm
              let A : Fin (d + 1) → Fin (Fintype.card F) → ℚ := fun i t =>
                Fin.lastCases (fun _ => 1) (fun j _ => qa (e t).1 j) i ()
              obtain ⟨v', hv'ne, hv'sum⟩ := rat_nullspace_exists hd1_lt A
              let v : Fin L → ℚ := fun r =>
                if hr : r ∈ F then v' (Fintype.equivFin F ⟨r, hr⟩) else 0
              have hv_eq : ∀ t : Fin (Fintype.card F), v (e t).1 = v' t := fun t => by
                simp [v, (e t).2, e]
              let Fnz := F.filter (fun r => v r ≠ 0)
              have hFnz_ne : Fnz.Nonempty := by
                by_contra hemp
                rw [Finset.not_nonempty_iff_eq_empty] at hemp
                apply hv'ne
                funext t
                have hmem : (e t).1 ∉ Fnz := hemp ▸ Finset.notMem_empty _
                simp only [Fnz, Finset.mem_filter, (e t).2, true_and, not_not] at hmem
                simpa [hv_eq t] using hmem
              let bnd : Fin L → ℚ := fun r =>
                if 0 < v r then (1 - μ r) / v r else μ r / (-v r)
              have hbnd_pos : ∀ r ∈ Fnz, 0 < bnd r := by
                intro r hr
                have hrF : r ∈ F := (Finset.mem_filter.mp hr).1
                have hrnz : v r ≠ 0 := (Finset.mem_filter.mp hr).2
                have hμr := (Finset.mem_filter.mp hrF).2
                dsimp only [bnd]
                split_ifs with hpos
                · exact div_pos (sub_pos.mpr hμr.2) hpos
                · have hneg : v r < 0 := lt_of_le_of_ne (not_lt.mp hpos) hrnz
                  exact div_pos hμr.1 (neg_pos.mpr hneg)
              obtain ⟨r_hit, hr_hit_mem, hr_hit_min⟩ := Finset.exists_min_image Fnz bnd hFnz_ne
              let α : ℚ := bnd r_hit
              have hα_pos : 0 < α := hbnd_pos r_hit hr_hit_mem
              let μ' : Fin L → ℚ := fun r => μ r + α * v r
              have hv_sum0 : ∑ r ∈ S, v r = 0 := by
                have hFsub : F ⊆ S := Finset.filter_subset _ _
                have hS_split : ∑ r ∈ S, v r = ∑ r ∈ F, v r := by
                  rw [← Finset.sum_subset hFsub]
                  intro r _ hrF
                  simp [v, hrF]
                rw [hS_split, ← Finset.sum_attach F, ← Finset.univ_eq_attach]
                have hbij : ∑ x : F, v x.1 = ∑ t : Fin (Fintype.card F), v (e t).1 :=
                  (Fintype.sum_equiv (Fintype.equivFin F).symm _ _ fun _ => rfl).symm
                rw [hbij]
                have hA := hv'sum (Fin.last d)
                simpa [A, Fin.lastCases_last, hv_eq] using hA
              have hv_vec0 : ∀ i : Fin d, ∑ r ∈ S, v r * qa r i = 0 := by
                intro i
                have hFsub : F ⊆ S := Finset.filter_subset _ _
                have hS_split : ∑ r ∈ S, v r * qa r i = ∑ r ∈ F, v r * qa r i := by
                  rw [← Finset.sum_subset hFsub]
                  intro r _ hrF
                  simp [v, hrF]
                rw [hS_split, ← Finset.sum_attach F (fun r => v r * qa r i),
                  ← Finset.univ_eq_attach]
                have hbij : ∑ x : F, v x.1 * qa x.1 i =
                    ∑ t : Fin (Fintype.card F), v (e t).1 * qa (e t).1 i :=
                  (Fintype.sum_equiv (Fintype.equivFin F).symm _ _ fun _ => rfl).symm
                rw [hbij]
                have hA := hv'sum i.castSucc
                have hterm : ∀ t : Fin (Fintype.card F), v (e t).1 * qa (e t).1 i =
                    A i.castSucc t * v' t := fun t => by
                  simp [A, Fin.lastCases_castSucc, hv_eq t, mul_comm]
                rw [Finset.sum_congr rfl fun t _ => hterm t]
                exact hA
              have hμ' : Inv0 μ' := by
                refine ⟨fun r => ?_, fun r hr => ?_, ?_, fun i => ?_⟩
                · by_cases hrF : r ∈ F
                  · by_cases hvr : v r = 0
                    · simp only [μ', hvr, mul_zero, add_zero]; exact hμ.1 r
                    · have hrFnz : r ∈ Fnz := Finset.mem_filter.mpr ⟨hrF, hvr⟩
                      have hαle : α ≤ bnd r := hr_hit_min r hrFnz
                      have hμr := (Finset.mem_filter.mp hrF).2
                      dsimp only [bnd] at hαle
                      dsimp only [μ']
                      split_ifs at hαle with hpos
                      · constructor
                        · linarith [mul_pos hα_pos hpos]
                        · have hmul : α * v r ≤ 1 - μ r := (le_div_iff₀ hpos).mp hαle
                          linarith
                      · have hneg : v r < 0 := lt_of_le_of_ne (not_lt.mp hpos) hvr
                        have hneg_pos : 0 < -v r := neg_pos.mpr hneg
                        constructor
                        · have hmul : α * (-v r) ≤ μ r := (le_div_iff₀ hneg_pos).mp hαle
                          linarith
                        · have : α * v r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα_pos) (le_of_lt hneg)
                          linarith
                  · have hvr0 : v r = 0 := by simp [v, hrF]
                    simp only [μ', hvr0, mul_zero, add_zero]
                    exact hμ.1 r
                · have hrF : r ∉ F := fun h => hr (Finset.filter_subset _ _ h)
                  have hvr0 : v r = 0 := by simp [v, hrF]
                  simp [μ', hμ.2.1 r hr, hvr0]
                · have hsum : ∑ r ∈ S, μ' r = ∑ r ∈ S, μ r + α * ∑ r ∈ S, v r := by
                    simp only [μ', Finset.sum_add_distrib, Finset.mul_sum]
                  rw [hsum, hv_sum0, mul_zero, add_zero, hμ.2.2.1]
                · have hsum : ∑ r ∈ S, μ' r * qa r i =
                      ∑ r ∈ S, μ r * qa r i + α * ∑ r ∈ S, v r * qa r i := by
                    have : ∀ r ∈ S, μ' r * qa r i = μ r * qa r i + α * (v r * qa r i) :=
                      fun r _ => by dsimp only [μ']; ring
                    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.mul_sum]
                  rw [hsum, hv_vec0 i, mul_zero, add_zero, hμ.2.2.2 i]
              let F' := S.filter (fun r => 0 < μ' r ∧ μ' r < 1)
              have hF'sub : F' ⊂ F := by
                rw [Finset.ssubset_iff_of_subset]
                · refine ⟨r_hit, (Finset.mem_filter.mp hr_hit_mem).1, ?_⟩
                  intro hmem'
                  have hμ'_hit := (Finset.mem_filter.mp hmem').2
                  have hrnz : v r_hit ≠ 0 := (Finset.mem_filter.mp hr_hit_mem).2
                  dsimp only [μ', α, bnd] at hμ'_hit
                  split_ifs at hμ'_hit with hpos
                  · rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hμ'_hit
                    linarith
                  · have hneg : v r_hit < 0 := lt_of_le_of_ne (not_lt.mp hpos) hrnz
                    have hmul : (μ r_hit / (-v r_hit)) * v r_hit = -μ r_hit := by
                      have hne_neg : -v r_hit ≠ 0 := ne_of_gt (neg_pos.mpr hneg)
                      calc (μ r_hit / (-v r_hit)) * v r_hit
                          = -(μ r_hit / (-v r_hit) * (-v r_hit)) := by ring
                        _ = -μ r_hit := by rw [div_mul_cancel₀ _ hne_neg]
                    rw [hmul] at hμ'_hit
                    linarith
                · intro r hr'
                  have hrS : r ∈ S := (Finset.mem_filter.mp hr').1
                  by_contra hrF
                  have hvr0 : v r = 0 := by simp [v, hrF]
                  have hμ'eq : μ' r = μ r := by simp [μ', hvr0]
                  have hbd := (Finset.mem_filter.mp hr').2
                  rw [hμ'eq] at hbd
                  exact hrF (Finset.mem_filter.mpr ⟨hrS, hbd⟩)
              have hcard_lt : F'.card < n := hn ▸ Finset.card_lt_card hF'sub
              exact ihn F'.card hcard_lt μ' hμ' rfl
      obtain ⟨μ', hμ', hF'le⟩ := hreduce _ (fun r => c * lam r) hμ0 rfl
      have hzero : ∃ r₀ ∈ S, μ' r₀ = 0 := by
        by_contra hnone
        push Not at hnone
        have hpos_all : ∀ r ∈ S, 0 < μ' r := fun r hr =>
          lt_of_le_of_ne (hμ'.1 r).1 (Ne.symm (hnone r hr))
        let F' := S.filter (fun r => 0 < μ' r ∧ μ' r < 1)
        let Ones := S.filter (fun r => μ' r = 1)
        have hdisj : Disjoint F' Ones := by
          rw [Finset.disjoint_filter]
          intro r _ h1 h2
          linarith [h1.2]
        have hunion : F' ∪ Ones = S := by
          ext r
          simp only [F', Ones, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (h | h) <;> exact h.1
          · intro hr
            rcases lt_or_eq_of_le (hμ'.1 r).2 with hlt1 | heq1
            · exact Or.inl ⟨hr, hpos_all r hr, hlt1⟩
            · exact Or.inr ⟨hr, heq1⟩
        have hcard_eq : F'.card + Ones.card = m + 1 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
        have hsum_ones : ∑ r ∈ Ones, μ' r = (Ones.card : ℚ) := by
          calc ∑ r ∈ Ones, μ' r = ∑ _ ∈ Ones, (1 : ℚ) :=
                Finset.sum_congr rfl fun r hr => (Finset.mem_filter.mp hr).2
            _ = (Ones.card : ℚ) := by simp
        have hsum_split : ∑ r ∈ S, μ' r = ∑ r ∈ F', μ' r + ∑ r ∈ Ones, μ' r := by
          rw [← hunion, Finset.sum_union hdisj]
        rcases F'.eq_empty_or_nonempty with hFempty | hFne
        · have hOcard : Ones.card = m + 1 := by simp [hFempty] at hcard_eq; exact hcard_eq
          rw [hFempty, Finset.sum_empty, zero_add, hsum_ones, hOcard] at hsum_split
          rw [hμ'.2.2.1] at hsum_split
          push_cast at hsum_split
          linarith
        · obtain ⟨rx, hrx⟩ := hFne
          have hrx_pos : 0 < μ' rx := (Finset.mem_filter.mp hrx).2.1
          have hrx_le : μ' rx ≤ ∑ r ∈ F', μ' r :=
            finset_single_le_sum (fun r hr => le_of_lt (Finset.mem_filter.mp hr).2.1) hrx
          have hFpos : 0 < ∑ r ∈ F', μ' r := lt_of_lt_of_le hrx_pos hrx_le
          have hFcard_le : F'.card ≤ d + 1 := hF'le
          have hOle : (m : ℚ) - (d : ℚ) ≤ (Ones.card : ℚ) := by
            have : m - d ≤ Ones.card := by omega
            have hdm : (d : ℚ) ≤ (m : ℚ) := Nat.cast_le.mpr hm
            have := (Nat.cast_le (α := ℚ)).mpr this
            rw [Nat.cast_sub hm] at this
            exact this
          linarith [hμ'.2.2.1]
      obtain ⟨r₀, hr₀S, hr₀0⟩ := hzero
      refine ⟨r₀, hr₀S, μ', ?_, hμ'.1, fun r hr => ?_, ?_, fun i => ?_⟩
      · rw [Finset.card_erase_of_mem hr₀S, hScard]; rfl
      · by_cases hrr₀ : r = r₀
        · subst hrr₀; exact hr₀0
        · exact hμ'.2.1 r fun hrS => hr (Finset.mem_erase.mpr ⟨hrr₀, hrS⟩)
      · have hsum := hμ'.2.2.1
        rw [← Finset.add_sum_erase S μ' hr₀S, hr₀0, zero_add] at hsum
        exact hsum
      · have hvec := hμ'.2.2.2 i
        rw [← Finset.add_sum_erase S (fun r => μ' r * qa r i) hr₀S, hr₀0, zero_mul, zero_add] at hvec
        exact hvec
    have hInv_bound : ∀ t (_ : t ≤ L - d) (S : Finset (Fin L)) (lam : Fin L → ℚ),
        Inv (L - t) S lam → ∀ i : Fin d,
          |∑ r ∈ S, qa r i| ≤ ((d * M : ℕ) : ℚ) + |qb i| := by
      intro t ht S lam ⟨hScard, hlam01, _, hlamSum, hlamVec⟩ i
      have hsplit : ∑ r ∈ S, qa r i =
          ∑ r ∈ S, (1 - lam r) * qa r i + ∑ r ∈ S, lam r * qa r i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      have h1 : |∑ r ∈ S, (1 - lam r) * qa r i| ≤ ((d * M : ℕ) : ℚ) := by
        have hsum_abs : |∑ r ∈ S, (1 - lam r) * qa r i| ≤
            ∑ r ∈ S, |(1 - lam r) * qa r i| := finset_abs_sum_le_sum_abs _ _
        have hterm : ∀ r ∈ S, |(1 - lam r) * qa r i| ≤ (1 - lam r) * (M : ℚ) := by
          intro r _
          rw [rat_abs_mul, abs_of_nonneg (sub_nonneg.mpr (hlam01 r).2)]
          have hq : |qa r i| ≤ (M : ℚ) := by dsimp only [qa]; exact_mod_cast ha r i
          exact mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr (hlam01 r).2)
        have hsum_le : ∑ r ∈ S, |(1 - lam r) * qa r i| ≤
            ∑ r ∈ S, (1 - lam r) * (M : ℚ) := finset_sum_le_sum hterm
        have hsum_1lam : ∑ r ∈ S, (1 - lam r) = (d : ℚ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hScard, hlamSum]
          ring
        rw [← Finset.sum_mul, hsum_1lam] at hsum_le
        simpa [Nat.cast_mul] using le_trans hsum_abs hsum_le
      have h2 : |∑ r ∈ S, lam r * qa r i| ≤ |qb i| := by
        rw [hlamVec i, rat_abs_mul]
        have hc_le : |(((L - t : ℕ) : ℚ) - (d : ℚ)) / (L : ℚ)| ≤ 1 := by
          have h0 : 0 ≤ (((L - t : ℕ) : ℚ) - (d : ℚ)) / (L : ℚ) :=
            div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) (le_of_lt hLpos)
          rw [abs_of_nonneg h0]
          exact (div_le_iff₀ hLpos).mpr (by
            have hle : ((L - t : ℕ) : ℚ) ≤ (L : ℚ) := Nat.cast_le.mpr (Nat.sub_le L t)
            linarith [show (0 : ℚ) ≤ (d : ℚ) from Nat.cast_nonneg d])
        calc |(((L - t : ℕ) : ℚ) - (d : ℚ)) / (L : ℚ)| * |qb i| ≤ 1 * |qb i| :=
              mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)
          _ = |qb i| := one_mul _
      rw [hsplit]
      have htri : |∑ r ∈ S, (1 - lam r) * qa r i + ∑ r ∈ S, lam r * qa r i| ≤
          |∑ r ∈ S, (1 - lam r) * qa r i| + |∑ r ∈ S, lam r * qa r i| := abs_add_le _ _
      linarith
    have hex_chain : ∀ t, t ≤ L - d →
        ∃ (S : Finset (Fin L)) (lam : Fin L → ℚ) (tail : List (Fin L)),
          Inv (L - t) S lam ∧ tail.Nodup ∧ tail.length = t ∧
          (∀ r ∈ tail, r ∉ S) ∧ (∀ r : Fin L, r ∈ S ∨ r ∈ tail) ∧
          (∀ s ≤ t, ∀ i : Fin d,
            |∑ r ∈ Finset.univ \ (tail.drop (t - s)).toFinset, qa r i| ≤
              ((d * M : ℕ) : ℚ) + |qb i|) := by
      intro t
      induction t with
      | zero =>
          intro ht
          refine ⟨Finset.univ, fun _ => ((L : ℚ) - (d : ℚ)) / (L : ℚ), [],
            by simpa using hbase, List.nodup_nil, rfl, fun _ h => (by cases h),
            fun r => Or.inl (Finset.mem_univ r), fun s hs i => ?_⟩
          have hs0 : s = 0 := Nat.le_zero.mp hs
          subst hs0
          simpa using hInv_bound 0 ht Finset.univ _ (by simpa using hbase) i
      | succ t ih =>
          intro ht
          have ht_le : t ≤ L - d := Nat.le_of_lt (Nat.lt_of_succ_le ht)
          obtain ⟨S, lam, tail, hInv, hnodup, hlen, hdisj, hcov, hbd⟩ := ih ht_le
          have hm_ge : d ≤ L - (t + 1) := by omega
          have hm_lt : L - (t + 1) < L := by omega
          have hsucc_eq : L - (t + 1) + 1 = L - t := by omega
          obtain ⟨r₀, hr₀S, lam', hInv'⟩ := hstep_drop (L - (t + 1)) hm_ge hm_lt S lam (hsucc_eq ▸ hInv)
          have hdisj' : ∀ r ∈ r₀ :: tail, r ∉ S.erase r₀ := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr_tail
            · exact Finset.notMem_erase _ _
            · exact fun hmem => hdisj r hr_tail (Finset.erase_subset _ _ hmem)
          have hcov' : ∀ r : Fin L, r ∈ S.erase r₀ ∨ r ∈ r₀ :: tail := by
            intro r
            by_cases hrr₀ : r = r₀
            · subst hrr₀; exact Or.inr (List.mem_cons_self ..)
            · rcases hcov r with hrS | hrtail
              · exact Or.inl (Finset.mem_erase.mpr ⟨hrr₀, hrS⟩)
              · exact Or.inr (List.mem_cons_of_mem _ hrtail)
          refine ⟨S.erase r₀, lam', r₀ :: tail, hInv',
            List.nodup_cons.mpr ⟨fun h => hdisj r₀ h hr₀S, hnodup⟩,
            by rw [List.length_cons, hlen], hdisj', hcov', fun s hs i => ?_⟩
          rcases Nat.eq_or_lt_of_le hs with rfl | hlt_s
          · have hset_eq : Finset.univ \ ((r₀ :: tail).drop ((t + 1) - (t + 1))).toFinset =
                S.erase r₀ := by
              rw [Nat.sub_self, List.drop_zero]
              ext r
              simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and]
              exact ⟨fun hnot => (hcov' r).resolve_right hnot,
                fun hS hr => hdisj' r hr hS⟩
            rw [hset_eq]
            exact hInv_bound (t + 1) ht (S.erase r₀) lam' hInv' i
          · have hs_le : s ≤ t := Nat.lt_succ_iff.mp hlt_s
            have hsub : (t + 1) - s = (t - s) + 1 := by omega
            rw [hsub, List.drop_succ_cons]
            exact hbd s hs_le i
    obtain ⟨Sd, _, tail, hInvd, htail_nd, htail_len, hdisj_d, hcov_d, htail_bd⟩ :=
      hex_chain (L - d) (le_refl _)
    let π : List (Fin L) := Sd.toList ++ tail
    have hSd_card : Sd.card = d := by have := hInvd.1; omega
    have hπ_nd : π.Nodup := by
      rw [List.nodup_append]
      refine ⟨Finset.nodup_toList Sd, htail_nd, fun a ha b hb hab => ?_⟩
      exact hdisj_d b hb (hab ▸ Finset.mem_toList.mp ha)
    have hπ_len : π.length = L := by
      rw [List.length_append, Finset.length_toList, hSd_card, htail_len]
      omega
    refine ⟨π, hπ_nd, hπ_len, fun m hm i => ?_⟩
    by_cases hmd : m < d
    · have hlen_m : (π.take m).length ≤ d := by
        have h1 : (π.take m).length ≤ m := by rw [List.length_take]; exact Nat.min_le_left _ _
        exact le_trans h1 (le_of_lt hmd)
      have hsum_le : |((π.take m).map (fun r => a r i)).sum| ≤
          (((π.take m).length : ℤ) * (M : ℤ)) := by
        clear hlen_m
        induction (π.take m) with
        | nil => simp
        | cons r rs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
            have := ha r i
            have htri := abs_add_le (a r i) (rs.map (fun r => a r i)).sum
            nlinarith
      have hmul : (((π.take m).length : ℤ) * (M : ℤ)) ≤ (d : ℤ) * (M : ℤ) :=
        mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hlen_m) (Int.natCast_nonneg M)
      have habs : (0 : ℤ) ≤ |b i| := abs_nonneg _
      linarith
    · have hdm : d ≤ m := Nat.le_of_not_lt hmd
      have hSd_len : Sd.toList.length = d := by rw [Finset.length_toList, hSd_card]
      have hdrop_eq : π.drop m = tail.drop ((L - d) - (L - m)) := by
        dsimp only [π]
        rw [List.drop_append, hSd_len, List.drop_eq_nil_of_le (by omega), List.nil_append]
        congr 1; omega
      have htake_nd : (π.take m).Nodup := hπ_nd.sublist (List.take_sublist m π)
      have htake_set : (π.take m).toFinset = Finset.univ \ (π.drop m).toFinset := by
        have hsplit_nd : (π.take m ++ π.drop m).Nodup := by
          rw [List.take_append_drop]; exact hπ_nd
        have hdisj_td := (List.nodup_append.mp hsplit_nd).2.2
        ext r
        simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · intro h1 h2
          exact hdisj_td r h1 r h2 rfl
        · intro hnot
          have hr_in : r ∈ π := by
            rcases hcov_d r with hrS | hrtail
            · exact List.mem_append_left _ (Finset.mem_toList.mpr hrS)
            · exact List.mem_append_right _ hrtail
          rw [← List.take_append_drop m π, List.mem_append] at hr_in
          exact hr_in.resolve_right hnot
      have hbound_q := htail_bd (L - m) (by omega) i
      rw [← hdrop_eq, ← htake_set] at hbound_q
      have hcast_sum : ((π.take m).map (fun r => qa r i)).sum =
          (((π.take m).map (fun r => a r i)).sum : ℚ) := by
        clear hbound_q htake_set htake_nd hdrop_eq hSd_len
        induction (π.take m) with
        | nil => simp
        | cons r rs ihr => simp [qa, ihr]
      have hq_lhs : ∑ r ∈ (π.take m).toFinset, qa r i =
          (((π.take m).map (fun r => a r i)).sum : ℚ) := by
        rw [← list_nodup_sum_map htake_nd, hcast_sum]
      rw [hq_lhs] at hbound_q
      dsimp only [qb] at hbound_q
      exact_mod_cast hbound_q

/-- **Integer Cone Solution Bound (`integer_cone_bounded_sol`):**
any finite list of integer vectors in `ℤ^d` with `‖v‖_∞ ≤ M₀` summing to `b` contains a
sublist `vs'` (preserving membership) summing to `b` of length `< (2 * (d * M₀ + ‖b‖_∞) + 1) ^ d`. -/
theorem integer_cone_bounded_sol {d M₀ : ℕ} (_hM₀ : 1 ≤ M₀) (b : Fin d → ℤ) :
    ∀ vs : List (Fin d → ℤ),
      (∀ v ∈ vs, ∀ i : Fin d, |v i| ≤ (M₀ : ℤ)) →
      (∀ i : Fin d, (vs.map (· i)).sum = b i) →
      ∃ vs' : List (Fin d → ℤ),
        (∀ v ∈ vs', v ∈ vs) ∧
        vs'.length < (2 * (d * M₀ + Finset.univ.sup (fun i : Fin d => (b i).natAbs)) + 1) ^ d ∧
        (∀ i : Fin d, (vs'.map (· i)).sum = b i) := by
  classical
  let Bmax : ℕ := Finset.univ.sup (fun i : Fin d => (b i).natAbs)
  let C : ℕ := d * M₀ + Bmax
  let BoxCard : ℕ := (2 * C + 1) ^ d
  intro vs
  induction hlen : vs.length using Nat.strong_induction_on generalizing vs with
  | h n ih =>
      intro hvsM hvsSum
      by_cases hlt : vs.length < BoxCard
      · exact ⟨vs, fun _ hv => hv, hlt, hvsSum⟩
      · have hge : BoxCard ≤ vs.length := Nat.le_of_not_lt hlt
        let a : Fin vs.length → Fin d → ℤ := fun r => vs[r]
        have ha : ∀ r i, |a r i| ≤ (M₀ : ℤ) := fun r i => hvsM vs[r] (List.getElem_mem ..) i
        have hsum_a : ∀ i, (∑ r : Fin vs.length, a r i) = b i := by
          intro i
          rw [← hvsSum i]
          have haux : ∀ (l : List (Fin d → ℤ)), (∑ r : Fin l.length, l[r] i) = (l.map (· i)).sum := by
            intro l
            induction l with
            | nil => simp
            | cons v l' ih' =>
                simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons]
                congr 1
          exact haux vs
        obtain ⟨π, hπ_nd, hπ_len, hπ_bd⟩ := steinitz_rearrange_int a ha b hsum_a
        let pref : Fin (vs.length + 1) → Fin d → ℤ := fun m i =>
          ((π.take m.val).map (fun r => a r i)).sum
        have hpref_bd : ∀ m i, |pref m i| ≤ (C : ℤ) := by
          intro m i
          have h1 := hπ_bd m.val (Nat.le_of_lt_succ m.isLt) i
          have hb_le : |b i| ≤ (Bmax : ℤ) := by
            rw [← Int.natCast_natAbs (b i)]
            exact Int.ofNat_le.mpr (Finset.le_sup (f := fun j => (b j).natAbs) (Finset.mem_univ i))
          dsimp only [pref, C]
          push_cast
          linarith
        let boxMap : Fin (vs.length + 1) → (Fin d → Fin (2 * C + 1)) := fun m i =>
          ⟨Int.toNat (pref m i + (C : ℤ)), by
            have hab := abs_le.mp (hpref_bd m i)
            have h0 : 0 ≤ pref m i + (C : ℤ) := by linarith
            have hup : pref m i + (C : ℤ) < ((2 * C + 1 : ℕ) : ℤ) := by push_cast; linarith
            exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h0]; exact hup)⟩
        have hcard : Fintype.card (Fin d → Fin (2 * C + 1)) <
            Fintype.card (Fin (vs.length + 1)) := by
          simp only [Fintype.card_fun, Fintype.card_fin]
          exact Nat.lt_succ_of_le hge
        obtain ⟨m₁, m₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt boxMap hcard
        have hm_ord : m₁.val < m₂.val ∨ m₂.val < m₁.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
        have hpair : ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ t₂ ≤ vs.length ∧
            ∀ i : Fin d, ((π.take t₁).map (fun r => a r i)).sum =
              ((π.take t₂).map (fun r => a r i)).sum := by
          have heq_pref : ∀ i : Fin d, pref m₁ i = pref m₂ i := by
            intro i
            have hfeq := congrArg Fin.val (congrFun hbox i)
            have hm1 := (abs_le.mp (hpref_bd m₁ i)).1
            have hm2 := (abs_le.mp (hpref_bd m₂ i)).1
            have hcast := congrArg (fun n : ℕ => (n : ℤ)) hfeq
            dsimp only [boxMap] at hcast
            rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)] at hcast
            linarith
          rcases hm_ord with h12 | h21
          · exact ⟨m₁.val, m₂.val, h12, Nat.le_of_lt_succ m₂.isLt, heq_pref⟩
          · exact ⟨m₂.val, m₁.val, h21, Nat.le_of_lt_succ m₁.isLt, fun i => (heq_pref i).symm⟩
        rcases hpair with ⟨t₁, t₂, ht₁₂, ht₂, hsum_eq⟩
        let π' := π.take t₁ ++ π.drop t₂
        let vs₁ := π'.map a
        have hvs₁_mem : ∀ v ∈ vs₁, v ∈ vs := by
          intro v hv
          rcases List.mem_map.mp hv with ⟨r, _, rfl⟩
          exact List.getElem_mem ..
        have hvs₁_len : vs₁.length < n := by
          rw [← hlen]
          simp only [vs₁, π', List.length_map, List.length_append, List.length_take,
            List.length_drop, hπ_len]
          omega
        have hvs₁_M : ∀ v ∈ vs₁, ∀ i : Fin d, |v i| ≤ (M₀ : ℤ) :=
          fun v hv i => hvsM v (hvs₁_mem v hv) i
        have hvs₁_sum : ∀ i : Fin d, (vs₁.map (· i)).sum = b i := by
          intro i
          have hsplit : π = π.take t₁ ++ (π.take t₂).drop t₁ ++ π.drop t₂ := by
            have htake_ab : (π.take t₂).take t₁ = π.take t₁ := by
              rw [List.take_take, min_eq_left (le_of_lt ht₁₂)]
            have h1 : π.take t₂ = π.take t₁ ++ (π.take t₂).drop t₁ := by
              simpa [htake_ab] using (List.take_append_drop t₁ (π.take t₂)).symm
            rw [← h1, List.take_append_drop]
          have hmid_zero : (((π.take t₂).drop t₁).map (fun r => a r i)).sum = 0 := by
            have h1 : π.take t₂ = π.take t₁ ++ (π.take t₂).drop t₁ := by
              have htake_ab : (π.take t₂).take t₁ = π.take t₁ := by
                rw [List.take_take, min_eq_left (le_of_lt ht₁₂)]
              simpa [htake_ab] using (List.take_append_drop t₁ (π.take t₂)).symm
            have hmap := congrArg (fun l => (l.map (fun r => a r i)).sum) h1
            simp only [List.map_append, List.sum_append] at hmap
            linarith [hsum_eq i]
          have hπ_sum : (π.map (fun r => a r i)).sum = b i := by
            rw [← hsum_a i, list_nodup_sum_map hπ_nd]
            congr 1
            ext r
            simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
            by_contra hnot
            have hsub : π.toFinset ⊂ Finset.univ :=
              Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h =>
                hnot (List.mem_toFinset.mp (h ▸ Finset.mem_univ r))⟩
            have hlt_card : π.toFinset.card < Fintype.card (Fin vs.length) :=
              Finset.card_lt_card hsub
            rw [List.toFinset_card_of_nodup hπ_nd, hπ_len, Fintype.card_fin] at hlt_card
            exact Nat.lt_irrefl _ hlt_card
          have hsplit_sum := congrArg (fun l => (l.map (fun r => a r i)).sum) hsplit
          simp only [List.map_append, List.sum_append, hmid_zero, add_zero] at hsplit_sum
          simp only [vs₁, π', List.map_append, List.sum_append, List.map_map, Function.comp_def]
          exact hsplit_sum.symm.trans hπ_sum
        obtain ⟨vs', hvs'_mem, hvs'_len, hvs'_sum⟩ :=
          ih vs₁.length hvs₁_len vs₁ rfl hvs₁_M hvs₁_sum
        exact ⟨vs', fun v hv => hvs₁_mem v (hvs'_mem v hv), hvs'_len, hvs'_sum⟩

/-! ## Section 4: Bounded-Box Cycle Extraction, Splicing, and Loop Shortening -/

/-- Agreement of two vectors on coordinate subset `S`. -/
def SStateEq {k : ℕ} (S : Finset (Fin k)) (x y : IntVec k) : Prop :=
  ∀ j ∈ S, x j = y j

/-- `VisitsS S x p y` holds when some intermediate state along `p` from `x` agrees with `y` on `S`. -/
def VisitsS {k : ℕ} (S : Finset (Fin k)) (x : IntVec k) (p : List (IntVec k))
    (y : IntVec k) : Prop :=
  ∃ r ≤ p.length, SStateEq S (execInt x (p.take r)) y

private theorem extract_loops_from_seg {k : ℕ} {S : Finset (Fin k)} {B : ℕ} (_hB : 1 ≤ B)
    {W : Finset (IntVec k)} {x : IntVec k} (seg : List (IntVec k))
    (hseg : BoundedOn S (B : ℤ) W x seg) :
    ∃ (seg' : List (IntVec k)) (cs : List (IntVec k × List (IntVec k))),
      seg'.length < B ^ S.card ∧
      BoundedOn S (B : ℤ) W x seg' ∧
      SStateEq S (execInt x seg') (execInt x seg) ∧
      (∀ yc ∈ cs, BoundedOn S (B : ℤ) W yc.1 yc.2 ∧ yc.2.length ≤ B ^ S.card ∧
        SStateEq S (execInt yc.1 yc.2) yc.1 ∧ VisitsS S x seg yc.1) ∧
      pathDelta seg =
        vecAdd (pathDelta seg') ((cs.map (fun yc => pathDelta yc.2)).foldl vecAdd 0) := by
  classical
  induction hlen : seg.length using Nat.strong_induction_on generalizing seg with
  | h m ih =>
      by_cases hlt : seg.length < B ^ S.card
      · refine ⟨seg, [], hlt, hseg, fun _ _ => rfl, fun _ h => (by cases h), ?_⟩
        funext j; simp
      · have hge : B ^ S.card ≤ seg.length := Nat.le_of_not_lt hlt
        have hpref := (boundedOn_iff_forall_prefix S (B : ℤ) W x seg).mp hseg
        have hex_rep : ∃ b : ℕ, b ≤ seg.length ∧ ∃ a < b,
            SStateEq S (execInt x (seg.take a)) (execInt x (seg.take b)) := by
          let state : Fin (seg.length + 1) → ({ j : Fin k // j ∈ S } → Fin B) :=
            fun r j => ⟨Int.toNat (execInt x (seg.take r.val) j.1), by
              have hr := hpref.2 r.val (Nat.le_of_lt_succ r.isLt) j.1 j.2
              exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hr.1]; exact hr.2)⟩
          have hcard : Fintype.card ({ j : Fin k // j ∈ S } → Fin B) <
              Fintype.card (Fin (seg.length + 1)) := by
            simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
            exact Nat.lt_succ_of_le hge
          obtain ⟨r₁, r₂, hne, hstate⟩ := Fintype.exists_ne_map_eq_of_card_lt state hcard
          have hord := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
          rcases hord with h12 | h21
          · refine ⟨r₂.val, Nat.le_of_lt_succ r₂.isLt, r₁.val, h12, fun j hj => ?_⟩
            have h0₁ := (hpref.2 r₁.val (Nat.le_of_lt_succ r₁.isLt) j hj).1
            have h0₂ := (hpref.2 r₂.val (Nat.le_of_lt_succ r₂.isLt) j hj).1
            have hfeq := congrArg Fin.val (congrFun hstate ⟨j, hj⟩)
            have hcast := congrArg (fun n : ℕ => (n : ℤ)) hfeq
            dsimp only [state] at hcast
            simpa [Int.toNat_of_nonneg h0₁, Int.toNat_of_nonneg h0₂] using hcast
          · refine ⟨r₁.val, Nat.le_of_lt_succ r₁.isLt, r₂.val, h21, fun j hj => ?_⟩
            have h0₁ := (hpref.2 r₁.val (Nat.le_of_lt_succ r₁.isLt) j hj).1
            have h0₂ := (hpref.2 r₂.val (Nat.le_of_lt_succ r₂.isLt) j hj).1
            have hfeq := congrArg Fin.val (congrFun hstate ⟨j, hj⟩)
            have hcast := congrArg (fun n : ℕ => (n : ℤ)) hfeq.symm
            dsimp only [state] at hcast
            simpa [Int.toNat_of_nonneg h0₂, Int.toNat_of_nonneg h0₁] using hcast
        let b0 := Nat.find hex_rep
        have hb0_spec := Nat.find_spec hex_rep
        have hb0_le : b0 ≤ seg.length := hb0_spec.1
        obtain ⟨a0, ha0b0, heq_ab⟩ := hb0_spec.2
        have hb0_bd : b0 ≤ B ^ S.card := by
          by_contra hgt_N
          have hN_lt : B ^ S.card < b0 := Nat.lt_of_not_ge hgt_N
          let state0 : Fin b0 → ({ j : Fin k // j ∈ S } → Fin B) :=
            fun r j => ⟨Int.toNat (execInt x (seg.take r.val) j.1), by
              have hr := hpref.2 r.val (le_trans (le_of_lt r.isLt) hb0_le) j.1 j.2
              exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hr.1]; exact hr.2)⟩
          have hcard0 : Fintype.card ({ j : Fin k // j ∈ S } → Fin B) <
              Fintype.card (Fin b0) := by
            simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
            exact hN_lt
          obtain ⟨r₁, r₂, hne0, hstate0⟩ := Fintype.exists_ne_map_eq_of_card_lt state0 hcard0
          rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne0) with h12 | h21
          · refine Nat.find_min hex_rep r₂.isLt
              ⟨le_trans (le_of_lt r₂.isLt) hb0_le, r₁.val, h12, fun j hj => ?_⟩
            have h0₁ := (hpref.2 r₁.val (le_trans (le_of_lt r₁.isLt) hb0_le) j hj).1
            have h0₂ := (hpref.2 r₂.val (le_trans (le_of_lt r₂.isLt) hb0_le) j hj).1
            have hfeq := congrArg Fin.val (congrFun hstate0 ⟨j, hj⟩)
            have hcast := congrArg (fun n : ℕ => (n : ℤ)) hfeq
            dsimp only [state0] at hcast
            simpa [Int.toNat_of_nonneg h0₁, Int.toNat_of_nonneg h0₂] using hcast
          · refine Nat.find_min hex_rep r₁.isLt
              ⟨le_trans (le_of_lt r₁.isLt) hb0_le, r₂.val, h21, fun j hj => ?_⟩
            have h0₁ := (hpref.2 r₁.val (le_trans (le_of_lt r₁.isLt) hb0_le) j hj).1
            have h0₂ := (hpref.2 r₂.val (le_trans (le_of_lt r₂.isLt) hb0_le) j hj).1
            have hfeq := congrArg Fin.val (congrFun hstate0 ⟨j, hj⟩)
            have hcast := congrArg (fun n : ℕ => (n : ℤ)) hfeq.symm
            dsimp only [state0] at hcast
            simpa [Int.toNat_of_nonneg h0₂, Int.toNat_of_nonneg h0₁] using hcast
        let cyc := (seg.take b0).drop a0
        let y_c := execInt x (seg.take a0)
        let seg_next := seg.take a0 ++ seg.drop b0
        have hbd_next := boundedOn_excise_loop hseg (le_of_lt ha0b0) hb0_le heq_ab
        have hval_exc := validOn_excise_loop (validOn_of_boundedOn hseg) (le_of_lt ha0b0) hb0_le heq_ab
        have hlen_lt : seg_next.length < m := by
          have h1 : seg_next.length = seg.length - (b0 - a0) := hval_exc.2.1
          rw [h1, hlen]; omega
        obtain ⟨seg', cs', hlen', hbd', hend', hcs', hdelta'⟩ := ih _ hlen_lt seg_next hbd_next rfl
        have hsplit_b : seg = seg.take b0 ++ seg.drop b0 := (List.take_append_drop b0 seg).symm
        have htake_ab : (seg.take b0).take a0 = seg.take a0 := by
          rw [List.take_take, min_eq_left (le_of_lt ha0b0)]
        have hsplit_a : seg.take b0 = seg.take a0 ++ cyc := by
          simpa [htake_ab, cyc] using (List.take_append_drop a0 (seg.take b0)).symm
        have hcyc_bd : BoundedOn S (B : ℤ) W y_c cyc := by
          have h1 := (boundedOn_append_iff.mp (hsplit_b ▸ hseg)).1
          rw [hsplit_a] at h1
          exact (boundedOn_append_iff.mp h1).2
        have hcyc_len : cyc.length ≤ B ^ S.card := by
          simp only [cyc, List.length_drop, List.length_take_of_le hb0_le]
          omega
        have hcyc_loop : SStateEq S (execInt y_c cyc) y_c := by
          intro j hj
          dsimp only [y_c]
          rw [← execInt_append, ← hsplit_a]
          exact (heq_ab j hj).symm
        have hvis_yc : VisitsS S x seg y_c :=
          ⟨a0, le_trans (le_of_lt ha0b0) hb0_le, fun _ _ => rfl⟩
        have hvis_transfer : ∀ z, VisitsS S x seg_next z → VisitsS S x seg z := by
          intro z ⟨r, hr, hz⟩
          by_cases hra : r ≤ a0
          · refine ⟨r, le_trans hra (le_trans (le_of_lt ha0b0) hb0_le), fun j hj => ?_⟩
            have htk : seg_next.take r = seg.take r := by
              rw [List.take_append_of_le_length (by simp [List.length_take_of_le
                (le_trans (le_of_lt ha0b0) hb0_le), hra])]
              rw [List.take_take, min_eq_left hra]
            rw [← htk]; exact hz j hj
          · have hlt_a : a0 < r := Nat.lt_of_not_ge hra
            let r_seg := r - a0 + b0
            have htake_a_len : (seg.take a0).length = a0 :=
              List.length_take_of_le (le_trans (le_of_lt ha0b0) hb0_le)
            have hr_seg_le : r_seg ≤ seg.length := by
              have hlen_next : seg_next.length = a0 + (seg.length - b0) := by
                simp [seg_next, htake_a_len]
              omega
            refine ⟨r_seg, hr_seg_le, fun j hj => ?_⟩
            have htk_next : seg_next.take r = seg.take a0 ++ (seg.drop b0).take (r - a0) := by
              rw [List.take_append, List.take_of_length_le (by rw [htake_a_len]; omega), htake_a_len]
            have htk_seg : seg.take r_seg = seg.take b0 ++ (seg.drop b0).take (r - a0) := by
              conv_lhs => rw [hsplit_b]
              have htake_b_len : (seg.take b0).length = b0 := List.length_take_of_le hb0_le
              rw [List.take_append, List.take_of_length_le (by rw [htake_b_len]; omega),
                htake_b_len]
              congr 2; omega
            rw [htk_seg, execInt_append, execInt_coord_eq_of_eq (heq_ab j hj).symm]
            rw [← execInt_append, ← htk_next]
            exact hz j hj
        refine ⟨seg', (y_c, cyc) :: cs', hlen', hbd', fun j hj => (hend' j hj).trans
          (hval_exc.2.2 j hj), ?_, ?_⟩
        · intro yc hyc
          rcases List.mem_cons.mp hyc with rfl | hyc'
          · exact ⟨hcyc_bd, hcyc_len, hcyc_loop, hvis_yc⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hcs' yc hyc'
            exact ⟨h1, h2, h3, hvis_transfer _ h4⟩
        · have hdelta_seg : pathDelta seg = vecAdd (pathDelta seg_next) (pathDelta cyc) := by
            have hd1 : pathDelta seg = vecAdd (pathDelta (seg.take b0)) (pathDelta (seg.drop b0)) := by
              conv_lhs => rw [hsplit_b, pathDelta_append]
            have hd2 : pathDelta (seg.take b0) = vecAdd (pathDelta (seg.take a0)) (pathDelta cyc) := by
              conv_lhs => rw [hsplit_a, pathDelta_append]
            have hd3 : pathDelta seg_next =
                vecAdd (pathDelta (seg.take a0)) (pathDelta (seg.drop b0)) :=
              pathDelta_append _ _
            rw [hd1, hd2, hd3]
            funext j; simp only [vecAdd_apply]; omega
          rw [hdelta_seg, hdelta']
          simp only [List.map_cons, List.foldl_cons]
          have hfold_shift : ∀ (l : List (IntVec k)) (z : IntVec k),
              l.foldl vecAdd z = vecAdd z (l.foldl vecAdd 0) := by
            intro l z
            induction l generalizing z with
            | nil => funext j; simp
            | cons u l ihl =>
                simp only [List.foldl_cons]
                rw [ihl, ihl (vecAdd 0 u)]
                funext j; simp only [vecAdd_apply, Pi.zero_apply]; omega
          rw [hfold_shift _ (vecAdd 0 (pathDelta cyc))]
          funext j; simp only [vecAdd_apply, Pi.zero_apply]; omega

private theorem splice_one_bounded {k : ℕ} {S : Finset (Fin k)} {B : ℤ} {W : Finset (IntVec k)}
    {x y : IntVec k} {p c : List (IntVec k)}
    (hp : BoundedOn S B W x p) (hc : BoundedOn S B W y c)
    (hcloop : SStateEq S (execInt y c) y) (hvis : VisitsS S x p y) :
    ∃ p' : List (IntVec k),
      p'.length = p.length + c.length ∧
      BoundedOn S B W x p' ∧
      pathDelta p' = vecAdd (pathDelta p) (pathDelta c) ∧
      (∀ z, VisitsS S x p z → VisitsS S x p' z) := by
  obtain ⟨r, hr, hy⟩ := hvis
  let p' := p.take r ++ c ++ p.drop r
  have hsplit : p = p.take r ++ p.drop r := (List.take_append_drop r p).symm
  obtain ⟨hp1, hp2⟩ := boundedOn_append_iff.mp (hsplit ▸ hp)
  have hc_bd : BoundedOn S B W (execInt x (p.take r)) c := by
    rw [boundedOn_iff_forall_prefix] at hc ⊢
    refine ⟨hc.1, fun s hs j hj => ?_⟩
    rw [execInt_coord_eq_of_eq (hy j hj)]
    exact hc.2 s hs j hj
  have hloop_x : ∀ j ∈ S, execInt (execInt x (p.take r)) c j = execInt x (p.take r) j := by
    intro j hj
    rw [execInt_coord_eq_of_eq (hy j hj)]
    exact (hcloop j hj).trans (hy j hj).symm
  have hp2_bd : BoundedOn S B W (execInt (execInt x (p.take r)) c) (p.drop r) := by
    rw [boundedOn_iff_forall_prefix] at hp2 ⊢
    refine ⟨hp2.1, fun s hs j hj => ?_⟩
    rw [execInt_coord_eq_of_eq (hloop_x j hj)]
    exact hp2.2 s hs j hj
  have hp'_bd : BoundedOn S B W x p' := by
    dsimp only [p']
    rw [List.append_assoc, boundedOn_append_iff]
    exact ⟨hp1, boundedOn_append_iff.mpr ⟨hc_bd, hp2_bd⟩⟩
  have htake_len : (p.take r).length = r := List.length_take_of_le hr
  refine ⟨p', ?_, hp'_bd, ?_, ?_⟩
  · simp only [p', List.length_append, htake_len, List.length_drop]; omega
  · have hd_orig : pathDelta p = vecAdd (pathDelta (p.take r)) (pathDelta (p.drop r)) := by
      conv_lhs => rw [hsplit, pathDelta_append]
    simp only [p', pathDelta_append, hd_orig]
    funext j; simp only [vecAdd_apply]; omega
  · intro z ⟨s, hs, hzs⟩
    by_cases hsr : s ≤ r
    · refine ⟨s, by simp only [p', List.length_append, htake_len, List.length_drop]; omega,
        fun j hj => ?_⟩
      have htk : p'.take s = p.take s := by
        dsimp only [p']
        rw [List.append_assoc, List.take_append_of_le_length (by rw [htake_len]; exact hsr)]
        rw [List.take_take, min_eq_left hsr]
      rw [htk]; exact hzs j hj
    · have hrs : r < s := Nat.lt_of_not_ge hsr
      let s' := s + c.length
      have hs'_le : s' ≤ p'.length := by
        simp only [p', s', List.length_append, htake_len, List.length_drop]; omega
      refine ⟨s', hs'_le, fun j hj => ?_⟩
      have htk' : p'.take s' = (p.take r ++ c) ++ (p.drop r).take (s - r) := by
        dsimp only [p', s']
        have hrc_len : (p.take r ++ c).length = r + c.length := by
          rw [List.length_append, htake_len]
        rw [List.take_append, List.take_of_length_le (by rw [hrc_len]; omega), hrc_len]
        congr 2; omega
      have htk_p : p.take s = p.take r ++ (p.drop r).take (s - r) := by
        conv_lhs => rw [hsplit]
        rw [List.take_append, List.take_of_length_le (by rw [htake_len]; omega), htake_len]
      rw [htk', execInt_append, execInt_append, execInt_coord_eq_of_eq (hloop_x j hj)]
      rw [← execInt_append, ← htk_p]
      exact hzs j hj

private theorem splice_list_bounded {k : ℕ} {S : Finset (Fin k)} {B : ℤ} {W : Finset (IntVec k)}
    {x : IntVec k} (p₀ : List (IntVec k)) (hp₀ : BoundedOn S B W x p₀)
    (cs : List (IntVec k × List (IntVec k)))
    (hcs : ∀ yc ∈ cs, BoundedOn S B W yc.1 yc.2 ∧ SStateEq S (execInt yc.1 yc.2) yc.1 ∧
      VisitsS S x p₀ yc.1) :
    ∃ q : List (IntVec k),
      q.length = p₀.length + (cs.map (fun yc => yc.2.length)).sum ∧
      BoundedOn S B W x q ∧
      pathDelta q = vecAdd (pathDelta p₀) ((cs.map (fun yc => pathDelta yc.2)).foldl vecAdd 0) ∧
      (∀ z, VisitsS S x p₀ z → VisitsS S x q z) := by
  induction cs with
  | nil =>
      refine ⟨p₀, by simp, hp₀, ?_, fun _ hz => hz⟩
      funext j; simp
  | cons yc cs ih =>
      have hyc := hcs yc (List.mem_cons_self ..)
      have hcs' : ∀ u ∈ cs, BoundedOn S B W u.1 u.2 ∧ SStateEq S (execInt u.1 u.2) u.1 ∧
          VisitsS S x p₀ u.1 := fun u hu => hcs u (List.mem_cons_of_mem _ hu)
      obtain ⟨q₀, hlen₀, hbd₀, hdelta₀, hvis₀⟩ := ih hcs'
      obtain ⟨q₁, hlen₁, hbd₁, hdelta₁, hvis₁⟩ :=
        splice_one_bounded hbd₀ hyc.1 hyc.2.1 (hvis₀ yc.1 hyc.2.2)
      refine ⟨q₁, ?_, hbd₁, ?_, fun z hz => hvis₁ z (hvis₀ z hz)⟩
      · simp only [List.map_cons, List.sum_cons, hlen₁, hlen₀]; omega
      · rw [hdelta₁, hdelta₀]
        simp only [List.map_cons, List.foldl_cons]
        have hfold_shift : ∀ (l : List (IntVec k)) (z : IntVec k),
            l.foldl vecAdd z = vecAdd z (l.foldl vecAdd 0) := by
          intro l z
          induction l generalizing z with
          | nil => funext j; simp
          | cons u l ihl =>
              simp only [List.foldl_cons]
              rw [ihl, ihl (vecAdd 0 u)]
              funext j; simp only [vecAdd_apply, Pi.zero_apply]; omega
        rw [hfold_shift _ (vecAdd 0 (pathDelta yc.2))]
        funext j; simp only [vecAdd_apply, Pi.zero_apply]; omega

/-- Polynomial-in-`N` cycle-compression step function `N^2 + N * (2 * (k * (R * N + 1) + R * N^2 + 1) + 1)^k`. -/
def rackoffBoundCycleStep (k R N : ℕ) : ℕ :=
  N ^ 2 + N * (2 * (k * (R * N + 1) + R * N ^ 2 + 1) + 1) ^ k

private theorem segment_decompose_bounded {k : ℕ} {S : Finset (Fin k)} {B : ℕ} (hB : 1 ≤ B)
    {W : Finset (IntVec k)} {x : IntVec k} (p : List (IntVec k))
    (hp : BoundedOn S (B : ℤ) W x p) :
    ∀ ls : List ℕ, (hls : ls ≠ []) → ls.Pairwise (· < ·) →
      (∀ t ∈ ls, t ≤ p.length) →
    ∃ (p₀ : List (IntVec k)) (cs : List (IntVec k × List (IntVec k))),
      p₀.length ≤ (ls.length - 1) * B ^ S.card ∧
      BoundedOn S (B : ℤ) W (execInt x (p.take (ls.head hls))) p₀ ∧
      SStateEq S (execInt (execInt x (p.take (ls.head hls))) p₀)
        (execInt x (p.take (ls.getLast hls))) ∧
      (∀ t ∈ ls, VisitsS S (execInt x (p.take (ls.head hls))) p₀ (execInt x (p.take t))) ∧
      (∀ yc ∈ cs, BoundedOn S (B : ℤ) W yc.1 yc.2 ∧ yc.2.length ≤ B ^ S.card ∧
        SStateEq S (execInt yc.1 yc.2) yc.1 ∧
        ∃ r ≤ p.length, SStateEq S (execInt x (p.take r)) yc.1) ∧
      pathDelta ((p.take (ls.getLast hls)).drop (ls.head hls)) =
        vecAdd (pathDelta p₀) ((cs.map (fun yc => pathDelta yc.2)).foldl vecAdd 0) := by
  classical
  intro ls hls hchain hle
  cases ls with
  | nil => exact absurd rfl hls
  | cons t₀ rest =>
      induction rest generalizing t₀ with
      | nil =>
          refine ⟨[], [], by simp, ?_, fun _ _ => rfl, fun t ht => ?_, fun _ h => (by cases h), ?_⟩
          · have hp_pref := (boundedOn_iff_forall_prefix S (B : ℤ) W x p).mp hp
            rw [boundedOn_iff_forall_prefix]
            refine ⟨fun _ h => (by cases h), fun r hr j hj => ?_⟩
            have hr0 : r = 0 := Nat.le_zero.mp hr
            subst hr0
            simpa using hp_pref.2 t₀ (hle t₀ (List.mem_cons_self ..)) j hj
          · rcases List.mem_singleton.mp ht with rfl
            exact ⟨0, le_refl 0, fun _ _ => rfl⟩
          · funext j
            simp [List.drop_eq_nil_of_le (le_of_eq (List.length_take_of_le (hle t₀
              (List.mem_cons_self ..)))), pathDelta]
      | cons t₁ tail ih =>
          have hlt01 : t₀ < t₁ := (List.pairwise_cons.mp hchain).1 t₁ (List.mem_cons_self ..)
          have hchain_tail : (t₁ :: tail).Pairwise (· < ·) := (List.pairwise_cons.mp hchain).2
          have hle_tail : ∀ t ∈ (t₁ :: tail), t ≤ p.length := fun t ht =>
            hle t (List.mem_cons_of_mem _ ht)
          have ht₀ : t₀ ≤ p.length := hle t₀ (List.mem_cons_self ..)
          have ht₁ : t₁ ≤ p.length := hle t₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          let seg := (p.take t₁).drop t₀
          have hseg_bd : BoundedOn S (B : ℤ) W (execInt x (p.take t₀)) seg := by
            have hp_t₁ : BoundedOn S (B : ℤ) W x (p.take t₁) := by
              have hsp : p = p.take t₁ ++ p.drop t₁ := (List.take_append_drop t₁ p).symm
              exact (boundedOn_append_iff.mp (hsp ▸ hp)).1
            have htake_ab : (p.take t₁).take t₀ = p.take t₀ := by
              rw [List.take_take, min_eq_left (le_of_lt hlt01)]
            have hsp1 : p.take t₁ = p.take t₀ ++ seg := by
              simpa [htake_ab, seg] using (List.take_append_drop t₀ (p.take t₁)).symm
            exact (boundedOn_append_iff.mp (hsp1 ▸ hp_t₁)).2
          obtain ⟨seg', cs₁, hseg'_len, hseg'_bd, hseg'_end, hcs₁, hseg'_delta⟩ :=
            extract_loops_from_seg hB seg hseg_bd
          obtain ⟨p₀_t, cs_t, hp₀t_len, hp₀t_bd, hp₀t_end, hvis_t, hcs_t, hp₀t_delta⟩ :=
            ih t₁ (List.cons_ne_nil _ _) hchain_tail hle_tail
          have htake_ab : (p.take t₁).take t₀ = p.take t₀ := by
            rw [List.take_take, min_eq_left (le_of_lt hlt01)]
          have hsp1 : p.take t₁ = p.take t₀ ++ seg := by
            simpa [htake_ab, seg] using (List.take_append_drop t₀ (p.take t₁)).symm
          have hseg_end_eq : execInt (execInt x (p.take t₀)) seg = execInt x (p.take t₁) := by
            rw [← execInt_append, ← hsp1]
          have hseg'_end_t1 : SStateEq S (execInt (execInt x (p.take t₀)) seg')
              (execInt x (p.take t₁)) :=
            fun j hj => (hseg'_end j hj).trans (congrFun hseg_end_eq j)
          have hp₀t_bd' : BoundedOn S (B : ℤ) W (execInt (execInt x (p.take t₀)) seg') p₀_t := by
            rw [boundedOn_iff_forall_prefix] at hp₀t_bd ⊢
            refine ⟨hp₀t_bd.1, fun r hr j hj => ?_⟩
            rw [execInt_coord_eq_of_eq (hseg'_end_t1 j hj)]
            exact hp₀t_bd.2 r hr j hj
          let last := (t₁ :: tail).getLast (List.cons_ne_nil _ _)
          have hlast_eq : (t₀ :: t₁ :: tail).getLast (List.cons_ne_nil _ _) = last := rfl
          refine ⟨seg' ++ p₀_t, cs₁ ++ cs_t, ?_,
            boundedOn_append_iff.mpr ⟨hseg'_bd, hp₀t_bd'⟩, ?_, ?_, ?_, ?_⟩
          · rw [List.length_append]
            have hlen_sub : ((t₀ :: t₁ :: tail).length - 1) = 1 + ((t₁ :: tail).length - 1) := by
              simp; omega
            rw [hlen_sub, Nat.add_mul, Nat.one_mul]
            exact Nat.add_le_add (le_of_lt hseg'_len) hp₀t_len
          · intro j hj
            dsimp only [List.head_cons]
            rw [hlast_eq, execInt_append, execInt_coord_eq_of_eq (hseg'_end_t1 j hj)]
            exact hp₀t_end j hj
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact ⟨0, Nat.zero_le _, fun _ _ => rfl⟩
            · obtain ⟨r, hr, hzr⟩ := hvis_t t ht'
              refine ⟨seg'.length + r, by rw [List.length_append]; omega, fun j hj => ?_⟩
              have htk : (seg' ++ p₀_t).take (seg'.length + r) = seg' ++ p₀_t.take r := by
                rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
                simp
              dsimp only [List.head_cons]
              rw [htk, execInt_append, execInt_coord_eq_of_eq (hseg'_end_t1 j hj)]
              exact hzr j hj
          · intro yc hyc
            rcases List.mem_append.mp hyc with hyc1 | hyct
            · obtain ⟨h1, h2, h3, r, hr, hvis⟩ := hcs₁ yc hyc1
              refine ⟨h1, h2, h3, t₀ + r, ?_, fun j hj => ?_⟩
              · have hseg_len : seg.length = t₁ - t₀ := by
                  simp [seg, List.length_drop, List.length_take_of_le ht₁]
                omega
              · have htake_seg : p.take (t₀ + r) = p.take t₀ ++ seg.take r := by
                  have hsub_take : p.take (t₀ + r) = (p.take t₁).take (t₀ + r) := by
                    have hseg_len : seg.length = t₁ - t₀ := by
                      simp [seg, List.length_drop, List.length_take_of_le ht₁]
                    rw [List.take_take, min_eq_left (by omega)]
                  rw [hsub_take]
                  conv_lhs => rw [hsp1]
                  have htake0_len : (p.take t₀).length = t₀ := List.length_take_of_le ht₀
                  rw [List.take_append, List.take_of_length_le (by rw [htake0_len]; omega),
                    htake0_len]
                  simp
                rw [htake_seg, execInt_append]
                exact hvis j hj
            · exact hcs_t yc hyct
          · dsimp only [List.head_cons]
            rw [hlast_eq]
            have hlast_ge : t₁ ≤ last := by
              have hmem : last ∈ t₁ :: tail := List.getLast_mem _
              rcases List.mem_cons.mp hmem with heq | hmem_tail
              · exact le_of_eq heq.symm
              · exact le_of_lt ((List.pairwise_cons.mp hchain_tail).1 last hmem_tail)
            have hdrop_split : (p.take last).drop t₀ = seg ++ (p.take last).drop t₁ := by
              have htk1 : (p.take last).take t₁ = p.take t₁ := by
                rw [List.take_take, min_eq_left hlast_ge]
              have htk0 : (p.take last).take t₀ = p.take t₀ := by
                rw [List.take_take, min_eq_left (le_trans (le_of_lt hlt01) hlast_ge)]
              have hsp_last : p.take last = p.take t₁ ++ (p.take last).drop t₁ := by
                simpa [htk1] using (List.take_append_drop t₁ (p.take last)).symm
              have hsp_t0 : p.take last = p.take t₀ ++ (p.take last).drop t₀ := by
                simpa [htk0] using (List.take_append_drop t₀ (p.take last)).symm
              have hcomb : p.take t₀ ++ (p.take last).drop t₀ =
                  p.take t₀ ++ (seg ++ (p.take last).drop t₁) := by
                conv_lhs => rw [← hsp_t0, hsp_last, hsp1, List.append_assoc]
              exact List.append_cancel_left hcomb
            have hp₀t_delta' : pathDelta ((p.take last).drop t₁) =
                vecAdd (pathDelta p₀_t) ((cs_t.map (fun yc => pathDelta yc.2)).foldl vecAdd 0) := by
              simpa only [List.head_cons, last] using hp₀t_delta
            rw [hdrop_split, pathDelta_append, hseg'_delta, hp₀t_delta', pathDelta_append]
            simp only [List.map_append, List.foldl_append]
            have hfold_shift : ∀ (l : List (IntVec k)) (z : IntVec k),
                l.foldl vecAdd z = vecAdd z (l.foldl vecAdd 0) := by
              intro l z
              induction l generalizing z with
              | nil => funext j; simp
              | cons u l ihl =>
                  simp only [List.foldl_cons]
                  rw [ihl, ihl (vecAdd 0 u)]
                  funext j; simp only [vecAdd_apply, Pi.zero_apply]; omega
            rw [hfold_shift (cs_t.map _) ((cs₁.map _).foldl vecAdd 0)]
            funext j; simp only [vecAdd_apply]; omega

/-- **Bounded-Box Self-Covering Loop Shortening (`decompose_and_shorten_bounded_loop`):**
any `BoundedOn S B W x p` loop with `pathDelta p ≥ 0` and `1 ≤ pathDelta p j_pos` compresses to a
nonempty `BoundedOn S B W x q` loop satisfying `pathDelta q ≥ 0`, `1 ≤ pathDelta q j_pos`, and
`q.length ≤ rackoffBoundCycleStep k R (B ^ S.card)`. -/
theorem decompose_and_shorten_bounded_loop {k : ℕ} {S : Finset (Fin k)} {B R : ℕ}
    (hB : 1 ≤ B) (_hR1 : 1 ≤ R) {W : Finset (IntVec k)} (hR : maxStep W ≤ R)
    {x : IntVec k} {p : List (IntVec k)} (hp : BoundedOn S (B : ℤ) W x p)
    (hpos : ∀ j : Fin k, 0 ≤ pathDelta p j) (j_pos : Fin k) (hjpos : 1 ≤ pathDelta p j_pos) :
    ∃ q : List (IntVec k), q ≠ [] ∧ q.length ≤ rackoffBoundCycleStep k R (B ^ S.card) ∧
      BoundedOn S (B : ℤ) W x q ∧ (∀ j : Fin k, 0 ≤ pathDelta q j) ∧
      1 ≤ pathDelta q j_pos := by
  classical
  let N := B ^ S.card
  let firstPos : Finset ℕ := (Finset.range (p.length + 1)).filter fun r =>
    r = p.length ∨ ∀ r' < r, ¬ SStateEq S (execInt x (p.take r')) (execInt x (p.take r))
  have hp_ne : p ≠ [] := by
    intro hnil
    subst hnil
    simp [pathDelta] at hjpos
  have h0_mem : 0 ∈ firstPos := by
    simp only [firstPos, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and]
    exact Or.inr fun r' hr' => (Nat.not_lt_zero r' hr').elim
  have hlen_mem : p.length ∈ firstPos := by
    simp [firstPos]
  let ts : List ℕ := (List.range (p.length + 1)).filter (fun r => decide (r ∈ firstPos))
  have hts_mem : ∀ r : ℕ, r ∈ ts ↔ r ∈ firstPos := by
    intro r
    simp only [ts, List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hr
    exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hts_ne : ts ≠ [] := by
    intro hnil
    have h0 := (hts_mem 0).mpr h0_mem
    rw [hnil] at h0
    cases h0
  have hts_nd : ts.Nodup := List.nodup_range.filter _
  have hts_chain : ts.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hts_le : ∀ t ∈ ts, t ≤ p.length := by
    intro t ht
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ((hts_mem t).mp ht)).1)
  have hts_head : ts.head hts_ne = 0 := by
    have h0_in : 0 ∈ ts := (hts_mem 0).mpr h0_mem
    have hle0 : ts.head hts_ne ≤ 0 := by
      rcases List.mem_iff_getElem.mp h0_in with ⟨idx, hidx, hval⟩
      cases idx with
      | zero => exact le_of_eq (by simpa [List.head_eq_getElem] using hval)
      | succ i =>
          have hlt := List.pairwise_iff_getElem.mp hts_chain 0 (i + 1)
            (List.length_pos_of_ne_nil hts_ne) hidx (Nat.zero_lt_succ i)
          rw [← List.head_eq_getElem hts_ne, hval] at hlt
          exact False.elim (Nat.not_lt_zero _ hlt)
    exact Nat.le_zero.mp hle0
  have hts_last : ts.getLast hts_ne = p.length := by
    have hlen_in : p.length ∈ ts := (hts_mem p.length).mpr hlen_mem
    have hle_last := hts_le _ (List.getLast_mem hts_ne)
    rcases List.mem_iff_getElem.mp hlen_in with ⟨idx, hidx, hval⟩
    by_cases hlast_idx : idx = ts.length - 1
    · subst hlast_idx
      exact (List.getLast_eq_getElem hts_ne).trans hval
    · have hlt_last : idx < ts.length - 1 := by omega
      have hlt := List.pairwise_iff_getElem.mp hts_chain idx (ts.length - 1) hidx
        (Nat.sub_lt (List.length_pos_of_ne_nil hts_ne) zero_lt_one) hlt_last
      rw [hval, ← List.getLast_eq_getElem hts_ne] at hlt
      omega
  have hts_card_le : ts.length ≤ N + 1 := by
    have hsub_fin : ts.toFinset ⊆ firstPos := by
      intro r hr
      exact (hts_mem r).mp (List.mem_toFinset.mp hr)
    have hlen_fin : ts.length ≤ firstPos.card := by
      rw [← List.toFinset_card_of_nodup hts_nd]
      exact Finset.card_le_card hsub_fin
    let pureFirst := firstPos.erase p.length
    have hpure_card : pureFirst.card ≤ N := by
      have hp_pref := (boundedOn_iff_forall_prefix S (B : ℤ) W x p).mp hp
      let proj : { r : ℕ // r ∈ pureFirst } → ({ j : Fin k // j ∈ S } → Fin B) :=
        fun r j => ⟨Int.toNat (execInt x (p.take r.1) j.1), by
          have hr_le : r.1 ≤ p.length :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp
              (Finset.erase_subset _ _ r.2)).1)
          have hr := hp_pref.2 r.1 hr_le j.1 j.2
          exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hr.1]; exact hr.2)⟩
      have hinj : Function.Injective proj := by
        intro r₁ r₂ heq
        by_contra hne
        have hord := Nat.lt_or_gt.mp (Subtype.coe_ne_coe.mpr hne)
        have hf1 := (Finset.mem_filter.mp (Finset.erase_subset _ _ r₁.2)).2
        have hf2 := (Finset.mem_filter.mp (Finset.erase_subset _ _ r₂.2)).2
        have hne_len1 : r₁.1 ≠ p.length := (Finset.mem_erase.mp r₁.2).1
        have hne_len2 : r₂.1 ≠ p.length := (Finset.mem_erase.mp r₂.2).1
        have heqS : SStateEq S (execInt x (p.take r₁.1)) (execInt x (p.take r₂.1)) := by
          intro j hj
          have hr₁_le : r₁.1 ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp
            (Finset.mem_filter.mp (Finset.erase_subset _ _ r₁.2)).1)
          have hr₂_le : r₂.1 ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp
            (Finset.mem_filter.mp (Finset.erase_subset _ _ r₂.2)).1)
          have h0₁ := (hp_pref.2 r₁.1 hr₁_le j hj).1
          have h0₂ := (hp_pref.2 r₂.1 hr₂_le j hj).1
          have hfeq := congrArg Fin.val (congrFun heq ⟨j, hj⟩)
          have hcast := congrArg (fun n : ℕ => (n : ℤ)) hfeq
          dsimp only [proj] at hcast
          simpa [Int.toNat_of_nonneg h0₁, Int.toNat_of_nonneg h0₂] using hcast
        rcases hord with h12 | h21
        · rcases hf2 with h | hmin
          · exact hne_len2 h
          · exact hmin r₁.1 h12 heqS
        · rcases hf1 with h | hmin
          · exact hne_len1 h
          · exact hmin r₂.1 h21 (fun j hj => (heqS j hj).symm)
      have hcard := Fintype.card_le_of_injective proj hinj
      simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hcard
    have hsub : firstPos ⊆ insert p.length pureFirst := fun r hr => by
      by_cases h : r = p.length <;> simp [pureFirst, h, hr]
    have hcard_ins := Finset.card_le_card hsub
    exact le_trans hlen_fin (le_trans hcard_ins (le_trans (Finset.card_insert_le _ _) (by omega)))
  obtain ⟨p₀, cs, hp₀_len, hp₀_bd, _, hvis_ts, hcs_prop, hp_delta⟩ :=
    segment_decompose_bounded hB p hp ts hts_ne hts_chain hts_le
  rw [hts_head, List.take_zero, execInt_nil] at hp₀_bd hvis_ts
  rw [hts_head, hts_last, List.take_of_length_le (le_refl _), List.drop_zero] at hp_delta
  have hp₀_lenN : p₀.length ≤ N ^ 2 := by
    have h1 : ts.length - 1 ≤ N := by omega
    calc p₀.length ≤ (ts.length - 1) * N := hp₀_len
      _ ≤ N * N := Nat.mul_le_mul_right N h1
      _ = N ^ 2 := by ring
  have hvis_all : ∀ r ≤ p.length, VisitsS S x p₀ (execInt x (p.take r)) := by
    intro r hr
    have hex_first : ∃ s : ℕ, SStateEq S (execInt x (p.take s)) (execInt x (p.take r)) :=
      ⟨r, fun _ _ => rfl⟩
    let s0 := Nat.find hex_first
    have hs0_spec : SStateEq S (execInt x (p.take s0)) (execInt x (p.take r)) :=
      Nat.find_spec hex_first
    have hs0_le : s0 ≤ r := Nat.find_min' hex_first (fun _ _ => rfl)
    have hs0_mem : s0 ∈ ts := by
      rw [hts_mem]
      simp only [firstPos, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, Or.inr fun r' hr' heq' => ?_⟩
      exact Nat.find_min hex_first hr' (fun j hj => (heq' j hj).trans (hs0_spec j hj))
    obtain ⟨u, hu, hu_eq⟩ := hvis_ts s0 hs0_mem
    exact ⟨u, hu, fun j hj => (hu_eq j hj).trans (hs0_spec j hj)⟩
  have hcs_vis : ∀ yc ∈ cs, BoundedOn S (B : ℤ) W yc.1 yc.2 ∧ yc.2.length ≤ N ∧
      SStateEq S (execInt yc.1 yc.2) yc.1 ∧ VisitsS S x p₀ yc.1 := by
    intro yc hyc
    obtain ⟨h1, h2, h3, r, hr, hvis_r⟩ := hcs_prop yc hyc
    obtain ⟨u, hu, hvu⟩ := hvis_all r hr
    exact ⟨h1, h2, h3, u, hu, fun j hj => (hvu j hj).trans (hvis_r j hj)⟩
  let target : Fin k → ℤ := fun j => if j = j_pos then 1 else 0
  let slack : Fin k → ℕ := fun j => Int.toNat (pathDelta p j - target j)
  let negUnit : Fin k → IntVec k := fun j i => if i = j then -1 else 0
  let slackList : List (IntVec k) :=
    (List.finRange k).flatMap (fun j => List.replicate (slack j) (negUnit j))
  let vs : List (IntVec k) := cs.map (fun yc => pathDelta yc.2) ++ slackList
  let M₀ : ℕ := R * N + 1
  have hM₀1 : 1 ≤ M₀ := by omega
  have hvs_M : ∀ v ∈ vs, ∀ i : Fin k, |v i| ≤ (M₀ : ℤ) := by
    intro v hv i
    rcases List.mem_append.mp hv with hv_cs | hv_sl
    · rcases List.mem_map.mp hv_cs with ⟨yc, hyc, rfl⟩
      have hyc_prop := hcs_vis yc hyc
      have hyc_inW : ∀ w ∈ yc.2, w ∈ W := fun w hw => mem_W_of_validOn (validOn_of_boundedOn hyc_prop.1) hw
      have habs := abs_pathDelta_le hR hyc_inW i
      have hlen_le : (yc.2.length : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr hyc_prop.2.1
      have hmul : (R : ℤ) * (yc.2.length : ℤ) ≤ (R : ℤ) * (N : ℤ) :=
        mul_le_mul_of_nonneg_left hlen_le (Int.natCast_nonneg R)
      push_cast [M₀]
      linarith
    · rcases List.mem_flatMap.mp hv_sl with ⟨j, _, hj_rep⟩
      have heq := List.eq_of_mem_replicate hj_rep
      subst heq
      dsimp only [negUnit]
      have hRN0 : (0 : ℤ) ≤ (R : ℤ) * (N : ℤ) :=
        mul_nonneg (Int.natCast_nonneg R) (Int.natCast_nonneg N)
      push_cast [M₀]
      split_ifs <;> norm_num <;> linarith
  let b : Fin k → ℤ := vecSub target (pathDelta p₀)
  have hvs_sum : ∀ i : Fin k, (vs.map (· i)).sum = b i := by
    intro i
    have hfold_eq : ∀ (l : List (IntVec k)), (l.foldl vecAdd 0) i = (l.map (· i)).sum := by
      intro l
      have hgen : ∀ z : IntVec k, (l.foldl vecAdd z) i = z i + (l.map (· i)).sum := by
        intro z
        induction l generalizing z with
        | nil => simp
        | cons u l ihl =>
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            rw [ihl (vecAdd z u)]
            simp [vecAdd_apply]; omega
      simpa using hgen 0
    have hslack_sum : (slackList.map (· i)).sum = -(slack i : ℤ) := by
      have hsum_flatMap : ∀ (l : List (Fin k)) (f : Fin k → List ℤ),
          (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
        intro l f
        induction l with
        | nil => rfl
        | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]
      dsimp only [slackList]
      rw [List.map_flatMap, hsum_flatMap (List.finRange k) (fun a => (List.replicate (slack a) (negUnit a)).map (· i))]
      have hmap : ((List.finRange k).map fun j =>
          ((List.replicate (slack j) (negUnit j)).map (· i)).sum) =
          (List.finRange k).map fun j => if j = i then -(slack j : ℤ) else 0 := by
        refine List.map_congr_left fun j _ => ?_
        have hrep : ((List.replicate (slack j) (negUnit j)).map (· i)) =
            List.replicate (slack j) (negUnit j i) := List.map_replicate
        rw [hrep, List.sum_replicate, nsmul_eq_mul]
        dsimp only [negUnit]
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
      rw [hmap]
      have hfin_sum : ∀ (l : List (Fin k)), l.Nodup → i ∈ l →
          (l.map fun j => if j = i then -(slack j : ℤ) else 0).sum = -(slack i : ℤ) := by
        intro l hnd hi_mem
        induction l with
        | nil => cases hi_mem
        | cons a l ihl =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hi_mem with rfl | hi'
            · have hnot : i ∉ l := (List.nodup_cons.mp hnd).1
              have hrest : (l.map fun j => if j = i then -(slack j : ℤ) else 0).sum = 0 := by
                clear ihl hnd hi_mem
                induction l with
                | nil => rfl
                | cons x xs ihx =>
                    have hxi : x ≠ i := fun h => hnot (h ▸ List.mem_cons_self ..)
                    simp [hxi, ihx (fun h => hnot (List.mem_cons_of_mem _ h))]
              simp [hrest]
            · have hnd' := (List.nodup_cons.mp hnd).2
              have hnot : a ≠ i := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hi')
              simp [hnot, ihl hnd' hi']
      exact hfin_sum (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i)
    have hcs_sum : ((cs.map (fun yc => pathDelta yc.2)).map (· i)).sum =
        pathDelta p i - pathDelta p₀ i := by
      rw [← hfold_eq]
      have hp_i := congrFun hp_delta i
      rw [vecAdd_apply] at hp_i
      linarith
    have hslack_nonneg : 0 ≤ pathDelta p i - target i := by
      dsimp only [target]
      split_ifs with hij
      · subst hij; linarith
      · linarith [hpos i]
    have hslack_val : (slack i : ℤ) = pathDelta p i - target i := by
      dsimp only [slack]
      exact Int.toNat_of_nonneg hslack_nonneg
    simp only [vs, List.map_append, List.sum_append, hcs_sum, hslack_sum, hslack_val,
      b, vecSub_apply]
    omega
  obtain ⟨vs', hvs'_mem, hvs'_len, hvs'_sum⟩ := integer_cone_bounded_sol hM₀1 b vs hvs_M hvs_sum
  let pickCyc (v : IntVec k) (hv : v ∈ cs.map (fun yc => pathDelta yc.2)) :
      IntVec k × List (IntVec k) :=
    Classical.choose (List.mem_map.mp hv)
  have hpick_spec (v : IntVec k) (hv : v ∈ cs.map (fun yc => pathDelta yc.2)) :
      pickCyc v hv ∈ cs ∧ pathDelta (pickCyc v hv).2 = v :=
    Classical.choose_spec (List.mem_map.mp hv)
  let pickOpt : IntVec k → Option (IntVec k × List (IntVec k)) := fun v =>
    if h : v ∈ cs.map (fun yc => pathDelta yc.2) then some (pickCyc v h) else none
  let cs' : List (IntVec k × List (IntVec k)) := vs'.filterMap pickOpt
  have hcs'_mem : ∀ yc ∈ cs', yc ∈ cs := by
    intro yc hyc
    rcases List.mem_filterMap.mp hyc with ⟨v, _, hsome⟩
    dsimp only [pickOpt] at hsome
    split_ifs at hsome with hcs_v
    cases hsome
    exact (hpick_spec v hcs_v).1
  have hcs'_len : cs'.length ≤ vs'.length := by
    dsimp only [cs']
    have haux : ∀ l : List (IntVec k), (l.filterMap pickOpt).length ≤ l.length := by
      intro l
      induction l with
      | nil => exact le_refl 0
      | cons v l ih =>
          rw [List.filterMap_cons]
          cases pickOpt v with
          | none => simp only [List.length_cons]; omega
          | some _ => simp only [List.length_cons]; omega
    exact haux vs'
  have hcs'_sum_ge : ∀ i : Fin k, b i ≤ ((cs'.map (fun yc => pathDelta yc.2)).map (· i)).sum := by
    intro i
    rw [← hvs'_sum i]
    have hgen : ∀ (l : List (IntVec k)), (∀ v ∈ l, v ∈ vs) →
        (l.map (· i)).sum ≤
          (((l.filterMap pickOpt).map (fun yc => pathDelta yc.2)).map (· i)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons v l ihl =>
          have hv_vs : v ∈ vs := hl v (List.mem_cons_self ..)
          have ih' := ihl (fun u hu => hl u (List.mem_cons_of_mem _ hu))
          rw [List.filterMap_cons]
          by_cases hcs_v : v ∈ cs.map (fun yc => pathDelta yc.2)
          · have hopt : pickOpt v = some (pickCyc v hcs_v) := by
              dsimp only [pickOpt]; simp [hcs_v]
            rw [hopt]
            simp only [List.map_cons, List.sum_cons, (hpick_spec v hcs_v).2]
            linarith
          · have hopt : pickOpt v = none := by
              dsimp only [pickOpt]; simp [hcs_v]
            rw [hopt]
            simp only [List.map_cons, List.sum_cons]
            have hv_sl : v ∈ slackList := by
              rcases List.mem_append.mp hv_vs with h | h
              · exact absurd h hcs_v
              · exact h
            have hv_le0 : v i ≤ 0 := by
              rcases List.mem_flatMap.mp hv_sl with ⟨j, _, hj_rep⟩
              have heq := List.eq_of_mem_replicate hj_rep
              subst heq
              dsimp only [negUnit]
              split_ifs <;> omega
            linarith
    exact hgen vs' (fun v hv => hvs'_mem v hv)
  obtain ⟨q, hq_len, hq_bd, hq_delta, _⟩ :=
    splice_list_bounded p₀ hp₀_bd cs'
      (fun yc hyc => let h := hcs_vis yc (hcs'_mem yc hyc); ⟨h.1, h.2.2.1, h.2.2.2⟩)
  have hq_ge_target : ∀ i : Fin k, target i ≤ pathDelta q i := by
    intro i
    have hfold_eq : ((cs'.map (fun yc => pathDelta yc.2)).foldl vecAdd 0) i =
        ((cs'.map (fun yc => pathDelta yc.2)).map (· i)).sum := by
      have hgen : ∀ (l : List (IntVec k)) (z : IntVec k),
          (l.foldl vecAdd z) i = z i + (l.map (· i)).sum := by
        intro l z
        induction l generalizing z with
        | nil => simp
        | cons u l ihl =>
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            rw [ihl (vecAdd z u)]
            simp [vecAdd_apply]; omega
      simpa using hgen (cs'.map (fun yc => pathDelta yc.2)) 0
    have hq_i := congrFun hq_delta i
    rw [vecAdd_apply, hfold_eq] at hq_i
    have hb_i := hcs'_sum_ge i
    dsimp only [b, vecSub_apply] at hb_i
    linarith
  have hq_ne : q ≠ [] := by
    intro hnil
    have h1 := hq_ge_target j_pos
    rw [hnil] at h1
    simp [pathDelta, target] at h1
  have hq_len_le : q.length ≤ rackoffBoundCycleStep k R N := by
    have hp₀_inW : ∀ w ∈ p₀, w ∈ W := fun w hw => mem_W_of_validOn (validOn_of_boundedOn hp₀_bd) hw
    have hb_sup : Finset.univ.sup (fun i : Fin k => (b i).natAbs) ≤ R * N ^ 2 + 1 := by
      rw [Finset.sup_le_iff]
      intro i _
      have habs_p₀ := abs_pathDelta_le hR hp₀_inW i
      have hlen_p₀ : (p₀.length : ℤ) ≤ (N ^ 2 : ℤ) := Int.ofNat_le.mpr hp₀_lenN
      have hmul_p₀ : (R : ℤ) * (p₀.length : ℤ) ≤ (R : ℤ) * (N ^ 2 : ℤ) :=
        mul_le_mul_of_nonneg_left hlen_p₀ (Int.natCast_nonneg R)
      have ht_bd : |target i| ≤ 1 := by
        dsimp only [target]; split_ifs <;> norm_num
      have hb_abs : |b i| ≤ ((R * N ^ 2 + 1 : ℕ) : ℤ) := by
        dsimp only [b, vecSub_apply]
        have htri : |target i - pathDelta p₀ i| ≤ |target i| + |pathDelta p₀ i| := abs_sub _ _
        push_cast
        linarith
      rw [← Int.ofNat_le, Int.natCast_natAbs]
      exact hb_abs
    have hvs'_lt_step : vs'.length <
        (2 * (k * (R * N + 1) + R * N ^ 2 + 1) + 1) ^ k := by
      refine lt_of_lt_of_le hvs'_len (Nat.pow_le_pow_left ?_ k)
      dsimp only [M₀]
      omega
    have hcs'_sum_len : (cs'.map (fun yc => yc.2.length)).sum ≤ cs'.length * N := by
      have haux : ∀ (l : List (IntVec k × List (IntVec k))),
          (∀ yc ∈ l, yc.2.length ≤ N) → (l.map (fun yc => yc.2.length)).sum ≤ l.length * N := by
        intro l hl
        induction l with
        | nil => simp
        | cons yc rest ih =>
            have h1 := hl yc (List.mem_cons_self ..)
            have h2 := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            omega
      exact haux cs' (fun yc hyc => (hcs_vis yc (hcs'_mem yc hyc)).2.1)
    have hstep_mid : N ^ 2 + cs'.length * N ≤ N ^ 2 + N * vs'.length := by
      rw [Nat.mul_comm cs'.length N]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left N hcs'_len) _
    calc q.length = p₀.length + (cs'.map (fun yc => yc.2.length)).sum := hq_len
      _ ≤ N ^ 2 + cs'.length * N := Nat.add_le_add hp₀_lenN hcs'_sum_len
      _ ≤ N ^ 2 + N * vs'.length := hstep_mid
      _ ≤ N ^ 2 + N * (2 * (k * (R * N + 1) + R * N ^ 2 + 1) + 1) ^ k :=
          Nat.add_le_add_left (Nat.mul_le_mul_left N (le_of_lt hvs'_lt_step)) _
  refine ⟨q, hq_ne, hq_len_le, hq_bd, fun j => ?_, ?_⟩
  · have h1 := hq_ge_target j
    have h0 : 0 ≤ target j := by dsimp only [target]; split_ifs <;> omega
    exact le_trans h0 h1
  · simpa [target] using hq_ge_target j_pos

/-! ## Section 5: Rackoff's Boundedness Witness Theorem (`rack78_unbounded_short_witness`) -/

/-- Rackoff's recursive witness-length bound for VAS unboundedness (`k`-dimensional VAS with
transition entry bound `R`). -/
def rackoffSelfCoverBound (k R : ℕ) : ℕ → ℕ
  | 0 => rackoffBoundCycleStep k R 1
  | i + 1 =>
      let B := R * rackoffSelfCoverBound k R i + 1
      B ^ (i + 1) + rackoffBoundCycleStep k R (B ^ (i + 1))

private theorem rackoffSelfCoverBound_pos (k R i : ℕ) : 1 ≤ rackoffSelfCoverBound k R i := by
  cases i with
  | zero =>
      simp only [rackoffSelfCoverBound, rackoffBoundCycleStep]
      omega
  | succ i =>
      simp only [rackoffSelfCoverBound, rackoffBoundCycleStep]
      have : 1 ≤ R * rackoffSelfCoverBound k R i + 1 := by omega
      have : 1 ≤ (R * rackoffSelfCoverBound k R i + 1) ^ (i + 1) := Nat.one_le_pow _ _ this
      omega

private theorem rackoffSelfCoverBound_le_cycleStep (k R i : ℕ) (hR1 : 1 ≤ R) :
    rackoffSelfCoverBound k R i ≤
      rackoffBoundCycleStep k R ((R * rackoffSelfCoverBound k R i + 1) ^ (i + 1)) := by
  let B := R * rackoffSelfCoverBound k R i + 1
  have hB_ge : rackoffSelfCoverBound k R i ≤ B := by
    have : rackoffSelfCoverBound k R i ≤ R * rackoffSelfCoverBound k R i :=
      Nat.le_mul_of_pos_left _ hR1
    omega
  have hB_pos : 1 ≤ B := by omega
  have hN_ge : B ≤ B ^ (i + 1) := Nat.le_self_pow (Nat.succ_ne_zero i) B
  have hsq : B ^ (i + 1) ≤ (B ^ (i + 1)) ^ 2 := Nat.le_self_pow (by decide) _
  have hstep_ge : (B ^ (i + 1)) ^ 2 ≤ rackoffBoundCycleStep k R (B ^ (i + 1)) := by
    simp only [rackoffBoundCycleStep]; exact Nat.le_add_right _ _
  exact le_trans hB_ge (le_trans hN_ge (le_trans hsq hstep_ge))

/-- Subset-parameterized Rackoff Boundedness Short-Witness Lemma: if `S` has cardinality `i` and
some `S`-valid self-covering witness `x₀ →* u →+ u'` (`u < u'`) exists, then one exists of total
length `≤ rackoffSelfCoverBound k R i`. -/
theorem selfCoverOn_short_witness {k : ℕ} (W : Finset (IntVec k)) {R : ℕ}
    (hR1 : 1 ≤ R) (hR : maxStep W ≤ R) :
    ∀ (i : ℕ) (S : Finset (Fin k)), S.card = i →
      ∀ (x₀ : IntVec k), (∀ j ∈ S, 0 ≤ x₀ j) →
      ∀ (p₁ p₂ : List (IntVec k)), p₂ ≠ [] → ValidOn S W x₀ (p₁ ++ p₂) →
        intVecLt (execInt x₀ p₁) (execInt x₀ (p₁ ++ p₂)) →
        ∃ q₁ q₂ : List (IntVec k), q₂ ≠ [] ∧
          q₁.length + q₂.length ≤ rackoffSelfCoverBound k R i ∧
          ValidOn S W x₀ (q₁ ++ q₂) ∧
          intVecLt (execInt x₀ q₁) (execInt x₀ (q₁ ++ q₂)) := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro S hS x₀ hx₀ p₁ p₂ hp₂_ne hv₁₂ hlt
      have hΔpos : ∀ j : Fin k, 0 ≤ pathDelta p₂ j := by
        intro j
        have hle := hlt.1 j
        rw [execInt_append, execInt_eq_add_delta (execInt x₀ p₁) p₂, vecAdd_apply] at hle
        linarith
      obtain ⟨j_pos, hjpos⟩ := hlt.2
      have hΔjpos : 1 ≤ pathDelta p₂ j_pos := by
        rw [execInt_append, execInt_eq_add_delta (execInt x₀ p₁) p₂, vecAdd_apply] at hjpos
        linarith
      cases i with
      | zero =>
          have hSempty : S = ∅ := Finset.card_eq_zero.mp hS
          subst hSempty
          have hp₂_inW : ∀ w ∈ p₂, w ∈ W := fun w hw =>
            mem_W_of_validOn (validOn_append_iff.mp hv₁₂).2 hw
          have hp₂_bd : BoundedOn ∅ ((1 : ℕ) : ℤ) W x₀ p₂ := by
            rw [boundedOn_iff_forall_prefix]
            exact ⟨hp₂_inW, fun _ _ _ hj => by cases hj⟩
          obtain ⟨q₂, hq₂_ne, hq₂_len, hq₂_bd, hq₂_pos, hq₂_jpos⟩ :=
            decompose_and_shorten_bounded_loop (B := 1) (le_refl 1) hR1 hR hp₂_bd hΔpos j_pos hΔjpos
          simp only [Finset.card_empty, pow_zero] at hq₂_len
          refine ⟨[], q₂, hq₂_ne, by simpa [rackoffSelfCoverBound] using hq₂_len,
            validOn_of_boundedOn hq₂_bd, ?_⟩
          rw [execInt_nil, List.nil_append, execInt_eq_add_delta x₀ q₂]
          exact ⟨fun j => by simp only [vecAdd_apply]; linarith [hq₂_pos j],
            j_pos, by simp only [vecAdd_apply]; linarith⟩
      | succ i =>
          let B : ℕ := R * rackoffSelfCoverBound k R i + 1
          have hB : 1 ≤ B := by omega
          let p := p₁ ++ p₂
          by_cases hhit : ∃ r : ℕ, r ≤ p.length ∧ ∃ j ∈ S,
              (B : ℤ) ≤ execInt x₀ (p.take r) j
          · let r0 := Nat.find hhit
            have hr0_spec := Nat.find_spec hhit
            have hr0_le : r0 ≤ p.length := hr0_spec.1
            obtain ⟨j₀, hj₀, hB_j₀⟩ := hr0_spec.2
            have hstrict : ∀ r < r0, ∀ j ∈ S, execInt x₀ (p.take r) j < (B : ℤ) := by
              intro r hr j hj
              by_contra hnot
              push Not at hnot
              exact Nat.find_min hhit hr ⟨le_trans (le_of_lt hr) hr0_le, j, hj, hnot⟩
            have hsplit_p : p = p.take r0 ++ p.drop r0 := (List.take_append_drop r0 p).symm
            change ValidOn S W x₀ p at hv₁₂
            obtain ⟨hp₁_pref, hp₂_drop⟩ := validOn_append_iff.mp (hsplit_p ▸ hv₁₂)
            have hstrict₁ : ∀ r < (p.take r0).length, ∀ j ∈ S,
                execInt x₀ ((p.take r0).take r) j < (B : ℤ) := by
              intro r hr j hj
              have hr_lt : r < r0 := by have := List.length_take_le r0 p; omega
              have htake_r : (p.take r0).take r = p.take r := by
                rw [List.take_take, min_eq_left (le_of_lt hr_lt)]
              simpa [htake_r] using hstrict r hr_lt j hj
            obtain ⟨pref', hpref'len, hpref'val, hpref'end⟩ :=
              shorten_prefix_until_threshold hB hp₁_pref hstrict₁
            let u := execInt x₀ pref'
            have hu_eq : ∀ j ∈ S, u j = execInt x₀ (p.take r0) j := hpref'end
            let S' := S.erase j₀
            have hS'sub : S' ⊆ S := Finset.erase_subset j₀ S
            have hS'card : S'.card = i := by rw [Finset.card_erase_of_mem hj₀, hS]; rfl
            have hu_nonneg' : ∀ j ∈ S', 0 ≤ u j := fun j hj => by
              have hval_u : ValidOn S W u (p.drop r0) := (validOn_congr_on hu_eq).mpr hp₂_drop
              cases hd : p.drop r0 with
              | nil => exact (hd ▸ hval_u) j (hS'sub hj)
              | cons w ws => exact (hd ▸ hval_u).1 j (hS'sub hj)
            have hsub_witness : ∃ s₁ s₂ : List (IntVec k), s₂ ≠ [] ∧
                ValidOn S' W u (s₁ ++ s₂) ∧ intVecLt (execInt u s₁) (execInt u (s₁ ++ s₂)) := by
              by_cases hr0_p1 : r0 ≤ p₁.length
              · let s₁ := (p₁.drop r0)
                have hp₁_take : p.take r0 = p₁.take r0 :=
                  List.take_append_of_le_length hr0_p1
                have hp_drop : p.drop r0 = s₁ ++ p₂ := by
                  dsimp only [p, s₁]
                  rw [List.drop_append_of_le_length hr0_p1]
                have hval_u : ValidOn S W u (s₁ ++ p₂) :=
                  hp_drop ▸ ((validOn_congr_on hu_eq).mpr hp₂_drop)
                refine ⟨s₁, p₂, hp₂_ne, validOn_subset hS'sub hval_u, ?_⟩
                rw [execInt_append, execInt_eq_add_delta (execInt u s₁) p₂]
                exact ⟨fun j => by simp only [vecAdd_apply]; linarith [hΔpos j],
                  j_pos, by simp only [vecAdd_apply]; linarith⟩
              · have hp1_lt : p₁.length < r0 := Nat.lt_of_not_ge hr0_p1
                let r' := r0 - p₁.length
                have hr'_pos : 0 < r' := by omega
                have hr'_le : r' ≤ p₂.length := by
                  have : p.length = p₁.length + p₂.length := List.length_append
                  omega
                let α := p₂.take r'
                let β := p₂.drop r'
                have hp₂_split : p₂ = α ++ β := (List.take_append_drop r' p₂).symm
                have hp_take_r0 : p.take r0 = p₁ ++ α := by
                  dsimp only [p, α, r']
                  rw [List.take_append, List.take_of_length_le (le_of_lt hp1_lt)]
                have hval_p12 : ValidOn S W x₀ p₁ ∧ ValidOn S W (execInt x₀ p₁) p₂ :=
                  validOn_append_iff.mp hv₁₂
                have hval_αβ : ValidOn S W (execInt x₀ p₁) α ∧
                    ValidOn S W (execInt (execInt x₀ p₁) α) β :=
                  validOn_append_iff.mp (hp₂_split ▸ hval_p12.2)
                have hval_β : ValidOn S W (execInt x₀ (p.take r0)) β := by
                  rw [hp_take_r0, execInt_append]; exact hval_αβ.2
                have hle_end : ∀ j ∈ S,
                    execInt x₀ p₁ j ≤ execInt (execInt x₀ (p.take r0)) β j := by
                  intro j _
                  rw [hp_take_r0, execInt_append, ← execInt_append, ← hp₂_split,
                    execInt_eq_add_delta (execInt x₀ p₁) p₂, vecAdd_apply]
                  linarith [hΔpos j]
                have hval_α_shifted := (validOn_monotone hle_end hval_αβ.1).1
                have hval_rot_orig : ValidOn S W (execInt x₀ (p.take r0)) (β ++ α) :=
                  validOn_append_iff.mpr ⟨hval_β, hval_α_shifted⟩
                have hval_rot_u : ValidOn S' W u (β ++ α) :=
                  validOn_subset hS'sub ((validOn_congr_on hu_eq).mpr hval_rot_orig)
                have hrot_ne : β ++ α ≠ [] := by
                  intro hnil
                  have h1 := congrArg List.length hnil
                  rw [List.length_append, List.length_nil] at h1
                  have h2 : α.length = r' := by
                    dsimp only [α]; rw [List.length_take]; exact Nat.min_eq_left hr'_le
                  omega
                refine ⟨[], β ++ α, hrot_ne, hval_rot_u, ?_⟩
                rw [execInt_nil, List.nil_append, execInt_eq_add_delta u (β ++ α),
                  pathDelta_append_comm, ← hp₂_split]
                exact ⟨fun j => by simp only [vecAdd_apply]; linarith [hΔpos j],
                  j_pos, by simp only [vecAdd_apply]; linarith⟩
            obtain ⟨q₁, q₂, hq₂_ne, hq_len, hq_val', hq_lt⟩ :=
              ih i (Nat.lt_succ_self i) S' hS'card u hu_nonneg'
                (Classical.choose hsub_witness) (Classical.choose (Classical.choose_spec hsub_witness))
                (Classical.choose_spec (Classical.choose_spec hsub_witness)).1
                (Classical.choose_spec (Classical.choose_spec hsub_witness)).2.1
                (Classical.choose_spec (Classical.choose_spec hsub_witness)).2.2
            have hq_inW : ∀ w ∈ q₁ ++ q₂, w ∈ W := fun w hw => mem_W_of_validOn hq_val' hw
            have hj₀_nonneg : ∀ r ≤ (q₁ ++ q₂).length, 0 ≤ execInt u ((q₁ ++ q₂).take r) j₀ := by
              intro r hr
              have hmem_take : ∀ w ∈ (q₁ ++ q₂).take r, w ∈ W := fun w hw =>
                hq_inW w (List.mem_of_mem_take hw)
              have hlow := (execInt_step_bounds hR u hmem_take j₀).1
              have hlen_le : (((q₁ ++ q₂).take r).length : ℤ) ≤
                  (rackoffSelfCoverBound k R i : ℤ) := by
                have htk_le : ((q₁ ++ q₂).take r).length ≤ (q₁ ++ q₂).length := by
                  rw [List.length_take]; exact Nat.min_le_right _ _
                exact Int.ofNat_le.mpr (le_trans htk_le (by rw [List.length_append]; exact hq_len))
              have hmul_le : (R : ℤ) * (((q₁ ++ q₂).take r).length : ℤ) ≤
                  (R : ℤ) * (rackoffSelfCoverBound k R i : ℤ) :=
                mul_le_mul_of_nonneg_left hlen_le (Int.natCast_nonneg R)
              have hu_B : (R : ℤ) * (rackoffSelfCoverBound k R i : ℤ) ≤ u j₀ := by
                rw [hu_eq j₀ hj₀]
                have : ((B : ℕ) : ℤ) = (R : ℤ) * (rackoffSelfCoverBound k R i : ℤ) + 1 := by
                  simp [B, Nat.cast_add, Nat.cast_mul]
                linarith
              linarith
            have hq_full_val : ValidOn S W u (q₁ ++ q₂) := by
              rw [validOn_iff_forall_prefix]
              refine ⟨hq_inW, fun r hr j hj => ?_⟩
              by_cases hjj₀ : j = j₀
              · subst hjj₀; exact hj₀_nonneg r hr
              · exact ((validOn_iff_forall_prefix S' W u (q₁ ++ q₂)).mp hq_val').2 r hr j
                  (Finset.mem_erase.mpr ⟨hjj₀, hj⟩)
            refine ⟨pref' ++ q₁, q₂, hq₂_ne, ?_, ?_, ?_⟩
            · rw [List.length_append, add_assoc]
              have hle_step := rackoffSelfCoverBound_le_cycleStep k R i hR1
              simp only [rackoffSelfCoverBound]
              rw [hS] at hpref'len
              dsimp only [B] at hpref'len
              omega
            · rw [List.append_assoc]
              exact validOn_append_iff.mpr ⟨hpref'val, hq_full_val⟩
            · have hΔq : ∀ j, 0 ≤ pathDelta q₂ j := fun j => by
                have h := hq_lt.1 j
                rw [execInt_append, execInt_eq_add_delta (execInt u q₁) q₂, vecAdd_apply] at h
                linarith
              obtain ⟨j_q, hjq⟩ := hq_lt.2
              have hΔq_pos : 0 < pathDelta q₂ j_q := by
                rw [execInt_append, execInt_eq_add_delta (execInt u q₁) q₂, vecAdd_apply] at hjq
                linarith
              have heq_end : execInt x₀ ((pref' ++ q₁) ++ q₂) =
                  vecAdd (execInt x₀ (pref' ++ q₁)) (pathDelta q₂) := by
                rw [execInt_append, execInt_eq_add_delta]
              rw [heq_end]
              exact ⟨fun j => by simp only [vecAdd_apply]; linarith [hΔq j],
                j_q, by simp only [vecAdd_apply]; linarith⟩
          · push Not at hhit
            have hp_pref := (validOn_iff_forall_prefix S W x₀ p).mp hv₁₂
            have hbd_all : BoundedOn S (B : ℤ) W x₀ p := by
              rw [boundedOn_iff_forall_prefix]
              refine ⟨hp_pref.1, fun r hr j hj => ⟨hp_pref.2 r hr j hj, hhit r hr j hj⟩⟩
            obtain ⟨hbd₁, hbd₂⟩ := boundedOn_append_iff.mp hbd_all
            obtain ⟨q₁, hq₁_len, hq₁_bd, hq₁_end⟩ := shorten_boundedOn hB hbd₁
            have hbd₂_q₁ : BoundedOn S (B : ℤ) W (execInt x₀ q₁) p₂ := by
              rw [boundedOn_iff_forall_prefix] at hbd₂ ⊢
              refine ⟨hbd₂.1, fun r hr j hj => ?_⟩
              rw [execInt_coord_eq_of_eq (hq₁_end j hj)]
              exact hbd₂.2 r hr j hj
            obtain ⟨q₂, hq₂_ne, hq₂_len, hq₂_bd, hq₂_pos, hq₂_jpos⟩ :=
              decompose_and_shorten_bounded_loop hB hR1 hR hbd₂_q₁ hΔpos j_pos hΔjpos
            refine ⟨q₁, q₂, hq₂_ne, ?_, validOn_append_iff.mpr
              ⟨validOn_of_boundedOn hq₁_bd, validOn_of_boundedOn hq₂_bd⟩, ?_⟩
            · simp only [rackoffSelfCoverBound]
              rw [hS] at hq₁_len hq₂_len
              dsimp only [B] at hq₁_len hq₂_len
              omega
            · rw [execInt_append, execInt_eq_add_delta (execInt x₀ q₁) q₂]
              exact ⟨fun j => by simp only [vecAdd_apply]; linarith [hq₂_pos j],
                j_pos, by simp only [vecAdd_apply]; linarith⟩

private theorem rackoffBoundCycleStep_le_pow (k R N : ℕ) (hk : 1 ≤ k) (hR1 : 1 ≤ R)
    (hN : 1 ≤ N) :
    rackoffBoundCycleStep k R N ≤ (R + k + 2) ^ (3 * k + 1) * N ^ (2 * k + 2) := by
  let A := R + k + 2
  have hA4 : 4 ≤ A := by omega
  have hRN1 : R * N + 1 ≤ A * N ^ 2 := by
    have hN2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) N
    calc R * N + 1 ≤ R * N ^ 2 + N ^ 2 := Nat.add_le_add (Nat.mul_le_mul_left R hN2)
          (le_trans hN hN2)
      _ = (R + 1) * N ^ 2 := by ring
      _ ≤ A * N ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hk_term : k * (R * N + 1) + R * N ^ 2 + 1 ≤ A ^ 2 * N ^ 2 := by
    have h1 : k * (R * N + 1) ≤ k * (A * N ^ 2) := Nat.mul_le_mul_left k hRN1
    have h2 : R * N ^ 2 + 1 ≤ A * N ^ 2 := by
      have : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN
      calc R * N ^ 2 + 1 ≤ R * N ^ 2 + N ^ 2 := by omega
        _ = (R + 1) * N ^ 2 := by ring
        _ ≤ A * N ^ 2 := Nat.mul_le_mul_right _ (by omega)
    calc k * (R * N + 1) + R * N ^ 2 + 1 ≤ k * (A * N ^ 2) + A * N ^ 2 := by omega
      _ = (k + 1) * A * N ^ 2 := by ring
      _ ≤ A * A * N ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = A ^ 2 * N ^ 2 := by ring
  have hbase_le : 2 * (k * (R * N + 1) + R * N ^ 2 + 1) + 1 ≤ A ^ 3 * N ^ 2 := by
    have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN
    calc 2 * (k * (R * N + 1) + R * N ^ 2 + 1) + 1 ≤ 2 * (A ^ 2 * N ^ 2) + N ^ 2 := by omega
      _ ≤ 3 * (A ^ 2 * N ^ 2) := by
          have : N ^ 2 ≤ A ^ 2 * N ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
          omega
      _ ≤ A * (A ^ 2 * N ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = A ^ 3 * N ^ 2 := by ring
  have hpow_le : (2 * (k * (R * N + 1) + R * N ^ 2 + 1) + 1) ^ k ≤
      A ^ (3 * k) * N ^ (2 * k) := by
    calc (2 * (k * (R * N + 1) + R * N ^ 2 + 1) + 1) ^ k
        ≤ (A ^ 3 * N ^ 2) ^ k := Nat.pow_le_pow_left hbase_le k
      _ = A ^ (3 * k) * N ^ (2 * k) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  have hN_mul : N * (2 * (k * (R * N + 1) + R * N ^ 2 + 1) + 1) ^ k ≤
      A ^ (3 * k) * N ^ (2 * k + 1) := by
    calc N * (2 * (k * (R * N + 1) + R * N ^ 2 + 1) + 1) ^ k
        ≤ N * (A ^ (3 * k) * N ^ (2 * k)) := Nat.mul_le_mul_left N hpow_le
      _ = A ^ (3 * k) * N ^ (2 * k + 1) := by rw [Nat.pow_succ']; ring
  have hN2_le : N ^ 2 ≤ A ^ (3 * k) * N ^ (2 * k + 2) := by
    have hA_pos : 1 ≤ A ^ (3 * k) := Nat.one_le_pow _ _ (by omega)
    have hN_pow : N ^ 2 ≤ N ^ (2 * k + 2) := Nat.pow_le_pow_right hN (by omega)
    calc N ^ 2 = 1 * N ^ 2 := (Nat.one_mul _).symm
      _ ≤ A ^ (3 * k) * N ^ (2 * k + 2) := Nat.mul_le_mul hA_pos hN_pow
  have hmul_le : A ^ (3 * k) * N ^ (2 * k + 1) ≤ A ^ (3 * k) * N ^ (2 * k + 2) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (by omega))
  calc rackoffBoundCycleStep k R N
      = N ^ 2 + N * (2 * (k * (R * N + 1) + R * N ^ 2 + 1) + 1) ^ k := rfl
    _ ≤ A ^ (3 * k) * N ^ (2 * k + 2) + A ^ (3 * k) * N ^ (2 * k + 2) :=
        Nat.add_le_add hN2_le (le_trans hN_mul hmul_le)
    _ = 2 * (A ^ (3 * k) * N ^ (2 * k + 2)) := by ring
    _ ≤ A * (A ^ (3 * k) * N ^ (2 * k + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = A ^ (3 * k + 1) * N ^ (2 * k + 2) := by rw [Nat.pow_succ]; ring

private def selfCoverExp (k : ℕ) : ℕ → ℕ
  | 0 => 3 * k + 1
  | i + 1 => (3 * k + 2) + (2 * k + 2) * (i + 1) * (selfCoverExp k i + 1)

private theorem selfCoverExp_pos (k i : ℕ) : 3 * k + 1 ≤ selfCoverExp k i := by
  cases i with
  | zero => exact le_refl _
  | succ i => simp [selfCoverExp]; omega

private theorem rackoffSelfCoverBound_le_pow_exp (k R i : ℕ) (hk : 1 ≤ k) (hR1 : 1 ≤ R) :
    rackoffSelfCoverBound k R i ≤ (R + k + 2) ^ selfCoverExp k i := by
  let A := R + k + 2
  have hA4 : 4 ≤ A := by omega
  induction i with
  | zero =>
      have h := rackoffBoundCycleStep_le_pow k R 1 hk hR1 (le_refl 1)
      simpa [rackoffSelfCoverBound, selfCoverExp] using h
  | succ i ih =>
      let B := R * rackoffSelfCoverBound k R i + 1
      have hB_pos : 1 ≤ B := by omega
      have hA_pos : 1 ≤ A ^ selfCoverExp k i := Nat.one_le_pow _ _ (by omega)
      have hB_le : B ≤ A ^ (selfCoverExp k i + 1) := by
        calc B = R * rackoffSelfCoverBound k R i + 1 := rfl
          _ ≤ R * A ^ selfCoverExp k i + A ^ selfCoverExp k i :=
              Nat.add_le_add (Nat.mul_le_mul_left R ih) hA_pos
          _ = (R + 1) * A ^ selfCoverExp k i := by ring
          _ ≤ A * A ^ selfCoverExp k i := Nat.mul_le_mul_right _ (by omega)
          _ = A ^ (selfCoverExp k i + 1) := by rw [Nat.pow_succ']
      let N := B ^ (i + 1)
      have hN_pos : 1 ≤ N := Nat.one_le_pow _ _ hB_pos
      have hN_le : N ≤ A ^ ((i + 1) * (selfCoverExp k i + 1)) := by
        calc N = B ^ (i + 1) := rfl
          _ ≤ (A ^ (selfCoverExp k i + 1)) ^ (i + 1) := Nat.pow_le_pow_left hB_le _
          _ = A ^ ((i + 1) * (selfCoverExp k i + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have hstep := rackoffBoundCycleStep_le_pow k R N hk hR1 hN_pos
      have hN_le_step : N ≤ A ^ (3 * k + 1) * N ^ (2 * k + 2) := by
        have h1 : N ≤ N ^ (2 * k + 2) := Nat.le_self_pow (by omega) N
        have h2 : 1 ≤ A ^ (3 * k + 1) := Nat.one_le_pow _ _ (by omega)
        calc N ≤ 1 * N ^ (2 * k + 2) := by rw [Nat.one_mul]; exact h1
          _ ≤ A ^ (3 * k + 1) * N ^ (2 * k + 2) := Nat.mul_le_mul_right _ h2
      have hpow_N : A ^ (3 * k + 1) * N ^ (2 * k + 2) ≤
          A ^ (3 * k + 1 + (2 * k + 2) * (i + 1) * (selfCoverExp k i + 1)) := by
        have h1 : N ^ (2 * k + 2) ≤ A ^ ((2 * k + 2) * (i + 1) * (selfCoverExp k i + 1)) := by
          calc N ^ (2 * k + 2)
              ≤ (A ^ ((i + 1) * (selfCoverExp k i + 1))) ^ (2 * k + 2) :=
                Nat.pow_le_pow_left hN_le _
            _ = A ^ ((2 * k + 2) * (i + 1) * (selfCoverExp k i + 1)) := by
                rw [← Nat.pow_mul]; ring_nf
        calc A ^ (3 * k + 1) * N ^ (2 * k + 2)
            ≤ A ^ (3 * k + 1) * A ^ ((2 * k + 2) * (i + 1) * (selfCoverExp k i + 1)) :=
              Nat.mul_le_mul_left _ h1
          _ = A ^ (3 * k + 1 + (2 * k + 2) * (i + 1) * (selfCoverExp k i + 1)) := by
              rw [← Nat.pow_add]
      calc rackoffSelfCoverBound k R (i + 1)
          = N + rackoffBoundCycleStep k R N := rfl
        _ ≤ A ^ (3 * k + 1) * N ^ (2 * k + 2) + A ^ (3 * k + 1) * N ^ (2 * k + 2) :=
            Nat.add_le_add hN_le_step hstep
        _ ≤ 2 * A ^ (3 * k + 1 + (2 * k + 2) * (i + 1) * (selfCoverExp k i + 1)) := by
            have := Nat.add_le_add hpow_N hpow_N; omega
        _ ≤ A * A ^ (3 * k + 1 + (2 * k + 2) * (i + 1) * (selfCoverExp k i + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = A ^ selfCoverExp k (i + 1) := by
            rw [← Nat.pow_succ']; congr 1; simp only [selfCoverExp, Nat.succ_eq_add_one]; ring

private theorem selfCoverExp_le_doubly_exp (k i : ℕ) (hk : 1 ≤ k) (hi : i ≤ k) :
    selfCoverExp k i ≤ 2 ^ (8 * (i + 1) * Nat.log 2 (k + 2)) := by
  have hlog1 : 1 ≤ Nat.log 2 (k + 2) :=
    le_trans (by decide : 1 ≤ Nat.log 2 3) (Nat.log_mono_right (by omega))
  have hlog : k + 2 < 2 ^ (Nat.log 2 (k + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (k + 2)
  induction i with
  | zero =>
      simp only [selfCoverExp, Nat.zero_add, Nat.mul_one]
      have h1 : 3 * k + 1 ≤ 2 ^ 2 * (k + 2) := by omega
      have h2 : 2 ^ 2 * (k + 2) ≤ 2 ^ 2 * 2 ^ (Nat.log 2 (k + 2) + 1) :=
        Nat.mul_le_mul_left _ (le_of_lt hlog)
      have h3 : 2 + (Nat.log 2 (k + 2) + 1) ≤ 8 * Nat.log 2 (k + 2) := by omega
      calc 3 * k + 1 ≤ 2 ^ 2 * 2 ^ (Nat.log 2 (k + 2) + 1) := le_trans h1 h2
        _ = 2 ^ (2 + (Nat.log 2 (k + 2) + 1)) := by rw [← Nat.pow_add]
        _ ≤ 2 ^ (8 * Nat.log 2 (k + 2)) := Nat.pow_le_pow_right (by omega) h3
  | succ i ih =>
      have ih' := ih (Nat.le_of_lt (Nat.lt_of_succ_le hi))
      have hpos := selfCoverExp_pos k i
      have hstep : selfCoverExp k (i + 1) ≤ 8 * (k + 2) ^ 2 * selfCoverExp k i := by
        simp only [selfCoverExp]
        have h1 : selfCoverExp k i + 1 ≤ 2 * selfCoverExp k i := by omega
        have h2 : (2 * k + 2) * (i + 1) * (selfCoverExp k i + 1) ≤
            4 * (k + 1) * (k + 1) * selfCoverExp k i := by
          have : (2 * k + 2) * (i + 1) ≤ 2 * (k + 1) * (k + 1) := by
            have : i + 1 ≤ k + 1 := by omega
            nlinarith
          calc (2 * k + 2) * (i + 1) * (selfCoverExp k i + 1)
              ≤ (2 * (k + 1) * (k + 1)) * (2 * selfCoverExp k i) :=
                Nat.mul_le_mul this h1
            _ = 4 * (k + 1) * (k + 1) * selfCoverExp k i := by ring
        have h3 : 3 * k + 2 ≤ 4 * (k + 2) ^ 2 * selfCoverExp k i := by
          have : 3 * k + 2 ≤ 4 * (k + 2) ^ 2 := by nlinarith
          exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
        have h4 : 4 * (k + 1) * (k + 1) * selfCoverExp k i ≤
            4 * (k + 2) ^ 2 * selfCoverExp k i := by
          refine Nat.mul_le_mul_right _ ?_
          nlinarith
        linarith
      have hbase_2 : 8 * (k + 2) ^ 2 ≤ 2 ^ (8 * Nat.log 2 (k + 2)) := by
        have hsq : (k + 2) ^ 2 ≤ (2 ^ (Nat.log 2 (k + 2) + 1)) ^ 2 :=
          Nat.pow_le_pow_left (le_of_lt hlog) 2
        have hexp : 3 + 2 * (Nat.log 2 (k + 2) + 1) ≤ 8 * Nat.log 2 (k + 2) := by omega
        calc 8 * (k + 2) ^ 2 = 2 ^ 3 * (k + 2) ^ 2 := by norm_num
          _ ≤ 2 ^ 3 * (2 ^ (Nat.log 2 (k + 2) + 1)) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = 2 ^ (3 + 2 * (Nat.log 2 (k + 2) + 1)) := by
              rw [← Nat.pow_mul, Nat.mul_comm _ 2, ← Nat.pow_add]
          _ ≤ 2 ^ (8 * Nat.log 2 (k + 2)) := Nat.pow_le_pow_right (by omega) hexp
      calc selfCoverExp k (i + 1)
          ≤ 8 * (k + 2) ^ 2 * selfCoverExp k i := hstep
        _ ≤ 2 ^ (8 * Nat.log 2 (k + 2)) * 2 ^ (8 * (i + 1) * Nat.log 2 (k + 2)) :=
            Nat.mul_le_mul hbase_2 ih'
        _ = 2 ^ (8 * (i + 2) * Nat.log 2 (k + 2)) := by
            rw [← Nat.pow_add]; congr 1; ring

/-- Doubly-exponential upper bound on Rackoff's boundedness witness bound:
`rackoffSelfCoverBound k R k ≤ (R + k + 2) ^ (2 ^ (8 * (k + 1) * Nat.log 2 (k + 2)))` for
`1 ≤ k` and `1 ≤ R`. -/
theorem rackoffSelfCoverBound_le_doubly_exp (k R : ℕ) (hk : 1 ≤ k) (hR1 : 1 ≤ R) :
    rackoffSelfCoverBound k R k ≤
      (R + k + 2) ^ (2 ^ (8 * (k + 1) * Nat.log 2 (k + 2))) :=
  le_trans (rackoffSelfCoverBound_le_pow_exp k R k hk hR1)
    (Nat.pow_le_pow_right (by omega) (selfCoverExp_le_doubly_exp k k hk (le_refl k)))

/-- **Rackoff's Boundedness Short-Witness Theorem (`rack78_unbounded_short_witness`):**
a `k`-dimensional VAS `(W, v₀)` (`1 ≤ k`, `R = max 1 (maxStep W)`) is unbounded iff there exists a
valid self-covering witness `v₀ →* u →+ u'` (`u < u'`) of total length
`≤ rackoffSelfCoverBound k R k ≤ (R + k + 2) ^ (2 ^ (8 * (k + 1) * Nat.log 2 (k + 2)))`. -/
theorem rack78_unbounded_short_witness {k : ℕ} (hk : 1 ≤ k) (W : Finset (IntVec k))
    (v₀ : NatVec k) :
    ¬ IsBounded W v₀ ↔
      ∃ p₁ p₂ : List (IntVec k), p₂ ≠ [] ∧
        p₁.length + p₂.length ≤ rackoffSelfCoverBound k (max 1 (maxStep W)) k ∧
        p₁.length + p₂.length ≤
          (max 1 (maxStep W) + k + 2) ^ (2 ^ (8 * (k + 1) * Nat.log 2 (k + 2))) ∧
        ValidFrom W v₀ (p₁ ++ p₂) ∧
        intVecLt (execInt (toIntVec v₀) p₁) (execInt (toIntVec v₀) (p₁ ++ p₂)) := by
  rw [unbounded_iff_exists_self_covering]
  constructor
  · rintro ⟨p₁, p₂, hp₂_ne, hv₁₂, hlt⟩
    have hvalS : ValidOn Finset.univ W (toIntVec v₀) (p₁ ++ p₂) :=
      (validOn_univ_iff_validFrom v₀ (p₁ ++ p₂)).mpr hv₁₂
    obtain ⟨q₁, q₂, hq₂_ne, hq_len, hq_val, hq_lt⟩ :=
      selfCoverOn_short_witness W (le_max_left 1 _) (le_max_right 1 _) k Finset.univ
        (Finset.card_fin k) (toIntVec v₀) (fun j _ => Int.natCast_nonneg _) p₁ p₂ hp₂_ne
        hvalS hlt
    refine ⟨q₁, q₂, hq₂_ne, hq_len,
      le_trans hq_len (rackoffSelfCoverBound_le_doubly_exp k _ hk (le_max_left 1 _)),
      (validOn_univ_iff_validFrom v₀ (q₁ ++ q₂)).mp hq_val, hq_lt⟩
  · rintro ⟨p₁, p₂, hp₂_ne, _, _, hv₁₂, hlt⟩
    exact ⟨p₁, p₂, hp₂_ne, hv₁₂, hlt⟩

end PNP.Rack78CoveringInductionCore


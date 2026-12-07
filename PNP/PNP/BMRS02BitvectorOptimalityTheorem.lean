/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.BMRS02BitprobeMembershipCore
import PNP.BMRS02BipartiteExpanderStorageCore

/-!
# Randomized `1`-Bitprobe Lower Bounds & Exponential Separations (`BMRS02BitvectorOptimalityTheorem`)

This module completes the core theorem suite of H. Buhrman, P. B. Miltersen, J. Radhakrishnan, and
S. Venkatesh (*Are Bitvectors Optimal?*, *SIAM J. Comput.* 31(6):1723–1744, 2002,
`doi:10.1137/s0097539702405292`; preliminary *STOC 2000*, `doi:10.1145/335305.335357`):

1. **Two-Sided Error Counting Lower Bound (`Section 1`):**
   - `bmrs02_rand_two_sided_store_injective` & `bmrs02_rand_two_sided_counting_lb`: every randomized
     `t`-bitprobe scheme with two-sided error `ε < 1 / 2` has an injective storage encoder and
     satisfies `∑_{k ≤ n} C(m, k) ≤ 2 ^ s` and `Nat.log 2 (Nat.choose m n) ≤ s` (`Ω(n log(m / n))`).
2. **One-Sided Error Cover-Free / Disperser Characterization (`Section 2`):**
   - `oneSided_cover_free_mass` & `oneSided_cover_free_family`: every randomized `1`-bitprobe scheme
     with zero false negatives and false-positive error `≤ ε < 1` induces an `(n, 1 - ε)`-cover-free
     literal system over `Fin s × Bool`.
3. **Dual-Rail `OR`-Composition `Ω((n / ε) log(m ε / n))` Lower Bound (`Section 3`):**
   - `bmrs02_rand_1probe_one_sided_dual_rail_lb`: for EVERY randomized `1`-bitprobe scheme with
     one-sided error `≤ ε` and EVERY `k : Nat` with `(k : ℚ) * ε < 1`,
     `∑_{j ≤ k * n} C(m, j) ≤ 2 ^ (2 * s)` and `Nat.log 2 (Nat.choose m (k * n)) ≤ 2 * s`.
4. **Cauchy–Schwarz `Ω(n / ε²)` Lower Bound for One-Sided Error `1`-Bitprobe (`Section 4`):**
   - `bmrs02_rand_1probe_one_sided_eps_sq_lb`: for every randomized `1`-bitprobe scheme with
     one-sided error `ε ∈ (0, 1 / 2)` and `2 * s < m`,
     `(1 - ε) ^ 2 * n ≤ (ε + n / (m - 2 * s)) * (2 * s * ε + (1 - ε) * n)`.
   - `bmrs02_rand_1probe_one_sided_eps_sq_clean`: when `ε ≤ 1 / 4` and `n ≤ ε * (m - 2 * s)`,
     `3 * n ≤ 64 * ε ^ 2 * s` (`s = Ω(n / ε²)`).
5. **Unconditional Exponential & Polynomial-vs.-Logarithmic Separations (`Section 5`):**
   - `bmrs02_det_vs_rand_1probe_sep`: unconditional exponential `m` vs. `O((n / ε²) log m)`
     (existential) and `m` vs. `O((n² / ε²) log² m)` (explicit polynomial-hash) separation between
     deterministic and randomized `1`-bitprobe schemes.
   - `bmrs02_det_tprobe_lb_and_contrast`: unconditional polynomial-vs.-logarithmic separation
     between deterministic `t`-bitprobe (`s = Ω_t(m^{1 / (2 ^ t - 1)})`) and randomized `1`-bitprobe
     (`s = O(log m)` at `n = 1`) for every fixed `t ≥ 1`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BMRS02BitvectorOptimalityTheorem

open scoped BigOperators
open PNP.BMRS02BitprobeMembershipCore
open PNP.BMRS02BipartiteExpanderStorageCore

/-! ## Section 1: Two-Sided Error Randomized Counting Lower Bound -/

section TwoSidedCountingLB

/-- Any `RandBitprobeScheme m n s t` with two-sided error `ε < 1 / 2` has an injective storage map
`R.store : BoundedSubset m n → (Fin s → Bool)`. -/
theorem bmrs02_rand_two_sided_store_injective {m n s t : Nat}
    (R : RandBitprobeScheme m n s t) {ε : ℚ} (hε : ε < 1 / 2)
    (herr : R.HasTwoSidedError ε) :
    Function.Injective R.store := by
  intro S₁ S₂ hEq
  by_contra hne
  have hval_ne : S₁.val ≠ S₂.val := fun h => hne (Subtype.ext h)
  have hex : ∃ x : Fin m, (x ∈ S₁.val ∧ x ∉ S₂.val) ∨ (x ∈ S₂.val ∧ x ∉ S₁.val) := by
    by_contra hall
    push Not at hall
    apply hval_ne
    ext x
    specialize hall x
    tauto
  rcases hex with ⟨x, ⟨hx1, hx2⟩ | ⟨hx2, hx1⟩⟩
  · have ha1 := R.acceptProbTable_mem S₁ hx1
    have ha2 := R.acceptProbTable_notMem S₂ hx2
    have he1 := herr S₁ x
    have he2 := herr S₂ x
    rw [hEq] at ha1
    linarith
  · have ha2 := R.acceptProbTable_mem S₂ hx2
    have ha1 := R.acceptProbTable_notMem S₁ hx1
    have he1 := herr S₁ x
    have he2 := herr S₂ x
    rw [hEq] at ha1
    linarith

/-- **Information-Theoretic Counting Lower Bound for Two-Sided Error Randomized Schemes
(`bmrs02_rand_two_sided_counting_lb`):**
Every `RandBitprobeScheme m n s t` (for any probe count `t`) with two-sided error `ε < 1 / 2`
satisfies `∑_{k ≤ n} Nat.choose m k ≤ 2 ^ s`, `Nat.choose m n ≤ 2 ^ s`, and
`Nat.log 2 (Nat.choose m n) ≤ s`. -/
theorem bmrs02_rand_two_sided_counting_lb {m n s t : Nat}
    (R : RandBitprobeScheme m n s t) {ε : ℚ} (hε : ε < 1 / 2)
    (herr : R.HasTwoSidedError ε) :
    (∑ k ∈ Finset.range (n + 1), Nat.choose m k ≤ 2 ^ s) ∧
    (Nat.choose m n ≤ 2 ^ s) ∧
    (Nat.log 2 (Nat.choose m n) ≤ s) := by
  have hinj := bmrs02_rand_two_sided_store_injective R hε herr
  have hcard := Fintype.card_le_of_injective R.store hinj
  rw [card_boundedSubset] at hcard
  have hsum : ∑ k ∈ Finset.range (n + 1), Nat.choose m k ≤ 2 ^ s := by
    simpa [Fintype.card_pi, Fintype.card_bool] using hcard
  have hch : Nat.choose m n ≤ 2 ^ s := by
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem) hsum
  have hlog : Nat.log 2 (Nat.choose m n) ≤ s := by
    by_cases hc : Nat.choose m n = 0
    · simp [hc]
    · by_contra hgt
      have hlt : s + 1 ≤ Nat.log 2 (Nat.choose m n) := by omega
      have hpow := Nat.pow_log_le_self 2 hc
      have h2 : 2 ^ (s + 1) ≤ 2 ^ Nat.log 2 (Nat.choose m n) :=
        Nat.pow_le_pow_right (by omega) hlt
      have h3 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ]; omega
      have hpos : 0 < 2 ^ s := Nat.pos_of_ne_zero (by positivity)
      omega
  exact ⟨hsum, hch, hlog⟩

end TwoSidedCountingLB

/-! ## Section 2: One-Sided Error `1`-Bitprobe Literal-Cover-Free Characterization -/

section OneSidedCoverFree

/-- Normalized `OneProbeQuery s` for coin `r` and query `x` in a `RandBitprobeScheme m n s 1`. -/
def randOneProbe {m n s : Nat} (R : RandBitprobeScheme m n s 1)
    (r : Fin R.numCoins) (x : Fin m) : OneProbeQuery s :=
  (R.query r x).toOneProbe (R.depth_le r x)

/-- Set of literals `(idx, neg) ∈ Fin s × Bool` queried with strictly positive probability on input
`x` by a `1`-bitprobe scheme `R`. -/
noncomputable def queryLitSet {m n s : Nat} (R : RandBitprobeScheme m n s 1)
    (x : Fin m) : Finset (Fin s × Bool) := by
  classical
  exact Finset.univ.filter (fun u : Fin s × Bool =>
    ∃ r : Fin R.numCoins, 0 < R.weight r ∧ randOneProbe R r x = .read u.1 u.2)

/-- Probability mass placed by query `x` on a single literal `u = (idx, neg) ∈ Fin s × Bool`. -/
def queryLitProb {m n s : Nat} (R : RandBitprobeScheme m n s 1)
    (x : Fin m) (u : Fin s × Bool) : ℚ :=
  ∑ r : Fin R.numCoins, if randOneProbe R r x = .read u.1 u.2 then R.weight r else 0

/-- Total probability mass placed by query `x` on a set of literals `A ⊆ Fin s × Bool`. -/
def queryLitMass {m n s : Nat} (R : RandBitprobeScheme m n s 1)
    (x : Fin m) (A : Finset (Fin s × Bool)) : ℚ :=
  ∑ u ∈ A, queryLitProb R x u

/-- Probability mass placed by query `x` on the constant-`true` query `.const true`. -/
def queryConstTrueProb {m n s : Nat} (R : RandBitprobeScheme m n s 1) (x : Fin m) : ℚ :=
  ∑ r : Fin R.numCoins, if randOneProbe R r x = .const true then R.weight r else 0

/-- `queryLitProb` is nonnegative. -/
theorem queryLitProb_nonneg {m n s : Nat} (R : RandBitprobeScheme m n s 1)
    (x : Fin m) (u : Fin s × Bool) : 0 ≤ queryLitProb R x u := by
  unfold queryLitProb
  refine Finset.sum_nonneg ?_
  intro r _
  split_ifs
  · exact R.weight_nonneg r
  · exact le_rfl

/-- `u ∈ queryLitSet R x` iff `0 < queryLitProb R x u`. -/
theorem mem_queryLitSet_iff_pos {m n s : Nat} (R : RandBitprobeScheme m n s 1)
    (x : Fin m) (u : Fin s × Bool) :
    u ∈ queryLitSet R x ↔ 0 < queryLitProb R x u := by
  classical
  unfold queryLitSet queryLitProb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r0, hr0, hq0⟩
    have hle : R.weight r0 ≤
        ∑ r : Fin R.numCoins, if randOneProbe R r x = .read u.1 u.2 then R.weight r else 0 := by
      have hterm : R.weight r0 =
          (if randOneProbe R r0 x = .read u.1 u.2 then R.weight r0 else 0) := by
        simp [hq0]
      rw [hterm]
      refine Finset.single_le_sum
        (f := fun r : Fin R.numCoins =>
          if randOneProbe R r x = .read u.1 u.2 then R.weight r else 0)
        (fun r _ => ?_) (Finset.mem_univ r0)
      split_ifs
      · exact R.weight_nonneg r
      · exact le_rfl
    linarith
  · intro hpos
    by_contra hno
    push Not at hno
    have h0 : ∑ r : Fin R.numCoins,
        (if randOneProbe R r x = .read u.1 u.2 then R.weight r else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro r _
      split_ifs with hq
      · by_contra hne
        have hrpos : 0 < R.weight r := lt_of_le_of_ne (R.weight_nonneg r) (Ne.symm hne)
        exact hno r hrpos hq
      · rfl
    linarith

/-- If `u ∉ queryLitSet R x`, then `queryLitProb R x u = 0`. -/
theorem queryLitProb_eq_zero_of_notMem {m n s : Nat} (R : RandBitprobeScheme m n s 1)
    (x : Fin m) {u : Fin s × Bool} (hu : u ∉ queryLitSet R x) :
    queryLitProb R x u = 0 := by
  have hnonneg := queryLitProb_nonneg R x u
  have hnotpos : ¬ (0 < queryLitProb R x u) := fun h => hu ((mem_queryLitSet_iff_pos R x u).mpr h)
  linarith

/-- In a one-sided error (zero false negatives) `1`-bitprobe scheme with `1 ≤ n`, every positively
weighted coin `r` returns `true` on `R.store S` whenever `x ∈ S.val`. -/
theorem oneSided_supported_true_of_mem {m n s : Nat} (R : RandBitprobeScheme m n s 1) {ε : ℚ}
    (hone : R.HasOneSidedError ε) (S : BoundedSubset m n) {x : Fin m} (hx : x ∈ S.val)
    {r : Fin R.numCoins} (hr : 0 < R.weight r) :
    (randOneProbe R r x).eval (R.store S) = true := by
  have herr0 := hone.1 S x hx
  unfold RandBitprobeScheme.errorProb at herr0
  by_contra hne
  have hfalse : (R.query r x).eval (R.store S) = false := by
    rw [← BitprobeTree.toOneProbe_eval (R.query r x) (R.depth_le r x)]
    change (randOneProbe R r x).eval (R.store S) = false
    cases h : (randOneProbe R r x).eval (R.store S)
    · rfl
    · exact absurd h hne
  have hle : R.weight r ≤ ∑ r' : Fin R.numCoins,
      if (R.query r' x).eval (R.store S) = decide (x ∈ S.val) then 0 else R.weight r' := by
    have hterm : R.weight r =
        (if (R.query r x).eval (R.store S) = decide (x ∈ S.val) then 0 else R.weight r) := by
      simp [hfalse, hx]
    rw [hterm]
    refine Finset.single_le_sum
      (f := fun r' : Fin R.numCoins =>
        if (R.query r' x).eval (R.store S) = decide (x ∈ S.val) then 0 else R.weight r')
      (fun r' _ => ?_) (Finset.mem_univ r)
    split_ifs
    · exact le_rfl
    · exact R.weight_nonneg r'
  linarith

/-- In a one-sided error `1`-bitprobe scheme with `1 ≤ n`, no positively weighted coin can be
`.const false`, and `queryConstTrueProb R x + ∑ u, queryLitProb R x u = 1`. -/
theorem oneSided_constTrue_add_litMass_eq_one {m n s : Nat} (R : RandBitprobeScheme m n s 1)
    {ε : ℚ} (hn : 1 ≤ n) (hone : R.HasOneSidedError ε) (x : Fin m) :
    queryConstTrueProb R x + ∑ u : Fin s × Bool, queryLitProb R x u = 1 := by
  unfold queryConstTrueProb queryLitProb
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← R.weight_sum_one]
  refine Finset.sum_congr rfl ?_
  intro r _
  by_cases hr0 : R.weight r = 0
  · simp [hr0]
  · have hrpos : 0 < R.weight r := lt_of_le_of_ne (R.weight_nonneg r) (Ne.symm hr0)
    cases hq : randOneProbe R r x with
    | const b =>
        cases b with
        | false =>
            have ht := oneSided_supported_true_of_mem R hone (singletonBoundedSubset hn x)
              (Finset.mem_singleton_self x) hrpos
            rw [hq] at ht
            simp [OneProbeQuery.eval] at ht
        | true =>
            simp
    | read idx neg =>
        simp only [reduceCtorEq, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single (idx, neg)]
        · simp
        · intro u _ hne
          have : ¬ (OneProbeQuery.read idx neg = OneProbeQuery.read u.1 u.2) := by
            intro h
            apply hne
            cases h
            rfl
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- For any one-sided error `1`-bitprobe scheme, `queryConstTrueProb R x ≤ ε`. -/
theorem oneSided_constTrueProb_le {m n s : Nat} (R : RandBitprobeScheme m n s 1) {ε : ℚ}
    (hone : R.HasOneSidedError ε) (x : Fin m) :
    queryConstTrueProb R x ≤ ε := by
  have hx : x ∉ (emptyBoundedSubset m n).val := by simp [emptyBoundedSubset]
  have herr := hone.2 (emptyBoundedSubset m n) x hx
  have hle : queryConstTrueProb R x ≤ R.errorProb (emptyBoundedSubset m n) x := by
    unfold queryConstTrueProb RandBitprobeScheme.errorProb
    refine Finset.sum_le_sum ?_
    intro r _
    split_ifs with hq heq
    · have heval := BitprobeTree.toOneProbe_eval (R.query r x) (R.depth_le r x)
        (R.store (emptyBoundedSubset m n))
      change (randOneProbe R r x).eval (R.store (emptyBoundedSubset m n)) = _ at heval
      rw [hq] at heval
      simp only [OneProbeQuery.eval, emptyBoundedSubset, Finset.notMem_empty,
        decide_false] at heval heq
      rw [← heval] at heq
      cases heq
    · exact le_rfl
    · exact le_rfl
    · exact R.weight_nonneg r
  linarith

/-- **One-Sided Cover-Free / Disperser Mass Bound (`oneSided_cover_free_mass`):**
In any one-sided error `1`-bitprobe scheme `R`, for every `S : BoundedSubset m n` and `y ∉ S.val`,
the probability mass placed by `y` on the union of literals queried by `S` is at most `ε`. -/
theorem oneSided_cover_free_mass {m n s : Nat} (R : RandBitprobeScheme m n s 1) {ε : ℚ}
    (hone : R.HasOneSidedError ε) (S : BoundedSubset m n) {y : Fin m} (hy : y ∉ S.val) :
    queryLitMass R y (S.val.biUnion (queryLitSet R)) ≤ ε := by
  classical
  let U_S : Finset (Fin s × Bool) := S.val.biUnion (queryLitSet R)
  -- Every literal `u ∈ U_S` is satisfied by `R.store S`.
  have hsat : ∀ u ∈ U_S, xor (R.store S u.1) u.2 = true := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨x, hxS, hux⟩
    rcases (Finset.mem_filter.mp hux).2 with ⟨r, hrpos, hqr⟩
    have ht := oneSided_supported_true_of_mem R hone S hxS hrpos
    rw [hqr] at ht
    exact ht
  have hle : queryLitMass R y U_S ≤ R.errorProb S y := by
    unfold queryLitMass queryLitProb RandBitprobeScheme.errorProb
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum ?_
    intro r _
    by_cases hhit : ∃ u ∈ U_S, randOneProbe R r y = .read u.1 u.2
    · rcases hhit with ⟨u0, hu0, hqr⟩
      have hsum_eq :
          (∑ u ∈ U_S, if randOneProbe R r y = .read u.1 u.2 then R.weight r else 0) =
          R.weight r := by
        rw [Finset.sum_eq_single u0]
        · simp [hqr]
        · intro u _ hne
          rw [hqr]
          have : ¬ (OneProbeQuery.read u0.1 u0.2 = OneProbeQuery.read u.1 u.2) := by
            intro h
            apply hne
            rcases OneProbeQuery.read.inj h with ⟨h1, h2⟩
            exact Prod.ext h1.symm h2.symm
          simp [this]
        · intro h; exact absurd hu0 h
      have heval : (R.query r y).eval (R.store S) = true := by
        rw [← BitprobeTree.toOneProbe_eval (R.query r y) (R.depth_le r y)]
        change (randOneProbe R r y).eval (R.store S) = true
        rw [hqr]
        exact hsat u0 hu0
      rw [hsum_eq]
      simp [heval, hy]
    · push Not at hhit
      have hsum0 :
          (∑ u ∈ U_S, if randOneProbe R r y = .read u.1 u.2 then R.weight r else 0) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro u hu
        simp [hhit u hu]
      rw [hsum0]
      split_ifs
      · exact le_rfl
      · exact R.weight_nonneg r
  exact le_trans hle (hone.2 S y hy)

/-- **Cover-Free Family Corollary (`oneSided_cover_free_family`):**
When `1 ≤ n` and `ε < 1 / 2`, the literal support sets `{queryLitSet R x | x : Fin m}` form an
exact `n`-cover-free family over `Fin s × Bool`: no `queryLitSet R y` is covered by the union of
at most `n` other sets `queryLitSet R x`. -/
theorem oneSided_cover_free_family {m n s : Nat} (R : RandBitprobeScheme m n s 1) {ε : ℚ}
    (hn : 1 ≤ n) (hε : ε < 1 / 2) (hone : R.HasOneSidedError ε)
    (S : BoundedSubset m n) {y : Fin m} (hy : y ∉ S.val) :
    ¬ (queryLitSet R y ⊆ S.val.biUnion (queryLitSet R)) := by
  intro hsub
  have htot := oneSided_constTrue_add_litMass_eq_one R hn hone y
  have hct := oneSided_constTrueProb_le R hone y
  have hmass := oneSided_cover_free_mass R hone S hy
  have hsum_le : ∑ u : Fin s × Bool, queryLitProb R y u ≤
      queryLitMass R y (S.val.biUnion (queryLitSet R)) := by
    unfold queryLitMass
    have hsplit : ∑ u : Fin s × Bool, queryLitProb R y u =
        ∑ u ∈ queryLitSet R y, queryLitProb R y u := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro u _ hu
      exact queryLitProb_eq_zero_of_notMem R y hu
    rw [hsplit]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => queryLitProb_nonneg R y u)
  linarith

end OneSidedCoverFree

/-! ## Section 3: Dual-Rail `OR`-Composition `Ω((n / ε) log(m ε / n))` Lower Bound -/

section DualRailLowerBound

private theorem exists_fin_cover_of_card_le_mul {m n : Nat} :
    ∀ (k : Nat) (S : Finset (Fin m)), S.card ≤ k * n →
      ∃ parts : Fin k → BoundedSubset m n,
        ∀ x : Fin m, x ∈ S ↔ ∃ i : Fin k, x ∈ (parts i).val
  | 0, S, hS => by
      have h0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
      subst h0
      exact ⟨Fin.elim0, fun x => by simp⟩
  | k + 1, S, hS => by
      classical
      by_cases hle : S.card ≤ n
      · refine ⟨Fin.cons ⟨S, hle⟩ (fun _ => emptyBoundedSubset m n), fun x => ?_⟩
        constructor
        · intro hx; exact ⟨0, by simpa using hx⟩
        · rintro ⟨i, hi⟩
          refine Fin.cases ?_ ?_ i hi
          · intro h; simpa using h
          · intro j h; simp [emptyBoundedSubset] at h
      · have hge : n ≤ S.card := by omega
        rcases Finset.exists_subset_card_eq hge with ⟨S0, hS0sub, hS0card⟩
        have hrem_card : (S \ S0).card ≤ k * n := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS0sub, hS0card]
          have : (k + 1) * n = k * n + n := by ring
          omega
        rcases exists_fin_cover_of_card_le_mul k (S \ S0) hrem_card with ⟨rest, hrest⟩
        refine ⟨Fin.cons ⟨S0, le_of_eq hS0card⟩ rest, fun x => ?_⟩
        constructor
        · intro hx
          by_cases hx0 : x ∈ S0
          · exact ⟨0, by simpa using hx0⟩
          · have hmem : x ∈ S \ S0 := Finset.mem_sdiff.mpr ⟨hx, hx0⟩
            rcases (hrest x).mp hmem with ⟨j, hj⟩
            exact ⟨j.succ, by simpa using hj⟩
        · rintro ⟨i, hi⟩
          refine Fin.cases ?_ ?_ i hi
          · intro h; exact hS0sub (by simpa using h)
          · intro j h
            have hmem : x ∈ S \ S0 := (hrest x).mpr ⟨j, by simpa using h⟩
            exact (Finset.mem_sdiff.mp hmem).1

/-- **BMRS Dual-Rail `OR`-Composition Lower Bound (`bmrs02_rand_1probe_one_sided_dual_rail_lb`):**
For EVERY randomized `1`-bitprobe scheme `R : RandBitprobeScheme m n s 1` with one-sided error `≤ ε`
and EVERY `k : Nat` satisfying `(k : ℚ) * ε < 1`:
`∑_{j ≤ k * n} Nat.choose m j ≤ 2 ^ (2 * s)`, `Nat.choose m (k * n) ≤ 2 ^ (2 * s)`, and
`Nat.log 2 (Nat.choose m (k * n)) ≤ 2 * s` — yielding `s = Ω((n / ε) log(m ε / n))`. -/
theorem bmrs02_rand_1probe_one_sided_dual_rail_lb {m n s k : Nat}
    (R : RandBitprobeScheme m n s 1) {ε : ℚ}
    (hkε : (k : ℚ) * ε < 1) (hone : R.HasOneSidedError ε) :
    (∑ j ∈ Finset.range (k * n + 1), Nat.choose m j ≤ 2 ^ (2 * s)) ∧
    (Nat.choose m (k * n) ≤ 2 ^ (2 * s)) ∧
    (Nat.log 2 (Nat.choose m (k * n)) ≤ 2 * s) := by
  classical
  have hsum : ∑ j ∈ Finset.range (k * n + 1), Nat.choose m j ≤ 2 ^ (2 * s) := by
    cases k with
    | zero =>
        simp only [zero_mul, zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right]
        exact Nat.one_le_pow _ 2 (by omega)
    | succ k' =>
        let K := k' + 1
        let partFn : BoundedSubset m (K * n) → Fin K → BoundedSubset m n :=
          fun S => (exists_fin_cover_of_card_le_mul K S.val S.2).choose
        have hpart_spec : ∀ (S : BoundedSubset m (K * n)) (x : Fin m),
            x ∈ S.val ↔ ∃ i : Fin K, x ∈ (partFn S i).val :=
          fun S => (exists_fin_cover_of_card_le_mul K S.val S.2).choose_spec
        let dualRail : BoundedSubset m (K * n) → (Fin s → Bool) × (Fin s → Bool) :=
          fun S =>
            (fun j => decide (∃ i : Fin K, R.store (partFn S i) j = true),
             fun j => decide (∃ i : Fin K, R.store (partFn S i) j = false))
        have hinj : Function.Injective dualRail := by
          intro S₁ S₂ hEq
          by_contra hne
          have hval_ne : S₁.val ≠ S₂.val := fun h => hne (Subtype.ext h)
          -- Extract an element `x` in one subset and not the other.
          have hcontra : ∀ (A B : BoundedSubset m (K * n)),
              dualRail A = dualRail B → ∀ x : Fin m, x ∈ A.val → x ∉ B.val → False := by
            intro A B hAB x hxA hxB
            rcases (hpart_spec A x).mp hxA with ⟨i0, hxi0⟩
            have hnotB : ∀ i : Fin K, x ∉ (partFn B i).val :=
              fun i h => hxB ((hpart_spec B x).mpr ⟨i, h⟩)
            have h1_eq : (dualRail A).1 = (dualRail B).1 := congrArg Prod.fst hAB
            have h2_eq : (dualRail A).2 = (dualRail B).2 := congrArg Prod.snd hAB
            -- Every positively weighted coin `r` fires `true` on at least one `partFn B i`.
            have hcover : ∀ r : Fin R.numCoins,
                R.weight r ≤ ∑ i : Fin K,
                  if (R.query r x).eval (R.store (partFn B i)) = true then R.weight r else 0 := by
              intro r
              by_cases hr0 : R.weight r = 0
              · rw [hr0]
                refine Finset.sum_nonneg ?_
                intro i _
                split_ifs <;> exact le_rfl
              · have hrpos : 0 < R.weight r := lt_of_le_of_ne (R.weight_nonneg r) (Ne.symm hr0)
                have htrueA := oneSided_supported_true_of_mem R hone (partFn A i0) hxi0 hrpos
                have hexB : ∃ i : Fin K, (R.query r x).eval (R.store (partFn B i)) = true := by
                  cases hq : randOneProbe R r x with
                  | const b =>
                      cases b with
                      | false =>
                          rw [hq] at htrueA
                          simp [OneProbeQuery.eval] at htrueA
                      | true =>
                          refine ⟨0, ?_⟩
                          rw [← BitprobeTree.toOneProbe_eval (R.query r x) (R.depth_le r x)]
                          change (randOneProbe R r x).eval _ = true
                          rw [hq]; rfl
                  | read idx neg =>
                      rw [hq] at htrueA
                      cases neg with
                      | false =>
                          have hvalA : R.store (partFn A i0) idx = true := by
                            simpa [OneProbeQuery.eval] using htrueA
                          have hd1A : (dualRail A).1 idx = true :=
                            decide_eq_true ⟨i0, hvalA⟩
                          have hd1B : (dualRail B).1 idx = true := by rw [← h1_eq, hd1A]
                          rcases of_decide_eq_true hd1B with ⟨i1, hi1⟩
                          refine ⟨i1, ?_⟩
                          rw [← BitprobeTree.toOneProbe_eval (R.query r x) (R.depth_le r x)]
                          change (randOneProbe R r x).eval _ = true
                          rw [hq]
                          simp [OneProbeQuery.eval, hi1]
                      | true =>
                          have hvalA : R.store (partFn A i0) idx = false := by
                            cases h : R.store (partFn A i0) idx <;>
                              simp [OneProbeQuery.eval, h] at htrueA ⊢
                          have hd2A : (dualRail A).2 idx = true :=
                            decide_eq_true ⟨i0, hvalA⟩
                          have hd2B : (dualRail B).2 idx = true := by rw [← h2_eq, hd2A]
                          rcases of_decide_eq_true hd2B with ⟨i1, hi1⟩
                          refine ⟨i1, ?_⟩
                          rw [← BitprobeTree.toOneProbe_eval (R.query r x) (R.depth_le r x)]
                          change (randOneProbe R r x).eval _ = true
                          rw [hq]
                          simp [OneProbeQuery.eval, hi1]
                rcases hexB with ⟨i1, hi1⟩
                calc
                  R.weight r
                    = (if (R.query r x).eval (R.store (partFn B i1)) = true then R.weight r else 0) := by
                        simp [hi1]
                  _ ≤ ∑ i : Fin K,
                        if (R.query r x).eval (R.store (partFn B i)) = true then R.weight r else 0 := by
                        refine Finset.single_le_sum
                          (f := fun i : Fin K =>
                            if (R.query r x).eval (R.store (partFn B i)) = true then R.weight r else 0)
                          (fun i _ => ?_) (Finset.mem_univ i1)
                        split_ifs
                        · exact R.weight_nonneg r
                        · exact le_rfl
            have hsum_le : (1 : ℚ) ≤ (K : ℚ) * ε := by
              calc
                (1 : ℚ) = ∑ r : Fin R.numCoins, R.weight r := R.weight_sum_one.symm
                _ ≤ ∑ r : Fin R.numCoins, ∑ i : Fin K,
                      if (R.query r x).eval (R.store (partFn B i)) = true then R.weight r else 0 :=
                    Finset.sum_le_sum (fun r _ => hcover r)
                _ = ∑ i : Fin K, ∑ r : Fin R.numCoins,
                      if (R.query r x).eval (R.store (partFn B i)) = true then R.weight r else 0 :=
                    Finset.sum_comm
                _ = ∑ i : Fin K, R.errorProb (partFn B i) x := by
                    refine Finset.sum_congr rfl ?_
                    intro i _
                    rw [← R.acceptProbTable_notMem (partFn B i) (hnotB i)]
                    rfl
                _ ≤ ∑ _i : Fin K, ε := Finset.sum_le_sum (fun i _ => hone.2 (partFn B i) x (hnotB i))
                _ = (K : ℚ) * ε := by simp
            linarith
          have hex : ∃ x : Fin m, (x ∈ S₁.val ∧ x ∉ S₂.val) ∨ (x ∈ S₂.val ∧ x ∉ S₁.val) := by
            by_contra hall
            push Not at hall
            apply hval_ne
            ext x
            specialize hall x
            tauto
          rcases hex with ⟨x, ⟨hx1, hx2⟩ | ⟨hx2, hx1⟩⟩
          · exact hcontra S₁ S₂ hEq x hx1 hx2
          · exact hcontra S₂ S₁ hEq.symm x hx2 hx1
        have hcard := Fintype.card_le_of_injective dualRail hinj
        rw [card_boundedSubset] at hcard
        have hcod : Fintype.card ((Fin s → Bool) × (Fin s → Bool)) = 2 ^ (2 * s) := by
          simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          rw [← Nat.pow_add]
          congr 1
          omega
        rwa [hcod] at hcard
  have hch : Nat.choose m (k * n) ≤ 2 ^ (2 * s) := by
    have hmem : k * n ∈ Finset.range (k * n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem) hsum
  have hlog : Nat.log 2 (Nat.choose m (k * n)) ≤ 2 * s := by
    by_cases hc : Nat.choose m (k * n) = 0
    · simp [hc]
    · by_contra hgt
      have hlt : 2 * s + 1 ≤ Nat.log 2 (Nat.choose m (k * n)) := by omega
      have hpow := Nat.pow_log_le_self 2 hc
      have h2 : 2 ^ (2 * s + 1) ≤ 2 ^ Nat.log 2 (Nat.choose m (k * n)) :=
        Nat.pow_le_pow_right (by omega) hlt
      have h3 : 2 ^ (2 * s + 1) = 2 * 2 ^ (2 * s) := by rw [Nat.pow_succ]; omega
      have hpos : 0 < 2 ^ (2 * s) := Nat.pos_of_ne_zero (by positivity)
      omega
  exact ⟨hsum, hch, hlog⟩

end DualRailLowerBound

/-! ## Section 4: Cauchy–Schwarz `Ω(n / ε²)` Lower Bound for One-Sided Error `1`-Bitprobe -/

section CauchySchwarzEpsSqLB

private theorem one_add_mul_one_sub_pow_le_one (n : Nat) {p : ℚ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 + (n : ℚ) * p) * (1 - p) ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hstep : (1 + ((k + 1 : Nat) : ℚ) * p) * (1 - p) ≤ 1 + (k : ℚ) * p := by
        push_cast
        have hsq : 0 ≤ ((k : ℚ) + 1) * p ^ 2 := by positivity
        nlinarith
      have hpow_nonneg : 0 ≤ (1 - p) ^ k := pow_nonneg (by linarith) k
      calc
        (1 + ((k + 1 : Nat) : ℚ) * p) * (1 - p) ^ (k + 1)
          = ((1 + ((k + 1 : Nat) : ℚ) * p) * (1 - p)) * (1 - p) ^ k := by
              rw [pow_succ]; ring
        _ ≤ (1 + (k : ℚ) * p) * (1 - p) ^ k := mul_le_mul_of_nonneg_right hstep hpow_nonneg
        _ ≤ 1 := ih

private theorem rat_cauchy_schwarz_div {ι : Type} [Fintype ι] (q c : ι → ℚ)
    (hc : ∀ u, 0 < c u) :
    (∑ u : ι, q u) ^ 2 ≤ (∑ u : ι, q u ^ 2 / c u) * (∑ u : ι, c u) := by
  have hnonneg :
      0 ≤ ∑ u : ι, ∑ v : ι, (q u * c v - q v * c u) ^ 2 / (c u * c v) := by
    refine Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => ?_))
    have hpos : 0 < c u * c v := mul_pos (hc u) (hc v)
    exact div_nonneg (sq_nonneg _) (le_of_lt hpos)
  have hexpand :
      (∑ u : ι, ∑ v : ι, (q u * c v - q v * c u) ^ 2 / (c u * c v)) =
      2 * (∑ u : ι, q u ^ 2 / c u) * (∑ v : ι, c v) - 2 * (∑ u : ι, q u) ^ 2 := by
    have hterm : ∀ u v : ι,
        (q u * c v - q v * c u) ^ 2 / (c u * c v) =
        (q u ^ 2 / c u) * c v + c u * (q v ^ 2 / c v) - 2 * q u * q v := by
      intro u v
      have hu : c u ≠ 0 := ne_of_gt (hc u)
      have hv : c v ≠ 0 := ne_of_gt (hc v)
      field_simp
      ring
    calc
      ∑ u : ι, ∑ v : ι, (q u * c v - q v * c u) ^ 2 / (c u * c v)
        = ∑ u : ι, ∑ v : ι, ((q u ^ 2 / c u) * c v + c u * (q v ^ 2 / c v) - 2 * q u * q v) := by
            refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hterm u v))
      _ = (∑ u : ι, ∑ v : ι, (q u ^ 2 / c u) * c v) +
          (∑ u : ι, ∑ v : ι, c u * (q v ^ 2 / c v)) -
          (∑ u : ι, ∑ v : ι, 2 * q u * q v) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ u : ι, q u ^ 2 / c u) * (∑ v : ι, c v) +
          (∑ u : ι, c u) * (∑ v : ι, q v ^ 2 / c v) -
          2 * (∑ u : ι, q u) * (∑ v : ι, q v) := by
            have h1 : (∑ u : ι, ∑ v : ι, (q u ^ 2 / c u) * c v) =
                (∑ u : ι, q u ^ 2 / c u) * (∑ v : ι, c v) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
            have h2 : (∑ u : ι, ∑ v : ι, c u * (q v ^ 2 / c v)) =
                (∑ u : ι, c u) * (∑ v : ι, q v ^ 2 / c v) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
            have h3 : (∑ u : ι, ∑ v : ι, 2 * q u * q v) =
                2 * (∑ u : ι, q u) * (∑ v : ι, q v) := by
              calc
                ∑ u : ι, ∑ v : ι, 2 * q u * q v
                  = ∑ u : ι, (2 * q u) * (∑ v : ι, q v) := by
                      refine Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
                _ = (∑ u : ι, 2 * q u) * (∑ v : ι, q v) := (Finset.sum_mul _ _ _).symm
                _ = (2 * ∑ u : ι, q u) * (∑ v : ι, q v) := by rw [← Finset.mul_sum]
            rw [h1, h2, h3]
      _ = 2 * (∑ u : ι, q u ^ 2 / c u) * (∑ v : ι, c v) - 2 * (∑ u : ι, q u) ^ 2 := by ring
  linarith

private theorem oneSided_light_subset_card_ge {m n s : Nat}
    (R : RandBitprobeScheme m n s 1) {ε : ℚ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hone : R.HasOneSidedError ε) :
    m - 2 * s ≤
      (Finset.univ.filter (fun x : Fin m => ∀ u : Fin s × Bool, queryLitProb R x u ≤ ε)).card := by
  classical
  let heavy : Finset (Fin m) :=
    Finset.univ.filter (fun x => ∃ u : Fin s × Bool, ε < queryLitProb R x u)
  let M0 : Finset (Fin m) :=
    Finset.univ.filter (fun x => ∀ u : Fin s × Bool, queryLitProb R x u ≤ ε)
  have hheavy_le : heavy.card ≤ 2 * s := by
    let pickU : { x : Fin m // x ∈ heavy } → Fin s × Bool :=
      fun x => (Finset.mem_filter.mp x.property).2.choose
    have hpick_spec : ∀ x : { x : Fin m // x ∈ heavy }, ε < queryLitProb R x.val (pickU x) :=
      fun x => (Finset.mem_filter.mp x.property).2.choose_spec
    have hpick_inj : Function.Injective pickU := by
      intro x y hEq
      by_contra hne
      have hval_ne : x.val ≠ y.val := fun h => hne (Subtype.ext h)
      have hpos_y : 0 < queryLitProb R y.val (pickU x) := by
        rw [hEq]; exact lt_trans hε0 (hpick_spec y)
      have hmem_y : pickU x ∈ queryLitSet R y.val :=
        (mem_queryLitSet_iff_pos R y.val (pickU x)).mpr hpos_y
      have hmass := oneSided_cover_free_mass R hone (singletonBoundedSubset hn y.val)
        (y := x.val) (by simp [singletonBoundedSubset, hval_ne])
      have hle_mass : queryLitProb R x.val (pickU x) ≤
          queryLitMass R x.val ((singletonBoundedSubset hn y.val).val.biUnion (queryLitSet R)) := by
        unfold queryLitMass
        refine Finset.single_le_sum (fun u _ => queryLitProb_nonneg R x.val u) ?_
        exact Finset.mem_biUnion.mpr ⟨y.val, Finset.mem_singleton_self y.val, hmem_y⟩
      linarith [hpick_spec x]
    have hcard := Fintype.card_le_of_injective pickU hpick_inj
    simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool, mul_comm] using hcard
  have hdisj : Disjoint heavy M0 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases (Finset.mem_filter.mp hx1).2 with ⟨u, hu⟩
    have hle := (Finset.mem_filter.mp hx2).2 u
    linarith
  have hunion : heavy ∪ M0 = Finset.univ := by
    ext x
    simp only [heavy, M0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    by_cases h : ∃ u : Fin s × Bool, ε < queryLitProb R x u
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  have hsum : heavy.card + M0.card = m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  change m - 2 * s ≤ M0.card
  omega

private theorem oneSided_eps_sq_algebra {s n m' : Nat} {ε : ℚ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hm'_pos : 0 < m')
    (W : Fin s × Bool → ℚ) (deg : Fin s × Bool → Nat)
    (hW_nonneg : ∀ u, 0 ≤ W u)
    (hdeg_le : ∀ u, deg u ≤ m')
    (hW_le_deg : ∀ u, W u ≤ (deg u : ℚ) * ε)
    (hsum_W_ge : (1 - ε) * (m' : ℚ) ≤ ∑ u : Fin s × Bool, W u)
    (hdiv_bound :
      ∑ u : Fin s × Bool, (W u / (m' : ℚ)) * (1 - (1 - (deg u : ℚ) / (m' : ℚ)) ^ n) ≤
      ε + (n : ℚ) / (m' : ℚ)) :
    (1 - ε) ^ 2 * (n : ℚ) ≤
      (ε + (n : ℚ) / (m' : ℚ)) * (2 * (s : ℚ) * ε + (1 - ε) * (n : ℚ)) := by
  have hm'_qpos : (0 : ℚ) < (m' : ℚ) := Nat.cast_pos.mpr hm'_pos
  let qv : Fin s × Bool → ℚ := fun u => (n : ℚ) * W u / (ε * (m' : ℚ))
  have hqv_nonneg : ∀ u, 0 ≤ qv u := fun u => by
    unfold qv
    have h1 := hW_nonneg u
    positivity
  have hterm_lb : ∀ u : Fin s × Bool,
      (ε / (n : ℚ)) * (qv u ^ 2 / (1 + qv u)) ≤
      (W u / (m' : ℚ)) * (1 - (1 - (deg u : ℚ) / (m' : ℚ)) ^ n) := by
    intro u
    let p : ℚ := (deg u : ℚ) / (m' : ℚ)
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := (div_le_one hm'_qpos).mpr (by exact_mod_cast hdeg_le u)
    have hbern := one_add_mul_one_sub_pow_le_one n hp0 hp1
    have hden_pos : 0 < 1 + (n : ℚ) * p := by positivity
    have h1sub : (n : ℚ) * p / (1 + (n : ℚ) * p) ≤ 1 - (1 - p) ^ n := by
      have h1 : (1 - p) ^ n ≤ 1 / (1 + (n : ℚ) * p) := (le_div_iff₀' hden_pos).mpr hbern
      have h2 : (n : ℚ) * p / (1 + (n : ℚ) * p) = 1 - 1 / (1 + (n : ℚ) * p) := by
        field_simp
        ring
      linarith
    have hqv_le : qv u ≤ (n : ℚ) * p := by
      unfold qv p
      have hW := hW_le_deg u
      have hpos : 0 < ε * (m' : ℚ) := mul_pos hε0 hm'_qpos
      rw [div_le_iff₀ hpos]
      have hmul : (n : ℚ) * W u ≤ (n : ℚ) * ((deg u : ℚ) * ε) :=
        mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n)
      have hEq : (n : ℚ) * ((deg u : ℚ) / (m' : ℚ)) * (ε * (m' : ℚ)) =
          (n : ℚ) * ((deg u : ℚ) * ε) := by
        have hm'_ne : (m' : ℚ) ≠ 0 := ne_of_gt hm'_qpos
        field_simp
      linarith
    have hmono : qv u / (1 + qv u) ≤ (n : ℚ) * p / (1 + (n : ℚ) * p) := by
      have hd1 : 0 < 1 + qv u := by linarith [hqv_nonneg u]
      rw [div_le_div_iff₀ hd1 hden_pos]
      nlinarith
    have hW_eq : W u / (m' : ℚ) = (ε / (n : ℚ)) * qv u := by
      unfold qv
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hε_ne : ε ≠ 0 := ne_of_gt hε0
      have hm'_ne : (m' : ℚ) ≠ 0 := ne_of_gt hm'_qpos
      field_simp
    have hstep := mul_le_mul_of_nonneg_left (le_trans hmono h1sub)
      (div_nonneg (hW_nonneg u) (le_of_lt hm'_qpos))
    have hEqL : (W u / (m' : ℚ)) * (qv u / (1 + qv u)) =
        (ε / (n : ℚ)) * (qv u ^ 2 / (1 + qv u)) := by
      rw [hW_eq]
      ring
    linarith
  have hcs := rat_cauchy_schwarz_div qv (fun u => 1 + qv u) (fun u => by linarith [hqv_nonneg u])
  let Sq : ℚ := ∑ u : Fin s × Bool, qv u
  have hSq_ge : (1 - ε) * (n : ℚ) / ε ≤ Sq := by
    have hSq_eq : Sq = (n : ℚ) / (ε * (m' : ℚ)) * ∑ u : Fin s × Bool, W u := by
      unfold Sq qv
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => by ring)
    rw [hSq_eq]
    have hpos : 0 ≤ (n : ℚ) / (ε * (m' : ℚ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_W_ge hpos
    have hEq : (n : ℚ) / (ε * (m' : ℚ)) * ((1 - ε) * (m' : ℚ)) = (1 - ε) * (n : ℚ) / ε := by
      have hm'_ne : (m' : ℚ) ≠ 0 := ne_of_gt hm'_qpos
      have hε_ne : ε ≠ 0 := ne_of_gt hε0
      field_simp
    linarith
  have hsum_c : ∑ u : Fin s × Bool, (1 + qv u) = 2 * (s : ℚ) + Sq := by
    rw [Finset.sum_add_distrib]
    simp [Sq, Fintype.card_prod, Fintype.card_bool, mul_comm]
  rw [hsum_c] at hcs
  have hsum_lb : (ε / (n : ℚ)) * (∑ u : Fin s × Bool, qv u ^ 2 / (1 + qv u)) ≤
      ε + (n : ℚ) / (m' : ℚ) := by
    calc
      (ε / (n : ℚ)) * (∑ u : Fin s × Bool, qv u ^ 2 / (1 + qv u))
        = ∑ u : Fin s × Bool, (ε / (n : ℚ)) * (qv u ^ 2 / (1 + qv u)) := Finset.mul_sum _ _ _
      _ ≤ ∑ u : Fin s × Bool, (W u / (m' : ℚ)) * (1 - (1 - (deg u : ℚ) / (m' : ℚ)) ^ n) :=
          Finset.sum_le_sum (fun u _ => hterm_lb u)
      _ ≤ ε + (n : ℚ) / (m' : ℚ) := hdiv_bound
  have h2sSq_pos : 0 < 2 * (s : ℚ) + Sq := by
    have h1 : 0 < (1 - ε) * (n : ℚ) / ε := by
      have h1e : 0 < 1 - ε := by linarith
      have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
      positivity
    linarith
  have hSq_bound : (ε / (n : ℚ)) * (Sq ^ 2 / (2 * (s : ℚ) + Sq)) ≤ ε + (n : ℚ) / (m' : ℚ) := by
    have h1 : Sq ^ 2 / (2 * (s : ℚ) + Sq) ≤ ∑ u : Fin s × Bool, qv u ^ 2 / (1 + qv u) :=
      (div_le_iff₀ h2sSq_pos).mpr hcs
    have h2 : 0 ≤ ε / (n : ℚ) := by positivity
    exact le_trans (mul_le_mul_of_nonneg_left h1 h2) hsum_lb
  let t0 : ℚ := (1 - ε) * (n : ℚ) / ε
  have ht0_pos : 0 < t0 := by
    unfold t0
    have h1e : 0 < 1 - ε := by linarith
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    positivity
  have h2st0_pos : 0 < 2 * (s : ℚ) + t0 := by linarith
  have hmono_t : t0 ^ 2 / (2 * (s : ℚ) + t0) ≤ Sq ^ 2 / (2 * (s : ℚ) + Sq) := by
    rw [div_le_div_iff₀ h2st0_pos h2sSq_pos]
    have hdiff : 0 ≤ (Sq - t0) * (2 * (s : ℚ) * (Sq + t0) + Sq * t0) := by
      have hs0 : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
      have h1 : 0 ≤ Sq - t0 := by linarith
      have h2 : 0 ≤ 2 * (s : ℚ) * (Sq + t0) + Sq * t0 := by nlinarith
      exact mul_nonneg h1 h2
    linarith
  have hstep_t0 : (ε / (n : ℚ)) * (t0 ^ 2 / (2 * (s : ℚ) + t0)) ≤ ε + (n : ℚ) / (m' : ℚ) :=
    le_trans (mul_le_mul_of_nonneg_left hmono_t (by positivity)) hSq_bound
  have hden2_pos : 0 < 2 * (s : ℚ) * ε + (1 - ε) * (n : ℚ) := by
    have h1e : 0 < 1 - ε := by linarith
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    have hs0 : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
    nlinarith
  have hsimp_t0 : (ε / (n : ℚ)) * (t0 ^ 2 / (2 * (s : ℚ) + t0)) =
      (1 - ε) ^ 2 * (n : ℚ) / (2 * (s : ℚ) * ε + (1 - ε) * (n : ℚ)) := by
    unfold t0
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hε_ne : ε ≠ 0 := ne_of_gt hε0
    have hd_ne : 2 * (s : ℚ) * ε + (1 - ε) * (n : ℚ) ≠ 0 := ne_of_gt hden2_pos
    field_simp
  rw [hsimp_t0] at hstep_t0
  exact (div_le_iff₀ hden2_pos).mp hstep_t0

/-- **BMRS One-Sided Error `1`-Bitprobe `Ω(n / ε²)` Lower Bound
(`bmrs02_rand_1probe_one_sided_eps_sq_lb`):**
For every randomized `1`-bitprobe scheme `R : RandBitprobeScheme m n s 1` with one-sided error
`ε ∈ (0, 1 / 2)` (`1 ≤ n`) and `2 * s < m`, letting `m' = m - 2 * s`:
`(1 - ε) ^ 2 * (n : ℚ) ≤ (ε + (n : ℚ) / (m' : ℚ)) * (2 * (s : ℚ) * ε + (1 - ε) * (n : ℚ))`. -/
theorem bmrs02_rand_1probe_one_sided_eps_sq_lb {m n s : Nat}
    (R : RandBitprobeScheme m n s 1) {ε : ℚ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hone : R.HasOneSidedError ε) (h2s : 2 * s < m) :
    (1 - ε) ^ 2 * (n : ℚ) ≤
      (ε + (n : ℚ) / ((m - 2 * s : Nat) : ℚ)) *
        (2 * (s : ℚ) * ε + (1 - ε) * (n : ℚ)) := by
  classical
  let M0 : Finset (Fin m) :=
    Finset.univ.filter (fun x => ∀ u : Fin s × Bool, queryLitProb R x u ≤ ε)
  have hM0_card_ge : m - 2 * s ≤ M0.card := oneSided_light_subset_card_ge R hn hε0 hone
  have hM0_pos : 0 < M0.card := by omega
  let m' : Nat := M0.card
  have hm'_pos : (0 : ℚ) < (m' : ℚ) := Nat.cast_pos.mpr hM0_pos
  let M0T := { x : Fin m // x ∈ M0 }
  have hcard_M0T : Fintype.card M0T = m' := Fintype.card_coe M0
  let W : Fin s × Bool → ℚ := fun u => ∑ y : M0T, queryLitProb R y.val u
  let deg : Fin s × Bool → Nat :=
    fun u => (Finset.univ.filter (fun x : M0T => u ∈ queryLitSet R x.val)).card
  have hW_nonneg : ∀ u, 0 ≤ W u := fun u =>
    Finset.sum_nonneg (fun y _ => queryLitProb_nonneg R y.val u)
  have hdeg_le : ∀ u, deg u ≤ m' := fun u => by
    rw [← hcard_M0T]
    exact Finset.card_le_univ _
  have hW_le_deg : ∀ u, W u ≤ (deg u : ℚ) * ε := by
    intro u
    unfold W deg
    have hsplit : ∑ y : M0T, queryLitProb R y.val u =
        ∑ y ∈ Finset.univ.filter (fun x : M0T => u ∈ queryLitSet R x.val),
          queryLitProb R y.val u := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro y _ hy
      have hnot : u ∉ queryLitSet R y.val := by
        simpa [Finset.mem_filter] using hy
      exact queryLitProb_eq_zero_of_notMem R y.val hnot
    rw [hsplit]
    calc
      ∑ y ∈ Finset.univ.filter (fun x : M0T => u ∈ queryLitSet R x.val), queryLitProb R y.val u
        ≤ ∑ _y ∈ Finset.univ.filter (fun x : M0T => u ∈ queryLitSet R x.val), ε := by
          refine Finset.sum_le_sum ?_
          intro y _
          exact (Finset.mem_filter.mp y.property).2 u
      _ = ((Finset.univ.filter (fun x : M0T => u ∈ queryLitSet R x.val)).card : ℚ) * ε := by simp
  have hsum_W_ge : (1 - ε) * (m' : ℚ) ≤ ∑ u : Fin s × Bool, W u := by
    unfold W
    rw [Finset.sum_comm]
    calc
      (1 - ε) * (m' : ℚ) = ∑ _y : M0T, (1 - ε) := by simp [hcard_M0T]; ring
      _ ≤ ∑ y : M0T, ∑ u : Fin s × Bool, queryLitProb R y.val u := by
          refine Finset.sum_le_sum ?_
          intro y _
          have htot := oneSided_constTrue_add_litMass_eq_one R hn hone y.val
          have hct := oneSided_constTrueProb_le R hone y.val
          linarith
  let Uof : (Fin n → M0T) → Finset (Fin s × Bool) :=
    fun xs => (Finset.univ.image (fun i : Fin n => (xs i).val)).biUnion (queryLitSet R)
  have hupper :
      ∑ xs : Fin n → M0T, ∑ y : M0T, queryLitMass R y.val (Uof xs) ≤
      ε * (m' : ℚ) ^ (n + 1) + (n : ℚ) * (m' : ℚ) ^ n := by
    have hper_xs : ∀ xs : Fin n → M0T,
        ∑ y : M0T, queryLitMass R y.val (Uof xs) ≤ ε * (m' : ℚ) + (n : ℚ) := by
      intro xs
      let Sx : Finset (Fin m) := Finset.univ.image (fun i : Fin n => (xs i).val)
      have hSx_card : Sx.card ≤ n := by
        calc
          Sx.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := by simp
      let BSx : BoundedSubset m n := ⟨Sx, hSx_card⟩
      have hterm_y : ∀ y : M0T,
          queryLitMass R y.val (Uof xs) ≤ ε + if y.val ∈ Sx then 1 else 0 := by
        intro y
        by_cases hy : y.val ∈ Sx
        · simp only [hy, ↓reduceIte]
          have hle1 : queryLitMass R y.val (Uof xs) ≤ 1 := by
            unfold queryLitMass
            have htot := oneSided_constTrue_add_litMass_eq_one R hn hone y.val
            have hct_nonneg : 0 ≤ queryConstTrueProb R y.val := by
              unfold queryConstTrueProb
              refine Finset.sum_nonneg (fun r _ => ?_)
              split_ifs
              · exact R.weight_nonneg r
              · exact le_rfl
            have hsub : ∑ u ∈ Uof xs, queryLitProb R y.val u ≤
                ∑ u : Fin s × Bool, queryLitProb R y.val u :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun u _ _ => queryLitProb_nonneg R y.val u)
            linarith
          linarith
        · simp only [hy, ↓reduceIte, add_zero]
          exact oneSided_cover_free_mass R hone BSx hy
      have hhit_card : (Finset.univ.filter (fun y : M0T => y.val ∈ Sx)).card ≤ n := by
        have himg_sub : (Finset.univ.filter (fun y : M0T => y.val ∈ Sx)).image Subtype.val ⊆ Sx := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact (Finset.mem_filter.mp hy).2
        calc
          (Finset.univ.filter (fun y : M0T => y.val ∈ Sx)).card
            = ((Finset.univ.filter (fun y : M0T => y.val ∈ Sx)).image Subtype.val).card :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ Sx.card := Finset.card_le_card himg_sub
          _ ≤ n := hSx_card
      calc
        ∑ y : M0T, queryLitMass R y.val (Uof xs)
          ≤ ∑ y : M0T, (ε + if y.val ∈ Sx then (1 : ℚ) else 0) :=
              Finset.sum_le_sum (fun y _ => hterm_y y)
        _ = (∑ _y : M0T, ε) + ∑ y : M0T, (if y.val ∈ Sx then (1 : ℚ) else 0) :=
              Finset.sum_add_distrib
        _ = (m' : ℚ) * ε + ((Finset.univ.filter (fun y : M0T => y.val ∈ Sx)).card : ℚ) := by
              simp [hcard_M0T, Finset.sum_boole]
        _ ≤ ε * (m' : ℚ) + (n : ℚ) := by
              have hq : ((Finset.univ.filter (fun y : M0T => y.val ∈ Sx)).card : ℚ) ≤ (n : ℚ) := by
                exact_mod_cast hhit_card
              linarith
    have hcard_fn : Fintype.card (Fin n → M0T) = m' ^ n := by
      simp [Fintype.card_pi, hcard_M0T]
    calc
      ∑ xs : Fin n → M0T, ∑ y : M0T, queryLitMass R y.val (Uof xs)
        ≤ ∑ _xs : Fin n → M0T, (ε * (m' : ℚ) + (n : ℚ)) :=
            Finset.sum_le_sum (fun xs _ => hper_xs xs)
      _ = (m' ^ n : ℚ) * (ε * (m' : ℚ) + (n : ℚ)) := by
            simp [hcard_fn]; ring
      _ = ε * (m' : ℚ) ^ (n + 1) + (n : ℚ) * (m' : ℚ) ^ n := by
            rw [pow_succ]; ring
  have hlower_exact :
      ∑ xs : Fin n → M0T, ∑ y : M0T, queryLitMass R y.val (Uof xs) =
      ∑ u : Fin s × Bool, W u * ((m' : ℚ) ^ n - ((m' - deg u : Nat) : ℚ) ^ n) := by
    have hswap :
        ∑ xs : Fin n → M0T, ∑ y : M0T, queryLitMass R y.val (Uof xs) =
        ∑ u : Fin s × Bool,
          ∑ xs : Fin n → M0T, if u ∈ Uof xs then W u else 0 := by
      calc
        ∑ xs : Fin n → M0T, ∑ y : M0T, ∑ u ∈ Uof xs, queryLitProb R y.val u
          = ∑ xs : Fin n → M0T, ∑ u : Fin s × Bool,
              if u ∈ Uof xs then W u else 0 := by
              refine Finset.sum_congr rfl ?_
              intro xs _
              rw [Finset.sum_comm]
              rw [← Finset.sum_filter]
              have hfilt : Finset.univ.filter (fun u : Fin s × Bool => u ∈ Uof xs) = Uof xs := by
                ext u; simp
              rw [hfilt]
        _ = ∑ u : Fin s × Bool, ∑ xs : Fin n → M0T, if u ∈ Uof xs then W u else 0 :=
              Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl ?_
    intro u _
    have hmiss_card :
        (Finset.univ.filter (fun xs : Fin n → M0T => u ∉ Uof xs)).card = (m' - deg u) ^ n := by
      let Avoid := { x : M0T // u ∉ queryLitSet R x.val }
      have hcard_avoid : Fintype.card Avoid = m' - deg u := by
        rw [Fintype.card_subtype_compl, hcard_M0T, Fintype.card_subtype]
      let e : { xs : Fin n → M0T // u ∉ Uof xs } ≃ (Fin n → Avoid) :=
        { toFun := fun xs i => ⟨xs.val i, fun hmem => xs.property (by
            exact Finset.mem_biUnion.mpr
              ⟨(xs.val i).val, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hmem⟩)⟩
          invFun := fun f => ⟨fun i => (f i).val, fun hmem => by
            rcases Finset.mem_biUnion.mp hmem with ⟨z, hz, huz⟩
            rcases Finset.mem_image.mp hz with ⟨i, _, hzi⟩
            rw [← hzi] at huz
            exact (f i).property huz⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e]
      simp [Fintype.card_pi, hcard_avoid]
    have hhit_add_miss :
        (Finset.univ.filter (fun xs : Fin n → M0T => u ∈ Uof xs)).card +
        (Finset.univ.filter (fun xs : Fin n → M0T => u ∉ Uof xs)).card = m' ^ n := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun xs : Fin n → M0T => u ∈ Uof xs))
          (Finset.univ.filter (fun xs : Fin n → M0T => u ∉ Uof xs)) := by
        rw [Finset.disjoint_left]
        intro xs h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion :
          Finset.univ.filter (fun xs : Fin n → M0T => u ∈ Uof xs) ∪
          Finset.univ.filter (fun xs : Fin n → M0T => u ∉ Uof xs) = Finset.univ := by
        ext xs
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard_M0T]
    have hhit_q :
        ((Finset.univ.filter (fun xs : Fin n → M0T => u ∈ Uof xs)).card : ℚ) =
        (m' : ℚ) ^ n - ((m' - deg u : Nat) : ℚ) ^ n := by
      have hnat : (Finset.univ.filter (fun xs : Fin n → M0T => u ∈ Uof xs)).card +
          (m' - deg u) ^ n = m' ^ n := by
        rwa [hmiss_card] at hhit_add_miss
      have hq : ((Finset.univ.filter (fun xs : Fin n → M0T => u ∈ Uof xs)).card : ℚ) +
          (((m' - deg u : Nat) : ℚ) ^ n) = (m' : ℚ) ^ n := by
        exact_mod_cast hnat
      linarith
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hhit_q, mul_comm]
  have hdiv_bound :
      ∑ u : Fin s × Bool, (W u / (m' : ℚ)) * (1 - (1 - (deg u : ℚ) / (m' : ℚ)) ^ n) ≤
      ε + (n : ℚ) / (m' : ℚ) := by
    have hpow_pos : (0 : ℚ) < (m' : ℚ) ^ (n + 1) := by positivity
    have hle := hupper
    rw [hlower_exact] at hle
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hpow_pos)
    have hR : (ε * (m' : ℚ) ^ (n + 1) + (n : ℚ) * (m' : ℚ) ^ n) / (m' : ℚ) ^ (n + 1) =
        ε + (n : ℚ) / (m' : ℚ) := by
      have hm'_ne : (m' : ℚ) ≠ 0 := ne_of_gt hm'_pos
      rw [pow_succ]
      field_simp
    have hL : (∑ u : Fin s × Bool, W u * ((m' : ℚ) ^ n - ((m' - deg u : Nat) : ℚ) ^ n)) /
        (m' : ℚ) ^ (n + 1) =
        ∑ u : Fin s × Bool, (W u / (m' : ℚ)) * (1 - (1 - (deg u : ℚ) / (m' : ℚ)) ^ n) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro u _
      have hsub : ((m' - deg u : Nat) : ℚ) = (m' : ℚ) - (deg u : ℚ) := Nat.cast_sub (hdeg_le u)
      have hm'_ne : (m' : ℚ) ≠ 0 := ne_of_gt hm'_pos
      rw [hsub]
      have h1 : (1 - (deg u : ℚ) / (m' : ℚ)) ^ n = ((m' : ℚ) - (deg u : ℚ)) ^ n / (m' : ℚ) ^ n := by
        rw [← div_pow]
        congr 1
        field_simp
      rw [h1, pow_succ]
      field_simp
    linarith
  have halg := oneSided_eps_sq_algebra hn hε0 hε1 hM0_pos W deg
    hW_nonneg hdeg_le hW_le_deg hsum_W_ge hdiv_bound
  have hden2_nonneg : 0 ≤ 2 * (s : ℚ) * ε + (1 - ε) * (n : ℚ) := by
    have h1e : 0 ≤ 1 - ε := by linarith
    have hs0 : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
    have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    nlinarith
  have hm_sub_pos : (0 : ℚ) < ((m - 2 * s : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hm_sub_le : ((m - 2 * s : Nat) : ℚ) ≤ (m' : ℚ) := by exact_mod_cast hM0_card_ge
  have hfrac_le : (n : ℚ) / (m' : ℚ) ≤ (n : ℚ) / ((m - 2 * s : Nat) : ℚ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) hm_sub_pos hm_sub_le
  exact le_trans halg (mul_le_mul_of_nonneg_right (by linarith) hden2_nonneg)

/-- **Clean `Ω(n / ε²)` Corollary (`bmrs02_rand_1probe_one_sided_eps_sq_clean`):**
When `ε ∈ (0, 1 / 4]`, `1 ≤ n`, `2 * s < m`, and `(n : ℚ) ≤ ε * ((m - 2 * s : Nat) : ℚ)`, every
one-sided error `1`-bitprobe scheme satisfies `3 * (n : ℚ) ≤ 64 * ε ^ 2 * (s : ℚ)`. -/
theorem bmrs02_rand_1probe_one_sided_eps_sq_clean {m n s : Nat}
    (R : RandBitprobeScheme m n s 1) {ε : ℚ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hone : R.HasOneSidedError ε) (h2s : 2 * s < m)
    (hmn : (n : ℚ) ≤ ε * ((m - 2 * s : Nat) : ℚ)) :
    3 * (n : ℚ) ≤ 64 * ε ^ 2 * (s : ℚ) := by
  have hlb := bmrs02_rand_1probe_one_sided_eps_sq_lb R hn hε0 (by linarith) hone h2s
  have hm_pos : (0 : ℚ) < ((m - 2 * s : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hfrac : (n : ℚ) / ((m - 2 * s : Nat) : ℚ) ≤ ε := (div_le_iff₀ hm_pos).mpr hmn
  have hden_nonneg : 0 ≤ 2 * (s : ℚ) * ε + (1 - ε) * (n : ℚ) := by
    have h1e : 0 ≤ 1 - ε := by linarith
    have hs0 : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
    have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    nlinarith
  have h1 : (1 - ε) ^ 2 * (n : ℚ) ≤ (2 * ε) * (2 * (s : ℚ) * ε + (1 - ε) * (n : ℚ)) :=
    le_trans hlb (mul_le_mul_of_nonneg_right (by linarith) hden_nonneg)
  -- `((1 - ε)^2 - 2 ε (1 - ε)) = (1 - ε)(1 - 3 ε) ≥ (3/4)(1/4) = 3/16`, while `4 s ε^2` is RHS.
  have hcoef : (3 / 16 : ℚ) ≤ (1 - ε) ^ 2 - 2 * ε * (1 - ε) := by
    have h1e : (3 / 4 : ℚ) ≤ 1 - ε := by linarith
    have h3e : (1 / 4 : ℚ) ≤ 1 - 3 * ε := by linarith
    nlinarith
  have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  have h2 : (3 / 16 : ℚ) * (n : ℚ) ≤ ((1 - ε) ^ 2 - 2 * ε * (1 - ε)) * (n : ℚ) :=
    mul_le_mul_of_nonneg_right hcoef hn0
  linarith

end CauchySchwarzEpsSqLB

/-! ## Section 5: Exponential & Polynomial-vs.-Logarithmic Separations -/

section ExponentialSeparations

private theorem exists_pow2_gt_pow_linear (E A : Nat) :
    ∃ K : Nat, 1 ≤ K ∧ A * (K + 2) ^ E < 2 ^ K := by
  have hsq : ∀ t : Nat, (t + 4) ^ 2 ≤ 2 ^ (t + 4) := by
    intro t
    induction t with
    | zero => decide
    | succ j ih =>
        have h1 : (j + 1 + 4) ^ 2 ≤ 2 * (j + 4) ^ 2 := by
          have ha : (j + 1 + 4) ^ 2 = j ^ 2 + 10 * j + 25 := by ring
          have hb : 2 * (j + 4) ^ 2 = 2 * j ^ 2 + 16 * j + 32 := by ring
          omega
        have h2 : 2 ^ (j + 1 + 4) = 2 * 2 ^ (j + 4) := by
          have : j + 1 + 4 = (j + 4) + 1 := by omega
          rw [this, Nat.pow_succ]; ring
        omega
  let r := A + E + 6
  have hr_sq : r ^ 2 ≤ 2 ^ r := by
    have := hsq (A + E + 2)
    simpa [r, Nat.add_assoc] using this
  have hlin : A + (r + 1) * E ≤ r ^ 2 := by
    have ha : A + (r + 1) * E = A + A * E + E ^ 2 + 7 * E := by dsimp only [r]; ring
    have hb : r ^ 2 = A ^ 2 + 2 * (A * E) + 12 * A + E ^ 2 + 12 * E + 36 := by dsimp only [r]; ring
    omega
  let K := 2 ^ r
  have hK2 : 2 ≤ K := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [K] using this
  refine ⟨K, by omega, ?_⟩
  have hKadd : K + 2 ≤ 2 ^ (r + 1) := by
    have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
    omega
  have hA : A < 2 ^ A := Nat.lt_two_pow_self
  have hposE : 0 < (2 ^ (r + 1)) ^ E := Nat.pos_of_ne_zero (by positivity)
  calc
    A * (K + 2) ^ E ≤ A * (2 ^ (r + 1)) ^ E := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hKadd E)
    _ < 2 ^ A * (2 ^ (r + 1)) ^ E := Nat.mul_lt_mul_of_pos_right hA hposE
    _ = 2 ^ (A + (r + 1) * E) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (le_trans hlin hr_sq)

private theorem exists_pow2_gt_mul_quad (A : Nat) :
    ∃ K : Nat, 1 ≤ K ∧ A * (K + 2) ^ 2 < 2 ^ K :=
  exists_pow2_gt_pow_linear 2 A

/-- **Unconditional Exponential Deterministic-vs.-Randomized `1`-Bitprobe Separation
(`bmrs02_det_vs_rand_1probe_sep`):**
Unifies the exact `s ≥ m` deterministic `1`-bitprobe barrier with BOTH the existential
`O((n / ε²) log m)` and explicit computable polynomial-hash `O((n² / ε²) log² m)` randomized
`1`-bitprobe schemes, proving an arbitrary-factor separation `C * s < m` for every `C, n, q`. -/
theorem bmrs02_det_vs_rand_1probe_sep :
    -- (1) Deterministic `1`-bitprobe requires `s ≥ m` for all `n ≥ 1`.
    (∀ {m n s : Nat} (_D : DetBitprobeScheme m n s 1), 1 ≤ n → m ≤ s) ∧
    -- (2) Existential `O((n / ε²) log m)` randomized `1`-bitprobe upper bound.
    (∀ {m n q : Nat}, 2 ≤ m → 1 ≤ n → 1 ≤ q →
      ∃ R : RandBitprobeScheme m n (96 * n * q ^ 2 * (Nat.log 2 m + 2)) 1,
        R.HasTwoSidedError (1 / (q : ℚ))) ∧
    -- (3) Explicit polynomial-hash `O((n² / ε²) log² m)` one-sided `1`-bitprobe upper bound.
    (∀ {m n q : Nat}, 2 ≤ m → 1 ≤ n → 1 ≤ q →
      ∃ (p : Nat) (hp : p.Prime),
        p * p ≤ 4 * (n * Nat.log 2 m * q + 2) ^ 2 ∧
        (polyHashScheme m n p (Nat.log 2 m + 1) hp.pos).HasOneSidedError (1 / (q : ℚ))) ∧
    -- (4) Arbitrary-factor separation: for every `C, n ≥ 1, q ≥ 1`, there exists `m ≥ 2` where
    -- BOTH existential AND explicit randomized `1`-probe schemes beat `m` by factor `> C`.
    (∀ (C n q : Nat), 1 ≤ n → 1 ≤ q →
      ∃ m : Nat, 2 ≤ m ∧
        (∀ s : Nat, (∃ _D : DetBitprobeScheme m n s 1, True) → m ≤ s) ∧
        (∃ s₁ : Nat, C * s₁ < m ∧
          ∃ R₁ : RandBitprobeScheme m n s₁ 1, R₁.HasTwoSidedError (1 / (q : ℚ))) ∧
        (∃ (p : Nat) (hp : p.Prime), C * (p * p) < m ∧
          (polyHashScheme m n p (Nat.log 2 m + 1) hp.pos).HasOneSidedError (1 / (q : ℚ)))) := by
  refine ⟨fun D hn => det_1probe_space_ge_m D hn,
    fun hm hn hq => bmrs02_existential_rand_1probe_ub hm hn hq,
    fun hm hn hq => ?_,
    fun C n q hn hq => ?_⟩
  · rcases bmrs02_explicit_polyhash_1probe_ub hm hn hq with ⟨p, hp, _, hsq, herr⟩
    exact ⟨p, hp, hsq, herr⟩
  · let A := (C + 1) * (96 * n * q ^ 2 + 4 * (n * q + 2) ^ 2)
    rcases exists_pow2_gt_mul_quad A with ⟨K, hK1, hAK⟩
    let m := 2 ^ K
    have hm2 : 2 ≤ m := by
      have h1 : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK1
      simpa using h1
    have hlogm : Nat.log 2 m = K := Nat.log_pow (by omega : 1 < 2) K
    refine ⟨m, hm2, fun s ⟨D, _⟩ => det_1probe_space_ge_m D hn, ?_, ?_⟩
    · let s₁ := 96 * n * q ^ 2 * (Nat.log 2 m + 2)
      rcases bmrs02_existential_rand_1probe_ub hm2 hn hq with ⟨R₁, hR₁⟩
      refine ⟨s₁, ?_, R₁, hR₁⟩
      have hs₁_le : C * s₁ ≤ A * (K + 2) ^ 2 := by
        have hK2 : K + 2 ≤ (K + 2) ^ 2 := by nlinarith
        have h1 : C * (96 * n * q ^ 2) ≤ A := by
          dsimp only [A]
          nlinarith
        calc
          C * s₁ = (C * (96 * n * q ^ 2)) * (K + 2) := by
            dsimp only [s₁]; rw [hlogm]; ring
          _ ≤ A * (K + 2) ^ 2 := Nat.mul_le_mul h1 hK2
      exact lt_of_le_of_lt hs₁_le hAK
    · rcases bmrs02_explicit_polyhash_1probe_ub hm2 hn hq with ⟨p, hp, _, hsq, herr⟩
      refine ⟨p, hp, ?_, herr⟩
      have hp_le : C * (p * p) ≤ A * (K + 2) ^ 2 := by
        have hB_le : n * K * q + 2 ≤ (n * q + 2) * (K + 2) := by nlinarith
        have hB2_le : (n * K * q + 2) ^ 2 ≤ (n * q + 2) ^ 2 * (K + 2) ^ 2 := by
          rw [← Nat.mul_pow]
          exact Nat.pow_le_pow_left hB_le 2
        have hsq' : p * p ≤ 4 * (n * q + 2) ^ 2 * (K + 2) ^ 2 := by
          rw [hlogm] at hsq
          calc
            p * p ≤ 4 * (n * K * q + 2) ^ 2 := hsq
            _ ≤ 4 * ((n * q + 2) ^ 2 * (K + 2) ^ 2) := Nat.mul_le_mul_left 4 hB2_le
            _ = 4 * (n * q + 2) ^ 2 * (K + 2) ^ 2 := by ring
        have hC_le : C * (4 * (n * q + 2) ^ 2) ≤ A := by
          exact Nat.mul_le_mul (Nat.le_succ C) (Nat.le_add_left _ _)
        calc
          C * (p * p) ≤ C * (4 * (n * q + 2) ^ 2 * (K + 2) ^ 2) := Nat.mul_le_mul_left C hsq'
          _ = (C * (4 * (n * q + 2) ^ 2)) * (K + 2) ^ 2 := by ring
          _ ≤ A * (K + 2) ^ 2 := Nat.mul_le_mul_right _ hC_le
      exact lt_of_le_of_lt hp_le hAK

/-- **Deterministic `t`-Probe Lower Bounds & Polynomial-vs.-Logarithmic Separation
(`bmrs02_det_tprobe_lb_and_contrast`):**
Unifies the adaptive and non-adaptive deterministic `t`-probe lower bounds from
`BMRS02BitprobeMembershipCore` and proves that for every fixed `t ≥ 1` and factor `C`, there exists
a universe size `m ≥ 2` where every deterministic `t`-bitprobe scheme for `n = 1` uses space `s`
with `C * s_rand < s` against a randomized `1`-bitprobe scheme with error `≤ 1 / 4`. -/
theorem bmrs02_det_tprobe_lb_and_contrast :
    -- (1) Deterministic adaptive `t`-probe tree-counting lower bound (`n ≥ 1`).
    (∀ {m n s t : Nat} (_D : DetBitprobeScheme m n s t), 1 ≤ n →
      m ≤ (s + 1) ^ (2 ^ t - 1) * 2 ^ (2 ^ t)) ∧
    -- (2) Deterministic non-adaptive `t`-probe tree-counting lower bound (`n ≥ 1`).
    (∀ {m n s t : Nat} (_D : DetNonAdaptiveBitprobeScheme m n s t), 1 ≤ n →
      m ≤ s ^ t * 2 ^ (2 ^ t)) ∧
    -- (3) Deterministic adaptive `t`-probe `n`-dependent lower bound (`2^t - 1 < n ≤ m`).
    (∀ {m n s t : Nat} (_D : DetBitprobeScheme m n s t), 2 ^ t - 1 < n → n ≤ m →
      m * (n - (2 ^ t - 1)) ^ (2 ^ t - 1) ≤ (n - 1) * s ^ (2 ^ t - 1)) ∧
    -- (4) Deterministic non-adaptive `t`-probe `n`-dependent lower bound (`t < n ≤ m`).
    (∀ {m n s t : Nat} (_D : DetNonAdaptiveBitprobeScheme m n s t), t < n → n ≤ m →
      m * (n - t) ^ t ≤ (n - 1) * s ^ t) ∧
    -- (5) Unconditional polynomial-vs.-logarithmic separation for every constant `t ≥ 1`.
    (∀ (t C : Nat), 1 ≤ t →
      ∃ m : Nat, 2 ≤ m ∧
        ∃ s_rand : Nat,
          (∃ R : RandBitprobeScheme m 1 s_rand 1, R.HasTwoSidedError (1 / 4 : ℚ)) ∧
          (∀ s_det : Nat, (∃ _D : DetBitprobeScheme m 1 s_det t, True) →
            C * s_rand < s_det)) := by
  refine ⟨fun D hn => det_adaptive_tprobe_tree_lb D hn,
    fun D hn => det_nonadaptive_tprobe_tree_lb D hn,
    fun D hK hnm => det_adaptive_tprobe_n_lb D hK hnm,
    fun D ht hnm => det_nonadaptive_tprobe_n_lb D ht hnm,
    fun t C ht => ?_⟩
  let E := 2 ^ t - 1
  have hE1 : 1 ≤ E := by
    have : 2 ≤ 2 ^ t := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) ht
      simpa using this
    omega
  let A := ((C + 1) * (96 * 1 * 4 ^ 2) + 1) ^ E * 2 ^ (2 ^ t)
  rcases exists_pow2_gt_pow_linear E A with ⟨K, hK1, hAK⟩
  let m := 2 ^ K
  have hm2 : 2 ≤ m := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hK1
    simpa using this
  have hlogm : Nat.log 2 m = K := Nat.log_pow (by omega : 1 < 2) K
  let s_rand := 96 * 1 * 4 ^ 2 * (Nat.log 2 m + 2)
  rcases bmrs02_existential_rand_1probe_ub (m := m) (n := 1) (q := 4) hm2 le_rfl (by omega) with
    ⟨R, hR⟩
  refine ⟨m, hm2, s_rand, ⟨R, by simpa using hR⟩, ?_⟩
  intro s_det ⟨D, _⟩
  have hlb := det_adaptive_tprobe_tree_lb D le_rfl
  by_contra hle
  push Not at hle
  have hs_le : s_det + 1 ≤ ((C + 1) * (96 * 1 * 4 ^ 2) + 1) * (K + 2) := by
    have hsr : s_rand = 96 * 1 * 4 ^ 2 * (K + 2) := by simp [s_rand, hlogm]
    nlinarith
  have hpow_le : (s_det + 1) ^ E * 2 ^ (2 ^ t) ≤ A * (K + 2) ^ E := by
    have h1 : (s_det + 1) ^ E ≤ (((C + 1) * (96 * 1 * 4 ^ 2) + 1) * (K + 2)) ^ E :=
      Nat.pow_le_pow_left hs_le E
    rw [Nat.mul_pow] at h1
    calc
      (s_det + 1) ^ E * 2 ^ (2 ^ t)
        ≤ (((C + 1) * (96 * 1 * 4 ^ 2) + 1) ^ E * (K + 2) ^ E) * 2 ^ (2 ^ t) :=
            Nat.mul_le_mul_right _ h1
      _ = A * (K + 2) ^ E := by dsimp only [A]; ring
  have hm_lt : (s_det + 1) ^ E * 2 ^ (2 ^ t) < m := lt_of_le_of_lt hpow_le hAK
  change m ≤ (s_det + 1) ^ E * 2 ^ (2 ^ t) at hlb
  omega

end ExponentialSeparations

end PNP.BMRS02BitvectorOptimalityTheorem

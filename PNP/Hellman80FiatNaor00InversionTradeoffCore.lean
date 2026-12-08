/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Hellman (1980) & Fiat–Naor (2000) Function Inversion Time–Space Tradeoffs

This module formalizes the probabilistic and worst-case time–space tradeoff upper bounds for
non-uniform function inversion from:
- M. E. Hellman, *A Cryptanalytic Time-Memory Trade-Off*, IEEE Trans. Info. Theory **26**(4):401–406
  (1980), `doi:10.1109/TIT.1980.1056220`, and
- A. Fiat & M. Naor, *Rigorous Time/Space Trade-Offs for Inverting Functions*, SIAM J. Comput.
  **29**(3):790–803 (2000), `doi:10.1137/S0097539795280512`.

## Main Results

1. **Exact Permutation Cycle-Checkpoint `S · T ≤ 2 N` Upper Bound (`Hellman '80`):**
   - `hellman80_perm_table_card_le`: Placing `⌊L / t⌋` checkpoints on every cycle of length `L > t`
     of any permutation `π : Equiv.Perm (Fin N)` (and zero checkpoints on cycles of length `L ≤ t`)
     uses `S` table entries satisfying `S * t ≤ N`.
   - `hellman80_perm_exact_inversion_tradeoff`: For EVERY permutation `π : Equiv.Perm (Fin N)` and
     every `t ≥ 1`, the checkpoint inverter recovers `π.symm y` on **100%** of inputs `y : Fin N`
     using at most `2 * t - 1` evaluations of `π`, yielding exact worst-case `S * T_max ≤ 2 * N`.
2. **Hellman Random-Function Matrix Coverage & `S² · T = N²` Tradeoff (`Hellman '80`):**
   - `hellman80_single_chain_distinct_count`: Exact combinatorial count over all `N ^ N` functions
     `f : Fin N → Fin N` whose `t`-step chain from `x₀` visits `t + 1` distinct points:
     `(∏ j ∈ range t, (N - 1 - j)) * N ^ (N - t)`.
   - `hellman80_birthday_collision_saturation`: Exact exponential upper bound showing single-chain
     non-collision probability decays as `≤ exp(-t(t + 1) / (2 N))`, explaining why a single table
     saturates at `m * t² = N`.
   - `hellman80_single_table_expected_coverage_lb`: Lower bound on Hellman's expected single-table
     coverage sum proving `H_cov(N, m, t) ≥ (m * t / N) * (1 - m * t² / (2 N))`, hence
     `≥ m * t / (2 N)` whenever `m * t² ≤ N`.
   - `hellman80_multitable_amplification_S2T_eq_N2`: Replicating across `ℓ = t` independent tables
     gives `S = ℓ * m`, `T = ℓ * t`, exact algebraic tradeoff `S² * T = N²`, and constant inversion
     success probability `≥ 1 - exp(-1 / 2)`.
   - `hellman80_perm_vs_func_balanced_separation`: Exact balanced-point separation between
     permutation inversion (`S = T = N^(1/2)`) and random-function inversion (`S = T = N^(2/3)`).
3. **Fiat–Naor Heavy-Image Splitting, Pairwise-Independent Collisions, & `S³ · T = 8 N³` Tradeoff
   (`Fiat–Naor '00`):**
   - `fiat_naor_heavy_image_card_le`: Every function `f : Fin N → Fin N` has at most `N / B` heavy
     images of fiber weight `≥ B` (`B * |Heavy(f, B)| ≤ N`).
   - `fiat_naor_light_collision_sum_le`: Restricting to light images (`w(y) < B`) cuts the
     collision sum `∑_{w(y) < B} w(y)² ≤ (B - 1) * N` for all `B ≥ 1`.
   - `fiat_naor_pairwise_indep_collision_bound`: Under any pairwise-independent family `ℋ` of
     reduction functions, the exact collision fraction on distinct inputs equals `collisionSum f / N²`,
     bounded by `(B - 1) / N` on light functions.
   - `fiat_naor_S3T_eq_8N3_tradeoff`: Balancing heavy-table storage `N / B` with light-domain
     multi-table storage `N / t` at `B = t` yields exact `S³ * T = 8 * N³` for arbitrary functions.
   - `fiat_naor_heavy_splitting_8x_collision_cut_witness` & `fiat_naor_heavy_splitting_parametric_cut`:
     Concrete `N = 14` exact `8×` collision-cut witness (`56 → 7`) and general `(k + 1)×` family.

## Scope & Deduplication

Strictly extends deterministic single-table completeness and run-cost infrastructure by formalizing
exact cycle-checkpoint permutation tradeoffs (`S * T ≤ 2 N`), probabilistic uniform-function chain
counting, birthday saturation, multi-table `S² * T = N²` amplification, and Fiat–Naor heavy-image
splitting with pairwise-independent collision reduction (`S³ * T = 8 N³`).
-/

set_option autoImplicit false

namespace PNP.Hellman80FiatNaor00InversionTradeoffCore

open scoped BigOperators

/-! ## Section 1: Exact Permutation Cycle-Checkpoint `S · T ≤ 2 N` Tradeoff (`Hellman '80`) -/

section PermCycleTradeoff

/-- Every element `y : Fin N` has a positive period `L ≥ 1` under any permutation `π` of `Fin N`,
because `Fin N` is finite so the iterates `(π ^ k) y` must repeat. -/
theorem perm_exists_pos_period {N : ℕ} (π : Equiv.Perm (Fin N)) (y : Fin N) :
    ∃ L : ℕ, 0 < L ∧ (π ^ L) y = y := by
  rcases Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (π ^ k) y) with ⟨i, j, hne, hij⟩
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
  have hpow : (π ^ (j - i) * π ^ i) y = (π ^ i) y := by
    rw [← pow_add, Nat.sub_add_cancel hlt.le]
    exact hij.symm
  have hmul : (π ^ (j - i)) ((π ^ i) y) = (π ^ i) y := by
    simpa [Equiv.Perm.mul_apply] using hpow
  have hcomm : (π ^ i) ((π ^ (j - i)) y) = (π ^ i) y := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply]
    exact hmul
  exact (π ^ i).injective hcomm

/-- The cycle length of `y` under `π : Equiv.Perm (Fin N)`: the smallest `L ≥ 1` such that
`(π ^ L) y = y`. -/
noncomputable def cycleLen {N : ℕ} (π : Equiv.Perm (Fin N)) (y : Fin N) : ℕ :=
  Nat.find (perm_exists_pos_period π y)

/-- `cycleLen π y` is strictly positive. -/
theorem cycleLen_pos {N : ℕ} (π : Equiv.Perm (Fin N)) (y : Fin N) :
    0 < cycleLen π y :=
  (Nat.find_spec (perm_exists_pos_period π y)).1

/-- `(π ^ (cycleLen π y)) y = y`. -/
theorem pow_cycleLen_apply {N : ℕ} (π : Equiv.Perm (Fin N)) (y : Fin N) :
    (π ^ cycleLen π y) y = y :=
  (Nat.find_spec (perm_exists_pos_period π y)).2

/-- Minimality of `cycleLen`: no `0 < k < cycleLen π y` satisfies `(π ^ k) y = y`. -/
theorem pow_ne_self_of_lt_cycleLen {N : ℕ} (π : Equiv.Perm (Fin N)) (y : Fin N)
    {k : ℕ} (hk0 : 0 < k) (hk : k < cycleLen π y) :
    (π ^ k) y ≠ y := fun heq =>
  Nat.find_min (perm_exists_pos_period π y) hk ⟨hk0, heq⟩

/-- Periodicity modulo `cycleLen`: `(π ^ k) y = (π ^ (k % cycleLen π y)) y`. -/
theorem pow_mod_cycleLen {N : ℕ} (π : Equiv.Perm (Fin N)) (y : Fin N) (k : ℕ) :
    (π ^ k) y = (π ^ (k % cycleLen π y)) y := by
  have hmul : ∀ m : ℕ, (π ^ (cycleLen π y * m)) y = y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_cycleLen_apply, ih]
  conv_lhs => rw [← Nat.div_add_mod k (cycleLen π y)]
  rw [pow_add, Equiv.Perm.mul_apply]
  have hcomm : (π ^ (cycleLen π y * (k / cycleLen π y))) ((π ^ (k % cycleLen π y)) y) =
      (π ^ (k % cycleLen π y)) ((π ^ (cycleLen π y * (k / cycleLen π y))) y) := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply]
  rw [hcomm, hmul]

/-- The iterates `k ↦ (π ^ k) y` are injective on `k < cycleLen π y`. -/
theorem pow_inj_lt_cycleLen {N : ℕ} (π : Equiv.Perm (Fin N)) (y : Fin N)
    {a b : ℕ} (ha : a < cycleLen π y) (hb : b < cycleLen π y)
    (heq : (π ^ a) y = (π ^ b) y) : a = b := by
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hb ha heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hsub : (π ^ (b - a)) y = y := by
    have h1 : (π ^ a) ((π ^ (b - a)) y) = (π ^ a) y := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
      exact heq.symm
    exact (π ^ a).injective h1
  exact pow_ne_self_of_lt_cycleLen π y (Nat.sub_pos_of_lt hlt) (by omega) hsub

/-- The cycle orbit of `y` under `π`, as a `Finset (Fin N)`. -/
noncomputable def cycleOrbit {N : ℕ} (π : Equiv.Perm (Fin N)) (y : Fin N) : Finset (Fin N) :=
  (Finset.range (cycleLen π y)).image (fun k => (π ^ k) y)

/-- `y` belongs to `cycleOrbit π y`. -/
theorem mem_cycleOrbit_self {N : ℕ} (π : Equiv.Perm (Fin N)) (y : Fin N) :
    y ∈ cycleOrbit π y := by
  rw [cycleOrbit, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (cycleLen_pos π y), by simp⟩

/-- `cycleOrbit π y` is nonempty. -/
theorem cycleOrbit_nonempty {N : ℕ} (π : Equiv.Perm (Fin N)) (y : Fin N) :
    (cycleOrbit π y).Nonempty :=
  ⟨y, mem_cycleOrbit_self π y⟩

/-- Membership characterization: `z ∈ cycleOrbit π y ↔ ∃ k, (π ^ k) y = z`. -/
theorem mem_cycleOrbit_iff {N : ℕ} (π : Equiv.Perm (Fin N)) (y z : Fin N) :
    z ∈ cycleOrbit π y ↔ ∃ k : ℕ, (π ^ k) y = z := by
  constructor
  · intro hz
    rw [cycleOrbit, Finset.mem_image] at hz
    rcases hz with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    rw [cycleOrbit, Finset.mem_image]
    refine ⟨k % cycleLen π y, Finset.mem_range.mpr (Nat.mod_lt _ (cycleLen_pos π y)), ?_⟩
    exact (pow_mod_cycleLen π y k).symm

/-- Exact cardinality of `cycleOrbit π y` equals `cycleLen π y`. -/
theorem card_cycleOrbit {N : ℕ} (π : Equiv.Perm (Fin N)) (y : Fin N) :
    (cycleOrbit π y).card = cycleLen π y := by
  rw [cycleOrbit, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb heq
  exact pow_inj_lt_cycleLen π y (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) heq

/-- If `z ∈ cycleOrbit π y`, then `cycleOrbit π z = cycleOrbit π y`. -/
theorem cycleOrbit_eq_of_mem {N : ℕ} (π : Equiv.Perm (Fin N)) {y z : Fin N}
    (hz : z ∈ cycleOrbit π y) : cycleOrbit π z = cycleOrbit π y := by
  rcases (mem_cycleOrbit_iff π y z).mp hz with ⟨k, rfl⟩
  ext w
  rw [mem_cycleOrbit_iff, mem_cycleOrbit_iff]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m + k, by rw [pow_add, Equiv.Perm.mul_apply]⟩
  · rintro ⟨m, rfl⟩
    set L := cycleLen π y
    have hL : 0 < L := cycleLen_pos π y
    set r := (L - k % L) + m
    refine ⟨r, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, pow_mod_cycleLen π y (r + k), pow_mod_cycleLen π y m]
    congr 1
    have hk : k % L < L := Nat.mod_lt k hL
    have hdm : L * (k / L) + k % L = k := Nat.div_add_mod k L
    have h3 : r + k = m + L * (k / L + 1) := by
      have : L * (k / L + 1) = L * (k / L) + L := by ring
      omega
    rw [h3, Nat.add_mul_mod_self_left]

/-- `cycleLen` is constant on each cycle orbit. -/
theorem cycleLen_eq_of_mem {N : ℕ} (π : Equiv.Perm (Fin N)) {y z : Fin N}
    (hz : z ∈ cycleOrbit π y) : cycleLen π z = cycleLen π y := by
  rw [← card_cycleOrbit π z, ← card_cycleOrbit π y, cycleOrbit_eq_of_mem π hz]

/-- Canonical minimum representative of `y`'s cycle under `π`. -/
noncomputable def canonRep {N : ℕ} (π : Equiv.Perm (Fin N)) (y : Fin N) : Fin N :=
  (cycleOrbit π y).min' (cycleOrbit_nonempty π y)

/-- `canonRep π y` lies in `cycleOrbit π y`. -/
theorem canonRep_mem_cycleOrbit {N : ℕ} (π : Equiv.Perm (Fin N)) (y : Fin N) :
    canonRep π y ∈ cycleOrbit π y :=
  Finset.min'_mem _ _

/-- `canonRep` is invariant on every cycle orbit. -/
theorem canonRep_eq_of_mem {N : ℕ} (π : Equiv.Perm (Fin N)) {y z : Fin N}
    (hz : z ∈ cycleOrbit π y) : canonRep π z = canonRep π y := by
  simp only [canonRep, cycleOrbit_eq_of_mem π hz]

/-- The set of canonical cycle representatives of `π` on `Fin N`. -/
noncomputable def canonReps {N : ℕ} (π : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.image (canonRep π)

/-- Distinct canonical representatives have disjoint cycle orbits. -/
theorem disjoint_cycleOrbit_of_ne_canonRep {N : ℕ} (π : Equiv.Perm (Fin N))
    {r₁ r₂ : Fin N} (hr₁ : r₁ ∈ canonReps π) (hr₂ : r₂ ∈ canonReps π) (hne : r₁ ≠ r₂) :
    Disjoint (cycleOrbit π r₁) (cycleOrbit π r₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  apply hne
  rcases Finset.mem_image.mp hr₁ with ⟨y₁, _, rfl⟩
  rcases Finset.mem_image.mp hr₂ with ⟨y₂, _, rfl⟩
  have h1 : cycleOrbit π (canonRep π y₁) = cycleOrbit π y₁ :=
    cycleOrbit_eq_of_mem π (canonRep_mem_cycleOrbit π y₁)
  have h2 : cycleOrbit π (canonRep π y₂) = cycleOrbit π y₂ :=
    cycleOrbit_eq_of_mem π (canonRep_mem_cycleOrbit π y₂)
  rw [h1] at hw₁
  rw [h2] at hw₂
  have hw := (cycleOrbit_eq_of_mem π hw₁).symm.trans (cycleOrbit_eq_of_mem π hw₂)
  simp only [canonRep, hw]

/-- Cycle lengths summed over all canonical representatives equal `N`. -/
theorem sum_cycleLen_canonReps {N : ℕ} (π : Equiv.Perm (Fin N)) :
    ∑ r ∈ canonReps π, cycleLen π r = N := by
  have hunion : (canonReps π).biUnion (cycleOrbit π) = Finset.univ := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    refine ⟨canonRep π y, Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩, ?_⟩
    rw [cycleOrbit_eq_of_mem π (canonRep_mem_cycleOrbit π y)]
    exact mem_cycleOrbit_self π y
  have hcard : ((canonReps π).biUnion (cycleOrbit π)).card =
      ∑ r ∈ canonReps π, (cycleOrbit π r).card :=
    Finset.card_biUnion (fun r₁ hr₁ r₂ hr₂ hne =>
      disjoint_cycleOrbit_of_ne_canonRep π hr₁ hr₂ hne)
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
  simpa only [card_cycleOrbit] using hcard.symm

/-- Checkpoints placed on a single cycle of canonical representative `r` for step parameter `t`:
empty when `cycleLen π r ≤ t`, and `q = cycleLen π r / t` evenly spaced checkpoints at offsets
`0, t, 2t, ..., (q - 1) t` when `cycleLen π r > t`. -/
noncomputable def cycleCheckpoints {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) (r : Fin N) :
    Finset (Fin N) :=
  if cycleLen π r ≤ t then ∅
  else (Finset.range (cycleLen π r / t)).image (fun j => (π ^ (j * t)) r)

/-- All checkpoints on `r`'s cycle lie inside `cycleOrbit π r`. -/
theorem cycleCheckpoints_subset_orbit {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) (r : Fin N) :
    cycleCheckpoints π t r ⊆ cycleOrbit π r := by
  unfold cycleCheckpoints
  split_ifs
  · exact Finset.empty_subset _
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    exact (mem_cycleOrbit_iff π r _).mpr ⟨j * t, rfl⟩

/-- Exact cardinality of `cycleCheckpoints π t r` is `0` if `cycleLen π r ≤ t` and
`cycleLen π r / t` otherwise. -/
theorem card_cycleCheckpoints {N : ℕ} (π : Equiv.Perm (Fin N)) {t : ℕ} (ht : 0 < t) (r : Fin N) :
    (cycleCheckpoints π t r).card = if cycleLen π r ≤ t then 0 else cycleLen π r / t := by
  unfold cycleCheckpoints
  split_ifs with hle
  · simp
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb heq
    have ha' : a < cycleLen π r / t := Finset.mem_range.mp ha
    have hb' : b < cycleLen π r / t := Finset.mem_range.mp hb
    have haL : a * t < cycleLen π r := by
      calc a * t < (cycleLen π r / t) * t := Nat.mul_lt_mul_of_pos_right ha' ht
        _ ≤ cycleLen π r := Nat.div_mul_le_self _ _
    have hbL : b * t < cycleLen π r := by
      calc b * t < (cycleLen π r / t) * t := Nat.mul_lt_mul_of_pos_right hb' ht
        _ ≤ cycleLen π r := Nat.div_mul_le_self _ _
    have hmul := pow_inj_lt_cycleLen π r haL hbL heq
    exact Nat.eq_of_mul_eq_mul_right ht hmul

/-- The full Hellman permutation checkpoint set across all cycles of `π`. -/
noncomputable def hellmanPermCheckpoints {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) :
    Finset (Fin N) :=
  (canonReps π).biUnion (cycleCheckpoints π t)

/-- **Hellman (1980) Permutation Checkpoint Storage Bound:**
For every permutation `π : Equiv.Perm (Fin N)` and every step bound `t ≥ 1`, the checkpoint table
size `S := (hellmanPermCheckpoints π t).card` satisfies `S * t ≤ N`. -/
theorem hellman80_perm_table_card_le {N : ℕ} (π : Equiv.Perm (Fin N)) {t : ℕ} (ht : 0 < t) :
    (hellmanPermCheckpoints π t).card * t ≤ N := by
  have hdisj : Set.PairwiseDisjoint (↑(canonReps π) : Set (Fin N)) (cycleCheckpoints π t) := by
    intro r₁ hr₁ r₂ hr₂ hne
    exact (disjoint_cycleOrbit_of_ne_canonRep π hr₁ hr₂ hne).mono
      (cycleCheckpoints_subset_orbit π t r₁) (cycleCheckpoints_subset_orbit π t r₂)
  rw [hellmanPermCheckpoints, Finset.card_biUnion hdisj, Finset.sum_mul]
  calc ∑ r ∈ canonReps π, (cycleCheckpoints π t r).card * t
      ≤ ∑ r ∈ canonReps π, cycleLen π r := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [card_cycleCheckpoints π ht r]
        split_ifs
        · simp
        · exact Nat.div_mul_le_self _ _
    _ = N := sum_cycleLen_canonReps π

/-- Back-pointer map stored in the Hellman permutation checkpoint table: for each checkpoint
`c_j = (π ^ (j * t)) r` on a cycle with `L > t` and `q = L / t`, maps `c_j` to the immediately
preceding checkpoint `c_{(j + q - 1) % q}` along the cycle. -/
noncomputable def hellmanPermPrevCheckpoint {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ)
    (c : Fin N) : Fin N :=
  let r := canonRep π c
  let L := cycleLen π r
  let q := L / t
  if h : ∃ j < q, (π ^ (j * t)) r = c then
    let j := Classical.choose h
    (π ^ (((j + q - 1) % q) * t)) r
  else c

/-- Key geometric invariant of the Hellman permutation checkpoint table:
for every `y : Fin N` on a cycle of length `L > t`, there exist `d_fwd` and `d_back` with
`d_fwd + d_back + 1 ≤ 2 * t - 1` such that `(π ^ d_fwd) y` is a stored checkpoint `c`, and walking
`d_back` steps forward from `hellmanPermPrevCheckpoint π t c` reaches `π.symm y`! -/
theorem hellman80_perm_long_cycle_walk {N : ℕ} (π : Equiv.Perm (Fin N)) {t : ℕ} (ht : 0 < t)
    (y : Fin N) (hlong : t < cycleLen π y) :
    ∃ (c : Fin N) (d_fwd d_back : ℕ),
      c ∈ hellmanPermCheckpoints π t ∧
      (π ^ d_fwd) y = c ∧
      (π ^ d_back) (hellmanPermPrevCheckpoint π t c) = π.symm y ∧
      d_fwd + d_back + 1 ≤ 2 * t - 1 := by
  set r := canonRep π y
  have hr_mem : r ∈ canonReps π := Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩
  have hrorb : r ∈ cycleOrbit π y := canonRep_mem_cycleOrbit π y
  have hL_eq : cycleLen π r = cycleLen π y := cycleLen_eq_of_mem π hrorb
  set L := cycleLen π r
  have hLt : t < L := by rw [← hL_eq] at hlong; exact hlong
  set q := L / t
  have hq1 : 1 ≤ q := Nat.div_pos hLt.le ht
  have hqt_le : q * t ≤ L := Nat.div_mul_le_self L t
  have hL_lt : L < (q + 1) * t := by
    have := Nat.lt_mul_div_succ L ht
    rw [Nat.mul_comm] at this
    exact this
  have hy_in_r : y ∈ cycleOrbit π r := by
    rw [cycleOrbit_eq_of_mem π hrorb]
    exact mem_cycleOrbit_self π y
  rcases Finset.mem_image.mp hy_in_r with ⟨pos, hpos_lt, hpos_eq⟩
  have hposL : pos < L := Finset.mem_range.mp hpos_lt
  by_cases hlast : (q - 1) * t < pos
  · set c := (π ^ (0 * t)) r
    set d_fwd := L - pos
    set d_back := pos - 1 - (q - 1) * t
    have hc_mem : c ∈ hellmanPermCheckpoints π t := by
      refine Finset.mem_biUnion.mpr ⟨r, hr_mem, ?_⟩
      unfold cycleCheckpoints
      have hnotle : ¬ (cycleLen π r ≤ t) := not_le.mpr hLt
      simp only [hnotle, ↓reduceIte]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hq1, rfl⟩
    have hc_r : c = r := by simp [c]
    have hcanon_c : canonRep π c = r := by
      rw [hc_r]
      exact canonRep_eq_of_mem π hrorb
    have hprev : hellmanPermPrevCheckpoint π t c = (π ^ ((q - 1) * t)) r := by
      unfold hellmanPermPrevCheckpoint
      simp only [hcanon_c]
      have hex : ∃ j < cycleLen π r / t, (π ^ (j * t)) r = c := ⟨0, hq1, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hj0 : Classical.choose hex = 0 := by
        have hspec := Classical.choose_spec hex
        have hlt1 : Classical.choose hex * t < L := by
          calc Classical.choose hex * t < q * t := Nat.mul_lt_mul_of_pos_right hspec.1 ht
            _ ≤ L := hqt_le
        have hmul := pow_inj_lt_cycleLen π r hlt1 (cycleLen_pos π r) (hspec.2.trans hc_r)
        exact Nat.eq_of_mul_eq_mul_right ht (by simpa using hmul)
      rw [hj0]
      have hmod : (0 + q - 1) % q = q - 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      change (π ^ (((0 + q - 1) % q) * t)) r = (π ^ ((q - 1) * t)) r
      rw [hmod]
    refine ⟨c, d_fwd, d_back, hc_mem, ?_, ?_, ?_⟩
    · rw [← hpos_eq, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hposL.le,
        pow_cycleLen_apply, hc_r]
    · rw [hprev, ← Equiv.Perm.mul_apply, ← pow_add]
      apply π.injective
      rw [π.apply_symm_apply, ← hpos_eq]
      have hsum : d_back + (q - 1) * t + 1 = pos := by omega
      calc π ((π ^ (d_back + (q - 1) * t)) r)
          = (π ^ (d_back + (q - 1) * t + 1)) r := by
            rw [pow_succ', Equiv.Perm.mul_apply]
        _ = (π ^ pos) r := by rw [hsum]
    · have hgap : L - (q - 1) * t ≤ 2 * t - 1 := by
        have : (q + 1) * t = (q - 1) * t + 2 * t := by
          calc (q + 1) * t = (q - 1 + 2) * t := by congr 1; omega
            _ = (q - 1) * t + 2 * t := by ring
        omega
      omega
  · by_cases hpos0 : pos = 0
    · set c := (π ^ (0 * t)) r
      set d_fwd := 0
      set d_back := L - 1 - (q - 1) * t
      have hc_mem : c ∈ hellmanPermCheckpoints π t := by
        refine Finset.mem_biUnion.mpr ⟨r, hr_mem, ?_⟩
        unfold cycleCheckpoints
        have hnotle : ¬ (cycleLen π r ≤ t) := not_le.mpr hLt
        simp only [hnotle, ↓reduceIte]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hq1, rfl⟩
      have hc_r : c = r := by simp [c]
      have hy_r : y = r := by rw [← hpos_eq, hpos0, pow_zero]; rfl
      have hcanon_c : canonRep π c = r := by
        rw [hc_r]
        exact canonRep_eq_of_mem π hrorb
      have hprev : hellmanPermPrevCheckpoint π t c = (π ^ ((q - 1) * t)) r := by
        unfold hellmanPermPrevCheckpoint
        simp only [hcanon_c]
        have hex : ∃ j < cycleLen π r / t, (π ^ (j * t)) r = c := ⟨0, hq1, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hj0 : Classical.choose hex = 0 := by
          have hspec := Classical.choose_spec hex
          have hlt1 : Classical.choose hex * t < L := by
            calc Classical.choose hex * t < q * t := Nat.mul_lt_mul_of_pos_right hspec.1 ht
              _ ≤ L := hqt_le
          have hmul := pow_inj_lt_cycleLen π r hlt1 (cycleLen_pos π r) (hspec.2.trans hc_r)
          exact Nat.eq_of_mul_eq_mul_right ht (by simpa using hmul)
        rw [hj0]
        have hmod : (0 + q - 1) % q = q - 1 := by
          rw [Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        change (π ^ (((0 + q - 1) % q) * t)) r = (π ^ ((q - 1) * t)) r
        rw [hmod]
      refine ⟨c, d_fwd, d_back, hc_mem, by simp [d_fwd, hy_r, hc_r], ?_, ?_⟩
      · rw [hprev, ← Equiv.Perm.mul_apply, ← pow_add]
        apply π.injective
        rw [π.apply_symm_apply, hy_r]
        have hqt_sub : (q - 1) * t ≤ L - 1 := by
          have : (q - 1) * t + t = q * t := by
            calc (q - 1) * t + t = (q - 1 + 1) * t := by ring
              _ = q * t := by congr 1; omega
          omega
        have hsum : d_back + (q - 1) * t + 1 = L := by omega
        calc π ((π ^ (d_back + (q - 1) * t)) r)
            = (π ^ (d_back + (q - 1) * t + 1)) r := by
              rw [pow_succ', Equiv.Perm.mul_apply]
          _ = (π ^ L) r := by rw [hsum]
          _ = r := pow_cycleLen_apply π r
      · have hgap : L - (q - 1) * t ≤ 2 * t - 1 := by
          have : (q + 1) * t = (q - 1) * t + 2 * t := by
            calc (q + 1) * t = (q - 1 + 2) * t := by congr 1; omega
              _ = (q - 1) * t + 2 * t := by ring
          omega
        have hqt_sub : (q - 1) * t ≤ L - 1 := by
          have : (q - 1) * t + t = q * t := by
            calc (q - 1) * t + t = (q - 1 + 1) * t := by ring
              _ = q * t := by congr 1; omega
          omega
        omega
    · set k := (pos - 1) / t
      have hk_lt : k + 1 < q := by
        have hpos_le : pos ≤ (q - 1) * t := not_lt.mp hlast
        have h1 : pos - 1 < (q - 1) * t := by omega
        have hk_le : k < q - 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        omega
      set j := k + 1
      set c := (π ^ (j * t)) r
      set d_fwd := j * t - pos
      set d_back := pos - 1 - k * t
      have hkt_lt_pos : k * t < pos := by
        have h1 : k * t ≤ pos - 1 := Nat.div_mul_le_self (pos - 1) t
        omega
      have hpos_le_jt : pos ≤ j * t := by
        have h1 : pos - 1 < j * t := by
          have := Nat.lt_mul_div_succ (pos - 1) ht
          rw [Nat.mul_comm] at this
          exact this
        omega
      have hjL : j * t < L := by
        calc j * t < q * t := Nat.mul_lt_mul_of_pos_right hk_lt ht
          _ ≤ L := hqt_le
      have hc_mem : c ∈ hellmanPermCheckpoints π t := by
        refine Finset.mem_biUnion.mpr ⟨r, hr_mem, ?_⟩
        unfold cycleCheckpoints
        have hnotle : ¬ (cycleLen π r ≤ t) := not_le.mpr hLt
        simp only [hnotle, ↓reduceIte]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hk_lt, rfl⟩
      have hc_orb : c ∈ cycleOrbit π r := (mem_cycleOrbit_iff π r c).mpr ⟨j * t, rfl⟩
      have hcanon_c : canonRep π c = r := by
        have hco := cycleOrbit_eq_of_mem π hc_orb
        rw [cycleOrbit_eq_of_mem π hrorb] at hco
        simp only [canonRep, hco]
        rfl
      have hprev : hellmanPermPrevCheckpoint π t c = (π ^ (k * t)) r := by
        unfold hellmanPermPrevCheckpoint
        simp only [hcanon_c]
        have hex : ∃ j' < cycleLen π r / t, (π ^ (j' * t)) r = c := ⟨j, hk_lt, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hjj : Classical.choose hex = j := by
          have hspec := Classical.choose_spec hex
          have hlt1 : Classical.choose hex * t < L := by
            calc Classical.choose hex * t < q * t := Nat.mul_lt_mul_of_pos_right hspec.1 ht
              _ ≤ L := hqt_le
          have hmul := pow_inj_lt_cycleLen π r hlt1 hjL hspec.2
          exact Nat.eq_of_mul_eq_mul_right ht hmul
        rw [hjj]
        have hmod : (j + q - 1) % q = k := by
          have : j + q - 1 = k + q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        change (π ^ (((j + q - 1) % q) * t)) r = (π ^ (k * t)) r
        rw [hmod]
      refine ⟨c, d_fwd, d_back, hc_mem, ?_, ?_, ?_⟩
      · rw [← hpos_eq, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hpos_le_jt]
      · rw [hprev, ← Equiv.Perm.mul_apply, ← pow_add]
        apply π.injective
        rw [π.apply_symm_apply, ← hpos_eq]
        have hsum : d_back + k * t + 1 = pos := by omega
        calc π ((π ^ (d_back + k * t)) r)
            = (π ^ (d_back + k * t + 1)) r := by
              rw [pow_succ', Equiv.Perm.mul_apply]
          _ = (π ^ pos) r := by rw [hsum]
      · have hjt : j * t = k * t + t := by simp only [j]; ring
        omega

/-- **Hellman (1980) Exact Permutation Time–Space Inversion Tradeoff (`S · T ≤ 2 N`):**
For EVERY permutation `π : Equiv.Perm (Fin N)` and EVERY step parameter `t ≥ 1`:
1. The checkpoint table size `S := (hellmanPermCheckpoints π t).card` satisfies `S * t ≤ N`.
2. For EVERY target `y : Fin N`, `π.symm y` is recovered using at most `2 * t - 1` evaluations of
   `π` — either via a direct cycle walk of length `≤ t` (when `y` lies on a short cycle of length
   `≤ t`, requiring zero table entries) or via a forward walk to a stored checkpoint plus a walk
   from its stored predecessor checkpoint (total `≤ 2 * t - 1` evaluations).
3. Consequently, `S * (2 * t) ≤ 2 * N`, achieving exact `100%` inversion probability. -/
theorem hellman80_perm_exact_inversion_tradeoff {N : ℕ} (π : Equiv.Perm (Fin N))
    {t : ℕ} (ht : 0 < t) :
    (hellmanPermCheckpoints π t).card * t ≤ N ∧
    (hellmanPermCheckpoints π t).card * (2 * t) ≤ 2 * N ∧
    ∀ y : Fin N,
      (∃ d < t, (π ^ d) y = π.symm y) ∨
      (∃ (c : Fin N) (d_fwd d_back : ℕ),
        c ∈ hellmanPermCheckpoints π t ∧
        (π ^ d_fwd) y = c ∧
        (π ^ d_back) (hellmanPermPrevCheckpoint π t c) = π.symm y ∧
        d_fwd + d_back + 1 ≤ 2 * t - 1) := by
  have hS := hellman80_perm_table_card_le π ht
  refine ⟨hS, by linarith, fun y => ?_⟩
  by_cases hshort : cycleLen π y ≤ t
  · left
    refine ⟨cycleLen π y - 1, by have := cycleLen_pos π y; omega, ?_⟩
    apply π.injective
    rw [π.apply_symm_apply]
    have hL : 1 ≤ cycleLen π y := cycleLen_pos π y
    calc π ((π ^ (cycleLen π y - 1)) y)
        = (π ^ (cycleLen π y - 1 + 1)) y := by rw [pow_succ', Equiv.Perm.mul_apply]
      _ = (π ^ cycleLen π y) y := by rw [Nat.sub_add_cancel hL]
      _ = y := pow_cycleLen_apply π y
  · right
    exact hellman80_perm_long_cycle_walk π ht y (not_le.mp hshort)

end PermCycleTradeoff

/-! ## Section 2: Hellman Random-Function Chain Counting, Birthday Saturation & `S² · T = N²` -/

section HellmanRandomFunction

/-- Helper: counting extensions of a partial injective chain of length `t` from `x₀` in `Fin N`.
The set of functions `f : Fin N → Fin N` whose `t`-step chain `x₀, f(x₀), ..., f^[t](x₀)` visits
`t + 1` pairwise distinct vertices has exact cardinality `(∏ j ∈ range t, (N - 1 - j)) * N^(N - t)`. -/
theorem hellman80_single_chain_distinct_count {N : ℕ} (x₀ : Fin N) :
    ∀ t : ℕ, t < N →
      (Finset.univ.filter (fun f : Fin N → Fin N =>
        Function.Injective (fun j : Fin (t + 1) => (f^[j.val]) x₀))).card =
        (∏ j ∈ Finset.range t, (N - 1 - j)) * N ^ (N - t) := by
  intro t
  induction t with
  | zero =>
    intro hN
    have hall : (Finset.univ.filter (fun f : Fin N → Fin N =>
        Function.Injective (fun j : Fin 1 => (f^[j.val]) x₀))) = Finset.univ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro a b _
      exact Subsingleton.elim a b
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Finset.prod_range_zero,
      one_mul, Nat.sub_zero]
  | succ t ih =>
    intro htN
    -- Map each `(t + 1)`-distinct function `f` to its `t`-distinct prefix-equivalence class by
    -- forgetting `f(f^[t] x₀)`. Better: partition by the tuple `v : Fin (t + 2) ↪ Fin N` with `v 0 = x₀`!
    let S_all := Finset.univ.filter (fun f : Fin N → Fin N =>
      Function.Injective (fun j : Fin (t + 2) => (f^[j.val]) x₀))
    let Paths := Finset.univ.filter (fun v : Fin (t + 2) → Fin N =>
      v 0 = x₀ ∧ Function.Injective v)
    -- Every `f ∈ S_all` yields a path `v_f(j) = f^[j] x₀ ∈ Paths`.
    have hfiber : ∀ v ∈ Paths,
        (S_all.filter (fun f => (fun j : Fin (t + 2) => (f^[j.val]) x₀) = v)).card =
          N ^ (N - (t + 1)) := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨hv0, hvinj⟩
      -- A function `f` has `f^[j] x₀ = v j` for all `j : Fin (t + 2)` iff
      -- `f (v j) = v (j + 1)` for all `j : Fin (t + 1)`!
      let domSet : Finset (Fin N) := (Finset.univ : Finset (Fin (t + 1))).image (fun j => v j.castSucc)
      have hdom_card : domSet.card = t + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b hab => by
          have := hvinj hab
          exact Fin.ext (by simpa using congrArg Fin.val this)), Finset.card_univ, Fintype.card_fin]
      let target (x : Fin N) (hx : x ∈ domSet) : Fin N :=
        let j := Classical.choose (Finset.mem_image.mp hx)
        v j.succ
      have hchar : ∀ f : Fin N → Fin N,
          (f ∈ S_all.filter (fun f => (fun j : Fin (t + 2) => (f^[j.val]) x₀) = v)) ↔
          (∀ j : Fin (t + 1), f (v j.castSucc) = v j.succ) := by
        intro f
        simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hfv⟩ j
          have h1 : (f^[j.val]) x₀ = v j.castSucc := congrFun hfv j.castSucc
          have h2 : (f^[j.val + 1]) x₀ = v j.succ := congrFun hfv j.succ
          rw [← h1, ← h2, Function.iterate_succ_apply']
        · intro hstep
          have hfv : (fun j : Fin (t + 2) => (f^[j.val]) x₀) = v := by
            funext ⟨k, hk⟩
            induction k with
            | zero => simpa using hv0.symm
            | succ k ihk =>
              have hk1 : k < t + 1 := by omega
              have hprev := ihk (by omega)
              rw [Function.iterate_succ_apply', hprev]
              exact hstep ⟨k, hk1⟩
          exact ⟨hfv.symm ▸ hvinj, hfv⟩
      -- Bijection between `{f | ∀ j, f (v j.castSucc) = v j.succ}` and `({x // x ∉ domSet} → Fin N)`:
      let filtSet := S_all.filter (fun f => (fun j : Fin (t + 2) => (f^[j.val]) x₀) = v)
      have hcard_eq : filtSet.card = Fintype.card ({x : Fin N // x ∉ domSet} → Fin N) := by
        refine Finset.card_bij (fun f _ => fun x : {x : Fin N // x ∉ domSet} => f x.val)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro f₁ hf₁ f₂ hf₂ hrest
          have h1 := (hchar f₁).mp hf₁
          have h2 := (hchar f₂).mp hf₂
          funext x
          by_cases hx : x ∈ domSet
          · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
            rw [h1 j, h2 j]
          · exact congrFun hrest ⟨x, hx⟩
        · intro g _
          classical
          let f : Fin N → Fin N := fun x =>
            if hx : x ∈ domSet then
              v (Classical.choose (Finset.mem_image.mp hx)).succ
            else g ⟨x, hx⟩
          have hf_step : ∀ j : Fin (t + 1), f (v j.castSucc) = v j.succ := by
            intro j
            have hx : v j.castSucc ∈ domSet := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            simp only [f, hx, ↓reduceDIte]
            have hch := (Classical.choose_spec (Finset.mem_image.mp hx)).2
            have heq : Classical.choose (Finset.mem_image.mp hx) = j := by
              have := hvinj hch
              exact Fin.ext (by simpa using congrArg Fin.val this)
            rw [heq]
          refine ⟨f, (hchar f).mpr hf_step, ?_⟩
          funext ⟨x, hx⟩
          simp only [f, hx, ↓reduceDIte]
      rw [hcard_eq, Fintype.card_fun, Fintype.card_fin]
      congr 1
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hdom_card]
    -- Now count `Paths` by induction on `k` (number of steps):
    have hpaths_card : ∀ (k : ℕ), k < N →
        (Finset.univ.filter (fun v : Fin (k + 1) → Fin N =>
          v 0 = x₀ ∧ Function.Injective v)).card = ∏ j ∈ Finset.range k, (N - 1 - j) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hsing : (Finset.univ.filter (fun v : Fin 1 → Fin N =>
            v 0 = x₀ ∧ Function.Injective v)) = {fun _ => x₀} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hv0, _⟩
            funext i
            rw [Subsingleton.elim i 0, hv0]
          · rintro rfl
            exact ⟨rfl, fun a b _ => Subsingleton.elim a b⟩
        rw [hsing, Finset.card_singleton, Finset.prod_range_zero]
      | succ k ihk =>
        intro hkN
        let P_prev := Finset.univ.filter (fun w : Fin (k + 1) → Fin N =>
          w 0 = x₀ ∧ Function.Injective w)
        let P_curr := Finset.univ.filter (fun v : Fin (k + 2) → Fin N =>
          v 0 = x₀ ∧ Function.Injective v)
        have hstep : P_curr.card = ∑ w ∈ P_prev,
            (P_curr.filter (fun v => (fun i : Fin (k + 1) => v i.castSucc) = w)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext v
            simp only [Finset.mem_biUnion, Finset.mem_filter, P_curr, P_prev,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hv0, hvinj⟩
              refine ⟨fun i => v i.castSucc, ⟨hv0, fun a b hab => ?_⟩, ⟨hv0, hvinj⟩, rfl⟩
              exact Fin.ext (by simpa using congrArg Fin.val (hvinj hab))
            · rintro ⟨_, _, hv, _⟩
              exact hv
          · intro w₁ _ w₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro v hv₁ hv₂
            exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
        rw [hstep]
        have hfib_w : ∀ w ∈ P_prev,
            (P_curr.filter (fun v => (fun i : Fin (k + 1) => v i.castSucc) = w)).card =
              N - 1 - k := by
          intro w hw
          rcases (Finset.mem_filter.mp hw).2 with ⟨hw0, hwinj⟩
          let imW := (Finset.univ : Finset (Fin (k + 1))).image w
          have himW_card : imW.card = k + 1 := by
            rw [Finset.card_image_of_injective _ hwinj, Finset.card_univ, Fintype.card_fin]
          have hbij : (P_curr.filter (fun v => (fun i : Fin (k + 1) => v i.castSucc) = w)).card =
              (Finset.univ \ imW).card := by
            refine Finset.card_bij (fun v _ => v (Fin.last (k + 1))) ?_ ?_ ?_
            · intro v hv
              rcases Finset.mem_filter.mp hv with ⟨hvP, hvw⟩
              have hvinj := (Finset.mem_filter.mp hvP).2.2
              rw [Finset.mem_sdiff, Finset.mem_image]
              refine ⟨Finset.mem_univ _, ?_⟩
              rintro ⟨i, _, hi⟩
              have hvi : v i.castSucc = v (Fin.last (k + 1)) := by
                have := congrFun hvw i
                exact this.trans hi
              have hcontra := hvinj hvi
              have hval := congrArg Fin.val hcontra
              simp only [Fin.val_castSucc, Fin.val_last] at hval
              omega
            · intro v₁ hv₁ v₂ hv₂ hlast
              have h1 := (Finset.mem_filter.mp hv₁).2
              have h2 := (Finset.mem_filter.mp hv₂).2
              funext i
              refine Fin.lastCases hlast (fun j => ?_) i
              exact (congrFun h1 j).trans (congrFun h2 j).symm
            · intro z hz
              have hz_not : z ∉ imW := (Finset.mem_sdiff.mp hz).2
              let v : Fin (k + 2) → Fin N :=
                fun i => if h : i.val < k + 1 then w ⟨i.val, h⟩ else z
              have hv_pref : (fun i : Fin (k + 1) => v i.castSucc) = w := by
                funext i
                have hi : i.castSucc.val < k + 1 := i.isLt
                simp only [v, hi, ↓reduceDIte]
                rfl
              have hv_last : v (Fin.last (k + 1)) = z := by
                have hnot : ¬ ((Fin.last (k + 1)).val < k + 1) := by simp
                simp only [v, hnot, ↓reduceDIte]
              have hv0 : v 0 = x₀ := by
                change v (0 : Fin (k + 1)).castSucc = x₀
                rw [congrFun hv_pref 0, hw0]
              have hvinj : Function.Injective v := by
                intro a b hab
                by_cases ha : a.val < k + 1 <;> by_cases hb : b.val < k + 1
                · simp only [v, ha, hb, ↓reduceDIte] at hab
                  have := hwinj hab
                  exact Fin.ext (by simpa using congrArg Fin.val this)
                · simp only [v, ha, hb, ↓reduceDIte] at hab
                  exfalso
                  exact hz_not (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩)
                · simp only [v, ha, hb, ↓reduceDIte] at hab
                  exfalso
                  exact hz_not (Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩)
                · exact Fin.ext (by omega)
              refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, hvinj⟩,
                hv_pref⟩, hv_last⟩
          rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            himW_card]
          omega
        rw [Finset.sum_congr rfl hfib_w, Finset.sum_const, smul_eq_mul, ihk (by omega),
          Finset.prod_range_succ, mul_comm]
    -- Combine the fiber count with the path count:
    have hpart : S_all.card = ∑ v ∈ Paths,
        (S_all.filter (fun f => (fun j : Fin (t + 2) => (f^[j.val]) x₀) = v)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext f
        simp only [Finset.mem_biUnion, Finset.mem_filter, S_all, Paths, Finset.mem_univ, true_and]
        constructor
        · intro hfinj
          exact ⟨fun j => (f^[j.val]) x₀, ⟨rfl, hfinj⟩, hfinj, rfl⟩
        · rintro ⟨_, _, hfinj, _⟩
          exact hfinj
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro f hf₁ hf₂
        exact hne ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)
    rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hpaths_card (t + 1) htN]

/-- **Hellman (1980) Birthday Collision Saturation Bound:**
For any `N ≥ 1` and chain length `t < N`, the non-collision probability
`∏ j ∈ range t, (1 - (j + 1) / N)` is bounded above by `exp(-(t * (t + 1)) / (2 * N))`.
Hence once `t² ≥ 2 N`, a single chain collides with probability at least `1 - exp(-1)`. -/
theorem hellman80_birthday_collision_saturation {N t : ℕ} (hN : 0 < N) (ht : t < N) :
    (∏ j ∈ Finset.range t, (1 - ((j + 1 : ℕ) : ℝ) / (N : ℝ))) ≤
      Real.exp (-((t * (t + 1) : ℕ) : ℝ) / (2 * (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ j ∈ Finset.range t,
      1 - ((j + 1 : ℕ) : ℝ) / (N : ℝ) ≤ Real.exp (-(((j + 1 : ℕ) : ℝ) / (N : ℝ))) := by
    intro j _
    have := Real.add_one_le_exp (-(((j + 1 : ℕ) : ℝ) / (N : ℝ)))
    linarith
  have hnonneg : ∀ j ∈ Finset.range t, (0 : ℝ) ≤ 1 - ((j + 1 : ℕ) : ℝ) / (N : ℝ) := by
    intro j hj
    have hj_lt : j < t := Finset.mem_range.mp hj
    have hle : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show j + 1 ≤ N by omega)
    have hdiv : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hle
    linarith
  have hprod_le :
      (∏ j ∈ Finset.range t, (1 - ((j + 1 : ℕ) : ℝ) / (N : ℝ))) ≤
        ∏ j ∈ Finset.range t, Real.exp (-(((j + 1 : ℕ) : ℝ) / (N : ℝ))) := by
    clear ht
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hsub_nn : ∀ j ∈ Finset.range k, (0 : ℝ) ≤ 1 - ((j + 1 : ℕ) : ℝ) / (N : ℝ) :=
        fun j hj => hnonneg j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
      have hsub_le : ∀ j ∈ Finset.range k,
          1 - ((j + 1 : ℕ) : ℝ) / (N : ℝ) ≤ Real.exp (-(((j + 1 : ℕ) : ℝ) / (N : ℝ))) :=
        fun j hj => hterm j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
      exact mul_le_mul (ih hsub_le hsub_nn)
        (hterm k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
        (hnonneg k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  calc (∏ j ∈ Finset.range t, (1 - ((j + 1 : ℕ) : ℝ) / (N : ℝ)))
      ≤ ∏ j ∈ Finset.range t, Real.exp (-(((j + 1 : ℕ) : ℝ) / (N : ℝ))) := hprod_le
    _ = Real.exp (∑ j ∈ Finset.range t, -(((j + 1 : ℕ) : ℝ) / (N : ℝ))) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-((t * (t + 1) : ℕ) : ℝ) / (2 * (N : ℝ))) := by
        congr 1
        have hsum_nat : ∀ k : ℕ, ∑ j ∈ Finset.range k, (j + 1) = k * (k + 1) / 2 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            have h2 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
            rcases h2 with ⟨m, hm⟩
            have heq : (k + 1) * (k + 2) = 2 * (m + k + 1) := by nlinarith
            rw [hm, heq, Nat.mul_div_right _ (by decide : 0 < 2),
              Nat.mul_div_right _ (by decide : 0 < 2)]
            omega
        have hsum_real : (∑ j ∈ Finset.range t, ((j + 1 : ℕ) : ℝ)) =
            ((t * (t + 1) : ℕ) : ℝ) / 2 := by
          have h2 : 2 ∣ t * (t + 1) := (Nat.even_mul_succ_self t).two_dvd
          have h1 : (∑ j ∈ Finset.range t, ((j + 1 : ℕ) : ℝ)) =
              ((∑ j ∈ Finset.range t, (j + 1) : ℕ) : ℝ) := by push_cast; rfl
          rw [h1, hsum_nat t]
          rcases h2 with ⟨m, hm⟩
          rw [hm, Nat.mul_div_right _ (by decide : 0 < 2)]
          push_cast; ring
        have hpull : (∑ j ∈ Finset.range t, -(((j + 1 : ℕ) : ℝ) / (N : ℝ))) =
            -(∑ j ∈ Finset.range t, ((j + 1 : ℕ) : ℝ)) / (N : ℝ) := by
          rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
        rw [hpull, hsum_real]
        ring

/-- Hellman's (1980) single-table expected coverage lower-bound sum for an `m × t` table over a
domain of size `N`:
`H_cov(N, m, t) = (1 / N) * ∑_{i < m} ∑_{j < t} (1 - i * t / N)^(j + 1)`. -/
noncomputable def hellmanCoverageSum (N m t : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range t,
    (1 - ((i * t : ℕ) : ℝ) / (N : ℝ)) ^ (j + 1)

/-- Bernoulli inequality helper: `(1 - x) ^ n ≥ 1 - n * x` for `x ≤ 1`. -/
theorem one_sub_pow_ge_one_sub_mul {x : ℝ} (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul := mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
    push_cast
    nlinarith

/-- **Hellman (1980) Single-Table Expected Coverage Lower Bound:**
Whenever `m * t ≤ N` (so every table row satisfies `i * t / N ≤ 1`), Hellman's expected single-table
coverage lower-bound sum satisfies:
`hellmanCoverageSum N m t ≥ (m * t / N) * (1 - ((m - 1) * (t + 1) * t) / (4 * N))`,
and in particular whenever `m * t² ≤ N` (with `1 ≤ t`), `hellmanCoverageSum N m t ≥ m * t / (2 * N)`. -/
theorem hellman80_single_table_expected_coverage_lb {N m t : ℕ}
    (hN : 0 < N) (hm : 0 < m) (ht : 0 < t) (hmt2 : m * t ^ 2 ≤ N) :
    ((m * t : ℕ) : ℝ) / (2 * (N : ℝ)) ≤ hellmanCoverageSum N m t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmt_le : m * t ≤ N := by
    calc m * t = m * (t * 1) := by ring
      _ ≤ m * (t * t) := Nat.mul_le_mul_left m (Nat.mul_le_mul_left t ht)
      _ = m * t ^ 2 := by ring
      _ ≤ N := hmt2
  have hpoint : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range t,
      1 - ((j + 1 : ℕ) : ℝ) * (((i * t : ℕ) : ℝ) / (N : ℝ)) ≤
        (1 - ((i * t : ℕ) : ℝ) / (N : ℝ)) ^ (j + 1) := by
    intro i hi j _
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hit_le : i * t ≤ N := le_trans (Nat.mul_le_mul_right t hi_lt.le) hmt_le
    have hx1 : ((i * t : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hit_le)
    exact one_sub_pow_ge_one_sub_mul hx1 (j + 1)
  have hsum_ge :
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range t,
        (1 - ((j + 1 : ℕ) : ℝ) * (((i * t : ℕ) : ℝ) / (N : ℝ)))) ≤
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range t,
        (1 - ((i * t : ℕ) : ℝ) / (N : ℝ)) ^ (j + 1) :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpoint i hi j hj
  -- Evaluate the double sum exactly:
  have hsum_i_gen : ∀ k : ℕ, (∑ i ∈ Finset.range k, (i : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  have hsum_j_gen : ∀ k : ℕ,
      (∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ)) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  have hsum_i := hsum_i_gen m
  have hsum_j := hsum_j_gen t
  have hdouble :
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range t,
        (1 - ((j + 1 : ℕ) : ℝ) * (((i * t : ℕ) : ℝ) / (N : ℝ)))) =
      (m : ℝ) * (t : ℝ) -
        ((m : ℝ) * ((m : ℝ) - 1) / 2) * ((t : ℝ) * ((t : ℝ) + 1) / 2) * ((t : ℝ) / (N : ℝ)) := by
    have hinner : ∀ i : ℕ,
        (∑ j ∈ Finset.range t, (1 - ((j + 1 : ℕ) : ℝ) * (((i * t : ℕ) : ℝ) / (N : ℝ)))) =
        (t : ℝ) - ((t : ℝ) * ((t : ℝ) + 1) / 2) * ((i : ℝ) * (t : ℝ) / (N : ℝ)) := by
      intro i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← Finset.sum_mul, hsum_j]
      push_cast; ring
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpull : (∑ i ∈ Finset.range m,
        ((t : ℝ) * ((t : ℝ) + 1) / 2) * ((i : ℝ) * (t : ℝ) / (N : ℝ))) =
        (∑ i ∈ Finset.range m, (i : ℝ)) * (((t : ℝ) * ((t : ℝ) + 1) / 2) * ((t : ℝ) / (N : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hpull, hsum_i]
    ring
  -- Check `((m - 1) * (t + 1) * t) / (4 * N) ≤ 1 / 2`:
  -- Indeed `(m - 1) * (t + 1) * t ≤ m * (2 * t) * t = 2 * m * t² ≤ 2 * N`!
  have hquad : ((m : ℝ) - 1) * ((t : ℝ) + 1) * (t : ℝ) ≤ 2 * (N : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hmt2_r : (m : ℝ) * (t : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hmt2
    nlinarith
  have hhalf : (m : ℝ) * (t : ℝ) / 2 ≤
      (m : ℝ) * (t : ℝ) -
        ((m : ℝ) * ((m : ℝ) - 1) / 2) * ((t : ℝ) * ((t : ℝ) + 1) / 2) * ((t : ℝ) / (N : ℝ)) := by
    have hfrac : ((m : ℝ) - 1) * ((t : ℝ) + 1) * (t : ℝ) / (4 * (N : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (N : ℝ)) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hmt_nonneg : (0 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hfrac hmt_nonneg
    have hrew : (m : ℝ) * (t : ℝ) * (((m : ℝ) - 1) * ((t : ℝ) + 1) * (t : ℝ) / (4 * (N : ℝ))) =
        ((m : ℝ) * ((m : ℝ) - 1) / 2) * ((t : ℝ) * ((t : ℝ) + 1) / 2) * ((t : ℝ) / (N : ℝ)) := by
      field_simp; ring
    linarith
  have hcov : (1 / (N : ℝ)) * ((m : ℝ) * (t : ℝ) / 2) ≤ hellmanCoverageSum N m t := by
    unfold hellmanCoverageSum
    exact mul_le_mul_of_nonneg_left (hhalf.trans (hdouble ▸ hsum_ge)) (by positivity)
  have hsimp : ((m * t : ℕ) : ℝ) / (2 * (N : ℝ)) = (1 / (N : ℝ)) * ((m : ℝ) * (t : ℝ) / 2) := by
    push_cast; field_simp
  rwa [hsimp]

/-- **Hellman (1980) Multi-Table Amplification & Exact `S² · T = N²` Tradeoff Law:**
Given `ℓ` independent Hellman tables each of dimensions `m × t` with `m * t² = N` and `ℓ = t`:
1. Total storage `S := ℓ * m` and total online query time `T := ℓ * t` satisfy exact
   `S ^ 2 * T = N ^ 2`.
2. If each table covers at least fraction `p ≥ (m * t) / (2 * N)`, then the multi-table failure
   probability satisfies `(1 - p) ^ ℓ ≤ exp(-1 / 2)`, so success probability is `≥ 1 - exp(-1 / 2)`. -/
theorem hellman80_multitable_amplification_S2T_eq_N2 {N m t ℓ : ℕ}
    (hN : 0 < N) (_hm : 0 < m) (_ht : 0 < t)
    (hmt2 : m * t ^ 2 = N) (hℓ : ℓ = t)
    {p : ℝ} (hp_lb : ((m * t : ℕ) : ℝ) / (2 * (N : ℝ)) ≤ p) (hp_le1 : p ≤ 1) :
    let S := ℓ * m
    let T := ℓ * t
    S ^ 2 * T = N ^ 2 ∧
    (1 - p) ^ ℓ ≤ Real.exp (-(1 : ℝ) / 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨?_, ?_⟩
  · rw [hℓ]
    calc (t * m) ^ 2 * (t * t) = (m * t ^ 2) ^ 2 := by ring
      _ = N ^ 2 := by rw [hmt2]
  · have h1p_nonneg : 0 ≤ 1 - p := by linarith
    have hexp1 : 1 - p ≤ Real.exp (-p) := by
      have := Real.add_one_le_exp (-p)
      linarith
    have hpow : (1 - p) ^ ℓ ≤ (Real.exp (-p)) ^ ℓ :=
      pow_le_pow_left₀ h1p_nonneg hexp1 ℓ
    rw [← Real.exp_nat_mul] at hpow
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hℓp : (1 : ℝ) / 2 ≤ (ℓ : ℝ) * p := by
      have h1 : (ℓ : ℝ) * (((m * t : ℕ) : ℝ) / (2 * (N : ℝ))) ≤ (ℓ : ℝ) * p :=
        mul_le_mul_of_nonneg_left hp_lb (Nat.cast_nonneg ℓ)
      have heq : (ℓ : ℝ) * (((m * t : ℕ) : ℝ) / (2 * (N : ℝ))) = (1 : ℝ) / 2 := by
        rw [hℓ]
        have hmt2_r : (m : ℝ) * (t : ℝ) ^ 2 = (N : ℝ) := by exact_mod_cast hmt2
        have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
        push_cast
        field_simp [hNne]
        linarith
      linarith
    linarith

/-- **Balanced-Point Separation: Permutations (`ST = N`) vs. Random Functions (`S²T = N²`):**
At the balanced operating point `S = T`, permutation inversion satisfies `S_perm² = N` while
Hellman random-function inversion satisfies `S_func³ = N²`, yielding the exact power separation
`S_func ^ 3 = S_perm ^ 4` (i.e., `S_func = N^(2/3)` vs. `S_perm = N^(1/2)`). -/
theorem hellman80_perm_vs_func_balanced_separation {N S_perm S_func : ℕ}
    (hPerm : S_perm * S_perm = N) (hFunc : S_func ^ 2 * S_func = N ^ 2) :
    S_func ^ 3 = S_perm ^ 4 ∧ (1 < N → S_perm < S_func) := by
  have heq : S_func ^ 3 = S_perm ^ 4 := by
    calc S_func ^ 3 = S_func ^ 2 * S_func := by ring
      _ = N ^ 2 := hFunc
      _ = (S_perm * S_perm) ^ 2 := by rw [hPerm]
      _ = S_perm ^ 4 := by ring
  refine ⟨heq, fun hN1 => ?_⟩
  by_contra hle
  have hle' : S_func ≤ S_perm := not_lt.mp hle
  have hSp1 : 1 < S_perm := by
    by_contra hSp
    have : S_perm ≤ 1 := not_lt.mp hSp
    nlinarith
  have hpow : S_func ^ 3 ≤ S_perm ^ 3 := Nat.pow_le_pow_left hle' 3
  have hstrict : S_perm ^ 3 < S_perm ^ 4 := by
    calc S_perm ^ 3 = S_perm ^ 3 * 1 := by ring
      _ < S_perm ^ 3 * S_perm := Nat.mul_lt_mul_of_pos_left hSp1 (by positivity)
      _ = S_perm ^ 4 := by ring
  omega

end HellmanRandomFunction

/-! ## Section 3: Fiat–Naor (2000) Arbitrary-Function Inversion & Heavy-Image Splitting -/

section FiatNaorArbitraryFunctions

/-- Fiber multiplicity `w(y) = |f⁻¹(y)|` of an output `y : Fin N` under `f : Fin N → Fin N`. -/
def fiberWeight {N : ℕ} (f : Fin N → Fin N) (y : Fin N) : ℕ :=
  (Finset.univ.filter (fun x : Fin N => f x = y)).card

/-- Heavy images of `f` at threshold `B`: outputs `y` with at least `B` preimages. -/
def heavyImages {N : ℕ} (f : Fin N → Fin N) (B : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun y : Fin N => B ≤ fiberWeight f y)

/-- Light images of `f` at threshold `B`: outputs `y` with strictly fewer than `B` preimages. -/
def lightImages {N : ℕ} (f : Fin N → Fin N) (B : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun y : Fin N => fiberWeight f y < B)

/-- Total collision sum `C(f) = ∑_y |f⁻¹(y)|²` (equal to the number of colliding input pairs). -/
def collisionSum {N : ℕ} (f : Fin N → Fin N) : ℕ :=
  ∑ y : Fin N, (fiberWeight f y) ^ 2

/-- Residual collision sum restricted to light images (`w(y) < B`). -/
def lightCollisionSum {N : ℕ} (f : Fin N → Fin N) (B : ℕ) : ℕ :=
  ∑ y ∈ lightImages f B, (fiberWeight f y) ^ 2

/-- Sum of all fiber weights equals the domain size `N`. -/
theorem sum_fiberWeight_eq_card {N : ℕ} (f : Fin N → Fin N) :
    ∑ y : Fin N, fiberWeight f y = N := by
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin N))) (fun _ _ => Finset.mem_univ _)
  simpa [fiberWeight] using h.symm

/-- **Fiat–Naor (2000) Heavy-Image Table Size Bound:**
For every function `f : Fin N → Fin N` and threshold `B`, the number of heavy images satisfies
`B * |heavyImages f B| ≤ N`. Hence storing one explicit preimage per heavy image costs `≤ N / B`
table entries. -/
theorem fiat_naor_heavy_image_card_le {N : ℕ} (f : Fin N → Fin N) (B : ℕ) :
    B * (heavyImages f B).card ≤ N := by
  calc B * (heavyImages f B).card
      = ∑ _y ∈ heavyImages f B, B := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ heavyImages f B, fiberWeight f y :=
        Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2
    _ ≤ ∑ y : Fin N, fiberWeight f y :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = N := sum_fiberWeight_eq_card f

/-- **Fiat–Naor (2000) Light-Domain Collision Reduction Bound:**
Removing heavy images (`w(y) ≥ B`) reduces the residual collision sum on light images to at most
`(B - 1) * N` for every `B ≥ 1` (and `≤ B * N` for all `B`). -/
theorem fiat_naor_light_collision_sum_le {N : ℕ} (f : Fin N → Fin N) {B : ℕ} (hB : 1 ≤ B) :
    lightCollisionSum f B ≤ (B - 1) * N := by
  calc lightCollisionSum f B
      = ∑ y ∈ lightImages f B, fiberWeight f y * fiberWeight f y := by
        refine Finset.sum_congr rfl fun y _ => sq _
    _ ≤ ∑ y ∈ lightImages f B, (B - 1) * fiberWeight f y := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hlt : fiberWeight f y < B := (Finset.mem_filter.mp hy).2
        exact Nat.mul_le_mul_right _ (by omega)
    _ = (B - 1) * ∑ y ∈ lightImages f B, fiberWeight f y := by rw [Finset.mul_sum]
    _ ≤ (B - 1) * ∑ y : Fin N, fiberWeight f y :=
        Nat.mul_le_mul_left _ (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
    _ = (B - 1) * N := by rw [sum_fiberWeight_eq_card]

/-- Exact combinatorial identity: `collisionSum f` equals the number of ordered colliding pairs
`(x₁, x₂) ∈ Fin N × Fin N` with `f x₁ = f x₂`. -/
theorem fiat_naor_collision_sum_eq_pairs {N : ℕ} (f : Fin N → Fin N) :
    collisionSum f = (Finset.univ.filter (fun p : Fin N × Fin N => f p.1 = f p.2)).card := by
  let P := Finset.univ.filter (fun p : Fin N × Fin N => f p.1 = f p.2)
  have hpart : P.card = ∑ y : Fin N, (P.filter (fun p => f p.1 = y)).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin N × Fin N => f p.1)
      (s := P) (t := (Finset.univ : Finset (Fin N))) (fun _ _ => Finset.mem_univ _)
    exact h
  rw [hpart, collisionSum]
  refine Finset.sum_congr rfl fun y _ => ?_
  let Fy := Finset.univ.filter (fun x : Fin N => f x = y)
  have hprod : P.filter (fun p => f p.1 = y) = Fy ×ˢ Fy := by
    ext ⟨x₁, x₂⟩
    simp only [P, Fy, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h12, h1⟩
      exact ⟨h1, h12.symm.trans h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans h2.symm, h1⟩
  rw [hprod, Finset.card_product, sq, fiberWeight]

/-- A finite family `ℋ : Fin K → (Fin N → Fin N)` of reduction functions is pairwise independent
if for every distinct `x₁ ≠ x₂` and every `(u, v) : Fin N × Fin N`, the number of indices `k` with
`ℋ k x₁ = u ∧ ℋ k x₂ = v` equals `K / N²` (formulated integrally without division as
`#{k | ℋ k x₁ = u ∧ ℋ k x₂ = v} * N ^ 2 = K`). -/
def IsPairwiseIndependent {K N : ℕ} (ℋ : Fin K → (Fin N → Fin N)) : Prop :=
  ∀ {x₁ x₂ : Fin N}, x₁ ≠ x₂ → ∀ u v : Fin N,
    (Finset.univ.filter (fun k : Fin K => ℋ k x₁ = u ∧ ℋ k x₂ = v)).card * N ^ 2 = K

/-- **Fiat–Naor (2000) Pairwise-Independent Reduction Collision Law:**
For ANY pairwise-independent family `ℋ : Fin K → (Fin N → Fin N)` and ANY function
`f : Fin N → Fin N`, on any distinct `x₁ ≠ x₂`:
`#{k | f (ℋ k x₁) = f (ℋ k x₂)} * N ^ 2 = K * collisionSum f`.
In particular, if every output of `f` has fiber weight `< B` (`1 ≤ B`), the collision probability
under `ℋ` is at most `(B - 1) / N`. -/
theorem fiat_naor_pairwise_indep_collision_bound {K N : ℕ} {ℋ : Fin K → (Fin N → Fin N)}
    (hPI : IsPairwiseIndependent ℋ) (f : Fin N → Fin N) {x₁ x₂ : Fin N} (hne : x₁ ≠ x₂) :
    (Finset.univ.filter (fun k : Fin K => f (ℋ k x₁) = f (ℋ k x₂))).card * N ^ 2 =
      K * collisionSum f := by
  let Coll := Finset.univ.filter (fun k : Fin K => f (ℋ k x₁) = f (ℋ k x₂))
  let Pairs := Finset.univ.filter (fun p : Fin N × Fin N => f p.1 = f p.2)
  have hpart : Coll.card = ∑ p ∈ Pairs,
      (Finset.univ.filter (fun k : Fin K => ℋ k x₁ = p.1 ∧ ℋ k x₂ = p.2)).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun k : Fin K => (ℋ k x₁, ℋ k x₂))
      (s := Coll) (t := Pairs) (fun k hk => by
        have hk' : f (ℋ k x₁) = f (ℋ k x₂) := (Finset.mem_filter.mp hk).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩)
    rw [h]
    refine Finset.sum_congr rfl fun p hp => ?_
    congr 1
    ext k
    rcases p with ⟨u, v⟩
    have hp' : f u = f v := (Finset.mem_filter.mp hp).2
    simp only [Coll, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2]; exact hp', h1, h2⟩
  rw [hpart, Finset.sum_mul]
  calc ∑ p ∈ Pairs,
        (Finset.univ.filter (fun k : Fin K => ℋ k x₁ = p.1 ∧ ℋ k x₂ = p.2)).card * N ^ 2
      = ∑ _p ∈ Pairs, K := Finset.sum_congr rfl fun p _ => hPI hne p.1 p.2
    _ = Pairs.card * K := by rw [Finset.sum_const, smul_eq_mul]
    _ = K * collisionSum f := by rw [mul_comm, fiat_naor_collision_sum_eq_pairs]

/-- Corollary of `fiat_naor_pairwise_indep_collision_bound` for `B`-light functions:
if `∀ y, fiberWeight f y < B` (`1 ≤ B`), then the collision fraction under any pairwise-independent
family `ℋ` is at most `(B - 1) / N`. -/
theorem fiat_naor_light_pairwise_collision_prob_le {K N B : ℕ}
    (hK : 0 < K) (hN : 0 < N) (hB : 1 ≤ B)
    {ℋ : Fin K → (Fin N → Fin N)} (hPI : IsPairwiseIndependent ℋ)
    (f : Fin N → Fin N) (hLight : ∀ y : Fin N, fiberWeight f y < B)
    {x₁ x₂ : Fin N} (hne : x₁ ≠ x₂) :
    ((Finset.univ.filter (fun k : Fin K => f (ℋ k x₁) = f (ℋ k x₂))).card : ℝ) / (K : ℝ) ≤
      ((B - 1 : ℕ) : ℝ) / (N : ℝ) := by
  have hlight_eq : lightImages f B = Finset.univ := by
    ext y; simp [lightImages, hLight y]
  have hcs_le : collisionSum f ≤ (B - 1) * N := by
    have := fiat_naor_light_collision_sum_le f hB
    rwa [lightCollisionSum, hlight_eq] at this
  have heq := fiat_naor_pairwise_indep_collision_bound hPI f hne
  have hle_nat :
      (Finset.univ.filter (fun k : Fin K => f (ℋ k x₁) = f (ℋ k x₂))).card * N ^ 2 ≤
        K * ((B - 1) * N) :=
    heq ▸ Nat.mul_le_mul_left K hcs_le
  have hle_r :
      ((Finset.univ.filter (fun k : Fin K => f (ℋ k x₁) = f (ℋ k x₂))).card : ℝ) * (N : ℝ) ^ 2 ≤
        (K : ℝ) * (((B - 1 : ℕ) : ℝ) * (N : ℝ)) := by exact_mod_cast hle_nat
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_le_div_iff₀ hKpos hNpos]
  nlinarith

/-- **Fiat–Naor (2000) Worst-Case `S³ · T = 8 · N³` Tradeoff Law:**
Balancing the heavy-image lookup table `S_heavy = N / B` with the light-domain multi-table storage
`S_light = ℓ * m` under the collision-free condition `m * t² * B = N` and coverage condition
`ℓ * m * t = N` at `B = t` (for `N > 0, t > 0`) yields total space `S = S_heavy + S_light = 2 * N / t`,
online query time `T = ℓ * t = t³`, and exact worst-case tradeoff `S ^ 3 * T = 8 * N ^ 3`. -/
theorem fiat_naor_S3T_eq_8N3_tradeoff {N B t m ℓ : ℝ}
    (hN : 0 < N) (hB : B = t) (ht : 0 < t)
    (hColl : m * t ^ 2 * B = N) (hCov : ℓ * m * t = N) :
    let S_heavy := N / B
    let S_light := ℓ * m
    let S := S_heavy + S_light
    let T := ℓ * t
    S = 2 * N / t ∧ T = t ^ 3 ∧ S ^ 3 * T = 8 * N ^ 3 := by
  have htne : t ≠ 0 := ne_of_gt ht
  have hmne : m ≠ 0 := by
    intro hm0
    have hN0 : N = 0 := by rw [← hColl, hm0]; ring
    linarith
  have hℓ : ℓ = t ^ 2 := by
    have h1 : ℓ * (m * t) = t ^ 2 * (m * t) := by
      calc ℓ * (m * t) = ℓ * m * t := by ring
        _ = N := hCov
        _ = m * t ^ 2 * B := hColl.symm
        _ = t ^ 2 * (m * t) := by rw [hB]; ring
    exact mul_right_cancel₀ (mul_ne_zero hmne htne) h1
  have hSlight : ℓ * m = N / t := by
    rw [eq_div_iff htne]
    exact hCov
  have hS : N / B + ℓ * m = 2 * N / t := by
    rw [hB, hSlight]; ring
  have hT : ℓ * t = t ^ 3 := by rw [hℓ]; ring
  refine ⟨hS, hT, ?_⟩
  rw [hS, hT]
  field_simp
  ring

/-- Parametric Fiat–Naor heavy-image function on `Fin (2 * k)` (`k ≥ 1`): maps the first `k` inputs
to `0` (creating one heavy image of weight `k`) and the remaining `k` inputs injectively to
`1, ..., k` (creating `k` light images of weight `1`). -/
def heavySpikeFn (k : ℕ) (hk : 1 ≤ k) : Fin (2 * k) → Fin (2 * k) :=
  fun x =>
    if h : x.val < k then ⟨0, by omega⟩
    else ⟨x.val - k + 1, by omega⟩

/-- Exact fiber weights of `heavySpikeFn k hk`: output `0` has weight `k`, outputs `1..k` have
weight `1`, and outputs `> k` have weight `0`. -/
theorem fiberWeight_heavySpikeFn (k : ℕ) (hk : 1 ≤ k) (y : Fin (2 * k)) :
    fiberWeight (heavySpikeFn k hk) y =
      if y.val = 0 then k else if y.val ≤ k then 1 else 0 := by
  unfold fiberWeight heavySpikeFn
  split_ifs with h0 hle
  · have hbij : (Finset.univ.filter (fun x : Fin (2 * k) =>
        (if h : x.val < k then (⟨0, by omega⟩ : Fin (2 * k)) else ⟨x.val - k + 1, by omega⟩) = y)).card =
        k := by
      have hset : Finset.univ.filter (fun x : Fin (2 * k) =>
          (if h : x.val < k then (⟨0, by omega⟩ : Fin (2 * k)) else ⟨x.val - k + 1, by omega⟩) = y) =
          (Finset.range k).attach.image (fun ⟨i, hi⟩ => ⟨i, by have := Finset.mem_range.mp hi; omega⟩) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hx
          split_ifs at hx with hxk
          · exact ⟨x.val, Finset.mem_range.mpr hxk, Fin.ext rfl⟩
          · have hval := congrArg Fin.val hx
            simp only at hval
            omega
        · rintro ⟨i, hi, rfl⟩
          have hik : i < k := Finset.mem_range.mp hi
          simp only [hik, ↓reduceDIte]
          exact Fin.ext h0.symm
      rw [hset, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
      intro a b hab
      exact Subtype.ext (by simpa using congrArg Fin.val hab)
    exact hbij
  · have hsing : Finset.univ.filter (fun x : Fin (2 * k) =>
        (if h : x.val < k then (⟨0, by omega⟩ : Fin (2 * k)) else ⟨x.val - k + 1, by omega⟩) = y) =
        {⟨y.val + k - 1, by omega⟩} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx
        split_ifs at hx with hxk
        · have hval := congrArg Fin.val hx
          simp only at hval
          omega
        · have hval := congrArg Fin.val hx
          simp only at hval
          apply Fin.ext; dsimp only; omega
      · rintro rfl
        have hnot : ¬ (y.val + k - 1 < k) := by omega
        simp only [hnot, ↓reduceDIte]
        apply Fin.ext; dsimp only; omega
    rw [hsing, Finset.card_singleton]
  · have hempty : Finset.univ.filter (fun x : Fin (2 * k) =>
        (if h : x.val < k then (⟨0, by omega⟩ : Fin (2 * k)) else ⟨x.val - k + 1, by omega⟩) = y) =
        ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hx
      split_ifs at hx with hxk
      · have hval := congrArg Fin.val hx
        simp only at hval
        omega
      · have hval := congrArg Fin.val hx
        simp only at hval
        omega
    rw [hempty, Finset.card_empty]

/-- **Fiat–Naor Parametric Heavy-Image Collision-Cut Family (`(k + 1)×` exact cut):**
For every `k ≥ 2`, splitting `heavySpikeFn k` at threshold `B = 2` isolates the single heavy image
`0` (table size `1 ≤ 2 * k / 2`), reducing the collision sum from `k² + k` to `k` — an exact
`(k + 1)×` collision reduction (`collisionSum = (k + 1) * lightCollisionSum`). -/
theorem fiat_naor_heavy_splitting_parametric_cut (k : ℕ) (hk : 2 ≤ k) :
    let f := heavySpikeFn k (by omega)
    (heavyImages f 2).card = 1 ∧
    collisionSum f = k ^ 2 + k ∧
    lightCollisionSum f 2 = k ∧
    collisionSum f = (k + 1) * lightCollisionSum f 2 := by
  have hk1 : 1 ≤ k := by omega
  let f := heavySpikeFn k hk1
  have hheavy : heavyImages f 2 = {⟨0, by omega⟩} := by
    ext y
    simp only [heavyImages, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [fiberWeight_heavySpikeFn k hk1 y]
    split_ifs with h0 hle
    · exact ⟨fun _ => Fin.ext h0, fun _ => hk⟩
    · exact ⟨fun h => by omega, fun h => by exfalso; exact h0 (congrArg Fin.val h)⟩
    · exact ⟨fun h => by omega, fun h => by exfalso; exact h0 (congrArg Fin.val h)⟩
  have hlight_set : lightImages f 2 = Finset.univ \ {⟨0, by omega⟩} := by
    ext y
    simp only [lightImages, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton]
    rw [fiberWeight_heavySpikeFn k hk1 y]
    split_ifs with h0 hle
    · exact ⟨fun h => by omega, fun h => by exfalso; exact h (Fin.ext h0)⟩
    · exact ⟨fun _ h => h0 (congrArg Fin.val h), fun _ => by omega⟩
    · exact ⟨fun _ h => h0 (congrArg Fin.val h), fun _ => by omega⟩
  have hlight_sum : lightCollisionSum f 2 = k := by
    unfold lightCollisionSum
    rw [hlight_set]
    have hsum_eq : ∑ y ∈ Finset.univ.filter (fun y : Fin (2 * k) => 1 ≤ y.val ∧ y.val ≤ k),
        (fiberWeight f y) ^ 2 =
        ∑ _y ∈ Finset.univ.filter (fun y : Fin (2 * k) => 1 ≤ y.val ∧ y.val ≤ k), 1 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rcases (Finset.mem_filter.mp hy).2 with ⟨h1, h2⟩
      have hne0 : y.val ≠ 0 := by omega
      rw [fiberWeight_heavySpikeFn k hk1 y]
      simp [hne0, h2]
    have hcard_mid : (Finset.univ.filter (fun y : Fin (2 * k) => 1 ≤ y.val ∧ y.val ≤ k)).card = k := by
      have hbij : Finset.univ.filter (fun y : Fin (2 * k) => 1 ≤ y.val ∧ y.val ≤ k) =
          (Finset.range k).attach.image
            (fun ⟨i, hi⟩ => ⟨i + 1, by have := Finset.mem_range.mp hi; omega⟩) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨y.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
          apply Fin.ext
          dsimp only
          omega
        · rintro ⟨i, hi, rfl⟩
          have hi' := Finset.mem_range.mp hi
          dsimp only
          omega
      rw [hbij, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
      intro a b hab
      exact Subtype.ext (by have := congrArg Fin.val hab; simp only at this; omega)
    have hsplit : ∑ y ∈ Finset.univ \ ({⟨0, by omega⟩} : Finset (Fin (2 * k))),
        (fiberWeight f y) ^ 2 =
        ∑ y ∈ Finset.univ.filter (fun y : Fin (2 * k) => 1 ≤ y.val ∧ y.val ≤ k),
          (fiberWeight f y) ^ 2 := by
      refine (Finset.sum_subset (fun y hy => ?_) (fun y hy hnot => ?_)).symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
        intro heq; have := congrArg Fin.val heq; simp only at this; omega
      · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hnot
        have hne0 : y.val ≠ 0 := fun h => hy (Fin.ext h)
        have hgt : ¬ (y.val ≤ k) := by omega
        rw [fiberWeight_heavySpikeFn k hk1 y]
        simp [hne0, hgt]
    rw [hsplit, hsum_eq, Finset.sum_const, smul_eq_mul, mul_one, hcard_mid]
  have hcoll : collisionSum f = k ^ 2 + k := by
    unfold collisionSum
    have hsplit : (Finset.univ : Finset (Fin (2 * k))) =
        insert ⟨0, by omega⟩ (Finset.univ \ {⟨0, by omega⟩}) := by
      ext y; simp
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0w : (fiberWeight f ⟨0, by omega⟩) ^ 2 = k ^ 2 := by
      rw [fiberWeight_heavySpikeFn k hk1 ⟨0, by omega⟩]
      simp
    have hrest : ∑ y ∈ Finset.univ \ ({⟨0, by omega⟩} : Finset (Fin (2 * k))),
        (fiberWeight f y) ^ 2 = k := by
      rwa [← hlight_set]
    rw [h0w, hrest]
  refine ⟨by rw [hheavy, Finset.card_singleton], hcoll, hlight_sum, ?_⟩
  rw [hcoll, hlight_sum]; ring

/-- **Concrete `N = 14` Exact `8×` Collision-Cut Witness (`Fiat–Naor '00`):**
On `Fin 14`, `heavySpikeFn 7` has `collisionSum = 56`, a single heavy image (`0` of weight `7`),
and `lightCollisionSum = 7` after threshold `B = 2` splitting — an exact `8×` collision cut
(`56 = 8 * 7`). -/
theorem fiat_naor_heavy_splitting_8x_collision_cut_witness :
    let f := heavySpikeFn 7 (by decide)
    (heavyImages f 2).card = 1 ∧
    collisionSum f = 56 ∧
    lightCollisionSum f 2 = 7 ∧
    collisionSum f = 8 * lightCollisionSum f 2 := by
  have h := fiat_naor_heavy_splitting_parametric_cut 7 (by decide)
  simpa using h

end FiatNaorArbitraryFunctions

end PNP.Hellman80FiatNaor00InversionTradeoffCore

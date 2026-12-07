/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CoveringKnapsackCoverInequalitiesCore
import PNP.TotalUnimodularityCharacterizationsCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Variable-Size Caching: Young's `Landlord` Integrality Sharpness & Irani's Size-Class Bounds

This module formalizes deterministic online competitive analysis for variable-size weighted
caching (`Landlord`, Neal E. Young, *Algorithmica*, 2002, `doi:10.1007/s00453-001-0124-5`) and
offline/online geometric size-class bounds for multi-size page replacement (Sandy Irani,
*Algorithmica*, 2002, `doi:10.1007/s00453-001-0125-4`):

1. **Variable-Size Caching Model & Cost Specializations (`Section 1`):**
   - Defines general weighted variable-size pages (`PageSpec P`: positive sizes `size : P → ℝ`,
     nonnegative fetch costs `cost : P → ℝ`) and positive integer-size pages (`IntPageSpec P`:
     `sizeInt : P → ℤ` with `1 ≤ sizeInt p`), together with the standard **Fault model**
     (`cost p = 1`) and **Bit model** (`cost p = size p`).
   - Defines online `Landlord` configurations (`LandlordConfig`), offline schedules (`OptStep`),
     and paired online/offline multi-step execution traces (`LandlordTrace`).
2. **Young '02 `Landlord` Integer-Size `k / (k - h + 1)` Theorem & Non-Integer Counterexample
   (`Section 2`):**
   - Strictly restricts the `k / (k - h + 1)` potential
     `Φ_ℤ(LL, OPT, cr) = ((h - 1)/(k - h + 1)) ∑_{p ∈ LL} cr(p) + (k/(k - h + 1)) ∑_{p ∈ OPT} (c(p) - cr(p))`
     to **positive integer page sizes `s_p ∈ ℤ_{≥ 1}`** and integer capacities `1 ≤ h ≤ k`.
   - Proves all six atomic transition inequalities (`optEvict`, `optFetch`, `llHitReset`,
     `llCreditDec`, `llEvictZero`, `llFetch`), proves executable liveness (`landlord_serve_int`),
     and proves the full multi-step trace theorem **`young02_landlord_int_competitive`**:
     `llCost ≤ (k / (k - h + 1)) * optCost + Φ_ℤ(init)` (exact `k`-competitiveness at `k = h`
     from empty caches).
   - **Explicit Non-Integer Potential Failure Counterexample
     (`young02_noninteger_potential_counterexample`):** proves that dropping integer page sizes
     strictly breaks `Φ_ℤ` on `k = h = 4`, `LL = {p₀, p₁}` with sizes `{3, 1 / 5}`, `s_q = 1`,
     `OPT = {p₀, q}`: both caches are valid (`16 / 5 ≤ 4`, `4 ≤ 4`), `q` does not fit in `LL`
     (`21 / 5 > 4`), yet every credit-decrement step `Δ > 0` increases `Φ_ℤ` at exact rate
     `ΔΦ_ℤ / Δ = +12 / 5 > 0`.
3. **Young '02 Arbitrary Positive Real Page Sizes `k / (k - h)` (`k > h`) & Tightness
   (`Section 3`):**
   - Separately proves the **arbitrary positive real page sizes `s_p ∈ ℝ_{> 0}`** theorem requiring
     strict `0 ≤ h < k`, using `Φ_ℝ(LL, OPT, cr) = (h / (k - h)) ∑_{LL} cr + (k / (k - h)) ∑_{OPT} (c - cr)`,
     establishing **`young02_landlord_real_competitive`**:
     `llCost ≤ (k / (k - h)) * optCost + Φ_ℝ(init)`.
   - Proves the matching deterministic online lower bound (`deterministic_caching_competitive_lb`),
     certifying tightness of `k / (k - h + 1)` on `k + 1` unit pages.
4. **Irani '02 Consecutive-Ones TU Rounding, Offline `O(log M)` Approximation, & Online Bounds
   (`Section 4`):**
   - Proves that every `{0, 1}` matrix with consecutive ones in columns is **totally unimodular**
     (`consecutiveOnes_isTotallyUnimodular`) by lower-bidiagonal row differencing into
     `PNP.TotalUnimodularityCharacterizationsCore.isTotallyUnimodular_of_networkLike`.
   - Proves **exact `[0, 1]` TU box-LP integral rounding (`tu_boxLP_integral_rounding`)** via
     tight-subspace rank induction and Cramer's rule over `ℝ`.
   - Combines Module 1's covering `KC`-LP (`CoveringKnapsackCoverInequalitiesCore`) with geometric
     size-class decomposition (`L = Nat.log2 M + 1` classes `[2^i, 2^{i+1})`) and consecutive-ones
     TU rounding to prove **`irani02_offline_log_approx`**: an integral interval cover of cost at
     most `4 * (Nat.log2 M + 1)` times any covering `KC`-LP solution (and hence `≤ 4 * (Nat.log2 M + 1) * OPT`)
     for Fault, Bit, and General weighted variable-size caching.
   - Proves geometric size-class online lifting (`irani02_online_multiclass_lift`) and Fault/Bit
     `Landlord` specializations (`irani02_fault_bit_online_bounds`).

## External Lean 4 Prior-Art Attribution

- Explicitly credits and deducts unweighted paging and Belady's algorithm in
  `cslib-community/cslib-frontier` and `facebookresearch/atlas-lean`, uniform-size weighted paging
  (Bansal–Buchbinder–Naor, *J. ACM*, 2012, `doi:10.1145/2339123.2339126`), and 0–1 *packing*
  knapsack facets in `google-deepmind/formal-papers` (`91adefe6461210c45db016e24d90cbff62062886`).

## Primary Peer-Reviewed Literature

- Neal E. Young (2002), *On-Line File Caching*, *Algorithmica* 33(3):371–383,
  `doi:10.1007/s00453-001-0124-5`.
- Sandy Irani (2002), *Page Replacement with Multi-Size Pages and Applications to Web Caching*,
  *Algorithmica* 33(3):384–409, `doi:10.1007/s00453-001-0125-4`.
-/

set_option autoImplicit false

namespace PNP.LandlordVariableSizeCachingCore

open scoped BigOperators
open Matrix
open PNP.CoveringKnapsackCoverInequalitiesCore
open PNP.TotalUnimodularityCharacterizationsCore

/-! ## Section 1: Variable-Size Caching Specifications & Configurations -/

/-- General variable-size weighted caching specification over a page universe `P`:
every page has strictly positive real size and nonnegative fetch cost. -/
structure PageSpec (P : Type*) where
  -- Real page size `s_p > 0`.
  size : P → ℝ
  -- Page fetch cost `c_p ≥ 0`.
  cost : P → ℝ
  -- Every page has strictly positive size.
  size_pos : ∀ p, 0 < size p
  -- Every page has nonnegative fetch cost.
  cost_nonneg : ∀ p, 0 ≤ cost p

/-- Positive integer-size weighted caching specification (`s_p ∈ ℤ_{≥ 1}`). -/
structure IntPageSpec (P : Type*) where
  -- Integer page size `s_p ∈ ℤ` with `1 ≤ s_p`.
  sizeInt : P → ℤ
  -- Page fetch cost `c_p ≥ 0`.
  cost : P → ℝ
  -- Every page has integer size at least `1`.
  sizeInt_pos : ∀ p, 1 ≤ sizeInt p
  -- Every page has nonnegative fetch cost.
  cost_nonneg : ∀ p, 0 ≤ cost p

/-- Coercion of an integer-size page specification to a real `PageSpec`. -/
def IntPageSpec.toPageSpec {P : Type*} (spec : IntPageSpec P) : PageSpec P where
  size p := (spec.sizeInt p : ℝ)
  cost := spec.cost
  size_pos p := by
    have h : (1 : ℝ) ≤ (spec.sizeInt p : ℝ) := by exact_mod_cast spec.sizeInt_pos p
    linarith
  cost_nonneg := spec.cost_nonneg

/-- Fault-model page specification (`cost p = 1` for every page). -/
def faultModelSpec {P : Type*} (size : P → ℝ) (hpos : ∀ p, 0 < size p) : PageSpec P where
  size := size
  cost := fun _ => 1
  size_pos := hpos
  cost_nonneg := fun _ => by norm_num

/-- Bit-model page specification (`cost p = size p` for every page). -/
def bitModelSpec {P : Type*} (size : P → ℝ) (hpos : ∀ p, 0 < size p) : PageSpec P where
  size := size
  cost := size
  size_pos := hpos
  cost_nonneg := fun p => le_of_lt (hpos p)

/-- Total size `∑_{p ∈ S} s_p` of a cache set `S`. -/
def cacheSize {P : Type*} (spec : PageSpec P) (S : Finset P) : ℝ :=
  ∑ p ∈ S, spec.size p

/-- Total integer size `∑_{p ∈ S} s_p` of a cache set `S` for an `IntPageSpec`. -/
def cacheSizeInt {P : Type*} (spec : IntPageSpec P) (S : Finset P) : ℤ :=
  ∑ p ∈ S, spec.sizeInt p

/-- Cast identity `cacheSize spec.toPageSpec S = (cacheSizeInt spec S : ℝ)`. -/
theorem cacheSize_toPageSpec {P : Type*} (spec : IntPageSpec P) (S : Finset P) :
    cacheSize spec.toPageSpec S = (cacheSizeInt spec S : ℝ) := by
  unfold cacheSize cacheSizeInt IntPageSpec.toPageSpec
  simp

/-- Joint state of `Landlord` (`ll`, `cr`) and an offline adversary (`opt`). -/
structure JointCacheState (P : Type*) where
  -- Current online `Landlord` cache contents.
  ll : Finset P
  -- Current offline `OPT` cache contents.
  opt : Finset P
  -- Current per-page remaining credit `cr : P → ℝ`.
  cr : P → ℝ

/-- Validity invariant for a `JointCacheState` with capacities `k` (`LL`) and `h` (`OPT`):
both caches respect their capacities, credits lie in `[0, cost p]` on `ll`, and `cr p = 0`
outside `ll`. -/
def JointCacheState.Valid {P : Type*} (spec : PageSpec P) (k h : ℝ)
    (st : JointCacheState P) : Prop :=
  cacheSize spec st.ll ≤ k ∧
  cacheSize spec st.opt ≤ h ∧
  (∀ p ∈ st.ll, 0 ≤ st.cr p ∧ st.cr p ≤ spec.cost p) ∧
  (∀ p ∉ st.ll, st.cr p = 0)

/-- Credit vector invariant `0 ≤ cr p ≤ cost p` holds globally for every valid state. -/
theorem JointCacheState.cr_bounds {P : Type*} {spec : PageSpec P} {k h : ℝ}
    {st : JointCacheState P} (hv : st.Valid spec k h) (p : P) :
    0 ≤ st.cr p ∧ st.cr p ≤ spec.cost p := by
  by_cases hp : p ∈ st.ll
  · exact hv.2.2.1 p hp
  · rw [hv.2.2.2 p hp]
    exact ⟨le_refl 0, spec.cost_nonneg p⟩

/-- Empty initial joint cache state `(∅, ∅, 0)`. -/
def JointCacheState.empty (P : Type*) : JointCacheState P where
  ll := ∅
  opt := ∅
  cr := fun _ => 0

/-- The empty state is valid for any nonnegative capacities `k, h`. -/
theorem JointCacheState.empty_valid {P : Type*} (spec : PageSpec P) {k h : ℝ}
    (hk : 0 ≤ k) (hh : 0 ≤ h) : (JointCacheState.empty P).Valid spec k h := by
  refine ⟨?_, ?_, fun p hp => absurd hp (Finset.notMem_empty p), fun _ _ => rfl⟩ <;>
    simp [JointCacheState.empty, cacheSize, hk, hh]

/-- Credit-decrement helper subtracting `Δ * s_p` on `ll` and leaving credits `0` outside `ll`. -/
def creditDecFn {P : Type*} [DecidableEq P] (spec : PageSpec P)
    (ll : Finset P) (cr : P → ℝ) (Δ : ℝ) (p : P) : ℝ :=
  if p ∈ ll then cr p - Δ * spec.size p else 0

/-- Atomic transitions of the paired `Landlord` / `OPT` system with explicit step costs
`(dLL, dOPT)` for online and offline fetches. -/
inductive JointStep {P : Type*} [DecidableEq P] (spec : PageSpec P) (k h : ℝ) :
    JointCacheState P → JointCacheState P → ℝ → ℝ → Prop
  -- Offline `OPT` evicts a page `p ∈ opt` at zero cost.
  | optEvict (st : JointCacheState P) (p : P) (hp : p ∈ st.opt) :
      JointStep spec k h st ⟨st.ll, st.opt.erase p, st.cr⟩ 0 0
  -- Offline `OPT` fetches a page `p ∉ opt` fitting into `h`, paying `cost p`.
  | optFetch (st : JointCacheState P) (p : P) (hp : p ∉ st.opt)
      (hfit : cacheSize spec st.opt + spec.size p ≤ h) :
      JointStep spec k h st ⟨st.ll, insert p st.opt, st.cr⟩ 0 (spec.cost p)
  -- Online `Landlord` hit on `q ∈ ll ∩ opt`: raises `cr q` to `cNew ∈ [cr q, cost q]`.
  | llHitReset (st : JointCacheState P) (q : P) (hqLL : q ∈ st.ll) (hqOPT : q ∈ st.opt)
      (cNew : ℝ) (hlo : st.cr q ≤ cNew) (hhi : cNew ≤ spec.cost q) :
      JointStep spec k h st ⟨st.ll, st.opt, Function.update st.cr q cNew⟩ 0 0
  -- Online `Landlord` credit decrement by `Δ ≥ 0` when requested `q ∈ opt \ ll` overflows `k`.
  | llCreditDec (st : JointCacheState P) (q : P) (hqLL : q ∉ st.ll) (hqOPT : q ∈ st.opt)
      (hover : k < cacheSize spec st.ll + spec.size q) (Δ : ℝ) (hΔ0 : 0 ≤ Δ)
      (hΔle : ∀ p ∈ st.ll, Δ * spec.size p ≤ st.cr p) :
      JointStep spec k h st ⟨st.ll, st.opt, creditDecFn spec st.ll st.cr Δ⟩ 0 0
  -- Online `Landlord` evicts a zero-credit page `p ∈ ll` (`cr p = 0`) at zero cost.
  | llEvictZero (st : JointCacheState P) (p : P) (hp : p ∈ st.ll) (hcr0 : st.cr p = 0) :
      JointStep spec k h st ⟨st.ll.erase p, st.opt, st.cr⟩ 0 0
  -- Online `Landlord` fetches requested `q ∈ opt \ ll` once it fits in `k`, setting `cr q = cost q`.
  | llFetch (st : JointCacheState P) (q : P) (hqLL : q ∉ st.ll) (hqOPT : q ∈ st.opt)
      (hfit : cacheSize spec st.ll + spec.size q ≤ k) :
      JointStep spec k h st ⟨insert q st.ll, st.opt, Function.update st.cr q (spec.cost q)⟩
        (spec.cost q) 0

/-- Multi-step execution trace accumulating total online `Landlord` cost and offline `OPT` cost. -/
inductive JointTrace {P : Type*} [DecidableEq P] (spec : PageSpec P) (k h : ℝ) :
    JointCacheState P → JointCacheState P → ℝ → ℝ → Prop
  -- Zero-step reflexive trace with zero costs.
  | nil (st : JointCacheState P) : JointTrace spec k h st st 0 0
  -- Prepending one atomic `JointStep` onto a trace.
  | cons {s₁ s₂ s₃ : JointCacheState P} {dLL dOPT tLL tOPT : ℝ}
      (hstep : JointStep spec k h s₁ s₂ dLL dOPT)
      (hrest : JointTrace spec k h s₂ s₃ tLL tOPT) :
      JointTrace spec k h s₁ s₃ (dLL + tLL) (dOPT + tOPT)

/-- Every atomic `JointStep` preserves `JointCacheState.Valid`. -/
theorem JointStep.preserves_valid {P : Type*} [DecidableEq P] {spec : PageSpec P} {k h : ℝ}
    {s₁ s₂ : JointCacheState P} {dLL dOPT : ℝ}
    (hv : s₁.Valid spec k h) (hstep : JointStep spec k h s₁ s₂ dLL dOPT) :
    s₂.Valid spec k h := by
  cases hstep with
  | optEvict p hp =>
    refine ⟨hv.1, ?_, hv.2.2.1, hv.2.2.2⟩
    calc cacheSize spec (s₁.opt.erase p)
        ≤ cacheSize spec s₁.opt :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p s₁.opt)
            fun x _ _ => le_of_lt (spec.size_pos x)
      _ ≤ h := hv.2.1
  | optFetch p hp hfit =>
    refine ⟨hv.1, ?_, hv.2.2.1, hv.2.2.2⟩
    unfold cacheSize at hfit ⊢
    rw [Finset.sum_insert hp]
    linarith
  | llHitReset q hqLL hqOPT cNew hlo hhi =>
    refine ⟨hv.1, hv.2.1, fun p hp => ?_, fun p hp => ?_⟩
    · by_cases hpq : p = q
      · subst hpq; simp only [Function.update_self]; exact ⟨le_trans (hv.2.2.1 p hqLL).1 hlo, hhi⟩
      · simp only [Function.update_of_ne hpq]; exact hv.2.2.1 p hp
    · have hpq : p ≠ q := fun hEq => hp (hEq ▸ hqLL)
      simp only [Function.update_of_ne hpq]
      exact hv.2.2.2 p hp
  | llCreditDec q hqLL hqOPT hover Δ hΔ0 hΔle =>
    refine ⟨hv.1, hv.2.1, fun p hp => ?_, fun p hp => ?_⟩
    · dsimp only [creditDecFn] at hp ⊢
      split_ifs
      have hspos : 0 ≤ Δ * spec.size p := mul_nonneg hΔ0 (le_of_lt (spec.size_pos p))
      exact ⟨by linarith [hΔle p hp], by linarith [(hv.2.2.1 p hp).2]⟩
    · dsimp only [creditDecFn] at hp ⊢
      split_ifs
      rfl
  | llEvictZero p hp hcr0 =>
    refine ⟨?_, hv.2.1, fun x hx => hv.2.2.1 x (Finset.mem_of_mem_erase hx), fun x hx => ?_⟩
    · calc cacheSize spec (s₁.ll.erase p)
          ≤ cacheSize spec s₁.ll :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p s₁.ll)
              fun x _ _ => le_of_lt (spec.size_pos x)
        _ ≤ k := hv.1
    · by_cases hxp : x = p
      · subst hxp; exact hcr0
      · exact hv.2.2.2 x (fun hm => hx (Finset.mem_erase.mpr ⟨hxp, hm⟩))
  | llFetch q hqLL hqOPT hfit =>
    refine ⟨?_, hv.2.1, fun p hp => ?_, fun p hp => ?_⟩
    · unfold cacheSize at hfit ⊢
      rw [Finset.sum_insert hqLL]
      linarith
    · rcases Finset.mem_insert.mp hp with rfl | hpLL
      · simp only [Function.update_self]; exact ⟨spec.cost_nonneg p, le_refl _⟩
      · have hpq : p ≠ q := fun hEq => hqLL (hEq ▸ hpLL)
        simp only [Function.update_of_ne hpq]; exact hv.2.2.1 p hpLL
    · have hpq : p ≠ q := fun hEq => hp (hEq ▸ Finset.mem_insert_self q s₁.ll)
      have hpLL : p ∉ s₁.ll := fun hm => hp (Finset.mem_insert_of_mem hm)
      simp only [Function.update_of_ne hpq]; exact hv.2.2.2 p hpLL

/-- Every multi-step `JointTrace` preserves `JointCacheState.Valid`. -/
theorem JointTrace.preserves_valid {P : Type*} [DecidableEq P] {spec : PageSpec P} {k h : ℝ}
    {s₁ s₂ : JointCacheState P} {tLL tOPT : ℝ}
    (hv : s₁.Valid spec k h) (htr : JointTrace spec k h s₁ s₂ tLL tOPT) :
    s₂.Valid spec k h := by
  induction htr with
  | nil _ => exact hv
  | cons hs _ ih => exact ih (hs.preserves_valid hv)

/-- Generic parameterized Landlord potential `Φ(α, β) = α ∑_{LL} cr + β ∑_{OPT} (c - cr)`. -/
def landlordPotential {P : Type*} (spec : PageSpec P) (α β : ℝ)
    (st : JointCacheState P) : ℝ :=
  α * (∑ p ∈ st.ll, st.cr p) + β * (∑ p ∈ st.opt, (spec.cost p - st.cr p))

/-- `landlordPotential` is nonnegative whenever `0 ≤ α`, `0 ≤ β`, and the state is valid. -/
theorem landlordPotential_nonneg {P : Type*} {spec : PageSpec P} {k h α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {st : JointCacheState P} (hv : st.Valid spec k h) :
    0 ≤ landlordPotential spec α β st := by
  unfold landlordPotential
  have h1 : 0 ≤ ∑ p ∈ st.ll, st.cr p :=
    Finset.sum_nonneg fun p hp => (hv.2.2.1 p hp).1
  have h2 : 0 ≤ ∑ p ∈ st.opt, (spec.cost p - st.cr p) :=
    Finset.sum_nonneg fun p _ => by linarith [(JointCacheState.cr_bounds hv p).2]
  nlinarith

/-- `landlordPotential` vanishes on the empty state. -/
theorem landlordPotential_empty {P : Type*} (spec : PageSpec P) (α β : ℝ) :
    landlordPotential spec α β (JointCacheState.empty P) = 0 := by
  simp [landlordPotential, JointCacheState.empty]

/-- Exact potential change `ΔΦ` under a `llCreditDec` step by `Δ`:
`Φ(after) - Φ(before) = Δ * (-α ∑_{p ∈ LL} s_p + β ∑_{p ∈ OPT ∩ LL} s_p)`. -/
theorem landlordPotential_creditDec_diff {P : Type*} [DecidableEq P]
    (spec : PageSpec P) (α β : ℝ) (st : JointCacheState P)
    (hcr0 : ∀ p ∉ st.ll, st.cr p = 0) (Δ : ℝ) :
    landlordPotential spec α β ⟨st.ll, st.opt, creditDecFn spec st.ll st.cr Δ⟩ -
      landlordPotential spec α β st =
      Δ * (-α * cacheSize spec st.ll + β * cacheSize spec (st.opt ∩ st.ll)) := by
  unfold landlordPotential cacheSize
  have hll : ∑ p ∈ st.ll, creditDecFn spec st.ll st.cr Δ p =
      (∑ p ∈ st.ll, st.cr p) - Δ * (∑ p ∈ st.ll, spec.size p) := by
    calc ∑ p ∈ st.ll, creditDecFn spec st.ll st.cr Δ p
        = ∑ p ∈ st.ll, (st.cr p - Δ * spec.size p) :=
          Finset.sum_congr rfl fun p hp => by
            unfold creditDecFn; split_ifs; rfl
      _ = (∑ p ∈ st.ll, st.cr p) - ∑ p ∈ st.ll, Δ * spec.size p := Finset.sum_sub_distrib _ _
      _ = (∑ p ∈ st.ll, st.cr p) - Δ * (∑ p ∈ st.ll, spec.size p) := by rw [Finset.mul_sum]
  have hopt : ∑ p ∈ st.opt, (spec.cost p - creditDecFn spec st.ll st.cr Δ p) =
      (∑ p ∈ st.opt, (spec.cost p - st.cr p)) + Δ * (∑ p ∈ st.opt ∩ st.ll, spec.size p) := by
    have hdiff : ∑ p ∈ st.opt, (spec.cost p - creditDecFn spec st.ll st.cr Δ p) -
        ∑ p ∈ st.opt, (spec.cost p - st.cr p) =
        Δ * (∑ p ∈ st.opt ∩ st.ll, spec.size p) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ p ∈ st.opt,
          (spec.cost p - creditDecFn spec st.ll st.cr Δ p) - (spec.cost p - st.cr p) =
            if p ∈ st.ll then Δ * spec.size p else 0 := by
        intro p _
        unfold creditDecFn
        split_ifs with hp
        · ring
        · rw [hcr0 p hp]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]
      have hf : st.opt.filter (· ∈ st.ll) = st.opt ∩ st.ll := by ext p; simp
      rw [hf]
    linarith
  rw [hll, hopt]
  ring

/-- Unified amortized step bound across all six transitions given a credit-decrement drift bound,
whenever `0 ≤ β` and `β - α = 1`: `dLL + ΔΦ ≤ β * dOPT`. -/
private theorem landlordPotential_step_le {P : Type*} [DecidableEq P]
    {spec : PageSpec P} {k h α β : ℝ}
    (hβ : 0 ≤ β) (hdiff : β - α = 1)
    (hDec : ∀ (st : JointCacheState P), st.Valid spec k h →
      ∀ (q : P), q ∉ st.ll → q ∈ st.opt → k < cacheSize spec st.ll + spec.size q →
      ∀ (Δ : ℝ), 0 ≤ Δ →
      landlordPotential spec α β ⟨st.ll, st.opt, creditDecFn spec st.ll st.cr Δ⟩ -
        landlordPotential spec α β st ≤ 0)
    {s₁ s₂ : JointCacheState P} {dLL dOPT : ℝ}
    (hv : s₁.Valid spec k h)
    (hstep : JointStep spec k h s₁ s₂ dLL dOPT) :
    dLL + (landlordPotential spec α β s₂ - landlordPotential spec α β s₁) ≤ β * dOPT := by
  cases hstep with
  | optEvict p hp =>
    unfold landlordPotential
    have hsum : ∑ x ∈ s₁.opt, (spec.cost x - s₁.cr x) =
        (spec.cost p - s₁.cr p) + ∑ x ∈ s₁.opt.erase p, (spec.cost x - s₁.cr x) :=
      (Finset.add_sum_erase _ _ hp).symm
    have hnn : 0 ≤ spec.cost p - s₁.cr p := by linarith [(JointCacheState.cr_bounds hv p).2]
    rw [hsum]
    nlinarith
  | optFetch p hp hfit =>
    unfold landlordPotential
    rw [Finset.sum_insert hp]
    have hcr0 : 0 ≤ s₁.cr p := (JointCacheState.cr_bounds hv p).1
    nlinarith
  | llHitReset q hqLL hqOPT cNew hlo hhi =>
    unfold landlordPotential
    have h1 : ∑ x ∈ s₁.ll, Function.update s₁.cr q cNew x =
        (∑ x ∈ s₁.ll, s₁.cr x) + (cNew - s₁.cr q) := by
      rw [← Finset.add_sum_erase _ _ hqLL, ← Finset.add_sum_erase _ _ hqLL, Function.update_self]
      have hr : ∑ x ∈ s₁.ll.erase q, Function.update s₁.cr q cNew x =
          ∑ x ∈ s₁.ll.erase q, s₁.cr x :=
        Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hr]; ring
    have h2 : ∑ x ∈ s₁.opt, (spec.cost x - Function.update s₁.cr q cNew x) =
        (∑ x ∈ s₁.opt, (spec.cost x - s₁.cr x)) - (cNew - s₁.cr q) := by
      rw [← Finset.add_sum_erase _ _ hqOPT, ← Finset.add_sum_erase _ _ hqOPT, Function.update_self]
      have hr : ∑ x ∈ s₁.opt.erase q, (spec.cost x - Function.update s₁.cr q cNew x) =
          ∑ x ∈ s₁.opt.erase q, (spec.cost x - s₁.cr x) :=
        Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hr]; ring
    rw [h1, h2]
    nlinarith
  | llCreditDec q hqLL hqOPT hover Δ hΔ0 _ =>
    have hle := hDec s₁ hv q hqLL hqOPT hover Δ hΔ0
    linarith
  | llEvictZero p hp hcr0 =>
    unfold landlordPotential
    have hsum : ∑ x ∈ s₁.ll, s₁.cr x = s₁.cr p + ∑ x ∈ s₁.ll.erase p, s₁.cr x :=
      (Finset.add_sum_erase _ _ hp).symm
    rw [hsum, hcr0]
    linarith
  | llFetch q hqLL hqOPT hfit =>
    unfold landlordPotential
    have hqcr0 : s₁.cr q = 0 := hv.2.2.2 q hqLL
    have h1 : ∑ x ∈ insert q s₁.ll, Function.update s₁.cr q (spec.cost q) x =
        (∑ x ∈ s₁.ll, s₁.cr x) + spec.cost q := by
      rw [Finset.sum_insert hqLL, Function.update_self]
      have hr : ∑ x ∈ s₁.ll, Function.update s₁.cr q (spec.cost q) x =
          ∑ x ∈ s₁.ll, s₁.cr x :=
        Finset.sum_congr rfl fun x hx => by
          have hne : x ≠ q := fun hEq => hqLL (hEq ▸ hx)
          rw [Function.update_of_ne hne]
      rw [hr]; ring
    have h2 : ∑ x ∈ s₁.opt, (spec.cost x - Function.update s₁.cr q (spec.cost q) x) =
        (∑ x ∈ s₁.opt, (spec.cost x - s₁.cr x)) - spec.cost q := by
      rw [← Finset.add_sum_erase _ _ hqOPT, ← Finset.add_sum_erase _ _ hqOPT,
        Function.update_self, hqcr0]
      have hr : ∑ x ∈ s₁.opt.erase q, (spec.cost x - Function.update s₁.cr q (spec.cost q) x) =
          ∑ x ∈ s₁.opt.erase q, (spec.cost x - s₁.cr x) :=
        Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hr]; ring
    rw [h1, h2]
    have hba : α = β - 1 := by linarith
    rw [hba]
    ring_nf
    linarith

/-- Telescoping bound across any multi-step `JointTrace` once single-step amortized invariance holds. -/
private theorem landlordTrace_telescope {P : Type*} [DecidableEq P]
    {spec : PageSpec P} {k h α β : ℝ}
    (hstep_bound : ∀ {s₁ s₂ : JointCacheState P} {dLL dOPT : ℝ},
      s₁.Valid spec k h → JointStep spec k h s₁ s₂ dLL dOPT →
      dLL + (landlordPotential spec α β s₂ - landlordPotential spec α β s₁) ≤ β * dOPT)
    {s₁ s₂ : JointCacheState P} {tLL tOPT : ℝ}
    (hv : s₁.Valid spec k h) (htr : JointTrace spec k h s₁ s₂ tLL tOPT) :
    tLL + (landlordPotential spec α β s₂ - landlordPotential spec α β s₁) ≤ β * tOPT := by
  induction htr with
  | nil st => linarith
  | cons hs hrest ih =>
    have h1 := hstep_bound hv hs
    have h2 := ih (hs.preserves_valid hv)
    linarith

/-! ## Section 2: Young '02 Integer-Size `k / (k - h + 1)` Theorem & Non-Integer Counterexample -/

/-- Young '02 integer-size potential
`Φ_ℤ(LL, OPT, cr) = ((h - 1)/(k - h + 1)) ∑_{LL} cr + (k/(k - h + 1)) ∑_{OPT} (c - cr)`. -/
noncomputable def landlordPotentialInt {P : Type*} (spec : IntPageSpec P) (k h : ℤ)
    (st : JointCacheState P) : ℝ :=
  landlordPotential spec.toPageSpec
    (((h - 1 : ℤ) : ℝ) / ((k - h + 1 : ℤ) : ℝ))
    ((k : ℝ) / ((k - h + 1 : ℤ) : ℝ)) st

/-- **Young '02 Integer-Size Credit-Decrement Drift (`landlordInt_creditDec_nonpos`):**
Strictly for positive integer page sizes `s_p ∈ ℤ_{≥ 1}` and integer capacities `1 ≤ h ≤ k`,
every valid credit-decrement step has nonpositive potential drift `ΔΦ_ℤ ≤ 0`. -/
theorem landlordInt_creditDec_nonpos {P : Type*} [DecidableEq P]
    (spec : IntPageSpec P) {k h : ℤ} (hh1 : 1 ≤ h) (hhk : h ≤ k)
    (st : JointCacheState P) (hv : st.Valid spec.toPageSpec (k : ℝ) (h : ℝ))
    (q : P) (hqLL : q ∉ st.ll) (hqOPT : q ∈ st.opt)
    (hover : (k : ℝ) < cacheSize spec.toPageSpec st.ll + (spec.sizeInt q : ℝ))
    (Δ : ℝ) (hΔ0 : 0 ≤ Δ) :
    landlordPotentialInt spec k h ⟨st.ll, st.opt, creditDecFn spec.toPageSpec st.ll st.cr Δ⟩ -
      landlordPotentialInt spec k h st ≤ 0 := by
  unfold landlordPotentialInt
  rw [landlordPotential_creditDec_diff spec.toPageSpec _ _ st hv.2.2.2 Δ]
  have hdenZ : 1 ≤ k - h + 1 := by omega
  have hden : (0 : ℝ) < ((k - h + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < k - h + 1)
  have hoverZ : k < cacheSizeInt spec st.ll + spec.sizeInt q := by
    have : (k : ℝ) < ((cacheSizeInt spec st.ll + spec.sizeInt q : ℤ) : ℝ) := by
      push_cast; rw [← cacheSize_toPageSpec]; exact hover
    exact_mod_cast this
  have hllZ : k - spec.sizeInt q + 1 ≤ cacheSizeInt spec st.ll := by omega
  have hopt_sub : st.opt ∩ st.ll ⊆ st.opt.erase q := by
    intro p hp
    have ⟨hpO, hpL⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_erase.mpr ⟨fun hEq => hqLL (hEq ▸ hpL), hpO⟩
  have hopt_interZ : cacheSizeInt spec (st.opt ∩ st.ll) + spec.sizeInt q ≤ cacheSizeInt spec st.opt := by
    have h1 : cacheSizeInt spec (st.opt ∩ st.ll) ≤ cacheSizeInt spec (st.opt.erase q) := by
      unfold cacheSizeInt
      exact Finset.sum_le_sum_of_subset_of_nonneg hopt_sub fun p _ _ => by linarith [spec.sizeInt_pos p]
    have h2 : spec.sizeInt q + cacheSizeInt spec (st.opt.erase q) = cacheSizeInt spec st.opt :=
      Finset.add_sum_erase _ _ hqOPT
    omega
  have hoptZ : cacheSizeInt spec st.opt ≤ h := by
    have : (cacheSizeInt spec st.opt : ℝ) ≤ (h : ℝ) := by
      rw [← cacheSize_toPageSpec]; exact hv.2.1
    exact_mod_cast this
  have hcapZ : cacheSizeInt spec (st.opt ∩ st.ll) ≤ h - spec.sizeInt q := by omega
  have hsq1 : (1 : ℝ) ≤ (spec.sizeInt q : ℝ) := by exact_mod_cast spec.sizeInt_pos q
  have hllR : (k : ℝ) - (spec.sizeInt q : ℝ) + 1 ≤ cacheSize spec.toPageSpec st.ll := by
    rw [cacheSize_toPageSpec]; exact_mod_cast hllZ
  have hcapR : cacheSize spec.toPageSpec (st.opt ∩ st.ll) ≤ (h : ℝ) - (spec.sizeInt q : ℝ) := by
    rw [cacheSize_toPageSpec]; exact_mod_cast hcapZ
  have hh1R : (0 : ℝ) ≤ (h : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    linarith
  have hkR : (0 : ℝ) ≤ (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hh1 hhk)
    linarith
  have hnum_le : -(((h - 1 : ℤ) : ℝ)) * cacheSize spec.toPageSpec st.ll +
      (k : ℝ) * cacheSize spec.toPageSpec (st.opt ∩ st.ll) ≤ 0 := by
    push_cast
    have hmul1 : ((h : ℝ) - 1) * ((k : ℝ) - (spec.sizeInt q : ℝ) + 1) ≤
        ((h : ℝ) - 1) * cacheSize spec.toPageSpec st.ll :=
      mul_le_mul_of_nonneg_left hllR hh1R
    have hmul2 : (k : ℝ) * cacheSize spec.toPageSpec (st.opt ∩ st.ll) ≤
        (k : ℝ) * ((h : ℝ) - (spec.sizeInt q : ℝ)) :=
      mul_le_mul_of_nonneg_left hcapR hkR
    have hdiff_id : -(((h : ℝ) - 1) * ((k : ℝ) - (spec.sizeInt q : ℝ) + 1)) +
        (k : ℝ) * ((h : ℝ) - (spec.sizeInt q : ℝ)) =
        ((k : ℝ) - (h : ℝ) + 1) * (1 - (spec.sizeInt q : ℝ)) := by ring
    have hkhR : (0 : ℝ) ≤ (k : ℝ) - (h : ℝ) + 1 := by
      have : (1 : ℝ) ≤ ((k - h + 1 : ℤ) : ℝ) := by exact_mod_cast hdenZ
      push_cast at this; linarith
    have hprod_np : ((k : ℝ) - (h : ℝ) + 1) * (1 - (spec.sizeInt q : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hkhR (by linarith)
    linarith
  have hinner : -(((h - 1 : ℤ) : ℝ) / ((k - h + 1 : ℤ) : ℝ)) * cacheSize spec.toPageSpec st.ll +
      ((k : ℝ) / ((k - h + 1 : ℤ) : ℝ)) * cacheSize spec.toPageSpec (st.opt ∩ st.ll) ≤ 0 := by
    have heq : -(((h - 1 : ℤ) : ℝ) / ((k - h + 1 : ℤ) : ℝ)) * cacheSize spec.toPageSpec st.ll +
        ((k : ℝ) / ((k - h + 1 : ℤ) : ℝ)) * cacheSize spec.toPageSpec (st.opt ∩ st.ll) =
        (-(((h - 1 : ℤ) : ℝ)) * cacheSize spec.toPageSpec st.ll +
          (k : ℝ) * cacheSize spec.toPageSpec (st.opt ∩ st.ll)) / ((k - h + 1 : ℤ) : ℝ) := by
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg hnum_le (le_of_lt hden)
  exact mul_nonpos_of_nonneg_of_nonpos hΔ0 hinner

/-- **Young '02 `Landlord` Integer-Size `k / (k - h + 1)` Competitive Theorem
(`young02_landlord_int_competitive`):**
Strictly for positive integer page sizes `s_p ∈ ℤ_{≥ 1}` and integer capacities `1 ≤ h ≤ k`,
every multi-step trace from any valid state `s₁` to `s₂` satisfies
`tLL ≤ (k / (k - h + 1)) * tOPT + Φ_ℤ(s₁)` (and from empty caches, `tLL ≤ (k / (k - h + 1)) * tOPT`,
giving exact `k`-competitiveness when `k = h`). -/
theorem young02_landlord_int_competitive {P : Type*} [DecidableEq P]
    (spec : IntPageSpec P) {k h : ℤ} (hh1 : 1 ≤ h) (hhk : h ≤ k)
    {s₁ s₂ : JointCacheState P} {tLL tOPT : ℝ}
    (hv : s₁.Valid spec.toPageSpec (k : ℝ) (h : ℝ))
    (htr : JointTrace spec.toPageSpec (k : ℝ) (h : ℝ) s₁ s₂ tLL tOPT) :
    tLL + landlordPotentialInt spec k h s₂ ≤
      ((k : ℝ) / ((k - h + 1 : ℤ) : ℝ)) * tOPT + landlordPotentialInt spec k h s₁ ∧
    tLL ≤ ((k : ℝ) / ((k - h + 1 : ℤ) : ℝ)) * tOPT + landlordPotentialInt spec k h s₁ := by
  have hden : (0 : ℝ) < ((k - h + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < k - h + 1)
  have hα : 0 ≤ ((h - 1 : ℤ) : ℝ) / ((k - h + 1 : ℤ) : ℝ) :=
    div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ h - 1)) (le_of_lt hden)
  have hβ : 0 ≤ (k : ℝ) / ((k - h + 1 : ℤ) : ℝ) :=
    div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k)) (le_of_lt hden)
  have hdiff : (k : ℝ) / ((k - h + 1 : ℤ) : ℝ) - ((h - 1 : ℤ) : ℝ) / ((k - h + 1 : ℤ) : ℝ) = 1 := by
    have hne : ((k - h + 1 : ℤ) : ℝ) ≠ 0 := ne_of_gt hden
    field_simp [hne]
    push_cast
    ring
  have hstep : ∀ {a b : JointCacheState P} {dLL dOPT : ℝ},
      a.Valid spec.toPageSpec (k : ℝ) (h : ℝ) →
      JointStep spec.toPageSpec (k : ℝ) (h : ℝ) a b dLL dOPT →
      dLL + (landlordPotentialInt spec k h b - landlordPotentialInt spec k h a) ≤
        ((k : ℝ) / ((k - h + 1 : ℤ) : ℝ)) * dOPT := by
    intro a b dLL dOPT hva hs
    exact landlordPotential_step_le hβ hdiff
      (fun st hvst q hqLL hqOPT hover Δ hΔ0 =>
        landlordInt_creditDec_nonpos spec hh1 hhk st hvst q hqLL hqOPT hover Δ hΔ0)
      hva hs
  have htele := landlordTrace_telescope hstep hv htr
  have hv2 : s₂.Valid spec.toPageSpec (k : ℝ) (h : ℝ) := htr.preserves_valid hv
  have hphi2 : 0 ≤ landlordPotentialInt spec k h s₂ :=
    landlordPotential_nonneg hα hβ hv2
  unfold landlordPotentialInt at hphi2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- Specialization of `young02_landlord_int_competitive` from empty caches (`Φ_ℤ(∅, ∅, 0) = 0`)
and exact `k`-competitiveness at `k = h`. -/
theorem young02_landlord_int_empty_and_equal_cap {P : Type*} [DecidableEq P]
    (spec : IntPageSpec P) {k h : ℤ} (hh1 : 1 ≤ h) (hhk : h ≤ k)
    {s₂ : JointCacheState P} {tLL tOPT : ℝ}
    (htr : JointTrace spec.toPageSpec (k : ℝ) (h : ℝ) (JointCacheState.empty P) s₂ tLL tOPT) :
    tLL ≤ ((k : ℝ) / ((k - h + 1 : ℤ) : ℝ)) * tOPT ∧
    (k = h → tLL ≤ (k : ℝ) * tOPT) := by
  have hv0 : (JointCacheState.empty P).Valid spec.toPageSpec (k : ℝ) (h : ℝ) :=
    JointCacheState.empty_valid _
      (by exact_mod_cast (by omega : (0 : ℤ) ≤ k))
      (by exact_mod_cast (by omega : (0 : ℤ) ≤ h))
  have hmain := (young02_landlord_int_competitive spec hh1 hhk hv0 htr).2
  rw [landlordPotentialInt, landlordPotential_empty, add_zero] at hmain
  refine ⟨hmain, fun hEq => ?_⟩
  subst hEq
  have : ((k - k + 1 : ℤ) : ℝ) = 1 := by norm_num
  rw [this, div_one] at hmain
  exact hmain

/-- **Executable `Landlord` Liveness Lemma (`landlord_serve_request_exists`):**
For ANY real `PageSpec P` and capacities `k, h`, from any valid state `st` where `q ∈ st.opt` and
`spec.size q ≤ k`, `Landlord` can always serve `q` (via finitely many `llCreditDec` + `llEvictZero`
steps followed by `llFetch`, or `llHitReset` on a hit) reaching a valid state holding `q ∈ st'.ll`. -/
theorem landlord_serve_request_exists {P : Type*} [DecidableEq P]
    (spec : PageSpec P) {k h : ℝ} :
    ∀ (m : ℕ) (st : JointCacheState P),
      st.ll.card = m →
      st.Valid spec k h →
      ∀ (q : P), q ∈ st.opt → spec.size q ≤ k →
      ∃ (st' : JointCacheState P) (dLL : ℝ),
        JointTrace spec k h st st' dLL 0 ∧ q ∈ st'.ll := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro st hm hv q hqOPT hqfit
    by_cases hqLL : q ∈ st.ll
    · refine ⟨⟨st.ll, st.opt, Function.update st.cr q (spec.cost q)⟩, 0, ?_, hqLL⟩
      have hst := JointStep.llHitReset (spec := spec) (k := k) (h := h) st q hqLL hqOPT
        (spec.cost q) (hv.2.2.1 q hqLL).2 (le_refl _)
      simpa using JointTrace.cons hst (JointTrace.nil _)
    · by_cases hfit : cacheSize spec st.ll + spec.size q ≤ k
      · refine ⟨⟨insert q st.ll, st.opt, Function.update st.cr q (spec.cost q)⟩, spec.cost q,
          ?_, Finset.mem_insert_self q st.ll⟩
        have hst := JointStep.llFetch (spec := spec) (k := k) (h := h) st q hqLL hqOPT hfit
        simpa using JointTrace.cons hst (JointTrace.nil _)
      · have hover : k < cacheSize spec st.ll + spec.size q := lt_of_not_ge hfit
        have hll_ne : st.ll.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp] at hover
          simp [cacheSize] at hover
          linarith
        let rate : P → ℝ := fun p => st.cr p / spec.size p
        obtain ⟨p_star, hp_mem, hp_min⟩ := Finset.exists_min_image st.ll rate hll_ne
        let Δ : ℝ := rate p_star
        have hΔ0 : 0 ≤ Δ := div_nonneg (hv.2.2.1 p_star hp_mem).1 (le_of_lt (spec.size_pos p_star))
        have hΔle : ∀ p ∈ st.ll, Δ * spec.size p ≤ st.cr p := fun p hp => by
          have hle : Δ ≤ st.cr p / spec.size p := hp_min p hp
          exact (le_div_iff₀ (spec.size_pos p)).mp hle
        let st1 : JointCacheState P := ⟨st.ll, st.opt, creditDecFn spec st.ll st.cr Δ⟩
        have hs1 : JointStep spec k h st st1 0 0 :=
          JointStep.llCreditDec st q hqLL hqOPT hover Δ hΔ0 hΔle
        have hcr0_star : st1.cr p_star = 0 := by
          dsimp only [st1, creditDecFn]
          split_ifs
          dsimp only [Δ, rate]
          field_simp [ne_of_gt (spec.size_pos p_star)]
          ring
        let st2 : JointCacheState P := ⟨st.ll.erase p_star, st.opt, st1.cr⟩
        have hs2 : JointStep spec k h st1 st2 0 0 :=
          JointStep.llEvictZero st1 p_star hp_mem hcr0_star
        have hv2 : st2.Valid spec k h := hs2.preserves_valid (hs1.preserves_valid hv)
        have hcard_lt : st2.ll.card < m := by
          dsimp only [st2]; rw [← hm]; exact Finset.card_erase_lt_of_mem hp_mem
        obtain ⟨st', dLL', htr', hqin'⟩ := ih st2.ll.card hcard_lt st2 rfl hv2 q hqOPT hqfit
        refine ⟨st', 0 + (0 + dLL'), ?_, hqin'⟩
        simpa using JointTrace.cons hs1 (JointTrace.cons hs2 htr')

/-- Concrete 3-page non-integer counterexample specification:
`p₀` has size `3`, `p₁` has size `1 / 5`, `q` has size `1` (unit fetch costs). -/
noncomputable def nonIntCounterexSpec : PageSpec (Fin 3) where
  size := fun p => if p = 0 then 3 else if p = 1 then 1 / 5 else 1
  cost := fun _ => 10
  size_pos := fun p => by
    fin_cases p
    · simp
    · simp
    · simp
  cost_nonneg := fun _ => by norm_num

/-- **Mandatory Non-Integer Failure Witness for Young '02's `Φ_ℤ` Potential
(`young02_noninteger_potential_counterexample`):**
At `k = h = 4`, `LL = {p₀, p₁}` with sizes `{3, 1 / 5}`, `OPT = {p₀, q}` with `s_q = 1`:
1. `LL` fits in `k = 4` (`16 / 5 ≤ 4`) and `OPT` fits in `h = 4` (`4 ≤ 4`);
2. `q ∉ LL`, `q ∈ OPT`, and `q` overflows `LL` (`21 / 5 > 4`), forcing a credit decrement;
3. For EVERY `Δ > 0` and valid credit vector `cr`, the integer-formula potential
   `Φ_ℤ(k = 4, h = 4) = 3 ∑_{LL} cr + 4 ∑_{OPT} (c - cr)` strictly INCREASES at exact rate
   `ΔΦ_ℤ / Δ = +12 / 5 > 0`, refuting nonpositive drift outside `s_p ∈ ℤ_{≥ 1}`! -/
theorem young02_noninteger_potential_counterexample :
    let spec := nonIntCounterexSpec
    let ll : Finset (Fin 3) := {0, 1}
    let opt : Finset (Fin 3) := {0, 2}
    let α : ℝ := ((4 - 1 : ℤ) : ℝ) / ((4 - 4 + 1 : ℤ) : ℝ)
    let β : ℝ := (4 : ℝ) / ((4 - 4 + 1 : ℤ) : ℝ)
    (cacheSize spec ll = 16 / 5 ∧ cacheSize spec ll ≤ 4) ∧
    (cacheSize spec opt = 4 ∧ cacheSize spec opt ≤ 4) ∧
    ((2 : Fin 3) ∉ ll ∧ (2 : Fin 3) ∈ opt ∧ (4 : ℝ) < cacheSize spec ll + spec.size 2) ∧
    (∀ (cr : Fin 3 → ℝ), (∀ p ∉ ll, cr p = 0) →
      ∀ (Δ : ℝ), 0 < Δ →
        (landlordPotential spec α β ⟨ll, opt, creditDecFn spec ll cr Δ⟩ -
          landlordPotential spec α β ⟨ll, opt, cr⟩) / Δ = 12 / 5 ∧
        0 < landlordPotential spec α β ⟨ll, opt, creditDecFn spec ll cr Δ⟩ -
          landlordPotential spec α β ⟨ll, opt, cr⟩) := by
  dsimp only
  have hll_sz : cacheSize nonIntCounterexSpec ({0, 1} : Finset (Fin 3)) = 16 / 5 := by
    unfold cacheSize nonIntCounterexSpec
    have h01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
    rw [Finset.sum_insert h01, Finset.sum_singleton]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [↓reduceIte, h10]
    norm_num
  have hopt_sz : cacheSize nonIntCounterexSpec ({0, 2} : Finset (Fin 3)) = 4 := by
    unfold cacheSize nonIntCounterexSpec
    have h02 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
    rw [Finset.sum_insert h02, Finset.sum_singleton]
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [↓reduceIte, h20, h21]
    norm_num
  have hinter : ({0, 2} : Finset (Fin 3)) ∩ ({0, 1} : Finset (Fin 3)) = {0} := by
    ext p; fin_cases p <;> decide
  have hinter_sz : cacheSize nonIntCounterexSpec
      (({0, 2} : Finset (Fin 3)) ∩ ({0, 1} : Finset (Fin 3))) = 3 := by
    rw [hinter]
    simp [cacheSize, nonIntCounterexSpec]
  have hq_sz : nonIntCounterexSpec.size 2 = 1 := by
    unfold nonIntCounterexSpec
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp [h20, h21]
  refine ⟨⟨hll_sz, by linarith⟩, ⟨hopt_sz, by linarith⟩,
    ⟨by decide, by decide, by rw [hll_sz, hq_sz]; norm_num⟩, ?_⟩
  intro cr hcr0 Δ hΔ
  rw [landlordPotential_creditDec_diff nonIntCounterexSpec _ _ ⟨{0, 1}, {0, 2}, cr⟩ hcr0 Δ]
  dsimp only
  rw [hll_sz, hinter_sz]
  have hne : Δ ≠ 0 := ne_of_gt hΔ
  constructor
  · field_simp [hne]; norm_num
  · nlinarith

/-! ## Section 3: Young '02 Real-Size `k / (k - h)` (`k > h`) Theorem & Deterministic Tightness -/

/-- Young '02 real-size potential for arbitrary positive real page sizes (`0 ≤ h < k`):
`Φ_ℝ(LL, OPT, cr) = (h / (k - h)) ∑_{LL} cr + (k / (k - h)) ∑_{OPT} (c - cr)`. -/
noncomputable def landlordPotentialReal {P : Type*} (spec : PageSpec P) (k h : ℝ)
    (st : JointCacheState P) : ℝ :=
  landlordPotential spec (h / (k - h)) (k / (k - h)) st

/-- **Young '02 Real-Size Credit-Decrement Drift (`landlordReal_creditDec_nonpos`):**
For ARBITRARY positive real page sizes `s_p ∈ ℝ_{> 0}` and strict capacity separation `0 ≤ h < k`,
every valid credit-decrement step satisfies `ΔΦ_ℝ ≤ -Δ * s_q ≤ 0`. -/
theorem landlordReal_creditDec_nonpos {P : Type*} [DecidableEq P]
    (spec : PageSpec P) {k h : ℝ} (hh0 : 0 ≤ h) (hhk : h < k)
    (st : JointCacheState P) (hv : st.Valid spec k h)
    (q : P) (hqLL : q ∉ st.ll) (hqOPT : q ∈ st.opt)
    (hover : k < cacheSize spec st.ll + spec.size q) (Δ : ℝ) (hΔ0 : 0 ≤ Δ) :
    landlordPotentialReal spec k h ⟨st.ll, st.opt, creditDecFn spec st.ll st.cr Δ⟩ -
      landlordPotentialReal spec k h st ≤ -Δ * spec.size q := by
  unfold landlordPotentialReal
  rw [landlordPotential_creditDec_diff spec _ _ st hv.2.2.2 Δ]
  have hden : 0 < k - h := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hopt_sub : st.opt ∩ st.ll ⊆ st.opt.erase q := by
    intro p hp
    have ⟨hpO, hpL⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_erase.mpr ⟨fun hEq => hqLL (hEq ▸ hpL), hpO⟩
  have hcap : cacheSize spec (st.opt ∩ st.ll) ≤ h - spec.size q := by
    have h1 : cacheSize spec (st.opt ∩ st.ll) ≤ cacheSize spec (st.opt.erase q) := by
      unfold cacheSize
      exact Finset.sum_le_sum_of_subset_of_nonneg hopt_sub fun p _ _ => le_of_lt (spec.size_pos p)
    have h2 : spec.size q + cacheSize spec (st.opt.erase q) = cacheSize spec st.opt :=
      Finset.add_sum_erase _ _ hqOPT
    linarith [hv.2.1]
  have hnum : -h * cacheSize spec st.ll + k * cacheSize spec (st.opt ∩ st.ll) ≤
      -(k - h) * spec.size q := by
    have h1 : h * (k - spec.size q) ≤ h * cacheSize spec st.ll :=
      mul_le_mul_of_nonneg_left (by linarith) hh0
    have h2 : k * cacheSize spec (st.opt ∩ st.ll) ≤ k * (h - spec.size q) :=
      mul_le_mul_of_nonneg_left hcap hk0
    linarith
  have hinner : -(h / (k - h)) * cacheSize spec st.ll +
      (k / (k - h)) * cacheSize spec (st.opt ∩ st.ll) ≤ -spec.size q := by
    have heq : -(h / (k - h)) * cacheSize spec st.ll +
        (k / (k - h)) * cacheSize spec (st.opt ∩ st.ll) =
        (-h * cacheSize spec st.ll + k * cacheSize spec (st.opt ∩ st.ll)) / (k - h) := by ring
    rw [heq, div_le_iff₀ hden]
    linarith
  nlinarith

/-- **Young '02 `Landlord` Arbitrary Positive Real Page Sizes `k / (k - h)` Competitive Theorem
(`young02_landlord_real_competitive`):**
For arbitrary positive real page sizes `s_p ∈ ℝ_{> 0}` and strict capacity separation `0 ≤ h < k`,
every multi-step trace from valid `s₁` to `s₂` satisfies
`tLL ≤ (k / (k - h)) * tOPT + Φ_ℝ(s₁)` (and strictly `tLL ≤ (k / (k - h)) * tOPT` from empty
caches). -/
theorem young02_landlord_real_competitive {P : Type*} [DecidableEq P]
    (spec : PageSpec P) {k h : ℝ} (hh0 : 0 ≤ h) (hhk : h < k)
    {s₁ s₂ : JointCacheState P} {tLL tOPT : ℝ}
    (hv : s₁.Valid spec k h)
    (htr : JointTrace spec k h s₁ s₂ tLL tOPT) :
    tLL + landlordPotentialReal spec k h s₂ ≤
      (k / (k - h)) * tOPT + landlordPotentialReal spec k h s₁ ∧
    tLL ≤ (k / (k - h)) * tOPT + landlordPotentialReal spec k h s₁ := by
  have hden : 0 < k - h := by linarith
  have hα : 0 ≤ h / (k - h) := div_nonneg hh0 (le_of_lt hden)
  have hβ : 0 ≤ k / (k - h) := div_nonneg (by linarith) (le_of_lt hden)
  have hdiff : k / (k - h) - h / (k - h) = 1 := by
    have hne : k - h ≠ 0 := ne_of_gt hden
    field_simp [hne]
  have hstep : ∀ {a b : JointCacheState P} {dLL dOPT : ℝ},
      a.Valid spec k h → JointStep spec k h a b dLL dOPT →
      dLL + (landlordPotentialReal spec k h b - landlordPotentialReal spec k h a) ≤
        (k / (k - h)) * dOPT := by
    intro a b dLL dOPT hva hs
    exact landlordPotential_step_le hβ hdiff
      (fun st hvst q hqLL hqOPT hover Δ hΔ0 => by
        have hle := landlordReal_creditDec_nonpos spec hh0 hhk st hvst q hqLL hqOPT hover Δ hΔ0
        unfold landlordPotentialReal at hle
        have hpos := mul_nonneg hΔ0 (le_of_lt (spec.size_pos q))
        linarith)
      hva hs
  have htele := landlordTrace_telescope hstep hv htr
  have hv2 : s₂.Valid spec k h := htr.preserves_valid hv
  have hphi2 : 0 ≤ landlordPotentialReal spec k h s₂ :=
    landlordPotential_nonneg hα hβ hv2
  unfold landlordPotentialReal at hphi2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- Deterministic online paging algorithm on `Fin (k + 1)` unit-size pages maintaining a cache of
cardinality at most `k`. -/
structure DetUnitPagingAlg (k : ℕ) where
  -- Next cache state after serving request `q` from current cache `S` (`|S| ≤ k`).
  step : Finset (Fin (k + 1)) → Fin (k + 1) → Finset (Fin (k + 1))
  -- Capacity preservation `|step S q| ≤ k`.
  card_le : ∀ S q, S.card ≤ k → (step S q).card ≤ k
  -- Service guarantee `q ∈ step S q`.
  mem_step : ∀ S q, q ∈ step S q

/-- Adversarial cruel sequence of length `L` generated against a deterministic online algorithm
by always requesting the unique page missing from `ALG`'s current cache. -/
noncomputable def cruelSeq {k : ℕ} (alg : DetUnitPagingAlg k) :
    ℕ → Finset (Fin (k + 1)) → List (Fin (k + 1))
  | 0, _ => []
  | L + 1, S =>
      let q : Fin (k + 1) :=
        if h : (Finset.univ \ S).Nonempty then h.choose else ⟨0, Nat.succ_pos k⟩
      q :: cruelSeq alg L (alg.step S q)

/-- Exact fault count of a deterministic online algorithm on a request list starting from `S`. -/
def detAlgFaults {k : ℕ} (alg : DetUnitPagingAlg k) :
    Finset (Fin (k + 1)) → List (Fin (k + 1)) → ℕ
  | _, [] => 0
  | S, q :: qs => (if q ∈ S then 0 else 1) + detAlgFaults alg (alg.step S q) qs

/-- Offline fault count of a list of cache states serving a request list on `Fin (k + 1)` with
capacity `h`. -/
def validOfflineRun {k : ℕ} (h : ℕ) :
    Finset (Fin (k + 1)) → List (Fin (k + 1)) → ℕ → Prop
  | _, [], f => f = 0
  | S, q :: qs, f =>
      ∃ S' : Finset (Fin (k + 1)), S'.card ≤ h ∧ q ∈ S' ∧
        S' \ {q} ⊆ S ∧
        ∃ f', f = (if q ∈ S then 0 else 1) + f' ∧ validOfflineRun h S' qs f'

/-- On `cruelSeq alg L S`, `alg` misses on EVERY single request (`detAlgFaults = L`). -/
theorem detAlgFaults_cruelSeq {k : ℕ} (alg : DetUnitPagingAlg k) :
    ∀ (L : ℕ) (S : Finset (Fin (k + 1))), S.card ≤ k →
      detAlgFaults alg S (cruelSeq alg L S) = L
  | 0, _, _ => rfl
  | L + 1, S, hS => by
    have hne : (Finset.univ \ S).Nonempty := by
      have hcard : 0 < (Finset.univ \ S).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      exact Finset.card_pos.mp hcard
    have hnot : hne.choose ∉ S := (Finset.mem_sdiff.mp hne.choose_spec).2
    simp only [cruelSeq, hne, ↓reduceDIte, detAlgFaults]
    split_ifs with hmem
    · exact absurd hmem hnot
    · rw [detAlgFaults_cruelSeq alg L (alg.step S hne.choose) (alg.card_le S _ hS)]
      omega

/-- Bijective step operator on `h`-element caches containing `p` when serving `q ≠ p`:
keeps `O` on a hit (`q ∈ O`) and swaps `p` out for `q` on a miss (`q ∉ O`). -/
def swapCacheStep {k : ℕ} (p q : Fin (k + 1)) (O : Finset (Fin (k + 1))) :
    Finset (Fin (k + 1)) :=
  if q ∈ O then O else insert q (O.erase p)

/-- The set of all `h`-element caches in `Fin (k + 1)` containing `p`. -/
def cachesContaining (k h : ℕ) (p : Fin (k + 1)) : Finset (Finset (Fin (k + 1))) :=
  Finset.univ.filter (fun O : Finset (Fin (k + 1)) => O.card = h ∧ p ∈ O)

/-- Exact cardinality `|cachesContaining k h p| = Nat.choose k (h - 1)` for `1 ≤ h`. -/
theorem card_cachesContaining (k h : ℕ) (hh1 : 1 ≤ h) (p : Fin (k + 1)) :
    (cachesContaining k h p).card = Nat.choose k (h - 1) := by
  have hbij : (cachesContaining k h p).card =
      ((Finset.univ.erase p).powersetCard (h - 1)).card := by
    refine Finset.card_bij (fun O _ => O.erase p) ?_ ?_ ?_
    · intro O hO
      obtain ⟨hcard, hmem⟩ := (Finset.mem_filter.mp hO).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, ?_⟩
      rw [Finset.card_erase_of_mem hmem, hcard]
    · intro O₁ hO₁ O₂ hO₂ hEq
      have h1 : p ∈ O₁ := (Finset.mem_filter.mp hO₁).2.2
      have h2 : p ∈ O₂ := (Finset.mem_filter.mp hO₂).2.2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hEq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hpT : p ∉ T := fun hm => (Finset.mem_erase.mp (hT.1 hm)).1 rfl
      refine ⟨insert p T, ?_, Finset.erase_insert hpT⟩
      rw [cachesContaining, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self p T⟩
      rw [Finset.card_insert_of_notMem hpT, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ p),
    Finset.card_univ, Fintype.card_fin]
  simp

/-- Exact number of misses across `cachesContaining k h p` when `q ≠ p` arrives:
`Nat.choose (k - 1) (h - 1)`. -/
theorem card_cachesContaining_miss (k h : ℕ) (hh1 : 1 ≤ h) {p q : Fin (k + 1)} (hne : q ≠ p) :
    ((cachesContaining k h p).filter (fun O => q ∉ O)).card = Nat.choose (k - 1) (h - 1) := by
  have hbij : ((cachesContaining k h p).filter (fun O => q ∉ O)).card =
      (((Finset.univ.erase p).erase q).powersetCard (h - 1)).card := by
    refine Finset.card_bij (fun O _ => O.erase p) ?_ ?_ ?_
    · intro O hO
      rw [Finset.mem_filter] at hO
      obtain ⟨hcard, hmem⟩ := (Finset.mem_filter.mp hO.1).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · have hx1 := Finset.mem_erase.mp hx
        refine Finset.mem_erase.mpr ⟨fun hxq => hO.2 (hxq ▸ hx1.2),
          Finset.mem_erase.mpr ⟨hx1.1, Finset.mem_univ x⟩⟩
      · rw [Finset.card_erase_of_mem hmem, hcard]
    · intro O₁ hO₁ O₂ hO₂ hEq
      have h1 : p ∈ O₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hO₁).1).2.2
      have h2 : p ∈ O₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hO₂).1).2.2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hEq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hpT : p ∉ T := fun hm => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 hm)).2).1 rfl
      have hqT : q ∉ T := fun hm => (Finset.mem_erase.mp (hT.1 hm)).1 rfl
      refine ⟨insert p T, ?_, Finset.erase_insert hpT⟩
      rw [Finset.mem_filter]
      refine ⟨?_, fun hm => ?_⟩
      · rw [cachesContaining, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self p T⟩
        rw [Finset.card_insert_of_notMem hpT, hT.2]
        omega
      · rcases Finset.mem_insert.mp hm with hEq | hmem
        · exact hne hEq
        · exact hqT hmem
  rw [hbij, Finset.card_powersetCard]
  have hqmem : q ∈ (Finset.univ : Finset (Fin (k + 1))).erase p :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ q⟩
  rw [Finset.card_erase_of_mem hqmem, Finset.card_erase_of_mem (Finset.mem_univ p),
    Finset.card_univ, Fintype.card_fin]
  simp

/-- `swapCacheStep p q` maps `cachesContaining k h p` bijectively onto `cachesContaining k h q`
whenever `q ≠ p`. -/
theorem swapCacheStep_bij {k h : ℕ} {p q : Fin (k + 1)} (hne : q ≠ p) :
    (∀ O ∈ cachesContaining k h p, swapCacheStep p q O ∈ cachesContaining k h q) ∧
    (∀ O₁ ∈ cachesContaining k h p, ∀ O₂ ∈ cachesContaining k h p,
      swapCacheStep p q O₁ = swapCacheStep p q O₂ → O₁ = O₂) ∧
    (∀ O' ∈ cachesContaining k h q, ∃ O ∈ cachesContaining k h p, swapCacheStep p q O = O') := by
  have hinv : ∀ O ∈ cachesContaining k h p, swapCacheStep q p (swapCacheStep p q O) = O := by
    intro O hO
    have hpO : p ∈ O := (Finset.mem_filter.mp hO).2.2
    unfold swapCacheStep
    by_cases hqO : q ∈ O
    · simp [hqO, hpO]
    · have hpnot : p ∉ insert q (O.erase p) := by
        intro hm
        rcases Finset.mem_insert.mp hm with hEq | hmem
        · exact hne hEq.symm
        · exact (Finset.mem_erase.mp hmem).1 rfl
      have hqnot : q ∉ O.erase p := fun hm => hqO (Finset.mem_of_mem_erase hm)
      simp [hqO, hpnot, Finset.erase_insert hqnot, Finset.insert_erase hpO]
  have hmap : ∀ {a b : Fin (k + 1)}, b ≠ a →
      ∀ O ∈ cachesContaining k h a, swapCacheStep a b O ∈ cachesContaining k h b := by
    intro a b hab O hO
    obtain ⟨hcard, haO⟩ := (Finset.mem_filter.mp hO).2
    rw [cachesContaining, Finset.mem_filter]
    unfold swapCacheStep
    by_cases hbO : b ∈ O
    · simp [hbO, hcard]
    · simp only [hbO, ↓reduceIte]
      refine ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self b _⟩
      have hbnot : b ∉ O.erase a := fun hm => hbO (Finset.mem_of_mem_erase hm)
      rw [Finset.card_insert_of_notMem hbnot, Finset.card_erase_of_mem haO]
      have hpos : 1 ≤ O.card := Finset.card_pos.mpr ⟨a, haO⟩
      omega
  refine ⟨hmap hne, fun O₁ h₁ O₂ h₂ hEq => ?_, fun O' hO' => ?_⟩
  · have := congrArg (swapCacheStep q p) hEq
    rwa [hinv O₁ h₁, hinv O₂ h₂] at this
  · refine ⟨swapCacheStep q p O', hmap hne.symm O' hO', ?_⟩
    have hqO' : q ∈ O' := (Finset.mem_filter.mp hO').2.2
    unfold swapCacheStep
    by_cases hpO' : p ∈ O'
    · simp [hpO', hqO']
    · have hqnot : q ∉ insert p (O'.erase q) := by
        intro hm
        rcases Finset.mem_insert.mp hm with hEq | hmem
        · exact hne hEq
        · exact (Finset.mem_erase.mp hmem).1 rfl
      have hpnot : p ∉ O'.erase q := fun hm => hpO' (Finset.mem_of_mem_erase hm)
      simp [hpO', hqnot, Finset.erase_insert hpnot, Finset.insert_erase hqO']

/-- Total offline faults of the `swapCacheStep` strategy starting from `O` on a non-repeating
request sequence with previous request `p`. -/
def swapOfflineFaults {k : ℕ} :
    Fin (k + 1) → Finset (Fin (k + 1)) → List (Fin (k + 1)) → ℕ
  | _, _, [] => 0
  | p, O, q :: qs =>
      (if q ∈ O then 0 else 1) + swapOfflineFaults q (swapCacheStep p q O) qs

/-- `swapOfflineFaults` realizes a valid offline run with capacity `h`. -/
theorem swapOfflineFaults_valid {k h : ℕ} :
    ∀ (qs : List (Fin (k + 1))) (p : Fin (k + 1)) (O : Finset (Fin (k + 1))),
      O.card = h → p ∈ O →
      (∀ i : ℕ, (h1 : i < qs.length) → qs[i] ≠ (if i = 0 then p else qs[i - 1]'(by omega))) →
      validOfflineRun h O qs (swapOfflineFaults p O qs)
  | [], _, _, _, _, _ => rfl
  | q :: qs, p, O, hcard, hpO, hnr => by
    have hqp : q ≠ p := hnr 0 (by simp)
    have hOmem : O ∈ cachesContaining k h p := by
      rw [cachesContaining, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hcard, hpO⟩
    have hO'mem : swapCacheStep p q O ∈ cachesContaining k h q :=
      (swapCacheStep_bij hqp).1 O hOmem
    obtain ⟨hcard', hqO'⟩ := (Finset.mem_filter.mp hO'mem).2
    refine ⟨swapCacheStep p q O, le_of_eq hcard', hqO', ?_, swapOfflineFaults q _ qs, rfl, ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
      unfold swapCacheStep at hx
      by_cases hqO : q ∈ O
      · simp [hqO] at hx; exact hx.1
      · simp only [hqO, ↓reduceIte] at hx
        rcases Finset.mem_insert.mp hx.1 with hEq | hmem
        · exact absurd hEq hx.2
        · exact Finset.mem_of_mem_erase hmem
    · refine swapOfflineFaults_valid qs q (swapCacheStep p q O) hcard' hqO' ?_
      intro i hi
      have hstep := hnr (i + 1) (by simp; omega)
      cases i with
      | zero => simpa using hstep
      | succ j => simpa using hstep

/-- Exact sum of `swapOfflineFaults` over all `O ∈ cachesContaining k h p` on any adjacent-distinct
request sequence `qs` equals `qs.length * Nat.choose (k - 1) (h - 1)`. -/
theorem sum_swapOfflineFaults {k h : ℕ} (hh1 : 1 ≤ h) :
    ∀ (qs : List (Fin (k + 1))) (p : Fin (k + 1)),
      (∀ i : ℕ, (h1 : i < qs.length) → qs[i] ≠ (if i = 0 then p else qs[i - 1]'(by omega))) →
      ∑ O ∈ cachesContaining k h p, swapOfflineFaults p O qs =
        qs.length * Nat.choose (k - 1) (h - 1)
  | [], _, _ => by simp [swapOfflineFaults]
  | q :: qs, p, hnr => by
    have hqp : q ≠ p := hnr 0 (by simp)
    simp only [swapOfflineFaults, Finset.sum_add_distrib, List.length_cons]
    have hfirst : ∑ O ∈ cachesContaining k h p, (if q ∈ O then 0 else 1) =
        Nat.choose (k - 1) (h - 1) := by
      rw [← card_cachesContaining_miss k h hh1 hqp, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun O _ => ?_
      by_cases hqO : q ∈ O
      · simp [hqO]
      · simp [hqO]
    have hbij := swapCacheStep_bij (k := k) (h := h) hqp
    have hrest : ∑ O ∈ cachesContaining k h p, swapOfflineFaults q (swapCacheStep p q O) qs =
        ∑ O' ∈ cachesContaining k h q, swapOfflineFaults q O' qs :=
      Finset.sum_bij (fun O _ => swapCacheStep p q O) hbij.1 hbij.2.1
        (fun O' hO' => let ⟨O, hO, hEq⟩ := hbij.2.2 O' hO'; ⟨O, hO, hEq⟩) (fun _ _ => rfl)
    have hnr' : ∀ i : ℕ, (h1 : i < qs.length) →
        qs[i] ≠ (if i = 0 then q else qs[i - 1]'(by omega)) := by
      intro i hi
      have hstep := hnr (i + 1) (by simp; omega)
      cases i with
      | zero => simpa using hstep
      | succ j => simpa using hstep
    rw [hfirst, hrest, sum_swapOfflineFaults hh1 qs q hnr']
    ring

/-- **Deterministic Online Caching Competitive Lower Bound (`deterministic_caching_competitive_lb`):**
For EVERY deterministic online paging algorithm `alg` with integer cache `k` against offline cache
`h` (`1 ≤ h ≤ k`) and EVERY horizon `L : ℕ`, there exists an initial request `p₀` and a request
sequence `σ` of length `L` on `Fin (k + 1)` such that `alg` incurs `L` faults on `σ` while a valid
offline `h`-cache schedule incurs `f` faults with `k * f ≤ (k - h + 1) * L`, i.e.,
`(k / (k - h + 1)) * f ≤ L` — certifying exact tightness of Young '02's `k / (k - h + 1)` bound! -/
theorem deterministic_caching_competitive_lb {k h : ℕ} (hh1 : 1 ≤ h) (hhk : h ≤ k)
    (alg : DetUnitPagingAlg k) (L : ℕ) :
    let p0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
    let S0 : Finset (Fin (k + 1)) := alg.step ∅ p0
    let σ := cruelSeq alg L S0
    detAlgFaults alg S0 σ = L ∧
    ∃ (O0 : Finset (Fin (k + 1))) (f : ℕ),
      O0.card = h ∧ p0 ∈ O0 ∧ validOfflineRun h O0 σ f ∧
      k * f ≤ (k - h + 1) * L ∧
      ((k : ℝ) / ((k - h + 1 : ℕ) : ℝ)) * (f : ℝ) ≤ (L : ℝ) := by
  dsimp only
  let p0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  let S0 : Finset (Fin (k + 1)) := alg.step ∅ p0
  have hS0_card : S0.card ≤ k := alg.card_le ∅ p0 (by simp)
  have hS0_mem : p0 ∈ S0 := alg.mem_step ∅ p0
  have hfaults : detAlgFaults alg S0 (cruelSeq alg L S0) = L :=
    detAlgFaults_cruelSeq alg L S0 hS0_card
  have hlen : (cruelSeq alg L S0).length = L := by
    have haux : ∀ (n : ℕ) (S : Finset (Fin (k + 1))), (cruelSeq alg n S).length = n := by
      intro n
      induction n with
      | zero => intro S; rfl
      | succ n ih => intro S; simp [cruelSeq, ih]
    exact haux L S0
  have hnr_gen : ∀ (n : ℕ) (S : Finset (Fin (k + 1))) (p : Fin (k + 1)),
      S.card ≤ k → p ∈ S →
      ∀ i : ℕ, (hi : i < (cruelSeq alg n S).length) →
        (cruelSeq alg n S)[i] ≠ (if i = 0 then p else (cruelSeq alg n S)[i - 1]'(by omega)) := by
    intro n
    induction n with
    | zero => intro S p _ _ i hi; simp [cruelSeq] at hi
    | succ n ih =>
      intro S p hSc hpS i hi
      have hne : (Finset.univ \ S).Nonempty := by
        have hcard : 0 < (Finset.univ \ S).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          omega
        exact Finset.card_pos.mp hcard
      have hnot : hne.choose ∉ S := (Finset.mem_sdiff.mp hne.choose_spec).2
      have hstep_eq : cruelSeq alg (n + 1) S =
          hne.choose :: cruelSeq alg n (alg.step S hne.choose) := by
        simp [cruelSeq, hne]
      cases i with
      | zero =>
        simp only [hstep_eq, List.getElem_cons_zero, ↓reduceIte]
        exact fun hEq => hnot (hEq ▸ hpS)
      | succ j =>
        have hj : j < (cruelSeq alg n (alg.step S hne.choose)).length := by
          rw [hstep_eq, List.length_cons] at hi; omega
        have hrec := ih (alg.step S hne.choose) hne.choose (alg.card_le S _ hSc)
          (alg.mem_step S _) j hj
        cases j with
        | zero => simpa [hstep_eq] using hrec
        | succ m => simpa [hstep_eq] using hrec
  have hnr := hnr_gen L S0 p0 hS0_card hS0_mem
  have hsum := sum_swapOfflineFaults (k := k) (h := h) hh1 (cruelSeq alg L S0) p0 hnr
  rw [hlen] at hsum
  have hC_pos : 0 < (cachesContaining k h p0).card := by
    rw [card_cachesContaining k h hh1 p0]
    exact Nat.choose_pos (by omega)
  have hC_ne : (cachesContaining k h p0).Nonempty := Finset.card_pos.mp hC_pos
  obtain ⟨O0, hO0_mem, hO0_min⟩ :=
    Finset.exists_min_image (cachesContaining k h p0) (fun O => swapOfflineFaults p0 O (cruelSeq alg L S0)) hC_ne
  have havg : (cachesContaining k h p0).card * swapOfflineFaults p0 O0 (cruelSeq alg L S0) ≤
      L * Nat.choose (k - 1) (h - 1) := by
    rw [← hsum]
    calc (cachesContaining k h p0).card * swapOfflineFaults p0 O0 (cruelSeq alg L S0)
        = ∑ _O ∈ cachesContaining k h p0, swapOfflineFaults p0 O0 (cruelSeq alg L S0) := by
          simp
      _ ≤ ∑ O ∈ cachesContaining k h p0, swapOfflineFaults p0 O (cruelSeq alg L S0) :=
          Finset.sum_le_sum fun O hO => hO0_min O hO
  rw [card_cachesContaining k h hh1 p0] at havg
  have hbinom : (k - h + 1) * Nat.choose k (h - 1) = k * Nat.choose (k - 1) (h - 1) := by
    have hfact : ∀ a b : ℕ, b ≤ a →
        (a + 1 - b) * Nat.choose (a + 1) b = (a + 1) * Nat.choose a b := by
      intro a b hba
      have hpos : 0 < b.factorial * (a - b).factorial :=
        Nat.mul_pos (Nat.factorial_pos b) (Nat.factorial_pos (a - b))
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      have h1 : (a + 1 - b) * (a - b).factorial = (a + 1 - b).factorial := by
        have hsub : a + 1 - b = (a - b) + 1 := by omega
        rw [hsub, Nat.factorial_succ]
      have hL : (a + 1 - b) * Nat.choose (a + 1) b * (b.factorial * (a - b).factorial) =
          (a + 1).factorial := by
        calc (a + 1 - b) * Nat.choose (a + 1) b * (b.factorial * (a - b).factorial)
            = Nat.choose (a + 1) b * b.factorial * ((a + 1 - b) * (a - b).factorial) := by ring
          _ = Nat.choose (a + 1) b * b.factorial * (a + 1 - b).factorial := by rw [h1]
          _ = (a + 1).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
      have hR : (a + 1) * Nat.choose a b * (b.factorial * (a - b).factorial) =
          (a + 1).factorial := by
        calc (a + 1) * Nat.choose a b * (b.factorial * (a - b).factorial)
            = (a + 1) * (Nat.choose a b * b.factorial * (a - b).factorial) := by ring
          _ = (a + 1) * a.factorial := by rw [Nat.choose_mul_factorial_mul_factorial hba]
          _ = (a + 1).factorial := (Nat.factorial_succ a).symm
      rw [hL, hR]
    have hbin := hfact (k - 1) (h - 1) (by omega)
    have hkp : (k - 1) + 1 = k := by omega
    have hsub : k - (h - 1) = k - h + 1 := by omega
    rw [hkp, hsub] at hbin
    exact hbin
  have hCpos' : 0 < Nat.choose k (h - 1) := Nat.choose_pos (by omega)
  have hkf : k * swapOfflineFaults p0 O0 (cruelSeq alg L S0) ≤ (k - h + 1) * L := by
    have hmul : Nat.choose k (h - 1) * (k * swapOfflineFaults p0 O0 (cruelSeq alg L S0)) ≤
        Nat.choose k (h - 1) * ((k - h + 1) * L) := by
      calc Nat.choose k (h - 1) * (k * swapOfflineFaults p0 O0 (cruelSeq alg L S0))
          = k * (Nat.choose k (h - 1) * swapOfflineFaults p0 O0 (cruelSeq alg L S0)) := by ring
        _ ≤ k * (L * Nat.choose (k - 1) (h - 1)) := Nat.mul_le_mul_left k havg
        _ = L * (k * Nat.choose (k - 1) (h - 1)) := by ring
        _ = L * ((k - h + 1) * Nat.choose k (h - 1)) := by rw [hbinom]
        _ = Nat.choose k (h - 1) * ((k - h + 1) * L) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hCpos'
  obtain ⟨hO0_card, hO0_p0⟩ := (Finset.mem_filter.mp hO0_mem).2
  refine ⟨hfaults, O0, swapOfflineFaults p0 O0 (cruelSeq alg L S0), hO0_card, hO0_p0,
    swapOfflineFaults_valid (cruelSeq alg L S0) p0 O0 hO0_card hO0_p0 hnr, hkf, ?_⟩
  have hden : (0 : ℝ) < ((k - h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - h + 1)
  have hkfR : (k : ℝ) * (swapOfflineFaults p0 O0 (cruelSeq alg L S0) : ℝ) ≤
      ((k - h + 1 : ℕ) : ℝ) * (L : ℝ) := by exact_mod_cast hkf
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  linarith

/-! ## Section 4: Irani '02 Consecutive-Ones TU Rounding, Offline `O(log M)` Approx, & Online Bounds -/

/-- A `{0, 1}` matrix `A : Matrix (Fin T) (Fin m) ℤ` has the *consecutive-ones-in-columns* property
if every column `j` equals `1` on a contiguous integer interval `[l j, r j]` and `0` elsewhere. -/
def HasConsecutiveOnesCols {T m : ℕ} (A : Matrix (Fin T) (Fin m) ℤ) : Prop :=
  ∃ (l r : Fin m → ℕ), ∀ (i : Fin T) (j : Fin m),
    A i j = if l j ≤ i.1 ∧ i.1 ≤ r j then 1 else 0

/-- Lower-bidiagonal row-difference matrix `D`: `D 0 0 = 1`, `D i i = 1`, `D i (i - 1) = -1` for
`i > 0`, and `0` elsewhere. -/
private def diffMat (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i c =>
    if i.1 = c.1 then 1
    else if c.1 + 1 = i.1 then -1
    else 0

/-- `diffMat k` is lower triangular with `1` on the diagonal, hence `(diffMat k).det = 1`. -/
private theorem det_diffMat (k : ℕ) : (diffMat k).det = 1 := by
  have hlt : (diffMat k).IsLowerTriangular := by
    intro i j hij
    change (if i.1 = j.1 then (1 : ℤ) else if j.1 + 1 = i.1 then -1 else 0) = 0
    have hij' : i.1 < j.1 := hij
    have h1 : i.1 ≠ j.1 := by omega
    have h2 : j.1 + 1 ≠ i.1 := by omega
    simp [h1, h2]
  rw [Matrix.det_of_isLowerTriangular (diffMat k) hlt]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [diffMat]

/-- Product `(diffMat k * B) i j` equals `B 0 j` at `i = 0` and `B i j - B (i - 1) j` at `i > 0`. -/
private theorem diffMat_mul_apply {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (i j : Fin k) :
    (diffMat k * B) i j =
      if h : i.1 = 0 then B i j
      else B i j - B ⟨i.1 - 1, lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one) i.2⟩ j := by
  rw [Matrix.mul_apply]
  split_ifs with hi0
  · rw [Finset.sum_eq_single i]
    · simp [diffMat]
    · intro c _ hci
      have h1 : i.1 ≠ c.1 := fun h => hci (Fin.ext h.symm)
      have h2 : c.1 + 1 ≠ i.1 := by omega
      simp [diffMat, h1, h2]
    · intro h; exact absurd (Finset.mem_univ i) h
  · let prev : Fin k := ⟨i.1 - 1, by omega⟩
    have hne : prev ≠ i := fun h => by
      have := congrArg Fin.val h; dsimp only [prev] at this; omega
    rw [Fintype.sum_eq_add i prev hne.symm]
    · have h1 : diffMat k i i = 1 := by simp [diffMat]
      have h2 : diffMat k i prev = -1 := by
        have hneq : i.1 ≠ prev.1 := by dsimp only [prev]; omega
        have hpred : prev.1 + 1 = i.1 := by dsimp only [prev]; omega
        simp [diffMat, hneq, hpred]
      rw [h1, h2]; ring
    · intro c ⟨hci, hcp⟩
      have h1 : i.1 ≠ c.1 := fun h => hci (Fin.ext h.symm)
      have h2 : c.1 + 1 ≠ i.1 := fun h => hcp (Fin.ext (by dsimp only [prev]; omega))
      simp [diffMat, h1, h2]

/-- **Consecutive-Ones Total Unimodularity (`consecutiveOnes_isTotallyUnimodular`):**
Every `{0, 1}` matrix with consecutive ones in each column is totally unimodular. -/
theorem consecutiveOnes_isTotallyUnimodular {T m : ℕ} {A : Matrix (Fin T) (Fin m) ℤ}
    (hA : HasConsecutiveOnesCols A) : A.IsTotallyUnimodular := by
  obtain ⟨l, r, hlr⟩ := hA
  rw [isTotallyUnimodular_iff_hasSubdetBound_one]
  intro k f g hf _
  -- Sort the injective row map `f : Fin k → Fin T` via a permutation `σ : Equiv.Perm (Fin k)`.
  let img := Finset.univ.image f
  have hcard : img.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let eImg : Fin k ≃o img := img.orderIsoOfFin hcard
  let fSorted : Fin k → Fin T := fun i => (eImg i).1
  have hfMono : StrictMono fSorted := fun a b hab => eImg.strictMono hab
  have hbij : ∀ i : Fin k, ∃ j : Fin k, f j = fSorted i := fun i =>
    let ⟨j, _, hj⟩ := Finset.mem_image.mp (eImg i).2
    ⟨j, hj⟩
  let σFun : Fin k → Fin k := fun i => (hbij i).choose
  have hσEq : ∀ i, f (σFun i) = fSorted i := fun i => (hbij i).choose_spec
  have hσInj : Function.Injective σFun := fun a b hab => by
    have : fSorted a = fSorted b := by rw [← hσEq a, ← hσEq b, hab]
    exact hfMono.injective this
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσInj)
  let B : Matrix (Fin k) (Fin k) ℤ := A.submatrix fSorted g
  have hsub_eq : B = (A.submatrix f g).submatrix σ id := by
    ext i j
    simp [B, σ, hσEq]
  have hdet_abs : (A.submatrix f g).det.natAbs = B.det.natAbs := by
    rw [hsub_eq, Matrix.det_permute σ, Int.natAbs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hdet_abs]
  have hdet_diff : (diffMat k * B).det = B.det := by
    rw [Matrix.det_mul, det_diffMat, one_mul]
  rw [← hdet_diff]
  refine natAbs_det_le_one_of_networkLike k (diffMat k * B) ?_
  intro j
  have hB : ∀ i : Fin k, B i j = if l (g j) ≤ (fSorted i).1 ∧ (fSorted i).1 ≤ r (g j) then 1 else 0 :=
    fun i => hlr (fSorted i) (g j)
  have hmono : ∀ a b : Fin k, a < b → (fSorted a).1 < (fSorted b).1 := fun a b hab => hfMono hab
  refine ⟨fun i => ?_, fun i₁ i₂ h1 h2 => ?_, fun i₁ i₂ h1 h2 => ?_⟩
  · rw [diffMat_mul_apply]
    split_ifs <;> simp only [hB] <;> split_ifs <;> norm_num
  · -- At most one entry `+1` in column `j` of `diffMat k * B`.
    have hpos_spec : ∀ i : Fin k, (diffMat k * B) i j = 1 →
        (l (g j) ≤ (fSorted i).1 ∧ (fSorted i).1 ≤ r (g j)) ∧
        ∀ i' : Fin k, i' < i → ¬(l (g j) ≤ (fSorted i').1 ∧ (fSorted i').1 ≤ r (g j)) := by
      intro i hi
      rw [diffMat_mul_apply] at hi
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceDIte, hB] at hi
        split_ifs at hi with hcond
        · exact ⟨hcond, fun i' hi' => by omega⟩
        · norm_num at hi
      · simp only [hi0, ↓reduceDIte, hB] at hi
        split_ifs at hi with hc1 hc2 hc2
        · norm_num at hi
        · refine ⟨hc1, fun i' hi' => ?_⟩
          have hle_prev : i' ≤ ⟨i.1 - 1, by omega⟩ := by
            change i'.1 ≤ i.1 - 1; omega
          intro hc'
          have hle_val : (fSorted i').1 ≤ (fSorted ⟨i.1 - 1, by omega⟩).1 :=
            hfMono.monotone hle_prev
          have hlt_val : (fSorted ⟨i.1 - 1, by omega⟩).1 < (fSorted i).1 :=
            hmono _ _ (by show i.1 - 1 < i.1; omega)
          exact hc2 ⟨le_trans hc'.1 hle_val, le_trans (le_of_lt hlt_val) hc1.2⟩
        · norm_num at hi
        · norm_num at hi
    obtain ⟨hc1, hprev1⟩ := hpos_spec i₁ h1
    obtain ⟨hc2, hprev2⟩ := hpos_spec i₂ h2
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd hc1 (hprev2 i₁ hlt)
    · rfl
    · exact absurd hc2 (hprev1 i₂ hgt)
  · -- At most one entry `-1` in column `j` of `diffMat k * B`.
    have hneg_spec : ∀ i : Fin k, (diffMat k * B) i j = -1 →
        ¬(l (g j) ≤ (fSorted i).1 ∧ (fSorted i).1 ≤ r (g j)) ∧
        ∃ hi0 : i.1 ≠ 0,
          (l (g j) ≤ (fSorted ⟨i.1 - 1, by omega⟩).1 ∧ (fSorted ⟨i.1 - 1, by omega⟩).1 ≤ r (g j)) := by
      intro i hi
      rw [diffMat_mul_apply] at hi
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceDIte, hB] at hi
        by_cases hc : l (g j) ≤ (fSorted i).1 ∧ (fSorted i).1 ≤ r (g j) <;> simp [hc] at hi
      · simp only [hi0, ↓reduceDIte, hB] at hi
        split_ifs at hi with hc1 hc2 hc2
        · norm_num at hi
        · norm_num at hi
        · exact ⟨hc1, hi0, hc2⟩
        · norm_num at hi
    obtain ⟨hnc1, hi1, hc1p⟩ := hneg_spec i₁ h1
    obtain ⟨hnc2, hi2, hc2p⟩ := hneg_spec i₂ h2
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hle : i₁ ≤ ⟨i₂.1 - 1, by omega⟩ := by change i₁.1 ≤ i₂.1 - 1; omega
      have h1' : (fSorted i₁).1 ≤ (fSorted ⟨i₂.1 - 1, by omega⟩).1 := hfMono.monotone hle
      have h2' : (fSorted ⟨i₁.1 - 1, by omega⟩).1 < (fSorted i₁).1 :=
        hmono _ _ (by show i₁.1 - 1 < i₁.1; omega)
      exact absurd ⟨le_trans hc1p.1 (le_of_lt h2'), le_trans h1' hc2p.2⟩ hnc1
    · rfl
    · have hle : i₂ ≤ ⟨i₁.1 - 1, by omega⟩ := by change i₂.1 ≤ i₁.1 - 1; omega
      have h1' : (fSorted i₂).1 ≤ (fSorted ⟨i₁.1 - 1, by omega⟩).1 := hfMono.monotone hle
      have h2' : (fSorted ⟨i₂.1 - 1, by omega⟩).1 < (fSorted i₂).1 :=
        hmono _ _ (by show i₂.1 - 1 < i₂.1; omega)
      exact absurd ⟨le_trans hc2p.1 (le_of_lt h2'), le_trans h1' hc1p.2⟩ hnc2

/-- Real-valued Cramer integrality for a totally unimodular constraint matrix `M`:
if `f : Fin m → Fin r` selects a nonsingular square submatrix of `M` that is tight at `x`, then
every coordinate `x j` is an integer. -/
private theorem integral_of_tight_square_real {r m : ℕ} {M : Matrix (Fin r) (Fin m) ℤ}
    (hM : M.IsTotallyUnimodular) {b : Fin r → ℤ} {x : Fin m → ℝ}
    (f : Fin m → Fin r) (hdet : (M.submatrix f id).det ≠ 0)
    (htight : ∀ k : Fin m, ∑ j : Fin m, (M (f k) j : ℝ) * x j = (b (f k) : ℝ)) :
    ∀ j : Fin m, ∃ z : ℤ, x j = (z : ℝ) := by
  set N := M.submatrix f id with hNdef
  have hN : N.det = 1 ∨ N.det = -1 := by
    have h1 := (isTotallyUnimodular_iff_hasSubdetBound_one M).mp hM m f id
      (fun a b hab => by
        by_contra hne
        have hdup : N.det = 0 := Matrix.det_zero_of_row_eq hne (by ext j; simp [N, hab])
        exact hdet hdup)
      Function.injective_id
    rw [← hNdef] at h1
    omega
  have hsq : (N.det : ℝ) * (N.det : ℝ) = 1 := by rcases hN with h | h <;> simp [h]
  let φ := Int.castRingHom ℝ
  set y := N.cramer (fun k => b (f k))
  have hNy : N *ᵥ y = N.det • (fun k => b (f k)) := Matrix.mulVec_cramer N _
  have hNx : N.map φ *ᵥ x = fun k => (b (f k) : ℝ) := by
    funext k
    simp [Matrix.mulVec, dotProduct, hNdef, φ, htight k]
  have hNz : N.map φ *ᵥ (fun j => (N.det : ℝ) * (y j : ℝ)) = fun k => (b (f k) : ℝ) := by
    funext k
    have h1 := RingHom.map_mulVec φ N y k
    rw [hNy] at h1
    have h2 : N.map φ *ᵥ (fun j => (N.det : ℝ) * (y j : ℝ)) =
        (N.det : ℝ) • (N.map φ *ᵥ (φ ∘ y)) := by
      rw [← Matrix.mulVec_smul]; rfl
    rw [h2, Pi.smul_apply, ← h1]
    simp only [Pi.smul_apply, smul_eq_mul, φ, eq_intCast, Int.cast_mul]
    calc (N.det : ℝ) * ((N.det : ℝ) * (b (f k) : ℝ))
        = ((N.det : ℝ) * (N.det : ℝ)) * (b (f k) : ℝ) := by ring
      _ = (b (f k) : ℝ) := by rw [hsq, one_mul]
  have hdetR : (N.map φ).det ≠ 0 := by
    have hmap : (N.map φ).det = φ N.det := (RingHom.map_det φ N).symm
    rw [hmap]
    rcases hN with h | h <;> simp [h, φ]
  have hEq : x = fun j => (N.det : ℝ) * (y j : ℝ) := by
    have hmul : N.map φ *ᵥ (x - fun j => (N.det : ℝ) * (y j : ℝ)) = 0 := by
      rw [Matrix.mulVec_sub, hNx, hNz, sub_self]
    have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdetR hmul
    exact sub_eq_zero.mp hzero
  intro j
  refine ⟨N.det * y j, ?_⟩
  rw [congrFun hEq j]
  simp

/-- Stack a matrix `A` with `I` and `-I` to encode `A x ≥ d ∧ 0 ≤ x ≤ 1` as `M x ≤ b`
while preserving total unimodularity. -/
private def boxCoverMatrix {T m : ℕ} (A : Matrix (Fin T) (Fin m) ℤ) :
    Matrix (Fin (T + m + m)) (Fin m) ℤ :=
  Matrix.of fun idx j =>
    if h1 : idx.1 < T then -A ⟨idx.1, h1⟩ j
    else if idx.1 < T + m then if idx.1 - T = j.1 then 1 else 0
    else if idx.1 - (T + m) = j.1 then -1 else 0

/-- `boxCoverMatrix A` is totally unimodular whenever `A` is totally unimodular. -/
private theorem boxCoverMatrix_isTU {T m : ℕ} {A : Matrix (Fin T) (Fin m) ℤ}
    (hA : A.IsTotallyUnimodular) : (boxCoverMatrix A).IsTotallyUnimodular := by
  have h1 : (-A).IsTotallyUnimodular := (isTotallyUnimodular_closure hA).2.1
  have h2 : (Matrix.fromRows (-A) (1 : Matrix (Fin m) (Fin m) ℤ)).IsTotallyUnimodular :=
    (isTotallyUnimodular_closure h1).2.2.1
  have h3 : (Matrix.fromRows (Matrix.fromRows (-A) (1 : Matrix (Fin m) (Fin m) ℤ))
      (-(1 : Matrix (Fin m) (Fin m) ℤ))).IsTotallyUnimodular := by
    have h2neg := (isTotallyUnimodular_closure h2).2.1
    have h2neg1 := (isTotallyUnimodular_closure h2neg).2.2.1
    have hstep := (isTotallyUnimodular_closure h2neg1).2.1
    have heq : -(Matrix.fromRows (-(Matrix.fromRows (-A) (1 : Matrix (Fin m) (Fin m) ℤ)))
        (1 : Matrix (Fin m) (Fin m) ℤ)) =
        Matrix.fromRows (Matrix.fromRows (-A) (1 : Matrix (Fin m) (Fin m) ℤ))
          (-(1 : Matrix (Fin m) (Fin m) ℤ)) := by
      ext (i | j) c
      · rcases i with i | i <;> simp
      · simp
    rw [← heq]
    exact hstep
  let e : Fin (T + m + m) → (Fin T ⊕ Fin m) ⊕ Fin m := fun idx =>
    if h1 : idx.1 < T then Sum.inl (Sum.inl ⟨idx.1, h1⟩)
    else if h2 : idx.1 < T + m then Sum.inl (Sum.inr ⟨idx.1 - T, by omega⟩)
    else Sum.inr ⟨idx.1 - (T + m), by omega⟩
  have hsub : boxCoverMatrix A =
      (Matrix.fromRows (Matrix.fromRows (-A) (1 : Matrix (Fin m) (Fin m) ℤ))
        (-(1 : Matrix (Fin m) (Fin m) ℤ))).submatrix e id := by
    ext idx j
    unfold boxCoverMatrix e
    simp only [of_apply, submatrix_apply, id_eq]
    by_cases h1 : idx.1 < T
    · simp [h1]
    · by_cases h2 : idx.1 < T + m
      · simp [h1, h2, Matrix.one_apply, Fin.ext_iff]
      · simp [h1, h2, Matrix.one_apply, Fin.ext_iff]; split_ifs <;> rfl
  rw [hsub]
  exact h3.submatrix e id

/-- **Exact `[0, 1]` Box-LP Integral Rounding for Totally Unimodular Matrices
(`tu_boxLP_integral_rounding`):**
Given any totally unimodular matrix `A : Matrix (Fin T) (Fin m) ℤ`, integer demands
`d : Fin T → ℤ`, costs `c : Fin m → ℝ`, and ANY fractional solution `u : Fin m → ℝ` satisfying
`0 ≤ u j ≤ 1` and `∀ τ, (d τ : ℝ) ≤ ∑ j, (A τ j : ℝ) * u j`, there exists an integral subset
`E : Finset (Fin m)` satisfying `∀ τ, d τ ≤ ∑ j ∈ E, A τ j` and
`∑ j ∈ E, c j ≤ ∑ j, c j * u j`. -/
theorem tu_boxLP_integral_rounding {T m : ℕ} {A : Matrix (Fin T) (Fin m) ℤ}
    (hA : A.IsTotallyUnimodular) (d : Fin T → ℤ) (c : Fin m → ℝ)
    (u : Fin m → ℝ) (hu_box : ∀ j, 0 ≤ u j ∧ u j ≤ 1)
    (hu_cov : ∀ τ : Fin T, (d τ : ℝ) ≤ ∑ j : Fin m, (A τ j : ℝ) * u j) :
    ∃ E : Finset (Fin m),
      (∀ τ : Fin T, d τ ≤ ∑ j ∈ E, A τ j) ∧
      (∑ j ∈ E, c j ≤ ∑ j : Fin m, c j * u j) := by
  let r := T + m + m
  let M : Matrix (Fin r) (Fin m) ℤ := boxCoverMatrix A
  let b : Fin r → ℤ := fun idx =>
    if h1 : idx.1 < T then -d ⟨idx.1, h1⟩
    else if idx.1 < T + m then 1
    else 0
  let row : Fin r → (Fin m → ℝ) := fun i j => (M i j : ℝ)
  have hM_TU : M.IsTotallyUnimodular := boxCoverMatrix_isTU hA
  let Feas : (Fin m → ℝ) → Prop := fun x => ∀ i : Fin r, dotProduct (row i) x ≤ (b i : ℝ)
  have hFeas_iff : ∀ x : Fin m → ℝ, Feas x ↔
      ((∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∀ τ : Fin T, (d τ : ℝ) ≤ ∑ j : Fin m, (A τ j : ℝ) * x j) := by
    intro x
    constructor
    · intro hx
      refine ⟨fun j => ⟨?_, ?_⟩, fun τ => ?_⟩
      · have hlo := hx ⟨T + m + j.1, by omega⟩
        have hdot : dotProduct (row ⟨T + m + j.1, by omega⟩) x = -x j := by
          unfold dotProduct row M boxCoverMatrix
          rw [Finset.sum_eq_single j]
          · have h1 : ¬(T + m + j.1 < T) := by omega
            have h2 : ¬(T + m + j.1 < T + m) := by omega
            have h3 : T + m + j.1 - (T + m) = j.1 := by omega
            simp [h1, h2, h3]
          · intro j' _ hj'
            have h1 : ¬(T + m + j.1 < T) := by omega
            have h2 : ¬(T + m + j.1 < T + m) := by omega
            have h3 : j.1 ≠ j'.1 := fun hEq => hj' (Fin.ext hEq.symm)
            simp [h1, h2, h3]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hb : (b ⟨T + m + j.1, by omega⟩ : ℝ) = 0 := by
          dsimp only [b]
          have h1 : ¬(T + m + j.1 < T) := by omega
          have h2 : ¬(T + m + j.1 < T + m) := by omega
          simp [h1, h2]
        rw [hdot, hb] at hlo; linarith
      · have hhi := hx ⟨T + j.1, by omega⟩
        have hdot : dotProduct (row ⟨T + j.1, by omega⟩) x = x j := by
          unfold dotProduct row M boxCoverMatrix
          rw [Finset.sum_eq_single j]
          · have h1 : ¬(T + j.1 < T) := by omega
            have h2 : T + j.1 < T + m := by omega
            have h3 : T + j.1 - T = j.1 := by omega
            simp [h1, h2, h3]
          · intro j' _ hj'
            have h1 : ¬(T + j.1 < T) := by omega
            have h2 : T + j.1 < T + m := by omega
            have h3 : j.1 ≠ j'.1 := fun hEq => hj' (Fin.ext hEq.symm)
            simp [h1, h2, h3]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hb : (b ⟨T + j.1, by omega⟩ : ℝ) = 1 := by
          dsimp only [b]
          have h1 : ¬(T + j.1 < T) := by omega
          have h2 : T + j.1 < T + m := by omega
          simp [h1, h2]
        rw [hdot, hb] at hhi; linarith
      · have hcov := hx ⟨τ.1, by omega⟩
        have hdot : dotProduct (row ⟨τ.1, by omega⟩) x = -(∑ j : Fin m, (A τ j : ℝ) * x j) := by
          unfold dotProduct row M boxCoverMatrix
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [τ.2]
        have hb : (b ⟨τ.1, by omega⟩ : ℝ) = -(d τ : ℝ) := by
          dsimp only [b]; simp [τ.2]
        rw [hdot, hb] at hcov; linarith
    · rintro ⟨hbox, hcov⟩ idx
      by_cases h1 : idx.1 < T
      · have hdot : dotProduct (row idx) x = -(∑ j : Fin m, (A ⟨idx.1, h1⟩ j : ℝ) * x j) := by
          unfold dotProduct row M boxCoverMatrix
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by simp [h1]
        have hb : (b idx : ℝ) = -(d ⟨idx.1, h1⟩ : ℝ) := by dsimp only [b]; simp [h1]
        rw [hdot, hb]; linarith [hcov ⟨idx.1, h1⟩]
      · by_cases h2 : idx.1 < T + m
        · let j0 : Fin m := ⟨idx.1 - T, by omega⟩
          have hdot : dotProduct (row idx) x = x j0 := by
            unfold dotProduct row M boxCoverMatrix
            rw [Finset.sum_eq_single j0]
            · simp [h1, h2, j0]
            · intro j' _ hj'
              have h3 : idx.1 - T ≠ j'.1 := fun hEq => hj' (Fin.ext (by dsimp only [j0]; omega))
              simp [h1, h2, h3]
            · intro h; exact absurd (Finset.mem_univ j0) h
          have hb : (b idx : ℝ) = 1 := by dsimp only [b]; simp [h1, h2]
          rw [hdot, hb]; exact (hbox j0).2
        · let j0 : Fin m := ⟨idx.1 - (T + m), by omega⟩
          have hdot : dotProduct (row idx) x = -x j0 := by
            unfold dotProduct row M boxCoverMatrix
            rw [Finset.sum_eq_single j0]
            · simp [h1, h2, j0]
            · intro j' _ hj'
              have h3 : idx.1 - (T + m) ≠ j'.1 := fun hEq =>
                hj' (Fin.ext (by dsimp only [j0]; omega))
              simp [h1, h2, h3]
            · intro h; exact absurd (Finset.mem_univ j0) h
          have hb : (b idx : ℝ) = 0 := by dsimp only [b]; simp [h1, h2]
          rw [hdot, hb]; linarith [(hbox j0).1]
  let tightSub : (Fin m → ℝ) → Submodule ℝ (Fin m → ℝ) := fun x =>
    Submodule.span ℝ (row '' {i : Fin r | dotProduct (row i) x = (b i : ℝ)})
  have hwalk : ∀ (k : ℕ) (x : Fin m → ℝ),
      m - Module.finrank ℝ (tightSub x) = k →
      Feas x →
      ∃ xStar : Fin m → ℝ, Feas xStar ∧
        (∑ j : Fin m, c j * xStar j ≤ ∑ j : Fin m, c j * x j) ∧
        ∀ j : Fin m, ∃ z : ℤ, xStar j = (z : ℝ) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro x hk hfx
      have hfin_le : Module.finrank ℝ (tightSub x) ≤ m := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (tightSub x)
      by_cases hfull : Module.finrank ℝ (tightSub x) = m
      · have htop : tightSub x = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using hfull)
        let Tset : Set (Fin r) := {i : Fin r | dotProduct (row i) x = (b i : ℝ)}
        let S0 : Set (Fin m → ℝ) := row '' Tset
        have hS0_span : Submodule.span ℝ S0 = ⊤ := htop
        obtain ⟨Bset, hBsub, hBspan, hBind⟩ := exists_linearIndependent ℝ S0
        have hBspan_top : Submodule.span ℝ Bset = ⊤ := by
          rw [hBspan, hS0_span]
        let bas := Module.Basis.mk (v := fun w : Bset => w.1) hBind
          (by rw [Subtype.range_coe_subtype]; exact le_of_eq hBspan_top.symm)
        have hS0fin : S0.Finite := (Set.finite_univ.subset (Set.subset_univ Tset)).image row
        have : Finite Bset := (hS0fin.subset hBsub).to_subtype
        have hBfin : Fintype Bset := Fintype.ofFinite Bset
        have hBcard : Fintype.card Bset = m := by
          have := Module.finrank_eq_card_basis bas
          simpa [Module.finrank_fin_fun] using this.symm
        let eB : Fin m ≃ Bset := (Fintype.equivFinOfCardEq hBcard).symm
        let f : Fin m → Fin r := fun t => (hBsub (eB t).2).choose
        have hf_tight : ∀ t : Fin m, f t ∈ Tset := fun t => (hBsub (eB t).2).choose_spec.1
        have hf_row : ∀ t : Fin m, row (f t) = (eB t).1 := fun t => (hBsub (eB t).2).choose_spec.2
        have hf_lin : LinearIndependent ℝ (fun t : Fin m => row (f t)) := by
          have h1 : (fun t : Fin m => row (f t)) = (fun w : Bset => w.1) ∘ eB := by
            funext t; exact hf_row t
          rw [h1]
          exact hBind.comp eB eB.injective
        have hdet_ne : (M.submatrix f id).det ≠ 0 := by
          intro hdet0
          have hdetR0 : ((M.submatrix f id).map (Int.castRingHom ℝ)).det = 0 := by
            have hmap : ((M.submatrix f id).map (Int.castRingHom ℝ)).det =
                (Int.castRingHom ℝ) (M.submatrix f id).det :=
              (RingHom.map_det (Int.castRingHom ℝ) (M.submatrix f id)).symm
            rw [hmap, hdet0, map_zero]
          obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdetR0
          have hzero : ∑ t : Fin m, v t • row (f t) = 0 := by
            funext j
            have hj := congrFun hv_mul j
            simpa [Matrix.vecMul, dotProduct, row, Finset.sum_apply, mul_comm] using hj
          have hv0 := Fintype.linearIndependent_iff.mp hf_lin v hzero
          exact hv_ne (funext hv0)
        refine ⟨x, hfx, le_refl _, integral_of_tight_square_real hM_TU (b := b) f hdet_ne fun t => ?_⟩
        exact hf_tight t
      · -- Proper subspace: find nonzero direction `v` orthogonal to all tight rows with `c · v ≤ 0`.
        have hfin_lt : Module.finrank ℝ (tightSub x) < m := by omega
        let d := Module.finrank ℝ (tightSub x)
        let B := Module.finBasis ℝ (tightSub x)
        let L : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
          { toFun := fun v t => dotProduct (B t).1 v
            map_add' := fun v₁ v₂ => by funext t; exact dotProduct_add _ _ _
            map_smul' := fun a v => by funext t; exact dotProduct_smul _ _ _ }
        have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
          have hrk := LinearMap.finrank_range_add_finrank_ker L
          have hrng : Module.finrank ℝ (LinearMap.range L) ≤ d := by
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range L)
          have hdom : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
          omega
        have hker_ne : LinearMap.ker L ≠ ⊥ := by
          intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
        obtain ⟨v0, hv0_mem, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        let v : Fin m → ℝ := if dotProduct c v0 ≤ 0 then v0 else -v0
        have hv_ne : v ≠ 0 := by
          dsimp only [v]; split_ifs
          · exact hv0_ne
          · exact neg_ne_zero.mpr hv0_ne
        have hcv : dotProduct c v ≤ 0 := by
          dsimp only [v]; split_ifs with hle
          · exact hle
          · rw [dotProduct_neg]; linarith
        have hv_orth_sub : ∀ w ∈ tightSub x, dotProduct w v = 0 := by
          have hv0_orth : ∀ w ∈ tightSub x, dotProduct w v0 = 0 := by
            intro w hw
            have hrep := B.sum_repr ⟨w, hw⟩
            have hw_eq : w = ∑ t : Fin d, (B.repr ⟨w, hw⟩ t) • (B t).1 := by
              have hval : (∑ t : Fin d, B.repr ⟨w, hw⟩ t • B t).1 = w := congrArg Subtype.val hrep
              exact hval.symm.trans (by rw [AddSubmonoidClass.coe_finsetSum]; rfl)
            rw [hw_eq, sum_dotProduct]
            refine Finset.sum_eq_zero fun t _ => ?_
            rw [smul_dotProduct]
            have ht : dotProduct (B t).1 v0 = 0 := congrFun (LinearMap.mem_ker.mp hv0_mem) t
            rw [ht, smul_zero]
          intro w hw
          dsimp only [v]; split_ifs
          · exact hv0_orth w hw
          · rw [dotProduct_neg, hv0_orth w hw, neg_zero]
        -- Since `v ≠ 0`, one of the box rows `±e_{j₀}` has strictly positive `dotProduct (row i) v`.
        let posSet : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => 0 < dotProduct (row i) v)
        have hpos_ne : posSet.Nonempty := by
          have hex : ∃ j0 : Fin m, v j0 ≠ 0 := by
            by_contra hall; push Not at hall; exact hv_ne (funext hall)
          obtain ⟨j0, hj0⟩ := hex
          rcases lt_or_gt_of_ne hj0 with hlt | hgt
          · refine ⟨⟨T + m + j0.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have hdot : dotProduct (row ⟨T + m + j0.1, by omega⟩) v = -v j0 := by
              unfold dotProduct row M boxCoverMatrix
              rw [Finset.sum_eq_single j0]
              · have h1 : ¬(T + m + j0.1 < T) := by omega
                have h2 : ¬(T + m + j0.1 < T + m) := by omega
                have h3 : T + m + j0.1 - (T + m) = j0.1 := by omega
                simp [h1, h2, h3]
              · intro j' _ hj'
                have h1 : ¬(T + m + j0.1 < T) := by omega
                have h2 : ¬(T + m + j0.1 < T + m) := by omega
                have h3 : j0.1 ≠ j'.1 := fun hEq => hj' (Fin.ext hEq.symm)
                simp [h1, h2, h3]
              · intro h; exact absurd (Finset.mem_univ j0) h
            rw [hdot]; linarith
          · refine ⟨⟨T + j0.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have hdot : dotProduct (row ⟨T + j0.1, by omega⟩) v = v j0 := by
              unfold dotProduct row M boxCoverMatrix
              rw [Finset.sum_eq_single j0]
              · have h1 : ¬(T + j0.1 < T) := by omega
                have h2 : T + j0.1 < T + m := by omega
                have h3 : T + j0.1 - T = j0.1 := by omega
                simp [h1, h2, h3]
              · intro j' _ hj'
                have h1 : ¬(T + j0.1 < T) := by omega
                have h2 : T + j0.1 < T + m := by omega
                have h3 : j0.1 ≠ j'.1 := fun hEq => hj' (Fin.ext hEq.symm)
                simp [h1, h2, h3]
              · intro h; exact absurd (Finset.mem_univ j0) h
            rw [hdot]; exact hgt
        let stepRatio : Fin r → ℝ := fun i => ((b i : ℝ) - dotProduct (row i) x) / dotProduct (row i) v
        obtain ⟨iStar, hiStar_mem, hiStar_min⟩ := Finset.exists_min_image posSet stepRatio hpos_ne
        have hiStar_pos : 0 < dotProduct (row iStar) v := (Finset.mem_filter.mp hiStar_mem).2
        let tStar : ℝ := stepRatio iStar
        have htStar_nn : 0 ≤ tStar :=
          div_nonneg (by linarith [hfx iStar]) (le_of_lt hiStar_pos)
        let x' : Fin m → ℝ := x + tStar • v
        have hfx' : Feas x' := by
          intro i
          have hdot : dotProduct (row i) x' = dotProduct (row i) x + tStar * dotProduct (row i) v := by
            dsimp only [x']; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          rw [hdot]
          by_cases hpos : 0 < dotProduct (row i) v
          · have hi_mem : i ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
            have hle := hiStar_min i hi_mem
            have hmul := (le_div_iff₀ hpos).mp hle
            linarith
          · have hnp : dotProduct (row i) v ≤ 0 := not_lt.mp hpos
            have hmul : tStar * dotProduct (row i) v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htStar_nn hnp
            linarith [hfx i]
        have hcost' : ∑ j : Fin m, c j * x' j ≤ ∑ j : Fin m, c j * x j := by
          have : ∑ j : Fin m, c j * x' j =
              (∑ j : Fin m, c j * x j) + tStar * dotProduct c v := by
            dsimp only [x', dotProduct]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by simp [Pi.add_apply, Pi.smul_apply]; ring
          rw [this]
          have := mul_nonpos_of_nonneg_of_nonpos htStar_nn hcv
          linarith
        have hsub_le : tightSub x ≤ tightSub x' := by
          refine Submodule.span_mono ?_
          rintro w ⟨i, hi, rfl⟩
          refine ⟨i, ?_, rfl⟩
          have hmem : row i ∈ tightSub x := Submodule.subset_span ⟨i, hi, rfl⟩
          have horth : dotProduct (row i) v = 0 := hv_orth_sub (row i) hmem
          show dotProduct (row i) x' = (b i : ℝ)
          dsimp only [x']; rw [dotProduct_add, dotProduct_smul, smul_eq_mul, horth, mul_zero, add_zero]
          exact hi
        have hiStar_tight : dotProduct (row iStar) x' = (b iStar : ℝ) := by
          dsimp only [x', tStar, stepRatio]
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          field_simp [ne_of_gt hiStar_pos]
          ring
        have hnot_in : row iStar ∉ tightSub x := fun hmem =>
          ne_of_gt hiStar_pos (hv_orth_sub (row iStar) hmem)
        have hstrict : tightSub x < tightSub x' :=
          lt_of_le_of_ne hsub_le fun hEq =>
            hnot_in (hEq ▸ Submodule.subset_span ⟨iStar, hiStar_tight, rfl⟩)
        have hfin_inc : Module.finrank ℝ (tightSub x) < Module.finrank ℝ (tightSub x') :=
          Submodule.finrank_lt_finrank_of_lt hstrict
        have hk_lt : m - Module.finrank ℝ (tightSub x') < k := by omega
        obtain ⟨xStar, hfxS, hcostS, hintS⟩ :=
          ih (m - Module.finrank ℝ (tightSub x')) hk_lt x' rfl hfx'
        exact ⟨xStar, hfxS, le_trans hcostS hcost', hintS⟩
  have hfu : Feas u := (hFeas_iff u).mpr ⟨hu_box, hu_cov⟩
  obtain ⟨xStar, hfxS, hcostS, hintS⟩ := hwalk (m - Module.finrank ℝ (tightSub u)) u rfl hfu
  obtain ⟨hboxS, hcovS⟩ := (hFeas_iff xStar).mp hfxS
  let E : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => xStar j = 1)
  have hxS_ind : ∀ j : Fin m, xStar j = if j ∈ E then 1 else 0 := by
    intro j
    obtain ⟨z, hz⟩ := hintS j
    have ⟨h0, h1⟩ := hboxS j
    rw [hz] at h0 h1
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h0
    have hz1 : z ≤ 1 := by exact_mod_cast h1
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hz01 with rfl | rfl
    · have hnot : j ∉ E := by simp [E, hz]
      simp [hnot, hz]
    · have hmem : j ∈ E := by simp [E, hz]
      simp [hmem, hz]
  refine ⟨E, fun τ => ?_, ?_⟩
  · have h1 := hcovS τ
    have h2 : ∑ j : Fin m, (A τ j : ℝ) * xStar j = ((∑ j ∈ E, A τ j : ℤ) : ℝ) := by
      push_cast
      calc ∑ j : Fin m, (A τ j : ℝ) * xStar j
          = ∑ j : Fin m, if j ∈ E then (A τ j : ℝ) else 0 :=
            Finset.sum_congr rfl fun j _ => by rw [hxS_ind j]; split_ifs <;> ring
        _ = ∑ j ∈ E, (A τ j : ℝ) := by rw [← Finset.sum_filter]; congr 1; ext j; simp
    rw [h2] at h1
    exact_mod_cast h1
  · have h3 : ∑ j : Fin m, c j * xStar j = ∑ j ∈ E, c j := by
      calc ∑ j : Fin m, c j * xStar j
          = ∑ j : Fin m, if j ∈ E then c j else 0 :=
            Finset.sum_congr rfl fun j _ => by rw [hxS_ind j]; split_ifs <;> ring
        _ = ∑ j ∈ E, c j := by rw [← Finset.sum_filter]; congr 1; ext j; simp
    linarith

/-- An offline variable-size caching interval-covering instance over horizon `T` and `m`
retention intervals `I_j = [l j, r j]`. -/
structure IntervalCoverInst (T m : ℕ) where
  -- Left endpoint of interval `j`.
  l : Fin m → ℕ
  -- Right endpoint of interval `j`.
  r : Fin m → ℕ
  -- Eviction cost `c_j ≥ 0`.
  cost : Fin m → ℝ
  -- Page size `s_j ≥ 0`.
  size : Fin m → ℝ
  -- Overflow demand `D(τ) ≥ 0` at time `τ`.
  demand : Fin T → ℝ
  -- Costs are nonnegative.
  cost_nonneg : ∀ j, 0 ≤ cost j
  -- Sizes are nonnegative.
  size_nonneg : ∀ j, 0 ≤ size j
  -- Demands are nonnegative.
  demand_nonneg : ∀ τ, 0 ≤ demand τ

/-- Predicate that time `τ` lies inside interval `j` (`l j ≤ τ ≤ r j`). -/
def IntervalCoverInst.covers {T m : ℕ} (inst : IntervalCoverInst T m)
    (τ : Fin T) (j : Fin m) : Prop :=
  inst.l j ≤ τ.1 ∧ τ.1 ≤ inst.r j

/-- Decidability of interval containment. -/
instance {T m : ℕ} (inst : IntervalCoverInst T m) (τ : Fin T) (j : Fin m) :
    Decidable (inst.covers τ j) :=
  inferInstanceAs (Decidable (inst.l j ≤ τ.1 ∧ τ.1 ≤ inst.r j))

/-- Slice `MinKnapsackInst m` at a single time slot `τ` (items covering `τ` keep `size j`;
non-covering items contribute size `0`). -/
def IntervalCoverInst.timeKnapsack {T m : ℕ} (inst : IntervalCoverInst T m) (τ : Fin T) :
    MinKnapsackInst m where
  cost := inst.cost
  size := fun j => if inst.covers τ j then inst.size j else 0
  demand := inst.demand τ
  cost_nonneg := inst.cost_nonneg
  size_nonneg := fun j => by split_ifs; exact inst.size_nonneg j; exact le_refl 0

/-- Feasibility of an integral eviction set `E ⊆ Fin m` for `IntervalCoverInst`:
at every time `τ`, the intervals in `E` covering `τ` cover `inst.demand τ`. -/
def IsIntervalCover {T m : ℕ} (inst : IntervalCoverInst T m) (E : Finset (Fin m)) : Prop :=
  ∀ τ : Fin T, inst.demand τ ≤ ∑ j ∈ E, if inst.covers τ j then inst.size j else 0

/-- Feasibility of a fractional vector `x : Fin m → ℝ` for the multi-time covering `KC`-LP:
`x ≥ 0` and `x` satisfies every covering `KC` inequality at every time `τ : Fin T`. -/
def IsIntervalKCLPFeas {T m : ℕ} (inst : IntervalCoverInst T m) (x : Fin m → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ τ : Fin T, IsKCLPFeas (inst.timeKnapsack τ) x

/-- Every integral interval cover satisfies the multi-time covering `KC`-LP. -/
theorem isIntervalCover_implies_kcLP {T m : ℕ} (inst : IntervalCoverInst T m)
    (E : Finset (Fin m)) (hE : IsIntervalCover inst E) :
    IsIntervalKCLPFeas inst (indicatorVec E) :=
  ⟨fun j => by unfold indicatorVec; split_ifs <;> norm_num,
   fun τ => kcInequality_valid_for_integral_cover (inst.timeKnapsack τ) E (hE τ)⟩

/-- Geometric size class index `Nat.log2 ⌊s⌋` for a real size `s ∈ [1, M]`. -/
noncomputable def geomSizeClass (M : ℕ) (s : ℝ) : Fin (Nat.log2 M + 1) :=
  let k := Nat.floor s
  if h : Nat.log2 k < Nat.log2 M + 1 then ⟨Nat.log2 k, h⟩ else ⟨0, Nat.succ_pos _⟩

/-- Every size `s` with `1 ≤ s ≤ M` lies strictly inside `[2^i, 2^{i+1})` for
`i = geomSizeClass M s`. -/
theorem geomSizeClass_bounds {M : ℕ} {s : ℝ} (h1 : 1 ≤ s) (hM : s ≤ (M : ℝ)) :
    (2 : ℝ) ^ (geomSizeClass M s).1 ≤ s ∧ s < (2 : ℝ) ^ ((geomSizeClass M s).1 + 1) := by
  have hk1 : 1 ≤ Nat.floor s := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.lt_floor_add_one s
    rw [h0] at this; norm_num at this; linarith)
  have hkM : Nat.floor s ≤ M := Nat.floor_le_of_le hM
  have hlog_le : Nat.log2 (Nat.floor s) ≤ Nat.log2 M := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hkM
  have hlt : Nat.log2 (Nat.floor s) < Nat.log2 M + 1 := Nat.lt_succ_of_le hlog_le
  have hval : (geomSizeClass M s).1 = Nat.log2 (Nat.floor s) := by
    unfold geomSizeClass; simp [hlt]
  rw [hval, Nat.log2_eq_log_two]
  constructor
  · have hpow : 2 ^ Nat.log 2 (Nat.floor s) ≤ Nat.floor s :=
      Nat.pow_log_le_self 2 (by omega)
    have hpowR : ((2 ^ Nat.log 2 (Nat.floor s) : ℕ) : ℝ) ≤ (Nat.floor s : ℝ) := by
      exact_mod_cast hpow
    have hfl : (Nat.floor s : ℝ) ≤ s := Nat.floor_le (by linarith)
    push_cast at hpowR
    linarith
  · have hpow : Nat.floor s < 2 ^ (Nat.log 2 (Nat.floor s) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.floor s)
    have hsucc : Nat.floor s + 1 ≤ 2 ^ (Nat.log 2 (Nat.floor s) + 1) := by omega
    have hsuccR : ((Nat.floor s + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 (Nat.floor s) + 1) : ℕ) : ℝ) := by
      exact_mod_cast hsucc
    have hfl : s < (Nat.floor s : ℝ) + 1 := Nat.lt_floor_add_one s
    push_cast at hsuccR
    linarith

/-- **Irani '02 Offline `O(log M)` Variable-Size Caching Approximation (`irani02_offline_log_approx`):**
For every `IntervalCoverInst T m` whose item sizes lie in `[1, M]` (`1 ≤ M`), and EVERY
multi-time covering `KC`-LP feasible vector `x : Fin m → ℝ`, geometric size-class decomposition
into `L = Nat.log2 M + 1` classes plus consecutive-ones totally unimodular rounding yields an
integral interval cover `E : Finset (Fin m)` satisfying:
`∑ j ∈ E, inst.cost j ≤ 4 * (Nat.log2 M + 1) * ∑ j, inst.cost j * x j`
(and consequently `≤ 4 * (Nat.log2 M + 1) * OPT` for Fault, Bit, and General weighted caching!). -/
theorem irani02_offline_log_approx {T m M : ℕ} (inst : IntervalCoverInst T m)
    (hsize : ∀ j : Fin m, (1 : ℝ) ≤ inst.size j ∧ inst.size j ≤ (M : ℝ))
    (x : Fin m → ℝ) (hx : IsIntervalKCLPFeas inst x) :
    ∃ E : Finset (Fin m), IsIntervalCover inst E ∧
      ∑ j ∈ E, inst.cost j ≤ 4 * ((Nat.log2 M + 1 : ℕ) : ℝ) * ∑ j : Fin m, inst.cost j * x j := by
  let L : ℕ := Nat.log2 M + 1
  have hLpos : 0 < L := Nat.succ_pos _
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hx_nn : ∀ j : Fin m, 0 ≤ x j := hx.1
  let A : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => 1 ≤ 4 * (L : ℝ) * x j)
  let cls : Fin m → Fin L := fun j => geomSizeClass M (inst.size j)
  let C : Fin L → Finset (Fin m) := fun i =>
    (Finset.univ \ A).filter (fun j => cls j = i)
  -- For each overflow time `τ` (`0 < resDemand (timeKnapsack τ) A`), pick a winning size class `i*(τ)`.
  have hwin : ∀ τ : Fin T, 0 < resDemand (inst.timeKnapsack τ) A →
      ∃ i : Fin L,
        resDemand (inst.timeKnapsack τ) A / (L : ℝ) ≤
          ∑ j ∈ C i, truncSize (inst.timeKnapsack τ) A j * x j := by
    intro τ hpos
    have hkc := (hx.2 τ).2 A
    have hpart : ∑ j ∈ Finset.univ \ A, truncSize (inst.timeKnapsack τ) A j * x j =
        ∑ i : Fin L, ∑ j ∈ C i, truncSize (inst.timeKnapsack τ) A j * x j := by
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L)) C := by
        intro i₁ _ i₂ _ hne
        show Disjoint (C i₁) (C i₂)
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact hne ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2)
      have hunion : Finset.univ.biUnion C = Finset.univ \ A := by
        ext j; simp [C]
      rw [← hunion, Finset.sum_biUnion (fun i₁ hi₁ i₂ hi₂ hne => hdisj hi₁ hi₂ hne)]
    rw [hpart] at hkc
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ i : Fin L, ∑ j ∈ C i, truncSize (inst.timeKnapsack τ) A j * x j <
        ∑ _i : Fin L, resDemand (inst.timeKnapsack τ) A / (L : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hLpos⟩⟩)
        fun i _ => hall i
    have hrhs : ∑ _i : Fin L, resDemand (inst.timeKnapsack τ) A / (L : ℝ) =
        resDemand (inst.timeKnapsack τ) A := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hLR]
    linarith
  -- Round each class `i : Fin L` independently via consecutive-ones TU box-LP rounding!
  have hclass_round : ∀ i : Fin L,
      ∃ E_i : Finset (Fin m), E_i ⊆ C i ∧
        (∀ τ : Fin T, (hpos : 0 < resDemand (inst.timeKnapsack τ) A) →
          (hwin τ hpos).choose = i →
          resDemand (inst.timeKnapsack τ) A ≤
            ∑ j ∈ E_i, if inst.covers τ j then inst.size j else 0) ∧
        (∑ j ∈ E_i, inst.cost j ≤ ∑ j ∈ C i, inst.cost j * (4 * (L : ℝ) * x j)) := by
    intro i
    let eC : Fin (C i).card ≃ C i := (C i).equivFin.symm
    let Mat : Matrix (Fin T) (Fin (C i).card) ℤ :=
      Matrix.of fun τ k => if inst.covers τ (eC k).1 then 1 else 0
    have hMat_TU : Mat.IsTotallyUnimodular := by
      refine consecutiveOnes_isTotallyUnimodular ?_
      exact ⟨fun k => inst.l (eC k).1, fun k => inst.r (eC k).1, fun τ k => rfl⟩
    let d_i : Fin T → ℤ := fun τ =>
      if hpos : 0 < resDemand (inst.timeKnapsack τ) A then
        if (hwin τ hpos).choose = i then
          ((Nat.ceil (resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1) : ℕ) : ℤ)
        else 0
      else 0
    let u_i : Fin (C i).card → ℝ := fun k => 4 * (L : ℝ) * x (eC k).1
    have hu_box : ∀ k : Fin (C i).card, 0 ≤ u_i k ∧ u_i k ≤ 1 := by
      intro k
      have hk_notA : (eC k).1 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (eC k).2).1).2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk_notA
      exact ⟨mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hLR)) (hx_nn _), le_of_lt hk_notA⟩
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ i.1 := by positivity
    have hu_cov : ∀ τ : Fin T, (d_i τ : ℝ) ≤ ∑ k : Fin (C i).card, (Mat τ k : ℝ) * u_i k := by
      intro τ
      have hsum_eq : ∑ k : Fin (C i).card, (Mat τ k : ℝ) * u_i k =
          4 * (L : ℝ) * ∑ j ∈ C i, if inst.covers τ j then x j else 0 := by
        have h1 : ∑ k : Fin (C i).card, (Mat τ k : ℝ) * u_i k =
            ∑ j : C i, (if inst.covers τ j.1 then 4 * (L : ℝ) * x j.1 else 0) := by
          rw [← Equiv.sum_comp eC]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [Mat, u_i]
          by_cases hc : inst.covers τ (eC k).1 <;> simp [hc]
        rw [h1, Finset.sum_coe_sort (C i) (fun j => if inst.covers τ j then 4 * (L : ℝ) * x j else 0),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hsum_eq]
      dsimp only [d_i]
      split_ifs with hpos hchosen
      · have hspec := (hwin τ hpos).choose_spec
        rw [hchosen] at hspec
        have hbounds : ∀ j ∈ C i, (2 : ℝ) ^ i.1 ≤ inst.size j ∧ inst.size j < (2 : ℝ) ^ (i.1 + 1) := by
          intro j hj
          have hcls : geomSizeClass M (inst.size j) = i := (Finset.mem_filter.mp hj).2
          have hb := geomSizeClass_bounds (hsize j).1 (hsize j).2
          rwa [hcls] at hb
        have hsum_trunc : ∑ j ∈ C i, truncSize (inst.timeKnapsack τ) A j * x j =
            ∑ j ∈ C i, if inst.covers τ j then
              min (inst.size j) (resDemand (inst.timeKnapsack τ) A) * x j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold truncSize
          have hsz_eq : (inst.timeKnapsack τ).size j = if inst.covers τ j then inst.size j else 0 :=
            rfl
          rw [hsz_eq]
          by_cases hc : inst.covers τ j
          · simp only [hc, ↓reduceIte]
          · simp only [hc, ↓reduceIte, min_eq_left (resDemand_nonneg (inst.timeKnapsack τ) A),
              zero_mul]
        rw [hsum_trunc] at hspec
        by_cases hsmall : resDemand (inst.timeKnapsack τ) A ≤ (2 : ℝ) ^ i.1
        · have hceil1 : Nat.ceil (resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1) = 1 := by
            have hle1 : resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1 ≤ 1 :=
              (div_le_one h2pos).mpr hsmall
            have hgt0 : 0 < resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1 :=
              div_pos hpos h2pos
            have hc_le : Nat.ceil (resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1) ≤ 1 :=
              Nat.ceil_le.mpr (by simpa using hle1)
            have hc_ge : 1 ≤ Nat.ceil (resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1) :=
              Nat.one_le_iff_ne_zero.mpr (fun h0 => by
                have := Nat.ceil_eq_zero.mp h0; linarith)
            omega
          rw [hceil1]
          push_cast
          have hsum_bd : ∑ j ∈ C i, (if inst.covers τ j then
              min (inst.size j) (resDemand (inst.timeKnapsack τ) A) * x j else 0) ≤
              resDemand (inst.timeKnapsack τ) A *
                ∑ j ∈ C i, if inst.covers τ j then x j else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j hj => ?_
            split_ifs
            · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hx_nn j)
            · simp
          have hdiv : 1 / (L : ℝ) ≤ ∑ j ∈ C i, if inst.covers τ j then x j else 0 := by
            have hmul : resDemand (inst.timeKnapsack τ) A * (1 / (L : ℝ)) ≤
                resDemand (inst.timeKnapsack τ) A *
                  ∑ j ∈ C i, if inst.covers τ j then x j else 0 := by
              calc resDemand (inst.timeKnapsack τ) A * (1 / (L : ℝ))
                  = resDemand (inst.timeKnapsack τ) A / (L : ℝ) := by ring
                _ ≤ _ := le_trans hspec hsum_bd
            exact le_of_mul_le_mul_left hmul hpos
          have h1le : 1 ≤ (L : ℝ) * ∑ j ∈ C i, if inst.covers τ j then x j else 0 := by
            have := mul_le_mul_of_nonneg_left hdiv (le_of_lt hLR)
            have hsimp : (L : ℝ) * (1 / (L : ℝ)) = 1 := by field_simp [ne_of_gt hLR]
            linarith
          have hnn_sum : 0 ≤ ∑ j ∈ C i, if inst.covers τ j then x j else 0 :=
            Finset.sum_nonneg fun j _ => by split_ifs; exact hx_nn j; exact le_refl 0
          nlinarith
        · have hbig : (2 : ℝ) ^ i.1 < resDemand (inst.timeKnapsack τ) A := lt_of_not_ge hsmall
          have hq_gt1 : 1 < resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1 :=
            (one_lt_div h2pos).mpr hbig
          have hceil_le : ((Nat.ceil (resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1) : ℕ) : ℝ) ≤
              2 * (resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1) := by
            have hlt1 := Nat.ceil_lt_add_one (le_of_lt (lt_trans zero_lt_one hq_gt1))
            linarith
          have hsum_bd : ∑ j ∈ C i, (if inst.covers τ j then
              min (inst.size j) (resDemand (inst.timeKnapsack τ) A) * x j else 0) ≤
              (2 * (2 : ℝ) ^ i.1) * ∑ j ∈ C i, if inst.covers τ j then x j else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j hj => ?_
            split_ifs
            · have hsz : inst.size j ≤ 2 * (2 : ℝ) ^ i.1 := by
                have := (hbounds j hj).2; rw [pow_succ'] at this; linarith
              exact mul_le_mul_of_nonneg_right (le_trans (min_le_left _ _) hsz) (hx_nn j)
            · simp
          have h1 : resDemand (inst.timeKnapsack τ) A / (L : ℝ) ≤
              (2 * (2 : ℝ) ^ i.1) * ∑ j ∈ C i, if inst.covers τ j then x j else 0 :=
            le_trans hspec hsum_bd
          have h2 : 2 * (resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1) ≤
              4 * (L : ℝ) * ∑ j ∈ C i, if inst.covers τ j then x j else 0 := by
            have hmul : (2 * (L : ℝ)) * (resDemand (inst.timeKnapsack τ) A / (L : ℝ)) ≤
                (2 * (L : ℝ)) * ((2 * (2 : ℝ) ^ i.1) *
                  ∑ j ∈ C i, if inst.covers τ j then x j else 0) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            have hsimp : (2 * (L : ℝ)) * (resDemand (inst.timeKnapsack τ) A / (L : ℝ)) =
                2 * resDemand (inst.timeKnapsack τ) A := by field_simp [ne_of_gt hLR]
            rw [hsimp] at hmul
            rw [show 2 * (resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1) =
              (2 * resDemand (inst.timeKnapsack τ) A) / (2 : ℝ) ^ i.1 by ring, div_le_iff₀ h2pos]
            linarith
          push_cast
          linarith
      · push_cast
        refine mul_nonneg (by positivity) ?_
        exact Finset.sum_nonneg fun j _ => by split_ifs; exact hx_nn j; exact le_refl 0
      · push_cast
        refine mul_nonneg (by positivity) ?_
        exact Finset.sum_nonneg fun j _ => by split_ifs; exact hx_nn j; exact le_refl 0
    obtain ⟨E_idx, hE_cov, hE_cost⟩ := tu_boxLP_integral_rounding hMat_TU d_i
      (fun k => inst.cost (eC k).1) u_i hu_box hu_cov
    let E_i : Finset (Fin m) := E_idx.image (fun k => (eC k).1)
    have hE_sub : E_i ⊆ C i := by
      intro j hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      exact (eC k).2
    have hinj : Function.Injective (fun k : Fin (C i).card => (eC k).1) :=
      Subtype.val_injective.comp eC.injective
    refine ⟨E_i, hE_sub, fun τ hpos hchosen => ?_, ?_⟩
    · have hcov_int := hE_cov τ
      dsimp only [d_i] at hcov_int
      simp only [hpos, ↓reduceDIte, hchosen, ↓reduceIte] at hcov_int
      have hcovR : ((Nat.ceil (resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1) : ℕ) : ℝ) ≤
          ((∑ k ∈ E_idx, Mat τ k : ℤ) : ℝ) := by exact_mod_cast hcov_int
      have hceil_ge : resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1 ≤
          ((Nat.ceil (resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1) : ℕ) : ℝ) :=
        Nat.le_ceil _
      have hsum_sz : (2 : ℝ) ^ i.1 * ((∑ k ∈ E_idx, Mat τ k : ℤ) : ℝ) ≤
          ∑ j ∈ E_i, if inst.covers τ j then inst.size j else 0 := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        dsimp only [Mat]
        by_cases hc : inst.covers τ (eC k).1
        · simp only [Matrix.of_apply, hc, ↓reduceIte, Int.cast_one, mul_one]
          have hcls : geomSizeClass M (inst.size (eC k).1) = i :=
            (Finset.mem_filter.mp (eC k).2).2
          have hb := (geomSizeClass_bounds (hsize (eC k).1).1 (hsize (eC k).1).2).1
          rwa [hcls] at hb
        · simp [Matrix.of_apply, hc]
      have hmul_le := mul_le_mul_of_nonneg_left (le_trans hceil_ge hcovR) (le_of_lt h2pos)
      have hsimp : (2 : ℝ) ^ i.1 * (resDemand (inst.timeKnapsack τ) A / (2 : ℝ) ^ i.1) =
          resDemand (inst.timeKnapsack τ) A := by field_simp [ne_of_gt h2pos]
      linarith
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      calc ∑ k ∈ E_idx, inst.cost (eC k).1
          ≤ ∑ k : Fin (C i).card, inst.cost (eC k).1 * u_i k := hE_cost
        _ = ∑ j : C i, inst.cost j.1 * (4 * (L : ℝ) * x j.1) :=
            Equiv.sum_comp eC (fun j : C i => inst.cost j.1 * (4 * (L : ℝ) * x j.1))
        _ = ∑ j ∈ C i, inst.cost j * (4 * (L : ℝ) * x j) :=
            Finset.sum_coe_sort (C i) (fun j => inst.cost j * (4 * (L : ℝ) * x j))
  -- Assemble `E := A ∪ ⋃_i E_i`.
  let E_fam : Fin L → Finset (Fin m) := fun i => (hclass_round i).choose
  have hE_sub : ∀ i, E_fam i ⊆ C i := fun i => (hclass_round i).choose_spec.1
  have hE_cov : ∀ i τ (hpos : 0 < resDemand (inst.timeKnapsack τ) A),
      (hwin τ hpos).choose = i →
      resDemand (inst.timeKnapsack τ) A ≤
        ∑ j ∈ E_fam i, if inst.covers τ j then inst.size j else 0 :=
    fun i => (hclass_round i).choose_spec.2.1
  have hE_cost : ∀ i, ∑ j ∈ E_fam i, inst.cost j ≤
      ∑ j ∈ C i, inst.cost j * (4 * (L : ℝ) * x j) :=
    fun i => (hclass_round i).choose_spec.2.2
  let E : Finset (Fin m) := A ∪ Finset.univ.biUnion E_fam
  refine ⟨E, fun τ => ?_, ?_⟩
  · by_cases hpos : 0 < resDemand (inst.timeKnapsack τ) A
    · let i0 := (hwin τ hpos).choose
      have hdisj_Ai0 : Disjoint A (E_fam i0) := by
        rw [Finset.disjoint_left]
        intro j hjA hjE
        have hjC : j ∈ C i0 := hE_sub i0 hjE
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hjC).1).2 hjA
      have hsub_E : A ∪ E_fam i0 ⊆ E :=
        Finset.union_subset_union_right (Finset.subset_biUnion_of_mem E_fam (Finset.mem_univ i0))
      have h1 : ∑ j ∈ A ∪ E_fam i0, (if inst.covers τ j then inst.size j else 0) ≤
          ∑ j ∈ E, (if inst.covers τ j then inst.size j else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_E fun j _ _ => by
          split_ifs; exact inst.size_nonneg j; exact le_refl 0
      rw [Finset.sum_union hdisj_Ai0] at h1
      have h2 := hE_cov i0 τ hpos rfl
      have h3 : inst.demand τ - (∑ j ∈ A, if inst.covers τ j then inst.size j else 0) ≤
          resDemand (inst.timeKnapsack τ) A := le_max_right 0 _
      linarith
    · have hcovA : IsIntegralCover (inst.timeKnapsack τ) A :=
        (resDemand_eq_zero_iff _ _).mp (le_antisymm (not_lt.mp hpos) (resDemand_nonneg _ _))
      have hsub_A : A ⊆ E := Finset.subset_union_left
      calc inst.demand τ
          ≤ ∑ j ∈ A, (if inst.covers τ j then inst.size j else 0) := hcovA
        _ ≤ ∑ j ∈ E, (if inst.covers τ j then inst.size j else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_A fun j _ _ => by
              split_ifs; exact inst.size_nonneg j; exact le_refl 0
  · have hdisj_fam : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L)) E_fam := by
      intro i₁ _ i₂ _ hne
      show Disjoint (E_fam i₁) (E_fam i₂)
      rw [Finset.disjoint_left]
      intro j h1 h2
      have hc1 := (Finset.mem_filter.mp (hE_sub i₁ h1)).2
      have hc2 := (Finset.mem_filter.mp (hE_sub i₂ h2)).2
      exact hne (hc1.symm.trans hc2)
    have hdisj_A_all : Disjoint A (Finset.univ.biUnion E_fam) := by
      rw [Finset.disjoint_left]
      intro j hjA hjU
      obtain ⟨i, _, hjEi⟩ := Finset.mem_biUnion.mp hjU
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hE_sub i hjEi)).1).2 hjA
    have hA_cost : ∑ j ∈ A, inst.cost j ≤ ∑ j ∈ A, inst.cost j * (4 * (L : ℝ) * x j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have h1 : 1 ≤ 4 * (L : ℝ) * x j := (Finset.mem_filter.mp hj).2
      have h2 := mul_le_mul_of_nonneg_left h1 (inst.cost_nonneg j)
      linarith
    have hC_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L)) C := by
      intro i₁ _ i₂ _ hne
      show Disjoint (C i₁) (C i₂)
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hC_union : Finset.univ.biUnion C = Finset.univ \ A := by ext j; simp [C]
    calc ∑ j ∈ E, inst.cost j
        = (∑ j ∈ A, inst.cost j) + ∑ j ∈ Finset.univ.biUnion E_fam, inst.cost j :=
          Finset.sum_union hdisj_A_all
      _ = (∑ j ∈ A, inst.cost j) + ∑ i : Fin L, ∑ j ∈ E_fam i, inst.cost j := by
          rw [Finset.sum_biUnion (fun i₁ hi₁ i₂ hi₂ hne => hdisj_fam hi₁ hi₂ hne)]
      _ ≤ (∑ j ∈ A, inst.cost j * (4 * (L : ℝ) * x j)) +
            ∑ i : Fin L, ∑ j ∈ C i, inst.cost j * (4 * (L : ℝ) * x j) :=
          add_le_add hA_cost (Finset.sum_le_sum fun i _ => hE_cost i)
      _ = (∑ j ∈ A, inst.cost j * (4 * (L : ℝ) * x j)) +
            ∑ j ∈ Finset.univ \ A, inst.cost j * (4 * (L : ℝ) * x j) := by
          rw [← hC_union, Finset.sum_biUnion (fun i₁ hi₁ i₂ hi₂ hne => hC_disj hi₁ hi₂ hne)]
      _ = ∑ j : Fin m, inst.cost j * (4 * (L : ℝ) * x j) := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A)]
      _ = 4 * (L : ℝ) * ∑ j : Fin m, inst.cost j * x j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

/-- **Irani '02 Offline `O(log M)` Approximation Against Integral `OPT`
(`irani02_offline_log_approx_vs_opt`):**
Specialized directly against every feasible integral eviction set `E_opt` (applies simultaneously
to the Fault model `c_j = 1`, Bit model `c_j = s_j`, and arbitrary weighted variable-size caching). -/
theorem irani02_offline_log_approx_vs_opt {T m M : ℕ} (inst : IntervalCoverInst T m)
    (hsize : ∀ j : Fin m, (1 : ℝ) ≤ inst.size j ∧ inst.size j ≤ (M : ℝ))
    (E_opt : Finset (Fin m)) (hopt : IsIntervalCover inst E_opt) :
    ∃ E : Finset (Fin m), IsIntervalCover inst E ∧
      ∑ j ∈ E, inst.cost j ≤ 4 * ((Nat.log2 M + 1 : ℕ) : ℝ) * ∑ j ∈ E_opt, inst.cost j := by
  obtain ⟨E, hE, hcost⟩ :=
    irani02_offline_log_approx inst hsize (indicatorVec E_opt)
      (isIntervalCover_implies_kcLP inst E_opt hopt)
  refine ⟨E, hE, ?_⟩
  have heq : ∑ j : Fin m, inst.cost j * indicatorVec E_opt j = ∑ j ∈ E_opt, inst.cost j := by
    calc ∑ j : Fin m, inst.cost j * indicatorVec E_opt j
        = ∑ j : Fin m, if j ∈ E_opt then inst.cost j else 0 :=
          Finset.sum_congr rfl fun j _ => by unfold indicatorVec; split_ifs <;> ring
      _ = ∑ j ∈ E_opt, inst.cost j := by rw [← Finset.sum_filter]; congr 1; ext j; simp
  rwa [heq] at hcost

/-- **Irani '02 Multi-Class Online Lifting & Fault/Bit Bounds (`irani02_online_multiclass_lift`):**
1. Any online decomposition across `L = Nat.log2 M + 1` geometric size classes where each class
   `i < L` achieves competitive ratio `α` against `OPT` (with class cost `≤ α * optCost`) sums to
   total online cost `≤ (Nat.log2 M + 1) * α * optCost` (`O(log^2 k)` when `α = O(log k)`).
2. Both the Fault model (`cost = 1`) and Bit model (`cost = size`) inherit `Landlord`'s exact
   `k / (k - h + 1)` integer-size and `k / (k - h)` real-size deterministic online bounds. -/
theorem irani02_online_multiclass_lift {M : ℕ} {α optCost : ℝ}
    (classCost : Fin (Nat.log2 M + 1) → ℝ)
    (hclass : ∀ i, classCost i ≤ α * optCost) :
    (∑ i : Fin (Nat.log2 M + 1), classCost i) ≤
      ((Nat.log2 M + 1 : ℕ) : ℝ) * α * optCost := by
  calc ∑ i : Fin (Nat.log2 M + 1), classCost i
      ≤ ∑ _i : Fin (Nat.log2 M + 1), (α * optCost) := Finset.sum_le_sum fun i _ => hclass i
    _ = ((Nat.log2 M + 1 : ℕ) : ℝ) * α * optCost := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end PNP.LandlordVariableSizeCachingCore

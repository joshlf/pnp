/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import PNP.UniversalRelationKRWLowerBound
import PNP.GKKRWHiddenMatchingQuantumCore
import PNP.RandomizedQueryAndCommCore
import PNP.BooleanHiddenHypermatchingAndMaxCutLBCore
import PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem
import PNP.AlgebrizationBarrier
import PNP.IK10MomentMethodChernoffCore

/-!
# Universal Relation One-Way Communication, `F_3` Sparse Sketches, & `O(min{n, t log^2(n/t)})` UB

This module lays the communication-complexity and linear-sketching foundations for Kapralov,
Nelson, Pachocki, Wang, Woodruff, and Yahyazadeh, *"Optimal Lower Bounds for Universal Relation,
and for Samplers and Finding Duplicates in Streams"* (*FOCS 2017*, `doi:10.1109/FOCS.2017.50`,
`https://arxiv.org/abs/1704.00633`):

1. **Generic One-Way Relational Protocols (`Section 1`):**
   - Generalizes one-way deterministic and public-coin randomized communication protocols
     (`OneWayDetRelProtocol`, `OneWayRandRelProtocol`, `UnifOneWayRandRelProtocol`) to arbitrary
     output types `Out : Type`, bridging cleanly to `GKKRWHiddenMatchingQuantumCore`,
     `DBIPWAdaptiveVsNonAdaptiveLBTheorem`, `RandomizedQueryAndCommCore.HasRandRelCCCost`, and
     `BooleanHiddenHypermatchingAndMaxCutLBCore.RandOnePassStreamAlgo`.
   - Proves `oneWayRandRel_approx_unif`, converting any real-weighted finite seed distribution
     `OneWayRandRelProtocol` into an explicit uniform-coin `UnifOneWayRandRelProtocol` with
     arbitrarily small error overhead `ε > 0` and identical message bit length `c`.
2. **Universal Relation Variants (`Section 2`):**
   - Defines `URRel`, `URSubsetRel`, `URSubsetSizeRel` (`supp(y) ⊂ supp(x)` with Bob optionally
     given `‖x‖₀`), `URKRel`, `URSubsetKRel`, and `URSubsetSizeKRel`, along with monotonicity
     reductions and the deterministic `UnivRelProm` bridge.
3. **Finite-Field Sparse Linear Sketch Existence (`Lemma 9` & `Corollary 4`, `Section 3`):**
   - Proves via finite counting over prime fields `IsPrimeModulus q` (including `q = 3` via
     `AlgebrizationBarrier.isPrimeModulus_3`) that whenever `C(n, 2k) * q^(2k) < q^m` (satisfied
     with `m = O(k log_q(q n / k))`), there exists `M : Fin m → Fin n → ZMod q` injective on
     `k`-sparse vectors (`knpw17_lemma9_sparse_sketch_exists`), together with a computable `Type 0`
     decoder `recoverKSparse` (`knpw17_corollary4_sparse_recovery`).
4. **Tight `O(min{n, t log^2(n/t)})` One-Way Protocol for `UR_k` (`Appendix A.1`, `Section 4`):**
   - Formalizes Bob's downward loop (`j = L, L-1, ..., 0`) over `L = ⌊log₂(n/k)⌋` hash levels in
     `F_3` (`alg10Protocol`), using the corrected `j ≥ j*` sparsity event `E`, union bound
     `Pr(¬E ∨ ¬F) ≤ Pr(¬E) + Pr(¬F)`, `‖a_j‖₀` notation, `j - j* + 1` geometric tail decay via
     `IK10MomentMethodChernoffCore`, and explicit `k' = max{k, ⌈4(ln(1/δ) + 2)⌉}` amplification
     with `n`-bit deterministic fallback (`knpw17_appendixA1_urK_ub`).
-/

set_option autoImplicit false

namespace PNP.KNPW17UniversalRelationSketchCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.AlgebrizationBarrier (IsPrimeModulus isPrimeModulus_3 zmod_one_ne_zero zmod_mul_eq_zero)
open PNP.IK10MomentMethodChernoffCore (ProbDist unifProbDist probEvent expect hitCount
  HasAllSubsetProdBound ik10_chernoff_kl_upper ik10_chernoff_kl_lower klDiv)

/-! ## Section 1: Generic One-Way Relational Protocols & Model Bridges -/

/-- A deterministic one-way communication protocol from Alice (`X`) to Bob (`Y → Out`) sending
a `c`-bit message. -/
structure OneWayDetRelProtocol (X Y Out : Type) (c : Nat) where
  -- Alice's encoding map into `c`-bit messages.
  alice : X → Fin (2 ^ c)
  -- Bob's decoding map producing an output in `Out`.
  bob : Fin (2 ^ c) → Y → Out

/-- A public-coin randomized one-way protocol over an arbitrary output type `Out` with finitely
many weighted seeds. -/
structure OneWayRandRelProtocol (X Y Out : Type) (c : Nat) where
  -- Number of public random seeds.
  seeds : Nat
  -- Probability weight of each seed.
  μ : Fin seeds → ℝ
  -- Nonnegativity of seed weights.
  μ_nonneg : ∀ r, 0 ≤ μ r
  -- Seed weights sum to `1`.
  μ_sum : ∑ r, μ r = 1
  -- Alice's message under each seed.
  alice : Fin seeds → X → Fin (2 ^ c)
  -- Bob's output under each seed.
  bob : Fin seeds → Fin (2 ^ c) → Y → Out

/-- A public-coin randomized one-way protocol using equiprobable uniform coins over `Fin numCoins`
(matching `DBIPWAdaptiveVsNonAdaptiveLBTheorem.OneWayRandProtocol`). -/
structure UnifOneWayRandRelProtocol (X Y Out : Type) where
  -- Number of equiprobable public random coins (`numCoins > 0`).
  numCoins : Nat
  -- Nonemptiness of the coin space.
  numCoins_pos : 0 < numCoins
  -- Number of bits in Alice's message.
  msgBits : Nat
  -- Alice's encoding map per coin.
  alice : Fin numCoins → X → Fin (2 ^ msgBits)
  -- Bob's decoding map per coin.
  bob : Fin numCoins → Fin (2 ^ msgBits) → Y → Out

/-- Probability that `P` outputs a valid answer satisfying `R x y` on inputs `(x, y)`. -/
noncomputable def OneWayRandRelProtocol.successProbRel {X Y Out : Type} {c : Nat}
    (P : OneWayRandRelProtocol X Y Out c) (R : X → Y → Out → Prop) (x : X) (y : Y) : ℝ :=
  by
    classical
    exact ∑ r, P.μ r * if R x y (P.bob r (P.alice r x) y) then 1 else 0

/-- Failure probability `1 - successProbRel` of `P` on relation `R` at `(x, y)`. -/
noncomputable def OneWayRandRelProtocol.failProbRel {X Y Out : Type} {c : Nat}
    (P : OneWayRandRelProtocol X Y Out c) (R : X → Y → Out → Prop) (x : X) (y : Y) : ℝ :=
  1 - P.successProbRel R x y

/-- `P` solves the promise relation `R` with worst-case error at most `δ`: for every valid
promise instance `(x, y)` (i.e., `∃ out, R x y out`), `1 - δ ≤ P.successProbRel R x y`. -/
def OneWayRandRelProtocol.SolvesRelWithError {X Y Out : Type} {c : Nat}
    (P : OneWayRandRelProtocol X Y Out c) (R : X → Y → Out → Prop) (δ : ℝ) : Prop :=
  ∀ x y, (∃ out, R x y out) → 1 - δ ≤ P.successProbRel R x y

/-- `c`-bit public-coin one-way relational communication complexity `R^{->,pub}_δ(R) ≤ c`. -/
def HasOneWayRandRelCost {X Y Out : Type} (R : X → Y → Out → Prop) (c : Nat) (δ : ℝ) : Prop :=
  ∃ P : OneWayRandRelProtocol X Y Out c, P.SolvesRelWithError R δ

/-- Probability that a uniform-coin protocol `P` outputs a valid answer for `R` at `(x, y)`. -/
noncomputable def UnifOneWayRandRelProtocol.successProbRel {X Y Out : Type}
    (P : UnifOneWayRandRelProtocol X Y Out) (R : X → Y → Out → Prop) (x : X) (y : Y) : ℝ :=
  by
    classical
    exact ((Finset.univ.filter fun r : Fin P.numCoins =>
      R x y (P.bob r (P.alice r x) y)).card : ℝ) / (P.numCoins : ℝ)

/-- Uniform-coin solvability predicate with error at most `δ`. -/
def UnifOneWayRandRelProtocol.SolvesRelWithError {X Y Out : Type}
    (P : UnifOneWayRandRelProtocol X Y Out) (R : X → Y → Out → Prop) (δ : ℝ) : Prop :=
  ∀ x y, (∃ out, R x y out) → 1 - δ ≤ P.successProbRel R x y

/-- `c`-bit uniform-coin one-way relational communication complexity predicate. -/
def HasUnifOneWayRandRelCost {X Y Out : Type} (R : X → Y → Out → Prop) (c : Nat) (δ : ℝ) : Prop :=
  ∃ P : UnifOneWayRandRelProtocol X Y Out, P.msgBits ≤ c ∧ P.SolvesRelWithError R δ

/-- Convert a deterministic protocol `OneWayDetRelProtocol` into a single-seed randomized one. -/
def OneWayDetRelProtocol.toRand {X Y Out : Type} {c : Nat}
    (P : OneWayDetRelProtocol X Y Out c) : OneWayRandRelProtocol X Y Out c where
  seeds := 1
  μ := fun _ => 1
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  alice := fun _ => P.alice
  bob := fun _ => P.bob

/-- A deterministic protocol solving `R` everywhere yields a `0`-error randomized protocol. -/
theorem OneWayDetRelProtocol.toRand_solves {X Y Out : Type} {c : Nat}
    (P : OneWayDetRelProtocol X Y Out c) (R : X → Y → Out → Prop)
    (hP : ∀ x y, (∃ out, R x y out) → R x y (P.bob (P.alice x) y)) :
    P.toRand.SolvesRelWithError R 0 := by
  classical
  intro x y hex
  unfold OneWayRandRelProtocol.successProbRel OneWayDetRelProtocol.toRand
  simp [hP x y hex]

/-- Embed a uniform-coin protocol into `OneWayRandRelProtocol` preserving cost and probability. -/
noncomputable def UnifOneWayRandRelProtocol.toRand {X Y Out : Type}
    (P : UnifOneWayRandRelProtocol X Y Out) : OneWayRandRelProtocol X Y Out P.msgBits where
  seeds := P.numCoins
  μ := fun _ => (P.numCoins : ℝ)⁻¹
  μ_nonneg := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  μ_sum := by
    have hp : (P.numCoins : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.numCoins_pos.ne'
    simp [Finset.sum_const, nsmul_eq_mul, hp]
  alice := P.alice
  bob := P.bob

/-- `UnifOneWayRandRelProtocol.toRand` preserves `successProbRel` identically. -/
theorem UnifOneWayRandRelProtocol.toRand_successProbRel {X Y Out : Type}
    (P : UnifOneWayRandRelProtocol X Y Out) (R : X → Y → Out → Prop) (x : X) (y : Y) :
    P.toRand.successProbRel R x y = P.successProbRel R x y := by
  classical
  unfold OneWayRandRelProtocol.successProbRel UnifOneWayRandRelProtocol.successProbRel toRand
  dsimp only
  rw [← Finset.mul_sum, div_eq_inv_mul]
  congr 1
  rw [Finset.sum_boole]

/-- Any uniform-coin `c`-bit protocol induces a `HasOneWayRandRelCost` bound. -/
theorem hasUnifOneWay_to_hasOneWayRand {X Y Out : Type} {R : X → Y → Out → Prop}
    {c : Nat} {δ : ℝ} (hU : HasUnifOneWayRandRelCost R c δ) :
    HasOneWayRandRelCost R c δ := by
  rcases hU with ⟨P, hbits, hsol⟩
  refine ⟨{
    seeds := P.numCoins
    μ := fun _ => (P.numCoins : ℝ)⁻¹
    μ_nonneg := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    μ_sum := by
      have hp : (P.numCoins : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.numCoins_pos.ne'
      simp [Finset.sum_const, nsmul_eq_mul, hp]
    alice := fun r x => Fin.castLE (Nat.pow_le_pow_right (by decide) hbits) (P.alice r x)
    bob := fun r msg y =>
      if h : msg.1 < 2 ^ P.msgBits then P.bob r ⟨msg.1, h⟩ y
      else P.bob r ⟨0, pow_pos (by decide) _⟩ y }, ?_⟩
  · classical
    intro x y hex
    have hs := hsol x y hex
    rw [← P.toRand_successProbRel] at hs
    refine le_trans hs (le_of_eq ?_)
    unfold OneWayRandRelProtocol.successProbRel UnifOneWayRandRelProtocol.toRand
    refine Finset.sum_congr rfl fun r _ => ?_
    have hlt : (P.alice r x).1 < 2 ^ P.msgBits := (P.alice r x).isLt
    simp only [Fin.val_castLE, hlt, ↓reduceDIte, Fin.eta]

/-- Approximate any real-weighted `OneWayRandRelProtocol` by a uniform-coin
`UnifOneWayRandRelProtocol` with identical message length `c` and error increase `≤ ε`. -/
theorem oneWayRandRel_approx_unif {X Y Out : Type} {R : X → Y → Out → Prop}
    {c : Nat} {δ ε : ℝ} (hε : 0 < ε) (hR : HasOneWayRandRelCost R c δ) :
    HasUnifOneWayRandRelCost R c (δ + ε) := by
  classical
  rcases hR with ⟨P, hsol⟩
  have hseeds_pos : 0 < P.seeds := by
    by_contra h0
    have hempty : IsEmpty (Fin P.seeds) := ⟨fun r => h0 (Nat.lt_of_le_of_lt (Nat.zero_le r.1) r.isLt)⟩
    have hsum := P.μ_sum
    simp at hsum
  let M : Nat := Nat.ceil ((2 * (P.seeds : ℝ)) / ε) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_real : (2 * (P.seeds : ℝ)) / ε ≤ (M : ℝ) := by
    have hceil := Nat.le_ceil ((2 * (P.seeds : ℝ)) / ε)
    have h1 : (Nat.ceil ((2 * (P.seeds : ℝ)) / ε) : ℝ) ≤ (M : ℝ) := by
      dsimp only [M]
      exact_mod_cast Nat.le_succ (Nat.ceil ((2 * (P.seeds : ℝ)) / ε))
    exact le_trans hceil h1
  have h2seeds_M : (2 * (P.seeds : ℝ)) / (M : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by exact_mod_cast hM_pos)]
    rw [div_le_iff₀ hε] at hM_real
    linarith
  let a : Fin P.seeds → Nat := fun r => Nat.floor ((M : ℝ) * P.μ r)
  have ha_le : ∀ r, (a r : ℝ) ≤ (M : ℝ) * P.μ r := fun r =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (P.μ_nonneg r))
  have ha_lt : ∀ r, (M : ℝ) * P.μ r < (a r : ℝ) + 1 := fun r => Nat.lt_floor_add_one _
  have hsum_a_le : ∑ r : Fin P.seeds, a r ≤ M := by
    have hr : ((∑ r : Fin P.seeds, a r : Nat) : ℝ) ≤ (M : ℝ) := by
      calc
        ((∑ r : Fin P.seeds, a r : Nat) : ℝ)
            = ∑ r : Fin P.seeds, (a r : ℝ) := by push_cast; rfl
        _ ≤ ∑ r : Fin P.seeds, (M : ℝ) * P.μ r := Finset.sum_le_sum fun r _ => ha_le r
        _ = (M : ℝ) * ∑ r : Fin P.seeds, P.μ r := (Finset.mul_sum _ _ _).symm
        _ = (M : ℝ) := by rw [P.μ_sum, mul_one]
    exact_mod_cast hr
  let rem : Nat := M - ∑ r : Fin P.seeds, a r
  let r0 : Fin P.seeds := ⟨0, hseeds_pos⟩
  let b : Fin P.seeds → Nat := fun r => if r = r0 then a r + rem else a r
  have hsum_b : ∑ r : Fin P.seeds, b r = M := by
    have hsplit : ∑ r : Fin P.seeds, b r = rem + ∑ r : Fin P.seeds, a r := by
      have h1 : ∑ r : Fin P.seeds, b r =
          (∑ r : Fin P.seeds, a r) + ∑ r : Fin P.seeds, (if r = r0 then rem else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [b]; split_ifs <;> omega
      rw [h1]
      simp [add_comm]
    rw [hsplit]
    exact Nat.sub_add_cancel hsum_a_le
  let Coins := Σ r : Fin P.seeds, Fin (b r)
  have hcardCoins : Fintype.card Coins = M := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact hsum_b
  let eqC : Fin M ≃ Coins := ((Fintype.equivFin Coins).trans (Fin.castOrderIso hcardCoins).toEquiv).symm
  let U : UnifOneWayRandRelProtocol X Y Out :=
    { numCoins := M
      numCoins_pos := hM_pos
      msgBits := c
      alice := fun k x => P.alice (eqC k).1 x
      bob := fun k msg y => P.bob (eqC k).1 msg y }
  refine ⟨U, le_rfl, fun x y hex => ?_⟩
  have hP := hsol x y hex
  let ind : Fin P.seeds → ℝ := fun r => if R x y (P.bob r (P.alice r x) y) then 1 else 0
  have hind_01 : ∀ r, 0 ≤ ind r ∧ ind r ≤ 1 := fun r => by
    dsimp only [ind]; split_ifs <;> norm_num
  have hU_eq : U.successProbRel R x y = ∑ r : Fin P.seeds, ((b r : ℝ) / (M : ℝ)) * ind r := by
    unfold UnifOneWayRandRelProtocol.successProbRel
    have hcnt : ((Finset.univ.filter fun k : Fin M => R x y (U.bob k (U.alice k x) y)).card : ℝ) =
        ∑ r : Fin P.seeds, (b r : ℝ) * ind r := by
      have hsum_k : ((Finset.univ.filter fun k : Fin M => R x y (U.bob k (U.alice k x) y)).card : ℝ) =
          ∑ k : Fin M, ind (eqC k).1 := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [U, ind]; split_ifs <;> simp
      rw [hsum_k]
      have hbi := Fintype.sum_equiv eqC (fun k => ind (eqC k).1) (fun p => ind p.1) (fun _ => rfl)
      rw [hbi, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun r _ => ?_
      change (∑ _y : Fin (b r), ind r) = (b r : ℝ) * ind r
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hcnt, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hdiff : P.successProbRel R x y - U.successProbRel R x y ≤
      ∑ r : Fin P.seeds, |P.μ r - (b r : ℝ) / (M : ℝ)| := by
    rw [hU_eq]
    unfold OneWayRandRelProtocol.successProbRel
    change (∑ r : Fin P.seeds, P.μ r * ind r) - ∑ r : Fin P.seeds, (b r : ℝ) / (M : ℝ) * ind r ≤ _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← sub_mul]
    have h1 := le_abs_self ((P.μ r - (b r : ℝ) / (M : ℝ)) * ind r)
    rw [abs_mul, abs_of_nonneg (hind_01 r).1] at h1
    exact le_trans h1 (mul_le_of_le_one_right (abs_nonneg _) (hind_01 r).2)
  have hL1 : ∑ r : Fin P.seeds, |P.μ r - (b r : ℝ) / (M : ℝ)| ≤ ε := by
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hnon0 : ∀ r : Fin P.seeds, r ≠ r0 → |P.μ r - (b r : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
      intro r hr
      have hb : b r = a r := by dsimp only [b]; simp [hr]
      rw [hb]
      have hlow : 0 ≤ P.μ r - (a r : ℝ) / (M : ℝ) := by
        rw [sub_nonneg, div_le_iff₀ hM_pos_r, mul_comm]; exact ha_le r
      have hhi : P.μ r - (a r : ℝ) / (M : ℝ) < 1 / (M : ℝ) := by
        have hmul : P.μ r * (M : ℝ) < (a r : ℝ) + 1 := by rw [mul_comm]; exact ha_lt r
        have hdiv := div_lt_div_of_pos_right hmul hM_pos_r
        rw [mul_div_cancel_right₀ _ hM_pos_r.ne', add_div] at hdiv
        linarith
      rw [abs_of_nonneg hlow]; exact hhi.le
    have hr0_eq : (b r0 : ℝ) / (M : ℝ) - P.μ r0 =
        ∑ r ∈ (Finset.univ : Finset (Fin P.seeds)).erase r0, (P.μ r - (a r : ℝ) / (M : ℝ)) := by
      have hsum_all : ∑ r : Fin P.seeds, (P.μ r - (b r : ℝ) / (M : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, P.μ_sum, ← Finset.sum_div]
        have hb_cast : (∑ r : Fin P.seeds, (b r : ℝ)) = (M : ℝ) := by exact_mod_cast hsum_b
        rw [hb_cast, div_self hM_pos_r.ne', sub_self]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)] at hsum_all
      have hcongr : ∑ r ∈ (Finset.univ : Finset (Fin P.seeds)).erase r0, (P.μ r - (b r : ℝ) / (M : ℝ)) =
          ∑ r ∈ (Finset.univ : Finset (Fin P.seeds)).erase r0, (P.μ r - (a r : ℝ) / (M : ℝ)) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : r ≠ r0 := (Finset.mem_erase.mp hr).1
        dsimp only [b]; simp [hne]
      rw [hcongr] at hsum_all
      linarith
    have hr0_bd : |P.μ r0 - (b r0 : ℝ) / (M : ℝ)| ≤ ((P.seeds : ℝ) - 1) / (M : ℝ) := by
      rw [abs_sub_comm, hr0_eq]
      have hnn : 0 ≤ ∑ r ∈ (Finset.univ : Finset (Fin P.seeds)).erase r0, (P.μ r - (a r : ℝ) / (M : ℝ)) :=
        Finset.sum_nonneg fun r _ => by
          rw [sub_nonneg, div_le_iff₀ hM_pos_r, mul_comm]; exact ha_le r
      rw [abs_of_nonneg hnn]
      calc
        ∑ r ∈ (Finset.univ : Finset (Fin P.seeds)).erase r0, (P.μ r - (a r : ℝ) / (M : ℝ))
            ≤ ∑ _r ∈ (Finset.univ : Finset (Fin P.seeds)).erase r0, (1 : ℝ) / (M : ℝ) := by
              refine Finset.sum_le_sum fun r _ => ?_
              have hmul : P.μ r * (M : ℝ) < (a r : ℝ) + 1 := by rw [mul_comm]; exact ha_lt r
              have hdiv := div_lt_div_of_pos_right hmul hM_pos_r
              rw [mul_div_cancel_right₀ _ hM_pos_r.ne', add_div] at hdiv
              linarith
        _ = ((P.seeds - 1 : Nat) : ℝ) * (1 / (M : ℝ)) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r0),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((P.seeds : ℝ) - 1) / (M : ℝ) := by
              rw [Nat.cast_sub hseeds_pos, Nat.cast_one, mul_one_div]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
    have hrest : ∑ r ∈ (Finset.univ : Finset (Fin P.seeds)).erase r0, |P.μ r - (b r : ℝ) / (M : ℝ)| ≤
        ((P.seeds : ℝ) - 1) / (M : ℝ) := by
      calc
        ∑ r ∈ (Finset.univ : Finset (Fin P.seeds)).erase r0, |P.μ r - (b r : ℝ) / (M : ℝ)|
            ≤ ∑ _r ∈ (Finset.univ : Finset (Fin P.seeds)).erase r0, (1 : ℝ) / (M : ℝ) :=
              Finset.sum_le_sum fun r hr => hnon0 r (Finset.mem_erase.mp hr).1
        _ = ((P.seeds : ℝ) - 1) / (M : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r0),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_sub hseeds_pos, Nat.cast_one, mul_one_div]
    have hsum_le : ((P.seeds : ℝ) - 1) / (M : ℝ) + ((P.seeds : ℝ) - 1) / (M : ℝ) ≤
        2 * (P.seeds : ℝ) / (M : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hM_pos_r.le
    exact le_trans (add_le_add hr0_bd hrest) (le_trans hsum_le h2seeds_M)
  linarith

/-- Relational success probability of a randomized single-pass streaming algorithm on stream `σ`
for predicate `V : Out → Prop`. -/
noncomputable def RandOnePassStreamAlgo.successProbPred {Item Out : Type} {S : Nat}
    (A : PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.RandOnePassStreamAlgo Item Out S)
    (σ : List Item) (V : Out → Prop) : ℝ := by
  classical
  exact ∑ r, if V ((A.algo r).eval σ) then A.μ r else 0

/-- Generalization of `onePassStream_to_oneWayRand` to arbitrary output type `Out : Type`. -/
theorem onePassStream_to_oneWayRandRel {X Y Item Out : Type} {S : Nat}
    (A : PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.RandOnePassStreamAlgo Item Out S)
    (streamA : X → List Item) (streamB : Y → List Item)
    (R : X → Y → Out → Prop) {δ : ℝ}
    (hA : ∀ x y, (∃ out, R x y out) →
      1 - δ ≤ RandOnePassStreamAlgo.successProbPred A (streamA x ++ streamB y) (R x y)) :
    HasOneWayRandRelCost R S δ := by
  classical
  refine ⟨⟨A.seeds, A.μ, A.μ_nonneg, A.μ_sum,
    fun r x => (A.algo r).runFrom (A.algo r).init (streamA x),
    fun r msg y => (A.algo r).decode ((A.algo r).runFrom msg (streamB y))⟩, ?_⟩
  intro x y hex
  have hs := hA x y hex
  refine le_trans hs (le_of_eq ?_)
  unfold RandOnePassStreamAlgo.successProbPred OneWayRandRelProtocol.successProbRel
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only
  change (if R x y ((A.algo r).decode ((A.algo r).runFrom (A.algo r).init (streamA x ++ streamB y)))
      then A.μ r else 0) =
    A.μ r * if R x y ((A.algo r).decode
      ((A.algo r).runFrom ((A.algo r).runFrom (A.algo r).init (streamA x)) (streamB y)))
      then 1 else 0
  rw [PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.OnePassStreamAlgo.runFrom_append]
  split_ifs <;> ring

/-- Embed a `DBIPW.OneWayRandProtocol` into `UnifOneWayRandRelProtocol` identically. -/
def dbipwToUnifOneWay {X Y Out : Type}
    (P : PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem.OneWayRandProtocol X Y Out) :
    UnifOneWayRandRelProtocol X Y Out where
  numCoins := P.numCoins
  numCoins_pos := P.numCoins_pos
  msgBits := P.msgBits
  alice := P.alice
  bob := P.bob

/-- Convert a Boolean `GKKRW.OneWayRandProtocol` solving `promise : X → Y → Bool → Prop` into
a `OneWayRandRelProtocol` solving `promise` with cost `c` and error `δ`. -/
theorem gkkrw_to_oneWayRandRel_bool {X Y : Type} (promise : X → Y → Bool → Prop)
    {c : Nat} {δ : ℝ}
    (hG : PNP.GKKRWHiddenMatchingQuantumCore.HasRandOneWayCost promise c δ) :
    HasOneWayRandRelCost promise c δ := by
  classical
  rcases hG with ⟨P, hsol⟩
  refine ⟨⟨P.seeds, P.μ, P.μ_nonneg, P.μ_sum, P.alice, P.bob⟩, ?_⟩
  intro x y ⟨b', hb'⟩
  have hs := hsol x y b' hb'
  refine le_trans hs ?_
  unfold PNP.GKKRWHiddenMatchingQuantumCore.OneWayRandProtocol.successProb
    OneWayRandRelProtocol.successProbRel
  refine Finset.sum_le_sum fun r _ => ?_
  dsimp only
  by_cases heq : P.bob r (P.alice r x) y = b'
  · simp [heq, hb']
  · simp only [heq, ↓reduceIte]
    split_ifs
    · simpa using P.μ_nonneg r
    · exact le_rfl

/-- Helper constructing a `DetCommProtocol` where Alice transmits `k` bits of `msg x` LSB-first
and continues with `cont (msg x)`. -/
def aliceSendBitsDet {X Y Out : Type} :
    (k : Nat) → (X → Nat) → (Nat → PNP.DeterministicQueryLiftingCore.DetCommProtocol X Y Out) →
      PNP.DeterministicQueryLiftingCore.DetCommProtocol X Y Out
  | 0, _, cont => cont 0
  | k + 1, msg, cont =>
      .alice (fun x => msg x % 2 == 1)
        (aliceSendBitsDet k (fun x => msg x / 2) (fun acc => cont (2 * acc)))
        (aliceSendBitsDet k (fun x => msg x / 2) (fun acc => cont (2 * acc + 1)))

/-- Communication cost of `aliceSendBitsDet` is at most `k` plus the maximum cost of `cont`. -/
theorem aliceSendBitsDet_ccCost_le {X Y Out : Type} :
    ∀ (k : Nat) (msg : X → Nat)
      (cont : Nat → PNP.DeterministicQueryLiftingCore.DetCommProtocol X Y Out) (d : Nat),
      (∀ v, (cont v).ccCost ≤ d) →
      (aliceSendBitsDet k msg cont).ccCost ≤ k + d
  | 0, _, cont, d, hd => by simpa [aliceSendBitsDet] using hd 0
  | k + 1, msg, cont, d, hd => by
      dsimp only [aliceSendBitsDet, PNP.DeterministicQueryLiftingCore.DetCommProtocol.ccCost]
      have h0 := aliceSendBitsDet_ccCost_le k (fun x => msg x / 2) (fun acc => cont (2 * acc)) d
        (fun _ => hd _)
      have h1 := aliceSendBitsDet_ccCost_le k (fun x => msg x / 2) (fun acc => cont (2 * acc + 1)) d
        (fun _ => hd _)
      have hm := max_le h0 h1
      omega

/-- Exact evaluation of `aliceSendBitsDet` when `msg x < 2 ^ k`. -/
theorem aliceSendBitsDet_eval {X Y Out : Type} :
    ∀ (k : Nat) (msg : X → Nat)
      (cont : Nat → PNP.DeterministicQueryLiftingCore.DetCommProtocol X Y Out)
      (x : X) (y : Y), msg x < 2 ^ k →
      (aliceSendBitsDet k msg cont).eval x y = (cont (msg x)).eval x y
  | 0, msg, cont, x, y, hlt => by
      have hm0 : msg x = 0 := Nat.lt_one_iff.mp hlt
      simp [aliceSendBitsDet, hm0]
  | k + 1, msg, cont, x, y, hlt => by
      dsimp only [aliceSendBitsDet, PNP.DeterministicQueryLiftingCore.DetCommProtocol.eval]
      have hdiv : msg x / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hlt
        omega
      by_cases hmod : msg x % 2 = 1
      · have hb : (msg x % 2 == 1) = true := by simp [hmod]
        simp only [hb, ↓reduceIte]
        rw [aliceSendBitsDet_eval k (fun x => msg x / 2) (fun acc => cont (2 * acc + 1)) x y hdiv]
        have hrec : 2 * (msg x / 2) + 1 = msg x := by omega
        rw [hrec]
      · have hmod0 : msg x % 2 = 0 := by omega
        have hb : (msg x % 2 == 1) = false := by simp [hmod0]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [aliceSendBitsDet_eval k (fun x => msg x / 2) (fun acc => cont (2 * acc)) x y hdiv]
        have hrec : 2 * (msg x / 2) = msg x := by omega
        rw [hrec]

/-- Helper constructing a `DetCommProtocol` where Bob transmits `k` bits of `val y` LSB-first
and continues with `cont (val y)`. -/
def bobSendBitsDet {X Y Out : Type} :
    (k : Nat) → (Y → Nat) → (Nat → PNP.DeterministicQueryLiftingCore.DetCommProtocol X Y Out) →
      PNP.DeterministicQueryLiftingCore.DetCommProtocol X Y Out
  | 0, _, cont => cont 0
  | k + 1, val, cont =>
      .bob (fun y => val y % 2 == 1)
        (bobSendBitsDet k (fun y => val y / 2) (fun acc => cont (2 * acc)))
        (bobSendBitsDet k (fun y => val y / 2) (fun acc => cont (2 * acc + 1)))

/-- Communication cost of `bobSendBitsDet` is at most `k` plus the maximum cost of `cont`. -/
theorem bobSendBitsDet_ccCost_le {X Y Out : Type} :
    ∀ (k : Nat) (val : Y → Nat)
      (cont : Nat → PNP.DeterministicQueryLiftingCore.DetCommProtocol X Y Out) (d : Nat),
      (∀ v, (cont v).ccCost ≤ d) →
      (bobSendBitsDet k val cont).ccCost ≤ k + d
  | 0, _, cont, d, hd => by simpa [bobSendBitsDet] using hd 0
  | k + 1, val, cont, d, hd => by
      dsimp only [bobSendBitsDet, PNP.DeterministicQueryLiftingCore.DetCommProtocol.ccCost]
      have h0 := bobSendBitsDet_ccCost_le k (fun y => val y / 2) (fun acc => cont (2 * acc)) d
        (fun _ => hd _)
      have h1 := bobSendBitsDet_ccCost_le k (fun y => val y / 2) (fun acc => cont (2 * acc + 1)) d
        (fun _ => hd _)
      have hm := max_le h0 h1
      omega

/-- Exact evaluation of `bobSendBitsDet` when `val y < 2 ^ k`. -/
theorem bobSendBitsDet_eval {X Y Out : Type} :
    ∀ (k : Nat) (val : Y → Nat)
      (cont : Nat → PNP.DeterministicQueryLiftingCore.DetCommProtocol X Y Out)
      (x : X) (y : Y), val y < 2 ^ k →
      (bobSendBitsDet k val cont).eval x y = (cont (val y)).eval x y
  | 0, val, cont, x, y, hlt => by
      have hv0 : val y = 0 := Nat.lt_one_iff.mp hlt
      simp [bobSendBitsDet, hv0]
  | k + 1, val, cont, x, y, hlt => by
      dsimp only [bobSendBitsDet, PNP.DeterministicQueryLiftingCore.DetCommProtocol.eval]
      have hdiv : val y / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hlt
        omega
      by_cases hmod : val y % 2 = 1
      · have hb : (val y % 2 == 1) = true := by simp [hmod]
        simp only [hb, ↓reduceIte]
        rw [bobSendBitsDet_eval k (fun y => val y / 2) (fun acc => cont (2 * acc + 1)) x y hdiv]
        have hrec : 2 * (val y / 2) + 1 = val y := by omega
        rw [hrec]
      · have hmod0 : val y % 2 = 0 := by omega
        have hb : (val y % 2 == 1) = false := by simp [hmod0]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [bobSendBitsDet_eval k (fun y => val y / 2) (fun acc => cont (2 * acc)) x y hdiv]
        have hrec : 2 * (val y / 2) = val y := by omega
        rw [hrec]

/-- Convert a `c`-bit `OneWayRandRelProtocol` over a finite nonempty output type `Out` into a
two-party `HasRandRelCCCost` bound of cost `c + Nat.clog 2 (Fintype.card Out)`. -/
theorem oneWayRandRel_to_randComm {X Y Out : Type} [Fintype Out] [Nonempty Out]
    (R : X → Y → Out → Prop) {c : Nat} {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : HasOneWayRandRelCost R c δ) :
    PNP.RandomizedQueryAndCommCore.HasRandRelCCCost
      (fun x y out => (∃ o, R x y o) → R x y out) δ
      (c + Nat.clog 2 (Fintype.card Out)) := by
  classical
  rcases h1 with ⟨P, hsol⟩
  let eqOut : Out ≃ Fin (Fintype.card Out) := Fintype.equivFin Out
  let bOut := Nat.clog 2 (Fintype.card Out)
  let detOf : Fin P.seeds →
      PNP.DeterministicQueryLiftingCore.DetCommProtocol X Y Out := fun r =>
    aliceSendBitsDet c (fun x => (P.alice r x).1) fun msg =>
      bobSendBitsDet bOut
        (fun y =>
          if h : msg < 2 ^ c then (eqOut (P.bob r ⟨msg, h⟩ y)).1 else 0)
        fun code =>
          if h : code < Fintype.card Out then .leaf (eqOut.symm ⟨code, h⟩)
          else .leaf (Classical.arbitrary Out)
  have hdet_cost : ∀ r, (detOf r).ccCost ≤ c + bOut := fun r => by
    refine aliceSendBitsDet_ccCost_le c _ _ bOut fun msg => ?_
    exact bobSendBitsDet_ccCost_le bOut _ _ 0 fun code => by
      split_ifs <;> simp [PNP.DeterministicQueryLiftingCore.DetCommProtocol.ccCost]
  have hdet_eval : ∀ r x y, (detOf r).eval x y = P.bob r (P.alice r x) y := by
    intro r x y
    dsimp only [detOf]
    rw [aliceSendBitsDet_eval c _ _ x y (P.alice r x).isLt]
    have hlt1 : (P.alice r x).1 < 2 ^ c := (P.alice r x).isLt
    have hcode_lt :
        (if h : (P.alice r x).1 < 2 ^ c then
          (eqOut (P.bob r ⟨(P.alice r x).1, h⟩ y)).1 else 0) < 2 ^ bOut := by
      simp only [hlt1, ↓reduceDIte]
      exact lt_of_lt_of_le (eqOut (P.bob r _ y)).isLt (Nat.le_pow_clog (by decide) _)
    rw [bobSendBitsDet_eval bOut _ _ x y hcode_lt]
    simp only [hlt1, ↓reduceDIte, Fin.eta]
    have hcard_lt : (eqOut (P.bob r (P.alice r x) y)).1 < Fintype.card Out :=
      (eqOut (P.bob r (P.alice r x) y)).isLt
    simp [hcard_lt, PNP.DeterministicQueryLiftingCore.DetCommProtocol.eval]
  let RC : PNP.RandomizedQueryAndCommCore.RandCommProtocol X Y Out :=
    { entries := (List.finRange P.seeds).map fun r => (P.μ r, detOf r)
      nonneg := by
        intro e he
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp he
        exact P.μ_nonneg r
      sum_one := by
        rw [List.map_map]
        change ((List.finRange P.seeds).map P.μ).sum = 1
        rw [← List.ofFn_eq_map, List.sum_ofFn]
        exact P.μ_sum }
  refine ⟨RC, ?_, ?_⟩
  · refine PNP.RandomizedQueryAndCommCore.RandCommProtocol.cost_le_of_all _ _ fun e he => ?_
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp he
    exact hdet_cost r
  · intro x y
    by_cases hex : ∃ o, R x y o
    · have hs := hsol x y hex
      unfold PNP.RandomizedQueryAndCommCore.RandCommProtocol.relErrProb
        PNP.RandomizedQueryAndCommCore.FinDist.expect
      dsimp only [RC]
      rw [List.map_map]
      have hsum_eq :
          ((List.finRange P.seeds).map (fun r => P.μ r *
              if R x y (P.bob r (P.alice r x) y) then (0 : ℝ) else 1)).sum =
          ∑ r : Fin P.seeds, P.μ r * if R x y (P.bob r (P.alice r x) y) then 0 else 1 := by
        rw [← List.ofFn_eq_map, List.sum_ofFn]
      have h_rhs : ((List.finRange P.seeds).map (fun r => P.μ r *
            if R x y (P.bob r (P.alice r x) y) then (0 : ℝ) else 1)).sum ≤ δ := by
        rw [hsum_eq]
        have hcompl :
            (∑ r : Fin P.seeds, P.μ r * if R x y (P.bob r (P.alice r x) y) then (0 : ℝ) else 1) =
            1 - P.successProbRel R x y := by
          unfold OneWayRandRelProtocol.successProbRel
          rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
          calc
            ∑ r : Fin P.seeds,
                ((P.μ r * if R x y (P.bob r (P.alice r x) y) then (0 : ℝ) else 1) +
                 (P.μ r * if R x y (P.bob r (P.alice r x) y) then (1 : ℝ) else 0))
                = ∑ r : Fin P.seeds, P.μ r := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  split_ifs <;> ring
            _ = 1 := P.μ_sum
        rw [hcompl]
        linarith
      refine le_trans (le_of_eq ?_) h_rhs
      congr 1
      refine List.map_congr_left fun r _ => ?_
      dsimp only [Function.comp_apply]
      rw [hdet_eval]
      by_cases hr : R x y (P.bob r (P.alice r x) y)
      · simp [hex, hr]
      · simp [hex, hr]
    · unfold PNP.RandomizedQueryAndCommCore.RandCommProtocol.relErrProb
        PNP.RandomizedQueryAndCommCore.FinDist.expect
      dsimp only [RC]
      rw [List.map_map]
      have h_rhs : ((List.finRange P.seeds).map fun _ => (0 : ℝ)).sum ≤ δ := by simp [hδ]
      refine le_trans (le_of_eq ?_) h_rhs
      congr 1
      refine List.map_congr_left fun r _ => ?_
      dsimp only [Function.comp_apply]
      simp [hex]

/-! ## Section 2: Universal Relation Variants & Deterministic Bridges -/

/-- Support `Finset` of a Boolean assignment `x : Assignment n`. -/
def suppSet {n : Nat} (x : Assignment n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

/-- Differing coordinates `Finset` between `x` and `y : Assignment n`. -/
def diffSet {n : Nat} (x y : Assignment n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ y i

/-- Characterization of `suppSet` membership. -/
theorem mem_suppSet {n : Nat} {x : Assignment n} {i : Fin n} :
    i ∈ suppSet x ↔ x i = true := by
  simp [suppSet]

/-- Characterization of `diffSet` membership. -/
theorem mem_diffSet {n : Nat} {x y : Assignment n} {i : Fin n} :
    i ∈ diffSet x y ↔ x i ≠ y i := by
  simp [diffSet]

/-- When `suppSet y ⊆ suppSet x`, `diffSet x y = suppSet x \ suppSet y`. -/
theorem diffSet_eq_sdiff_of_subset {n : Nat} {x y : Assignment n} (hsub : suppSet y ⊆ suppSet x) :
    diffSet x y = suppSet x \ suppSet y := by
  ext i
  simp only [mem_diffSet, Finset.mem_sdiff, mem_suppSet]
  constructor
  · intro hne
    by_cases hy : y i = true
    · exact absurd (mem_suppSet.mp (hsub (mem_suppSet.mpr hy))) fun hx => hne (hx.trans hy.symm)
    · have hyf : y i = false := Bool.eq_false_iff.mpr hy
      have hxt : x i = true := by cases hx : x i <;> simp_all
      exact ⟨hxt, by simp [hyf]⟩
  · rintro ⟨hx, hy⟩ heq
    exact hy (heq ▸ hx)

/-- Strict support subset `suppSet y ⊂ suppSet x` implies `x ≠ y`. -/
theorem ne_of_suppSet_ssubset {n : Nat} {x y : Assignment n} (h : suppSet y ⊂ suppSet x) :
    x ≠ y := by
  intro heq
  subst heq
  exact ssubset_irrefl _ h

/-- Indicator assignment `1_S : Assignment n` of a finite subset `S : Finset (Fin n)`. -/
def indAssign {n : Nat} (S : Finset (Fin n)) : Assignment n :=
  fun i => decide (i ∈ S)

/-- `suppSet (indAssign S) = S`. -/
theorem suppSet_indAssign {n : Nat} (S : Finset (Fin n)) :
    suppSet (indAssign S) = S := by
  ext i
  simp [suppSet, indAssign]

/-- `indAssign` recovers `x` from `suppSet x`. -/
theorem indAssign_suppSet {n : Nat} (x : Assignment n) :
    indAssign (suppSet x) = x := by
  funext i
  simp only [indAssign, suppSet, Finset.mem_filter, Finset.mem_univ, true_and]
  cases x i <;> decide

/-- Promise Universal Relation `UR_n`: given `x ≠ y`, output any index `i` with `x i ≠ y i`. -/
def URRel (n : Nat) (x y : Assignment n) (i : Fin n) : Prop :=
  x ≠ y ∧ x i ≠ y i

/-- Subset-promise Universal Relation `UR^⊂_n`: given `supp(y) ⊂ supp(x)`, output `i ∈ supp(x) \ supp(y)`. -/
def URSubsetRel (n : Nat) (x y : Assignment n) (i : Fin n) : Prop :=
  suppSet y ⊂ suppSet x ∧ x i = true ∧ y i = false

/-- Subset-promise Universal Relation `UR^⊂_n` where Bob also receives `‖x‖₀ = (suppSet x).card`. -/
def URSubsetSizeRel (n : Nat) (x : Assignment n) (ym : Assignment n × Nat) (i : Fin n) : Prop :=
  (suppSet ym.1 ⊂ suppSet x ∧ ym.2 = (suppSet x).card) ∧ x i = true ∧ ym.1 i = false

/-- `k`-witness Universal Relation `UR_{k,n}`: given `x ≠ y`, output `min(k, ‖x - y‖₀)` differing
indices. -/
def URKRel (n k : Nat) (x y : Assignment n) (S : Finset (Fin n)) : Prop :=
  x ≠ y ∧ S ⊆ diffSet x y ∧ S.card = min k (diffSet x y).card

/-- `k`-witness subset-promise Universal Relation `UR^⊂_{k,n}`. -/
def URSubsetKRel (n k : Nat) (x y : Assignment n) (S : Finset (Fin n)) : Prop :=
  suppSet y ⊂ suppSet x ∧ S ⊆ diffSet x y ∧ S.card = min k (diffSet x y).card

/-- `k`-witness subset-promise Universal Relation `UR^⊂_{k,n}` with Bob knowing `‖x‖₀`. -/
def URSubsetSizeKRel (n k : Nat) (x : Assignment n) (ym : Assignment n × Nat)
    (S : Finset (Fin n)) : Prop :=
  (suppSet ym.1 ⊂ suppSet x ∧ ym.2 = (suppSet x).card) ∧
    S ⊆ diffSet x ym.1 ∧ S.card = min k (diffSet x ym.1).card

/-- Every `URSubsetRel n` valid pair `(x, y)` satisfies `URRel n x y i`. -/
theorem urRel_of_urSubsetRel {n : Nat} {x y : Assignment n} {i : Fin n}
    (h : URSubsetRel n x y i) : URRel n x y i :=
  ⟨ne_of_suppSet_ssubset h.1, by simp [h.2.1, h.2.2]⟩

/-- Any randomized protocol solving `URRel n` also solves `URSubsetRel n` in the same bits and error. -/
theorem urRel_reduces_to_urSubset {n c : Nat} {δ : ℝ}
    (h : HasOneWayRandRelCost (URRel n) c δ) :
    HasOneWayRandRelCost (URSubsetRel n) c δ := by
  classical
  rcases h with ⟨P, hsol⟩
  refine ⟨P, fun x y ⟨i, hi⟩ => ?_⟩
  have hex : ∃ o, URRel n x y o := ⟨i, urRel_of_urSubsetRel hi⟩
  refine le_trans (hsol x y hex) ?_
  unfold OneWayRandRelProtocol.successProbRel
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    refine ⟨hi.1, ?_⟩
    have hx : x (P.bob r (P.alice r x) y) ≠ y (P.bob r (P.alice r x) y) := h1.2
    by_cases hy : y (P.bob r (P.alice r x) y) = true
    · exact absurd (mem_suppSet.mp (hi.1.1 (mem_suppSet.mpr hy))) (by simp_all)
    · have hyf : y (P.bob r (P.alice r x) y) = false := Bool.eq_false_iff.mpr hy
      have hxt : x (P.bob r (P.alice r x) y) = true := by
        cases hxv : x (P.bob r (P.alice r x) y) <;> simp_all
      exact ⟨hxt, hyf⟩
  · simpa using P.μ_nonneg r
  · exact le_rfl

/-- Any randomized protocol solving `URSubsetRel n` also solves `URSubsetSizeRel n` (ignoring `m`). -/
theorem urSubset_reduces_to_urSubsetSize {n c : Nat} {δ : ℝ}
    (h : HasOneWayRandRelCost (URSubsetRel n) c δ) :
    HasOneWayRandRelCost (URSubsetSizeRel n) c δ := by
  classical
  rcases h with ⟨P, hsol⟩
  refine ⟨⟨P.seeds, P.μ, P.μ_nonneg, P.μ_sum, P.alice, fun r msg ym => P.bob r msg ym.1⟩, ?_⟩
  intro x ym ⟨i, hi⟩
  have hex : ∃ o, URSubsetRel n x ym.1 o := ⟨i, hi.1.1, hi.2⟩
  refine le_trans (hsol x ym.1 hex) ?_
  unfold OneWayRandRelProtocol.successProbRel
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨hi.1, h1.2⟩ h2
  · simpa using P.μ_nonneg r
  · exact le_rfl

/-- Any `URKRel n 1` protocol (`0 < n`) solves `URRel n` with the same cost and error. -/
theorem urK1_reduces_to_urRel {n c : Nat} (hn : 0 < n) {δ : ℝ}
    (h : HasOneWayRandRelCost (URKRel n 1) c δ) :
    HasOneWayRandRelCost (URRel n) c δ := by
  classical
  rcases h with ⟨P, hsol⟩
  let dflt : Fin n := ⟨0, hn⟩
  refine ⟨⟨P.seeds, P.μ, P.μ_nonneg, P.μ_sum, P.alice, fun r msg y =>
    ((P.bob r msg y).toList.head?.getD dflt)⟩, ?_⟩
  intro x y ⟨i, hne, hid⟩
  have hex : ∃ S, URKRel n 1 x y S :=
    ⟨{i}, hne, by simp [mem_diffSet, hid], by
      have hpos : 0 < (diffSet x y).card := Finset.card_pos.mpr ⟨i, mem_diffSet.mpr hid⟩
      simp [Nat.min_eq_left hpos]⟩
  refine le_trans (hsol x y hex) ?_
  unfold OneWayRandRelProtocol.successProbRel
  refine Finset.sum_le_sum fun r _ => ?_
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    refine ⟨hne, ?_⟩
    have hpos : 0 < (diffSet x y).card := Finset.card_pos.mpr ⟨i, mem_diffSet.mpr hid⟩
    have hcard1 : (P.bob r (P.alice r x) y).card = 1 := by
      rw [h1.2.2, Nat.min_eq_left hpos]
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (P.bob r (P.alice r x) y).card)
    have hmem_l : j ∈ (P.bob r (P.alice r x) y).toList := Finset.mem_toList.mpr hj
    cases hl : (P.bob r (P.alice r x) y).toList with
    | nil => rw [hl] at hmem_l; simp at hmem_l
    | cons a rest =>
        have ha_mem : a ∈ P.bob r (P.alice r x) y := by
          rw [← Finset.mem_toList, hl]; exact List.mem_cons_self
        have ha_diff := mem_diffSet.mp (h1.2.1 ha_mem)
        simpa [hl] using ha_diff
  · simpa using P.μ_nonneg r
  · exact le_rfl

/-- Any `URKRel n k` protocol solves `URSubsetKRel n k` (and `URSubsetSizeKRel n k`). -/
theorem urK_reduces_to_urSubsetK {n k c : Nat} {δ : ℝ}
    (h : HasOneWayRandRelCost (URKRel n k) c δ) :
    HasOneWayRandRelCost (URSubsetKRel n k) c δ ∧
    HasOneWayRandRelCost (URSubsetSizeKRel n k) c δ := by
  classical
  rcases h with ⟨P, hsol⟩
  have hsub : HasOneWayRandRelCost (URSubsetKRel n k) c δ := by
    refine ⟨P, fun x y ⟨S, hS⟩ => ?_⟩
    have hex : ∃ S', URKRel n k x y S' := ⟨S, ne_of_suppSet_ssubset hS.1, hS.2⟩
    refine le_trans (hsol x y hex) ?_
    unfold OneWayRandRelProtocol.successProbRel
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨hS.1, h1.2⟩ h2
    · simpa using P.μ_nonneg r
    · exact le_rfl
  refine ⟨hsub, ?_⟩
  rcases hsub with ⟨Q, hQ⟩
  refine ⟨⟨Q.seeds, Q.μ, Q.μ_nonneg, Q.μ_sum, Q.alice, fun r msg ym => Q.bob r msg ym.1⟩, ?_⟩
  intro x ym ⟨S, hS⟩
  have hex : ∃ S', URSubsetKRel n k x ym.1 S' := ⟨S, hS.1.1, hS.2⟩
  refine le_trans (hQ x ym.1 hex) ?_
  unfold OneWayRandRelProtocol.successProbRel
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨hS.1, h1.2⟩ h2
  · simpa using Q.μ_nonneg r
  · exact le_rfl

/-- Bridge to `UniversalRelationKRWLowerBound.SolvesUnivRelProm`: any deterministic `c`-bit
one-way protocol for `URRel n` (`0 < n`) yields a two-party `CommProtocol` solving
`SolvesUnivRelProm` with depth `≤ c + Nat.clog 2 n`, forcing `n - 1 ≤ c + Nat.clog 2 n`. -/
theorem urRel_det_to_univRelProm_depth_lb {n c : Nat} (hn : 0 < n)
    (P : OneWayDetRelProtocol (Assignment n) (Assignment n) (Fin n) c)
    (hP : ∀ x y : Assignment n, x ≠ y → x (P.bob (P.alice x) y) ≠ y (P.bob (P.alice x) y)) :
    n - 1 ≤ c + Nat.clog 2 n := by
  let dflt : Fin n := ⟨0, hn⟩
  let bOut := Nat.clog 2 n
  let prot : PNP.KRWBlockCompositionCore.CommProtocol
      (Assignment n) (Assignment n) (Fin n) :=
    PNP.UniversalRelationKRWLowerBound.aliceSendBits c (fun x => (P.alice x).1) fun msg =>
      PNP.UniversalRelationKRWLowerBound.bobSendBits bOut
        (fun y => if h : msg < 2 ^ c then (P.bob ⟨msg, h⟩ y).1 else 0)
        fun code => if h : code < n then .leaf ⟨code, h⟩ else .leaf dflt
  have hdep : prot.depth ≤ c + bOut := by
    refine PNP.UniversalRelationKRWLowerBound.aliceSendBits_depth_le c _ _ bOut fun msg => ?_
    exact PNP.UniversalRelationKRWLowerBound.bobSendBits_depth_le bOut _ _ 0 fun code => by
      split_ifs <;> simp [PNP.KRWBlockCompositionCore.CommProtocol.depth]
  have hsol : PNP.UniversalRelationKRWLowerBound.SolvesUnivRelProm prot := by
    intro x y hne
    dsimp only [prot]
    rw [PNP.UniversalRelationKRWLowerBound.aliceSendBits_run c _ _ x y (P.alice x).isLt]
    have hlt1 : (P.alice x).1 < 2 ^ c := (P.alice x).isLt
    have hcode_lt : (if h : (P.alice x).1 < 2 ^ c then
        (P.bob ⟨(P.alice x).1, h⟩ y).1 else 0) < 2 ^ bOut := by
      simp only [hlt1, ↓reduceDIte]
      exact lt_of_lt_of_le (P.bob _ y).isLt (Nat.le_pow_clog (by decide) _)
    rw [PNP.UniversalRelationKRWLowerBound.bobSendBits_run bOut _ _ x y hcode_lt]
    simp only [hlt1, ↓reduceDIte, Fin.eta]
    have hlt_n : (P.bob (P.alice x) y).1 < n := (P.bob (P.alice x) y).isLt
    simp only [hlt_n, ↓reduceDIte, PNP.KRWBlockCompositionCore.CommProtocol.run]
    exact hP x y hne
  exact le_trans (PNP.UniversalRelationKRWLowerBound.univRelProm_depth_lb hn prot hsol) hdep

/-! ## Section 3: Finite-Field Sparse Linear Sketch Existence (`Lemma 9` & `Corollary 4`) -/

/-- Support of a vector `v : Fin n → ZMod q`. -/
def zmodSupport {n q : Nat} (v : Fin n → ZMod q) : Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter fun i => v i ≠ 0

/-- Hamming weight `‖v‖₀` of `v : Fin n → ZMod q`. -/
def zmodHammingWeight {n q : Nat} (v : Fin n → ZMod q) : Nat :=
  (zmodSupport v).card

/-- Matrix-vector multiplication `M * v` over `ZMod q`. -/
def zmodMatVecMul {m n q : Nat} (M : Fin m → Fin n → ZMod q) (v : Fin n → ZMod q) :
    Fin m → ZMod q :=
  fun r => ∑ j : Fin n, M r j * v j

/-- Linearity of `zmodMatVecMul` under subtraction. -/
theorem zmodMatVecMul_sub {m n q : Nat} (M : Fin m → Fin n → ZMod q)
    (w w' : Fin n → ZMod q) :
    zmodMatVecMul M w - zmodMatVecMul M w' = zmodMatVecMul M (w - w') := by
  funext r
  dsimp only [Pi.sub_apply, zmodMatVecMul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Triangle inequality for `zmodHammingWeight` under subtraction: `‖w - w'‖₀ ≤ ‖w‖₀ + ‖w'‖₀`. -/
theorem zmodHammingWeight_sub_le {n q : Nat} (w w' : Fin n → ZMod q) :
    zmodHammingWeight (w - w') ≤ zmodHammingWeight w + zmodHammingWeight w' := by
  classical
  have hsub : zmodSupport (w - w') ⊆ zmodSupport w ∪ zmodSupport w' := by
    intro i hi
    have hne : w i - w' i ≠ 0 := by simpa [zmodSupport] using hi
    by_cases hw : w i = 0
    · by_cases hw' : w' i = 0
      · exact absurd (by simp [hw, hw']) hne
      · exact Finset.mem_union_right _ (by simpa [zmodSupport] using hw')
    · exact Finset.mem_union_left _ (by simpa [zmodSupport] using hw)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Cardinality of `ZMod q` equals `q` whenever `[NeZero q]`. -/
theorem card_zmod_of_pos {q : Nat} [NeZero q] : Fintype.card (ZMod q) = q :=
  ZMod.card q

/-- Every `v : Fin n → ZMod q` with `zmodHammingWeight v ≤ r` (`r ≤ n`) is covered by some
size-`r` coordinate subset `S`, bounding the number of `r`-sparse vectors by `C(n, r) * q ^ r`. -/
theorem card_sparse_zmod_le {n q r : Nat} [NeZero q] (hr : r ≤ n) :
    (Finset.univ.filter fun v : Fin n → ZMod q => zmodHammingWeight v ≤ r).card ≤
      Nat.choose n r * q ^ r := by
  classical
  let subs := (Finset.univ : Finset (Fin n)).powersetCard r
  let fiber : Finset (Fin n) → Finset (Fin n → ZMod q) := fun S =>
    Finset.univ.filter fun v => zmodSupport v ⊆ S
  have hcov : (Finset.univ.filter fun v : Fin n → ZMod q => zmodHammingWeight v ≤ r) ⊆
      subs.biUnion fiber := by
    intro v hv
    have hw : (zmodSupport v).card ≤ r := (Finset.mem_filter.mp hv).2
    have hsub_u : zmodSupport v ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    have hcomp_card : (Finset.univ \ zmodSupport v).card = n - (zmodSupport v).card := by
      rw [Finset.card_sdiff_of_subset hsub_u, Finset.card_univ, Fintype.card_fin]
    have hneed : r - (zmodSupport v).card ≤ (Finset.univ \ zmodSupport v).card := by omega
    obtain ⟨U, hU_sub, hU_card⟩ :=
      Finset.exists_subset_card_eq hneed
    have hdisj : Disjoint (zmodSupport v) U :=
      Finset.disjoint_left.mpr fun _ hi hU => (Finset.mem_sdiff.mp (hU_sub hU)).2 hi
    let S := zmodSupport v ∪ U
    have hS_card : S.card = r := by
      dsimp only [S]
      rw [Finset.card_union_of_disjoint hdisj, hU_card]
      omega
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩⟩
  have hfiber_le : ∀ S ∈ subs, (fiber S).card ≤ q ^ r := by
    intro S hS
    have hS_card : S.card = r := (Finset.mem_powersetCard.mp hS).2
    have hinj : ∀ v₁ ∈ (fiber S : Set (Fin n → ZMod q)),
        ∀ v₂ ∈ (fiber S : Set (Fin n → ZMod q)),
        (fun i : S => v₁ i.1) = (fun i : S => v₂ i.1) → v₁ = v₂ := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hs1 : zmodSupport v₁ ⊆ S := (Finset.mem_filter.mp hv₁).2
      have hs2 : zmodSupport v₂ ⊆ S := (Finset.mem_filter.mp hv₂).2
      funext i
      by_cases hi : i ∈ S
      · exact congrFun heq ⟨i, hi⟩
      · have hv10 : v₁ i = 0 := by
          by_contra hnzv
          exact hi (hs1 (by simpa [zmodSupport] using hnzv))
        have hv20 : v₂ i = 0 := by
          by_contra hnzv
          exact hi (hs2 (by simpa [zmodSupport] using hnzv))
        exact hv10.trans hv20.symm
    have hcard_le : (fiber S).card ≤ Fintype.card (S → ZMod q) :=
      Finset.card_le_card_of_injOn (fun v (i : S) => v i.1) (fun _ _ => Finset.mem_univ _) hinj
    have hcard_rhs : Fintype.card (S → ZMod q) = q ^ r := by
      rw [Fintype.card_fun, Fintype.card_coe, hS_card, card_zmod_of_pos]
    exact hcard_le.trans_eq hcard_rhs
  calc
    (Finset.univ.filter fun v : Fin n → ZMod q => zmodHammingWeight v ≤ r).card
        ≤ (subs.biUnion fiber).card := Finset.card_le_card hcov
    _ ≤ ∑ S ∈ subs, (fiber S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ subs, q ^ r := Finset.sum_le_sum hfiber_le
    _ = subs.card * q ^ r := by simp
    _ = Nat.choose n r * q ^ r := by simp [subs]

/-- For prime modulus `IsPrimeModulus q` and any nonzero `v : Fin n → ZMod q`, the number of
matrices `M : Fin m → Fin n → ZMod q` with `zmodMatVecMul M v = 0` equals `(q ^ (n - 1)) ^ m`. -/
theorem card_mat_mul_eq_zero {m n q : Nat} [NeZero q] (hq : IsPrimeModulus q)
    (v : Fin n → ZMod q) (hv : v ≠ 0) :
    (Finset.univ.filter fun M : Fin m → Fin n → ZMod q =>
      zmodMatVecMul M v = 0).card = (q ^ (n - 1)) ^ m := by
  classical
  have hne : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  rcases hne with ⟨i₀, hi₀⟩
  have hmul_inj : Function.Injective (fun a : ZMod q => a * v i₀) := by
    intro a b hab
    dsimp only at hab
    have hsub : (a - b) * v i₀ = 0 := by rw [sub_mul, hab, sub_self]
    rcases zmod_mul_eq_zero hq (a - b) (v i₀) hsub with h0 | h1
    · exact sub_eq_zero.mp h0
    · exact absurd h1 hi₀
  have hmul_bij : Function.Bijective (fun a : ZMod q => a * v i₀) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hmul_inj, rfl⟩
  let invMul : ZMod q → ZMod q := Function.surjInv hmul_bij.2
  have hinv_spec : ∀ c : ZMod q, invMul c * v i₀ = c := Function.surjInv_eq hmul_bij.2
  let E := Finset.univ.erase i₀
  have hE_card : E.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  let rowKer : Finset (Fin n → ZMod q) :=
    Finset.univ.filter fun row => ∑ j : Fin n, row j * v j = 0
  let lift : (E → ZMod q) → (Fin n → ZMod q) := fun rest j =>
    if h : j = i₀ then invMul (-(∑ k : E, rest k * v k.1))
    else rest ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
  have hrow_card : rowKer.card = q ^ (n - 1) := by
    have hbij : Finset.card rowKer = Finset.card (Finset.univ : Finset (E → ZMod q)) := by
      refine Finset.card_bij (fun row _ k => row k.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r1 hr1 r2 hr2 heq
        have hs1 : ∑ j : Fin n, r1 j * v j = 0 := (Finset.mem_filter.mp hr1).2
        have hs2 : ∑ j : Fin n, r2 j * v j = 0 := (Finset.mem_filter.mp hr2).2
        have hsum_e : (∑ j ∈ E, r1 j * v j) = (∑ j ∈ E, r2 j * v j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have h12 := congrFun heq ⟨j, hj⟩
          rw [h12]
        rw [← Finset.add_sum_erase Finset.univ (fun j => r1 j * v j) (Finset.mem_univ i₀)] at hs1
        rw [← Finset.add_sum_erase Finset.univ (fun j => r2 j * v j) (Finset.mem_univ i₀)] at hs2
        have hi₀_eq : r1 i₀ = r2 i₀ := hmul_inj (by
          change r1 i₀ * v i₀ = r2 i₀ * v i₀
          linear_combination hs1 - hs2 - hsum_e)
        funext j
        by_cases hj : j = i₀
        · subst hj; exact hi₀_eq
        · exact congrFun heq ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
      · intro rest _
        refine ⟨lift rest, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          have hi₀_val : lift rest i₀ = invMul (-(∑ k : E, rest k * v k.1)) := by
            dsimp only [lift]; simp
          have hsum_e : ∑ j ∈ E, lift rest j * v j = ∑ k : E, rest k * v k.1 := by
            rw [← Finset.sum_attach E (fun j => lift rest j * v j)]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hne_k : k.1 ≠ i₀ := (Finset.mem_erase.mp k.2).1
            dsimp only [lift]
            simp [hne_k]
          rw [hi₀_val, hinv_spec, hsum_e, neg_add_cancel]
        · funext k
          have hne_k : k.1 ≠ i₀ := (Finset.mem_erase.mp k.2).1
          dsimp only [lift]
          simp [hne_k]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hE_card, card_zmod_of_pos]
  have hmat_eq : (Finset.univ.filter fun M : Fin m → Fin n → ZMod q => zmodMatVecMul M v = 0).card =
      (Finset.univ.filter fun _M : Fin m → rowKer => True).card := by
    refine Finset.card_bij
      (fun M hM r => ⟨M r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hz := congrFun (Finset.mem_filter.mp hM).2 r
        simpa [zmodMatVecMul] using hz⟩⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
    · intro M₁ _ M₂ _ heq
      funext r
      exact congrArg Subtype.val (congrFun heq r)
    · intro f _
      refine ⟨fun r => (f r).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun r => ?_⟩, ?_⟩
      · exact (Finset.mem_filter.mp (f r).2).2
      · funext r; exact Subtype.ext rfl
  rw [hmat_eq]
  simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, hrow_card]

/-- Helper bound: `r ^ r ≤ 3 ^ r * r!` for all `r : Nat`. -/
theorem pow_le_three_pow_mul_factorial : ∀ r : Nat, r ^ r ≤ 3 ^ r * Nat.factorial r
  | 0 => by simp
  | r + 1 => by
      by_cases hr : r = 0
      · subst hr; simp
      · have hpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
        have hexp : ((r + 1 : ℝ) / (r : ℝ)) ^ r ≤ 3 := by
          have h1 : (r + 1 : ℝ) / (r : ℝ) = 1 + 1 / (r : ℝ) := by field_simp [hpos.ne']
          have h2 : 1 + 1 / (r : ℝ) ≤ Real.exp (1 / (r : ℝ)) := by
            simpa [add_comm] using Real.add_one_le_exp (1 / (r : ℝ))
          have hpow : (1 + 1 / (r : ℝ)) ^ r ≤ (Real.exp (1 / (r : ℝ))) ^ r :=
            pow_le_pow_left₀ (by positivity) h2 r
          have heq : (Real.exp (1 / (r : ℝ))) ^ r = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; congr 1; field_simp [hpos.ne']
          rw [h1]
          exact le_trans hpow (le_trans heq.le (le_trans Real.exp_one_lt_d9.le (by norm_num)))
        have hnat_step : (r + 1) ^ r ≤ 3 * r ^ r := by
          have hr_real : ((r + 1 : Nat) : ℝ) ^ r ≤ 3 * (r : ℝ) ^ r := by
            have := mul_le_mul_of_nonneg_right hexp (pow_nonneg hpos.le r)
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero r hpos.ne')] at this
            simpa [Nat.cast_add, Nat.cast_one] using this
          exact_mod_cast hr_real
        have ih := pow_le_three_pow_mul_factorial r
        calc
          (r + 1) ^ (r + 1) = (r + 1) * (r + 1) ^ r := by rw [pow_succ']
          _ ≤ (r + 1) * (3 * r ^ r) := Nat.mul_le_mul_left (r + 1) hnat_step
          _ ≤ (r + 1) * (3 * (3 ^ r * Nat.factorial r)) :=
              Nat.mul_le_mul_left (r + 1) (Nat.mul_le_mul_left 3 ih)
          _ = 3 ^ (r + 1) * Nat.factorial (r + 1) := by
              rw [Nat.factorial_succ, pow_succ]; ring

/-- Explicit binomial bound: for `1 ≤ r` and `2 ≤ q`,
`Nat.choose n r * q ^ r ≤ q ^ (r * Nat.clog q (q * (3 * n / r + 1)))`. -/
theorem choose_mul_pow_le_clog {n q r : Nat} (hq : 2 ≤ q) (hr : 1 ≤ r) :
    Nat.choose n r * q ^ r ≤ q ^ (r * Nat.clog q (q * (3 * n / r + 1))) := by
  have h1 : Nat.choose n r * r ^ r ≤ (3 * n) ^ r := by
    have hdesc : Nat.choose n r * Nat.factorial r ≤ n ^ r := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n r
    have hfac := pow_le_three_pow_mul_factorial r
    calc
      Nat.choose n r * r ^ r ≤ Nat.choose n r * (3 ^ r * Nat.factorial r) :=
          Nat.mul_le_mul_left _ hfac
      _ = 3 ^ r * (Nat.choose n r * Nat.factorial r) := by ring
      _ ≤ 3 ^ r * n ^ r := Nat.mul_le_mul_left _ hdesc
      _ = (3 * n) ^ r := (mul_pow 3 n r).symm
  have hdiv_le : 3 * n ≤ (3 * n / r + 1) * r := by
    have h := Nat.div_add_mod (3 * n) r
    have hm : (3 * n) % r < r := Nat.mod_lt _ hr
    rw [mul_comm r (3 * n / r)] at h
    nlinarith
  have h2 : Nat.choose n r * r ^ r ≤ (3 * n / r + 1) ^ r * r ^ r :=
    le_trans h1 (le_trans (Nat.pow_le_pow_left hdiv_le r) (le_of_eq (mul_pow _ r r)))
  have hchoose_le : Nat.choose n r ≤ (3 * n / r + 1) ^ r :=
    Nat.le_of_mul_le_mul_right h2 (pow_pos hr r)
  have hclog : q * (3 * n / r + 1) ≤ q ^ Nat.clog q (q * (3 * n / r + 1)) :=
    Nat.le_pow_clog (by omega) _
  calc
    Nat.choose n r * q ^ r ≤ (3 * n / r + 1) ^ r * q ^ r := Nat.mul_le_mul_right _ hchoose_le
    _ = (q * (3 * n / r + 1)) ^ r := by rw [← mul_pow, mul_comm]
    _ ≤ (q ^ Nat.clog q (q * (3 * n / r + 1))) ^ r := Nat.pow_le_pow_left hclog r
    _ = q ^ (r * Nat.clog q (q * (3 * n / r + 1))) := by rw [← pow_mul, mul_comm]

/-- **KNPW17 Lemma 9 (`lem:sparse-recov`):** For any prime field modulus `IsPrimeModulus q`,
integers `1 ≤ k`, `2 * k ≤ n`, and `m` satisfying `Nat.choose n (2 * k) * q ^ (2 * k) ≤ q ^ m`
(fulfilled with `m = 2 * k * Nat.clog q (q * (3 * n / (2 * k) + 1))`), there exists a matrix
`M : Fin m → Fin n → ZMod q` separating all distinct `k`-sparse vectors (`M w ≠ M w'`). -/
theorem knpw17_lemma9_sparse_sketch_exists {n m k q : Nat} (hq : IsPrimeModulus q)
    (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (hm : Nat.choose n (2 * k) * q ^ (2 * k) ≤ q ^ m) :
    ∃ M : Fin m → Fin n → ZMod q,
      ∀ w w' : Fin n → ZMod q,
        zmodHammingWeight w ≤ k → zmodHammingWeight w' ≤ k → w ≠ w' →
        zmodMatVecMul M w ≠ zmodMatVecMul M w' := by
  classical
  have hq1 : 1 ≤ q := by have := hq.1; omega
  have hnz : NeZero q := ⟨by omega⟩
  let allSparse : Finset (Fin n → ZMod q) :=
    Finset.univ.filter fun v : Fin n → ZMod q => zmodHammingWeight v ≤ 2 * k
  let V : Finset (Fin n → ZMod q) := allSparse.erase 0
  let bad : (Fin n → ZMod q) → Finset (Fin m → Fin n → ZMod q) := fun v =>
    Finset.univ.filter fun M : Fin m → Fin n → ZMod q => zmodMatVecMul M v = 0
  have h0_mem : (0 : Fin n → ZMod q) ∈ allSparse := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [zmodHammingWeight, zmodSupport]
  have hV_card : V.card < Nat.choose n (2 * k) * q ^ (2 * k) := by
    have hle : allSparse.card ≤ Nat.choose n (2 * k) * q ^ (2 * k) :=
      card_sparse_zmod_le (n := n) (q := q) (r := 2 * k) hkn
    have hpos : 0 < allSparse.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
    have herase : V.card = allSparse.card - 1 := Finset.card_erase_of_mem h0_mem
    omega
  have hbad_lt : (V.biUnion bad).card < Fintype.card (Fin m → Fin n → ZMod q) := by
    have h1 : (V.biUnion bad).card ≤ ∑ v ∈ V, (bad v).card := Finset.card_biUnion_le
    have h2 : ∑ v ∈ V, (bad v).card = V.card * (q ^ (n - 1)) ^ m := by
      have hterm : ∀ v ∈ V, (bad v).card = (q ^ (n - 1)) ^ m := fun v hv =>
        card_mat_mul_eq_zero hq v (Finset.mem_erase.mp hv).1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hpow_pos : 0 < (q ^ (n - 1)) ^ m := pow_pos (pow_pos (by omega) _) m
    have hmul_lt : V.card * (q ^ (n - 1)) ^ m < q ^ m * (q ^ (n - 1)) ^ m :=
      Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hV_card hm) hpow_pos
    have hcard_all : Fintype.card (Fin m → Fin n → ZMod q) = q ^ m * (q ^ (n - 1)) ^ m := by
      simp only [Fintype.card_fun, Fintype.card_fin, card_zmod_of_pos, ← pow_mul, ← pow_add]
      congr 1
      have hn1 : 1 ≤ n := by omega
      calc
        n * m = (1 + (n - 1)) * m := by congr 1; omega
        _ = m + (n - 1) * m := by rw [Nat.add_mul, one_mul]
    rw [hcard_all]
    exact lt_of_le_of_lt (h1.trans_eq h2) hmul_lt
  have hgood_nonempty : ((Finset.univ : Finset (Fin m → Fin n → ZMod q)) \ V.biUnion bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq
    have hsub : (Finset.univ : Finset (Fin m → Fin n → ZMod q)) ⊆ V.biUnion bad :=
      Finset.sdiff_eq_empty_iff_subset.mp heq
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    exact absurd hle (not_le_of_gt hbad_lt)
  obtain ⟨M, hM⟩ := hgood_nonempty
  have hM_not : M ∉ V.biUnion bad := (Finset.mem_sdiff.mp hM).2
  refine ⟨M, fun w w' hw hw' hne hmul => ?_⟩
  let v := w - w'
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hne
  have hvw : zmodHammingWeight v ≤ 2 * k := by
    have htr := zmodHammingWeight_sub_le w w'
    dsimp only [v]
    omega
  have hvV : v ∈ V := Finset.mem_erase.mpr ⟨hv0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
  have hv_bad : M ∈ bad v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [← zmodMatVecMul_sub, hmul, sub_self]⟩
  exact hM_not (Finset.mem_biUnion.mpr ⟨v, hvV, hv_bad⟩)

/-- Specialization of `knpw17_lemma9_sparse_sketch_exists` to `F_3` (`q = 3`, `isPrimeModulus_3`),
giving explicit row count `m = 2 * k * Nat.clog 3 (3 * (3 * n / (2 * k) + 1))`. -/
theorem knpw17_lemma9_linear_sketch_f3 {n k : Nat} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    let m := 2 * k * Nat.clog 3 (3 * (3 * n / (2 * k) + 1))
    ∃ M : Fin m → Fin n → ZMod 3,
      ∀ w w' : Fin n → ZMod 3,
        zmodHammingWeight w ≤ k → zmodHammingWeight w' ≤ k → w ≠ w' →
        zmodMatVecMul M w ≠ zmodMatVecMul M w' := by
  intro m
  exact knpw17_lemma9_sparse_sketch_exists isPrimeModulus_3 hk hkn
    (choose_mul_pow_le_clog (by decide) (by omega))

/-- Computable `Type 0` enumeration of all vectors `Fin n → ZMod q` (for `1 ≤ q`). -/
def enumZModVecs (q : Nat) (hq : 1 ≤ q) : (n : Nat) → List (Fin n → ZMod q)
  | 0 => [fun i => i.elim0]
  | n + 1 =>
      (enumZModVecs q hq n).flatMap fun tail =>
        (List.range q).map fun c : Nat => Fin.cons (c : ZMod q) tail

/-- Every vector `w : Fin n → ZMod q` (`1 ≤ q`) belongs to `enumZModVecs q hq n`. -/
theorem mem_enumZModVecs {q : Nat} (hq : 1 ≤ q) :
    ∀ (n : Nat) (w : Fin n → ZMod q), w ∈ enumZModVecs q hq n
  | 0, w => by
      have heq : w = fun i => i.elim0 := funext fun i => i.elim0
      simp [enumZModVecs, heq]
  | n + 1, w => by
      dsimp only [enumZModVecs]
      rw [List.mem_flatMap]
      refine ⟨fun i => w i.succ, mem_enumZModVecs hq n _, ?_⟩
      rw [List.mem_map]
      have hnz : NeZero q := ⟨by omega⟩
      have hlt : (w 0).val < q := ZMod.val_lt (w 0)
      refine ⟨(w 0).val, List.mem_range.mpr hlt, ?_⟩
      funext i
      refine Fin.cases (by simp) (fun j => by simp) i

/-- Computable `Type 0` Boolean check whether `v : Fin n → ZMod q` is `k`-sparse. -/
def isKSparseBool {n q : Nat} (k : Nat) (v : Fin n → ZMod q) : Bool :=
  ((List.finRange n).countP fun i => decide (v i ≠ 0)) ≤ k

/-- `isKSparseBool k v = true` iff `zmodHammingWeight v ≤ k`. -/
theorem isKSparseBool_eq_true_iff {n q : Nat} (k : Nat) (v : Fin n → ZMod q) :
    isKSparseBool k v = true ↔ zmodHammingWeight v ≤ k := by
  classical
  have hcnt : ((List.finRange n).countP fun i => decide (v i ≠ 0)) = zmodHammingWeight v := by
    unfold zmodHammingWeight zmodSupport
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
      (List.Nodup.filter _ (List.nodup_finRange n))]
    congr 1
    ext i
    simp
  unfold isKSparseBool
  simp only [decide_eq_true_eq]
  rw [hcnt]

/-- Computable `Type 0` sparse-recovery decoder `recoverKSparse` (`Corollary 4`): given sketch `M`
and syndrome `y : Fin m → ZMod q`, searches `enumZModVecs q hq n` for the first `k`-sparse vector
`w` satisfying `zmodMatVecMul M w = y` (returning `0` if none exists). -/
def recoverKSparse {m n q : Nat} (hq : 1 ≤ q) (M : Fin m → Fin n → ZMod q) (k : Nat)
    (y : Fin m → ZMod q) : Fin n → ZMod q :=
  haveI : NeZero q := ⟨by omega⟩
  let pred : (Fin n → ZMod q) → Bool := fun w =>
    isKSparseBool k w && decide (zmodMatVecMul M w = y)
  ((enumZModVecs q hq n).find? pred).getD 0

/-- **KNPW17 Corollary 4 (`cor:ksparse`):** Whenever `M` separates all distinct `k`-sparse vectors
and `‖w*‖₀ ≤ k`, `recoverKSparse hq M k (zmodMatVecMul M w*) = w*`. -/
theorem knpw17_corollary4_sparse_recovery {m n q : Nat} (hq : 1 ≤ q)
    (M : Fin m → Fin n → ZMod q) (k : Nat)
    (hsep : ∀ w w' : Fin n → ZMod q,
      zmodHammingWeight w ≤ k → zmodHammingWeight w' ≤ k → w ≠ w' →
      zmodMatVecMul M w ≠ zmodMatVecMul M w')
    (wStar : Fin n → ZMod q) (hwStar : zmodHammingWeight wStar ≤ k) :
    recoverKSparse hq M k (zmodMatVecMul M wStar) = wStar := by
  have hnz : NeZero q := ⟨by omega⟩
  dsimp only [recoverKSparse]
  let pred : (Fin n → ZMod q) → Bool := fun w =>
    isKSparseBool k w && decide (zmodMatVecMul M w = zmodMatVecMul M wStar)
  have hmem : wStar ∈ enumZModVecs q hq n := mem_enumZModVecs hq n wStar
  have hpred_star : pred wStar = true := by
    dsimp only [pred]
    rw [Bool.and_eq_true, isKSparseBool_eq_true_iff, decide_eq_true_eq]
    exact ⟨hwStar, rfl⟩
  have hsome : ∃ w, (enumZModVecs q hq n).find? pred = some w := by
    cases hfind : (enumZModVecs q hq n).find? pred with
    | none =>
        have hnot := List.find?_eq_none.mp hfind wStar hmem
        exact absurd hpred_star hnot
    | some w => exact ⟨w, rfl⟩
  rcases hsome with ⟨w, hw_find⟩
  have hw_pred : pred w = true := List.find?_some hw_find
  dsimp only [pred] at hw_pred
  rw [Bool.and_eq_true, isKSparseBool_eq_true_iff, decide_eq_true_eq] at hw_pred
  have hweq : w = wStar := by
    by_contra hne
    exact hsep w wStar hw_pred.1 hwStar hne hw_pred.2
  rw [hw_find, Option.getD_some, hweq]

/-! ## Section 4: `O(min{n, t log^2(n/t)})` One-Way `UR_k` Protocol (`Appendix A.1`) -/

/-- Encode a vector `v : Fin m → ZMod 3` as a natural number `< 3 ^ m`. -/
def encodeZMod3 : (m : Nat) → (Fin m → ZMod 3) → Nat
  | 0, _ => 0
  | m + 1, v => (v 0).val + 3 * encodeZMod3 m (fun i => v i.succ)

/-- Decode a natural number back into `Fin m → ZMod 3` (left inverse of `encodeZMod3`). -/
def decodeZMod3 : (m : Nat) → Nat → Fin m → ZMod 3
  | 0, _ => fun i => i.elim0
  | m + 1, c => Fin.cons ((c % 3 : Nat) : ZMod 3) (decodeZMod3 m (c / 3))

/-- `encodeZMod3 m v` is strictly less than `3 ^ m`. -/
theorem encodeZMod3_lt : ∀ (m : Nat) (v : Fin m → ZMod 3), encodeZMod3 m v < 3 ^ m
  | 0, _ => by simp [encodeZMod3]
  | m + 1, v => by
      dsimp only [encodeZMod3]
      have h0 : (v 0).val < 3 := ZMod.val_lt (v 0)
      have ih := encodeZMod3_lt m (fun i => v i.succ)
      rw [Nat.pow_succ, mul_comm (3 ^ m) 3]
      omega

/-- `decodeZMod3 m (encodeZMod3 m v) = v`. -/
theorem decodeZMod3_encode :
    ∀ (m : Nat) (v : Fin m → ZMod 3), decodeZMod3 m (encodeZMod3 m v) = v
  | 0, v => funext fun i => i.elim0
  | m + 1, v => by
      dsimp only [encodeZMod3, decodeZMod3]
      have h0 : (v 0).val < 3 := ZMod.val_lt (v 0)
      have hmod : ((v 0).val + 3 * encodeZMod3 m (fun i => v i.succ)) % 3 = (v 0).val := by
        omega
      have hdiv : ((v 0).val + 3 * encodeZMod3 m (fun i => v i.succ)) / 3 =
          encodeZMod3 m (fun i => v i.succ) := by
        omega
      rw [hmod, hdiv, decodeZMod3_encode m]
      funext i
      refine Fin.cases (by simp) (fun j => by simp) i

/-- Encode a `k`-tuple of naturals `f : Fin k → Nat` in base `B` as a single natural `< B ^ k`. -/
def encodeTuple (B : Nat) : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f 0 + B * encodeTuple B k (fun i => f i.succ)

/-- Decode a natural number in base `B` into a `k`-tuple `Fin k → Nat`. -/
def decodeTuple (B : Nat) : (k : Nat) → Nat → Fin k → Nat
  | 0, _ => fun i => i.elim0
  | k + 1, c => Fin.cons (c % B) (decodeTuple B k (c / B))

/-- `encodeTuple B k f < B ^ k` whenever `0 < B` and every coordinate satisfies `f i < B`. -/
theorem encodeTuple_lt {B : Nat} (hB : 0 < B) :
    ∀ (k : Nat) (f : Fin k → Nat), (∀ i, f i < B) → encodeTuple B k f < B ^ k
  | 0, _, _ => by simp [encodeTuple]
  | k + 1, f, hf => by
      dsimp only [encodeTuple]
      have h0 : f 0 < B := hf 0
      have ih := encodeTuple_lt hB k (fun i => f i.succ) (fun i => hf i.succ)
      rw [Nat.pow_succ, mul_comm (B ^ k) B]
      have hmul : B * encodeTuple B k (fun i => f i.succ) + B ≤ B * B ^ k := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left B ih
      omega

/-- `decodeTuple B k (encodeTuple B k f) = f` whenever every coordinate satisfies `f i < B`. -/
theorem decodeTuple_encode {B : Nat} (hB : 0 < B) :
    ∀ (k : Nat) (f : Fin k → Nat), (∀ i, f i < B) →
      decodeTuple B k (encodeTuple B k f) = f
  | 0, f, _ => funext fun i => i.elim0
  | k + 1, f, hf => by
      dsimp only [encodeTuple, decodeTuple]
      have h0 : f 0 < B := hf 0
      have hmod : (f 0 + B * encodeTuple B k (fun i => f i.succ)) % B = f 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
      have hdiv : (f 0 + B * encodeTuple B k (fun i => f i.succ)) / B =
          encodeTuple B k (fun i => f i.succ) := by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, Nat.zero_add]
      rw [hmod, hdiv, decodeTuple_encode hB k _ (fun i => hf i.succ)]
      funext i
      refine Fin.cases rfl (fun j => rfl) i

/-- Computable `Type 0` Hamming weight of `v : Fin n → ZMod q`. -/
def zmodWeightNat {n q : Nat} (v : Fin n → ZMod q) : Nat :=
  (List.finRange n).countP fun i => decide (v i ≠ 0)

/-- `zmodWeightNat v = zmodHammingWeight v`. -/
theorem zmodWeightNat_eq {n q : Nat} (v : Fin n → ZMod q) :
    zmodWeightNat v = zmodHammingWeight v := by
  classical
  unfold zmodWeightNat zmodHammingWeight zmodSupport
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    (List.Nodup.filter _ (List.nodup_finRange n))]
  congr 1
  ext i
  simp

/-- Restriction of a Boolean assignment `x : Assignment n` to a `ZMod 3` vector masked by
`mask : Fin n → Bool`: `1` where `mask i && x i = true`, and `0` otherwise. -/
def assignMaskedZMod3 {n : Nat} (x : Assignment n) (mask : Fin n → Bool) : Fin n → ZMod 3 :=
  fun i => if mask i && x i then 1 else 0

/-- Support of `assignMaskedZMod3 x mask - assignMaskedZMod3 y mask` equals
`(diffSet x y).filter fun i => mask i = true`. -/
theorem zmodSupport_assignMaskedZMod3_sub {n : Nat} (x y : Assignment n) (mask : Fin n → Bool) :
    zmodSupport (assignMaskedZMod3 x mask - assignMaskedZMod3 y mask) =
      (diffSet x y).filter fun i => mask i = true := by
  ext i
  have hz : i ∈ zmodSupport (assignMaskedZMod3 x mask - assignMaskedZMod3 y mask) ↔
      (assignMaskedZMod3 x mask - assignMaskedZMod3 y mask) i ≠ 0 := by
    simp [zmodSupport]
  rw [hz, Finset.mem_filter, mem_diffSet]
  simp only [Pi.sub_apply, assignMaskedZMod3]
  cases mask i <;> cases x i <;> cases y i <;> decide

/-- Explicit sample space for Algorithm 10 (`Appendix A.1`): independent hash functions
`h_0, ..., h_L : Fin n → Fin (2 ^ j)` mapping `i ↦ (ω j i == 0)` with probability `2 ^ (-j)`. -/
abbrev HashSampleSpace (n L : Nat) : Type :=
  (j : Fin (L + 1)) → Fin n → Fin (2 ^ j.1)

/-- Hash indicator `h_j(i) = 1` iff `ω j i = 0`. -/
def hashHit {n L : Nat} (j : Fin (L + 1)) (i : Fin n) (ω : HashSampleSpace n L) : Bool :=
  decide (ω j i = 0)

/-- At level `j = 0`, `hashHit 0 i ω = true` unconditionally because `2 ^ 0 = 1`. -/
theorem hashHit_zero {n L : Nat} (i : Fin n) (ω : HashSampleSpace n L) :
    hashHit 0 i ω = true := by
  have hlt : (ω 0 i).1 < 1 := by
    have h := (ω 0 i).isLt
    simpa only [Fin.val_zero, pow_zero] using h
  have hzval : (0 : Fin (2 ^ (0 : Fin (L + 1)).1)).1 = 0 := Fin.val_zero _
  have h0 : ω 0 i = 0 := Fin.ext (by omega)
  unfold hashHit
  rw [h0]
  exact decide_eq_true rfl

/-- Exact finite-counting factorization for level-`j` predicates `P : Fin (2 ^ j.1) → Bool` over
`T : Finset (Fin n)` inside `HashSampleSpace n L`:
the number of `ω` with `∀ i ∈ T, P (ω j i) = true` equals
`(Finset.univ.filter fun z => P z = true).card ^ T.card * ...`. -/
theorem card_hashEvent_eq {n L : Nat} (j : Fin (L + 1)) (T : Finset (Fin n))
    (P : Fin (2 ^ j.1) → Bool) :
    let good := Finset.univ.filter fun ω : HashSampleSpace n L => ∀ i ∈ T, P (ω j i) = true
    good.card =
      (Finset.univ.filter fun z : Fin (2 ^ j.1) => P z = true).card ^ T.card *
        Fintype.card ({i : Fin n // i ∉ T} → Fin (2 ^ j.1)) *
        Fintype.card ((ℓ : {ℓ : Fin (L + 1) // ℓ ≠ j}) → Fin n → Fin (2 ^ ℓ.1.1)) := by
  classical
  dsimp only
  let ZSub := {z : Fin (2 ^ j.1) // P z = true}
  let Rest := (ℓ : {ℓ : Fin (L + 1) // ℓ ≠ j}) → Fin n → Fin (2 ^ ℓ.1.1)
  let NSub := {i : Fin n // i ∉ T} → Fin (2 ^ j.1)
  let Target := (T → ZSub) × NSub × Rest
  have hbij :
      (Finset.univ.filter fun ω : HashSampleSpace n L => ∀ i ∈ T, P (ω j i) = true).card =
        (Finset.univ : Finset Target).card := by
    refine Finset.card_bij
      (fun ω hω =>
        ((fun i : T => ⟨ω j i.1, (Finset.mem_filter.mp hω).2 i.1 i.2⟩),
         (fun i : {i : Fin n // i ∉ T} => ω j i.1),
         (fun ℓ : {ℓ : Fin (L + 1) // ℓ ≠ j} => ω ℓ.1)))
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ω₁ _ ω₂ _ heq
      rw [Prod.mk.injEq] at heq
      rcases heq with ⟨h1, h2⟩
      rw [Prod.mk.injEq] at h2
      rcases h2 with ⟨h21, h22⟩
      funext ℓ i
      by_cases hℓ : ℓ = j
      · subst hℓ
        by_cases hi : i ∈ T
        · exact congrArg Subtype.val (congrFun h1 ⟨i, hi⟩)
        · exact congrFun h21 ⟨i, hi⟩
      · exact congrFun (congrFun h22 ⟨ℓ, hℓ⟩) i
    · intro g _
      let ω : HashSampleSpace n L := fun ℓ =>
        if h : ℓ = j then
          h ▸ fun i => if hi : i ∈ T then (g.1 ⟨i, hi⟩).1 else g.2.1 ⟨i, hi⟩
        else g.2.2 ⟨ℓ, h⟩
      refine ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
      · have hωj : ω j i = (g.1 ⟨i, hi⟩).1 := by
          simp [ω, hi]
        rw [hωj]
        exact (g.1 ⟨i, hi⟩).2
      · refine Prod.ext (funext fun i => Subtype.ext ?_)
          (Prod.ext (funext fun i => ?_) (funext fun ℓ => funext fun i => ?_))
        · simp [ω, i.2]
        · simp [ω, i.2]
        · have hne : ℓ.1 ≠ j := ℓ.2
          simp [ω, hne]
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_coe]
  have hz : Fintype.card ZSub =
      (Finset.univ.filter fun z : Fin (2 ^ j.1) => P z = true).card :=
    Fintype.card_subtype _
  rw [hz]
  ring

/-- Product-probability scaling identity on `unifProbDist (HashSampleSpace n L)` for any
single-level coordinate predicate `P : Fin (2 ^ j.1) → Bool` over `T : Finset (Fin n)`. -/
theorem probEvent_hashEvent_eq {n L : Nat} (j : Fin (L + 1)) (T : Finset (Fin n))
    (P : Fin (2 ^ j.1) → Bool) :
    PNP.IK10MomentMethodChernoffCore.probEvent
        (PNP.IK10MomentMethodChernoffCore.unifProbDist (HashSampleSpace n L))
        (fun ω => ∀ i ∈ T, P (ω j i) = true) =
      (((Finset.univ.filter fun z : Fin (2 ^ j.1) => P z = true).card : ℝ) /
        ((2 ^ j.1 : Nat) : ℝ)) ^ T.card := by
  classical
  have hcP := card_hashEvent_eq j T P
  have hcAll := card_hashEvent_eq j T (fun _ => true)
  dsimp only at hcP hcAll
  have hgood_all :
      (Finset.univ.filter fun ω : HashSampleSpace n L => ∀ i ∈ T, true = true).card =
        Fintype.card (HashSampleSpace n L) := by
    simp
  have hfilt_all :
      (Finset.univ.filter fun z : Fin (2 ^ j.1) => true = true).card = 2 ^ j.1 := by
    simp
  rw [hgood_all, hfilt_all] at hcAll
  set c : Nat := (Finset.univ.filter fun z : Fin (2 ^ j.1) => P z = true).card
  set goodCard : Nat :=
    (Finset.univ.filter fun ω : HashSampleSpace n L => ∀ i ∈ T, P (ω j i) = true).card
  have hcross : goodCard * (2 ^ j.1) ^ T.card = c ^ T.card * Fintype.card (HashSampleSpace n L) := by
    rw [hcP, hcAll]
    ring
  have hcard_pos : (0 : ℝ) < (Fintype.card (HashSampleSpace n L) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hpow_pos : (0 : ℝ) < ((2 ^ j.1 : Nat) : ℝ) ^ T.card :=
    pow_pos (Nat.cast_pos.mpr (pow_pos (by decide) _)) _
  have hprob_eq :
      PNP.IK10MomentMethodChernoffCore.probEvent
          (PNP.IK10MomentMethodChernoffCore.unifProbDist (HashSampleSpace n L))
          (fun ω => ∀ i ∈ T, P (ω j i) = true) =
        (goodCard : ℝ) / (Fintype.card (HashSampleSpace n L) : ℝ) := by
    unfold PNP.IK10MomentMethodChernoffCore.probEvent
      PNP.IK10MomentMethodChernoffCore.unifProbDist
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hprob_eq, div_pow, div_eq_div_iff hcard_pos.ne' hpow_pos.ne']
  exact_mod_cast hcross

/-- Distinctness family `(X t ω := hashHit j (e t).1 ω)` satisfies
`HasAllSubsetProdBound (unifProbDist _) X (1 / (2 ^ j.1 : ℝ))`. -/
theorem hashHit_hasAllSubsetProdBound {n L d : Nat} (j : Fin (L + 1)) (A : Finset (Fin n))
    (e : Fin d ≃ A) :
    PNP.IK10MomentMethodChernoffCore.HasAllSubsetProdBound
      (PNP.IK10MomentMethodChernoffCore.unifProbDist (HashSampleSpace n L))
      (fun t ω => hashHit j (e t).1 ω) (1 / ((2 ^ j.1 : Nat) : ℝ)) := by
  intro S
  rw [PNP.IK10MomentMethodChernoffCore.expect_subsetProd_eq_prob]
  let T : Finset (Fin n) := S.image (fun t => (e t).1)
  have hT_card : T.card = S.card := by
    dsimp only [T]
    refine Finset.card_image_of_injective S ?_
    intro t1 t2 h12
    exact e.injective (Subtype.ext h12)
  have heq_prob :
      PNP.IK10MomentMethodChernoffCore.probEvent
          (PNP.IK10MomentMethodChernoffCore.unifProbDist (HashSampleSpace n L))
          (fun ω => ∀ t ∈ S, hashHit j (e t).1 ω = true) =
        PNP.IK10MomentMethodChernoffCore.probEvent
          (PNP.IK10MomentMethodChernoffCore.unifProbDist (HashSampleSpace n L))
          (fun ω => ∀ i ∈ T, decide (ω j i = 0) = true) :=
    le_antisymm
      (PNP.IK10MomentMethodChernoffCore.probEvent_mono _ fun _ h i hi => by
        obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hi; exact h t htS)
      (PNP.IK10MomentMethodChernoffCore.probEvent_mono _ fun _ h t htS =>
        h _ (Finset.mem_image.mpr ⟨t, htS, rfl⟩))
  rw [heq_prob, probEvent_hashEvent_eq j T (fun z => decide (z = 0))]
  have hfilt : (Finset.univ.filter fun z : Fin (2 ^ j.1) => decide (z = 0) = true).card = 1 := by
    have heq : (Finset.univ.filter fun z : Fin (2 ^ j.1) => decide (z = 0) = true) = {0} := by
      ext z; simp
    rw [heq, Finset.card_singleton]
  rw [hfilt, Nat.cast_one, hT_card]

/-- Complement family `(t ω ↦ !hashHit j (e t).1 ω)` satisfies
`HasAllSubsetProdBound (unifProbDist _) (!X) (1 - 1 / (2 ^ j.1 : ℝ))`. -/
theorem hashHit_not_hasAllSubsetProdBound {n L d : Nat} (j : Fin (L + 1)) (A : Finset (Fin n))
    (e : Fin d ≃ A) :
    PNP.IK10MomentMethodChernoffCore.HasAllSubsetProdBound
      (PNP.IK10MomentMethodChernoffCore.unifProbDist (HashSampleSpace n L))
      (fun t ω => !hashHit j (e t).1 ω) (1 - 1 / ((2 ^ j.1 : Nat) : ℝ)) := by
  intro S
  rw [PNP.IK10MomentMethodChernoffCore.expect_subsetProd_eq_prob]
  let T : Finset (Fin n) := S.image (fun t => (e t).1)
  have hT_card : T.card = S.card := by
    dsimp only [T]
    refine Finset.card_image_of_injective S ?_
    intro t1 t2 h12
    exact e.injective (Subtype.ext h12)
  have heq_prob :
      PNP.IK10MomentMethodChernoffCore.probEvent
          (PNP.IK10MomentMethodChernoffCore.unifProbDist (HashSampleSpace n L))
          (fun ω => ∀ t ∈ S, (!hashHit j (e t).1 ω) = true) =
        PNP.IK10MomentMethodChernoffCore.probEvent
          (PNP.IK10MomentMethodChernoffCore.unifProbDist (HashSampleSpace n L))
          (fun ω => ∀ i ∈ T, (!decide (ω j i = 0)) = true) :=
    le_antisymm
      (PNP.IK10MomentMethodChernoffCore.probEvent_mono _ fun _ h i hi => by
        obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hi; exact h t htS)
      (PNP.IK10MomentMethodChernoffCore.probEvent_mono _ fun _ h t htS =>
        h _ (Finset.mem_image.mpr ⟨t, htS, rfl⟩))
  rw [heq_prob, probEvent_hashEvent_eq j T (fun z => !decide (z = 0))]
  have hfilt : (Finset.univ.filter fun z : Fin (2 ^ j.1) => (!decide (z = 0)) = true).card =
      2 ^ j.1 - 1 := by
    have hdisj : Disjoint
        (Finset.univ.filter fun z : Fin (2 ^ j.1) => (!decide (z = 0)) = true)
        (Finset.univ.filter fun z : Fin (2 ^ j.1) => decide (z = 0) = true) := by
      rw [Finset.disjoint_filter]
      intro z _ h1 h2
      simp [h2] at h1
    have hunion :
        (Finset.univ.filter fun z : Fin (2 ^ j.1) => (!decide (z = 0)) = true) ∪
          (Finset.univ.filter fun z : Fin (2 ^ j.1) => decide (z = 0) = true) = Finset.univ := by
      ext z; by_cases hz : z = 0 <;> simp [hz]
    have h0 : (Finset.univ.filter fun z : Fin (2 ^ j.1) => decide (z = 0) = true).card = 1 := by
      have heq : (Finset.univ.filter fun z : Fin (2 ^ j.1) => decide (z = 0) = true) = {0} := by
        ext z; simp
      rw [heq, Finset.card_singleton]
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, h0] at hsum
    omega
  rw [hfilt, hT_card]
  have hpow_ge : 1 ≤ 2 ^ j.1 := Nat.one_le_pow _ _ (by decide)
  have hpow_pos : (0 : ℝ) < ((2 ^ j.1 : Nat) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos (by decide) _)
  have hsub_cast : ((2 ^ j.1 - 1 : Nat) : ℝ) / ((2 ^ j.1 : Nat) : ℝ) =
      1 - 1 / ((2 ^ j.1 : Nat) : ℝ) := by
    rw [Nat.cast_sub hpow_ge, Nat.cast_one, sub_div, div_self hpow_pos.ne']
  rw [hsub_cast]

/-- Lower-tail binary KL bound: `(δ - γ)^2 / (2 * δ) ≤ klDiv γ δ` for all `0 < γ ≤ δ < 1`. -/
theorem klDiv_lower_ge_sq_div {γ δ : ℝ} (hγ0 : 0 < γ) (hγδ : γ ≤ δ) (hδ1 : δ < 1) :
    (δ - γ) ^ 2 / (2 * δ) ≤ PNP.IK10MomentMethodChernoffCore.klDiv γ δ := by
  have hδ0 : 0 < δ := lt_of_lt_of_le hγ0 hγδ
  let g : ℝ → ℝ := fun x =>
    PNP.IK10MomentMethodChernoffCore.klDiv x δ - (δ - x) ^ 2 / (2 * δ)
  let g' : ℝ → ℝ := fun x =>
    Real.log (x / δ) - Real.log ((1 - x) / (1 - δ)) + (δ - x) / δ
  let g'' : ℝ → ℝ := fun x => 1 / x + 1 / (1 - x) - 1 / δ
  have hg'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hδ0' : δ ≠ 0 := ne_of_gt hδ0
    have h1δ' : 1 - δ ≠ 0 := by linarith
    have hlog1 : HasDerivAt (fun y => Real.log (y / δ)) (1 / x) x := by
      have hdiv : HasDerivAt (fun y : ℝ => y / δ) (1 / δ) x := by
        simpa using (hasDerivAt_id x).div_const δ
      convert hdiv.log (div_ne_zero hx0 hδ0') using 1
      field_simp [hx0, hδ0']
    have hlog2 : HasDerivAt (fun y => Real.log ((1 - y) / (1 - δ))) (-(1 / (1 - x))) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      convert (hsub.div_const (1 - δ)).log (div_ne_zero h1x h1δ') using 1
      field_simp [h1x, h1δ']
    have ht1 : HasDerivAt (fun y => y * Real.log (y / δ))
        (1 * Real.log (x / δ) + x * (1 / x)) x :=
      (hasDerivAt_id' x).mul hlog1
    have ht2 : HasDerivAt (fun y => (1 - y) * Real.log ((1 - y) / (1 - δ)))
        ((-1) * Real.log ((1 - x) / (1 - δ)) + (1 - x) * (-(1 / (1 - x)))) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      exact hsub.mul hlog2
    have ht3 : HasDerivAt (fun y => (δ - y) ^ 2 / (2 * δ)) (-(δ - x) / δ) x := by
      have hsub : HasDerivAt (fun y : ℝ => δ - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub δ
      have hsq : HasDerivAt (fun y => (δ - y) ^ 2) (2 * (δ - x) ^ (2 - 1) * (-1)) x :=
        hsub.pow 2
      convert hsq.div_const (2 * δ) using 1
      field_simp [hδ0']
      ring
    have hsum := (ht1.add ht2).sub ht3
    have hfun_eq :
        (((fun y => y * Real.log (y / δ)) +
          fun y => (1 - y) * Real.log ((1 - y) / (1 - δ))) -
          fun y => (δ - y) ^ 2 / (2 * δ)) = g := by
      funext y
      simp only [Pi.sub_apply, Pi.add_apply, g, PNP.IK10MomentMethodChernoffCore.klDiv]
    have hval_eq :
        1 * Real.log (x / δ) + x * (1 / x) +
          (-1 * Real.log ((1 - x) / (1 - δ)) + (1 - x) * -(1 / (1 - x))) -
          (-(δ - x) / δ) = g' x := by
      dsimp only [g']
      field_simp [hx0, h1x, hδ0']
      ring
    rwa [hfun_eq, hval_eq] at hsum
  have hg''_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (g'' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hδ0' : δ ≠ 0 := ne_of_gt hδ0
    have h1δ' : 1 - δ ≠ 0 := by linarith
    have hlog1 : HasDerivAt (fun y => Real.log (y / δ)) (1 / x) x := by
      have hdiv : HasDerivAt (fun y : ℝ => y / δ) (1 / δ) x := by
        simpa using (hasDerivAt_id x).div_const δ
      convert hdiv.log (div_ne_zero hx0 hδ0') using 1
      field_simp [hx0, hδ0']
    have hlog2 : HasDerivAt (fun y => Real.log ((1 - y) / (1 - δ))) (-(1 / (1 - x))) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      convert (hsub.div_const (1 - δ)).log (div_ne_zero h1x h1δ') using 1
      field_simp [h1x, h1δ']
    have hlin : HasDerivAt (fun y => (δ - y) / δ) (-(1 / δ)) x := by
      have hsub : HasDerivAt (fun y : ℝ => δ - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub δ
      convert hsub.div_const δ using 1
      ring
    convert (hlog1.sub hlog2).add hlin using 1
    dsimp only [g'']
    ring
  have hg'_mono : MonotoneOn g' (Set.Icc γ δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc γ δ) ?_ ?_ ?_
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hγ0 hx.1, lt_of_le_of_lt hx.2 hδ1⟩
      exact (hg''_deriv x hx').continuousAt.continuousWithinAt
    · intro x hx
      have hxIcc : x ∈ Set.Icc γ δ := interior_subset hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hγ0 hxIcc.1, lt_of_le_of_lt hxIcc.2 hδ1⟩
      exact (hg''_deriv x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hxIcc : x ∈ Set.Icc γ δ := interior_subset hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hγ0 hxIcc.1, lt_of_le_of_lt hxIcc.2 hδ1⟩
      rw [(hg''_deriv x hx').deriv]
      dsimp only [g'']
      have h1 : 1 / δ ≤ 1 / x := one_div_le_one_div_of_le hx'.1 hxIcc.2
      have h2 : 0 ≤ 1 / (1 - x) := div_nonneg zero_le_one (by linarith [hx'.2])
      linarith
  have hg'_at_δ : g' δ = 0 := by
    dsimp only [g']
    rw [div_self hδ0.ne', div_self (by linarith : 1 - δ ≠ 0), sub_self]
    simp
  have hg_anti : AntitoneOn g (Set.Icc γ δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc γ δ) ?_ ?_ ?_
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hγ0 hx.1, lt_of_le_of_lt hx.2 hδ1⟩
      exact (hg'_deriv x hx').continuousAt.continuousWithinAt
    · intro x hx
      have hxIcc : x ∈ Set.Icc γ δ := interior_subset hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hγ0 hxIcc.1, lt_of_le_of_lt hxIcc.2 hδ1⟩
      exact (hg'_deriv x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hxIcc : x ∈ Set.Icc γ δ := interior_subset hx
      rw [(hg'_deriv x ⟨lt_of_lt_of_le hγ0 hxIcc.1, lt_of_le_of_lt hxIcc.2 hδ1⟩).deriv, ← hg'_at_δ]
      exact hg'_mono hxIcc ⟨hγδ, le_rfl⟩ hxIcc.2
  have hg_at_δ : g δ = 0 := by
    dsimp only [g, PNP.IK10MomentMethodChernoffCore.klDiv]
    rw [div_self hδ0.ne', div_self (by linarith : 1 - δ ≠ 0), sub_self]
    simp
  have hge := hg_anti ⟨le_rfl, hγδ⟩ ⟨hγδ, le_rfl⟩ hγδ
  rw [hg_at_δ] at hge
  dsimp only [g] at hge
  linarith

/-- Upper-tail binary KL bound: `γ * (log (γ / δ) - 1) ≤ klDiv γ δ` for `0 < δ < γ < 1`. -/
theorem klDiv_upper_ge_log_ratio {γ δ : ℝ} (hδ0 : 0 < δ) (hδγ : δ < γ) (hγ1 : γ < 1) :
    γ * (Real.log (γ / δ) - 1) ≤ PNP.IK10MomentMethodChernoffCore.klDiv γ δ := by
  have h1γ : 0 < 1 - γ := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hlog : Real.log ((1 - δ) / (1 - γ)) ≤ (1 - δ) / (1 - γ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1δ h1γ)
  have hmul : (1 - γ) * Real.log ((1 - δ) / (1 - γ)) ≤ γ - δ := by
    have h1 := mul_le_mul_of_nonneg_left hlog h1γ.le
    have heq : (1 - γ) * ((1 - δ) / (1 - γ) - 1) = γ - δ := by
      field_simp [h1γ.ne']
      ring
    linarith
  have hneg : Real.log ((1 - γ) / (1 - δ)) = -Real.log ((1 - δ) / (1 - γ)) := by
    rw [Real.log_div h1γ.ne' h1δ.ne', Real.log_div h1δ.ne' h1γ.ne']
    ring
  unfold PNP.IK10MomentMethodChernoffCore.klDiv
  rw [hneg]
  nlinarith

/-- Finite union bound over a `Finset`: if `∀ ω, P ω → ∃ j ∈ s, Q j ω`, then
`probEvent D P ≤ ∑ j ∈ s, probEvent D (Q j)`. -/
theorem probEvent_finset_exists_le {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (D : PNP.IK10MomentMethodChernoffCore.ProbDist Ω) (s : Finset ι)
    (P : Ω → Prop) (Q : ι → Ω → Prop)
    [DecidablePred P] [∀ j, DecidablePred (Q j)]
    (h : ∀ ω, P ω → ∃ j ∈ s, Q j ω) :
    PNP.IK10MomentMethodChernoffCore.probEvent D P ≤
      ∑ j ∈ s, PNP.IK10MomentMethodChernoffCore.probEvent D (Q j) := by
  classical
  have hmono :
      PNP.IK10MomentMethodChernoffCore.probEvent D P ≤
        PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => ∃ j ∈ s, Q j ω) :=
    PNP.IK10MomentMethodChernoffCore.probEvent_mono D h
  have hsum_ins : ∀ s' : Finset ι,
      PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => ∃ j ∈ s', Q j ω) ≤
        ∑ j ∈ s', PNP.IK10MomentMethodChernoffCore.probEvent D (Q j) := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => simp [PNP.IK10MomentMethodChernoffCore.probEvent]
    | insert a s' ha ih =>
        have heq :
            PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => ∃ j ∈ insert a s', Q j ω) ≤
              PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => Q a ω ∨ ∃ j ∈ s', Q j ω) := by
          refine PNP.IK10MomentMethodChernoffCore.probEvent_mono D fun ω ⟨j, hj, hqj⟩ => ?_
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact Or.inl hqj
          · exact Or.inr ⟨j, hjs, hqj⟩
        have hor := PNP.IK10MomentMethodChernoffCore.probEvent_or_le D (Q a) (fun ω => ∃ j ∈ s', Q j ω)
        rw [Finset.sum_insert ha]
        exact le_trans heq (le_trans hor (add_le_add le_rfl ih))
  exact le_trans hmono (hsum_ins s)

/-- Finite geometric series bound for ratio `1 / 2`: `∑ r < m, (1 / 2 : ℝ) ^ r ≤ 2`. -/
theorem geom_half_sum_le_two : ∀ m : Nat, ∑ r ∈ Finset.range m, ((1 : ℝ) / 2) ^ r ≤ 2
  | 0 => by simp
  | m + 1 => by
      have hrec : ∑ r ∈ Finset.range (m + 1), ((1 : ℝ) / 2) ^ r =
          1 + (1 / 2 : ℝ) * ∑ r ∈ Finset.range m, ((1 : ℝ) / 2) ^ r := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_succ']
      rw [hrec]
      linarith [geom_half_sum_le_two m]

/-- Numerical logarithm bound `1 / 4 ≤ Real.log 4 - 1` and `1 / 2 ≤ Real.log 2`. -/
theorem log_four_sub_one_ge_quarter :
    (1 : ℝ) / 4 ≤ Real.log 4 - 1 ∧ (1 : ℝ) / 2 ≤ Real.log 2 := by
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he5 : Real.exp 5 ≤ 4 ^ 4 := by
    have hpow : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have hlt : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
    linarith [hlt, show (2.72 : ℝ) ^ 5 ≤ 4 ^ 4 by norm_num]
  have h54 : Real.exp (5 / 4) ≤ 4 := by
    by_contra hgt
    push Not at hgt
    have hpow : (4 : ℝ) ^ 4 < (Real.exp (5 / 4)) ^ 4 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by decide)
    have he5_eq : (Real.exp (5 / 4)) ^ 4 = Real.exp 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have h12 : Real.exp (1 / 2) ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hpow : (2 : ℝ) ^ 2 < (Real.exp (1 / 2)) ^ 2 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by decide)
    have he1_eq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  refine ⟨?_, ?_⟩
  · have := Real.log_le_log (Real.exp_pos _) h54
    rw [Real.log_exp] at this
    linarith
  · have := Real.log_le_log (Real.exp_pos _) h12
    rw [Real.log_exp] at this
    linarith

/-- Bob's downward level loop `j, j - 1, ..., 0` in Algorithm 10 (`Appendix A.1`). -/
def alg10Search {m n : Nat} (M : Fin m → Fin n → ZMod 3) (k : Nat)
    (syn : Nat → Fin m → ZMod 3) : Nat → Fin n → ZMod 3
  | 0 => recoverKSparse (by decide) M (16 * k) (syn 0)
  | j + 1 =>
      let w := recoverKSparse (by decide) M (16 * k) (syn (j + 1))
      if k ≤ zmodWeightNat w then w else alg10Search M k syn j

/-- Extract up to `k` nonzero support coordinates of `w : Fin n → ZMod 3`. -/
def takeKSupport {n : Nat} (k : Nat) (w : Fin n → ZMod 3) : Finset (Fin n) :=
  (((List.finRange n).filter fun i => decide (w i ≠ 0)).take k).toFinset

/-- Properties of `takeKSupport k w`: subset of `zmodSupport w` and cardinality
`min k (zmodHammingWeight w)`. -/
theorem takeKSupport_spec {n : Nat} (k : Nat) (w : Fin n → ZMod 3) :
    takeKSupport k w ⊆ zmodSupport w ∧ (takeKSupport k w).card = min k (zmodHammingWeight w) := by
  classical
  let xs := (List.finRange n).filter fun i => decide (w i ≠ 0)
  have hnd : xs.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
  have hlen : xs.length = zmodHammingWeight w := by
    rw [← zmodWeightNat_eq w]
    dsimp only [zmodWeightNat, xs]
    rw [List.countP_eq_length_filter]
  have hnd_take : (xs.take k).Nodup := hnd.sublist (List.take_sublist _ _)
  refine ⟨?_, ?_⟩
  · intro i hi
    have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hi)
    have hf := List.mem_filter.mp hmem
    simp only [decide_eq_true_eq] at hf
    simpa [zmodSupport] using hf.2
  · dsimp only [takeKSupport]
    rw [List.toFinset_card_of_nodup hnd_take, List.length_take, hlen]

/-- Case-1 invariant for `alg10Search`: if `j* ≤ u`, `k ≤ ‖a j*‖₀`, and every level `j ∈ [j*, u]`
satisfies `syn j = M * a j` and `‖a j‖₀ ≤ 16 * k`, then `alg10Search M k syn u = a j'` for some
`j* ≤ j' ≤ u` with `k ≤ ‖a j'‖₀`. -/
theorem alg10Search_case1_spec {m n : Nat} (M : Fin m → Fin n → ZMod 3) (k jStar : Nat)
    (hsep : ∀ w w' : Fin n → ZMod 3,
      zmodHammingWeight w ≤ 16 * k → zmodHammingWeight w' ≤ 16 * k → w ≠ w' →
      zmodMatVecMul M w ≠ zmodMatVecMul M w')
    (syn : Nat → Fin m → ZMod 3) (a : Nat → Fin n → ZMod 3) :
    ∀ u : Nat, jStar ≤ u → k ≤ zmodHammingWeight (a jStar) →
      (∀ j : Nat, jStar ≤ j → j ≤ u →
        syn j = zmodMatVecMul M (a j) ∧ zmodHammingWeight (a j) ≤ 16 * k) →
      ∃ j' : Nat, jStar ≤ j' ∧ j' ≤ u ∧
        alg10Search M k syn u = a j' ∧ k ≤ zmodHammingWeight (a j')
  | 0, hj0, hkj, hrec => by
      have hjz : jStar = 0 := by omega
      subst hjz
      have ⟨hs0, hw0⟩ := hrec 0 le_rfl le_rfl
      refine ⟨0, le_rfl, le_rfl, ?_, hkj⟩
      dsimp only [alg10Search]
      rw [hs0]
      exact knpw17_corollary4_sparse_recovery (by decide) M (16 * k) hsep (a 0) hw0
  | u + 1, hju, hkj, hrec => by
      have ⟨hs, hw⟩ := hrec (u + 1) hju le_rfl
      have hwu : recoverKSparse (by decide) M (16 * k) (syn (u + 1)) = a (u + 1) := by
        rw [hs]
        exact knpw17_corollary4_sparse_recovery (by decide) M (16 * k) hsep (a (u + 1)) hw
      dsimp only [alg10Search]
      rw [hwu, zmodWeightNat_eq]
      by_cases hk1 : k ≤ zmodHammingWeight (a (u + 1))
      · exact ⟨u + 1, hju, le_rfl, by simp [hk1], hk1⟩
      · have hjle : jStar ≤ u := by
          by_contra hgt
          have heq : jStar = u + 1 := by omega
          subst heq
          exact hk1 hkj
        have hsub := alg10Search_case1_spec M k jStar hsep syn a u hjle hkj
          fun j hj1 hj2 => hrec j hj1 (Nat.le_succ_of_le hj2)
        rcases hsub with ⟨j', hj1, hj2, heq, hkj'⟩
        simp only [hk1, ↓reduceIte]
        exact ⟨j', hj1, Nat.le_succ_of_le hj2, heq, hkj'⟩

/-- Case-2 invariant for `alg10Search`: if every level `j ≤ u` satisfies `syn j = M * a j` and
`‖a j‖₀ ≤ 16 * k`, then `alg10Search M k syn u = a j'` for some `j' ≤ u` with
`k ≤ ‖a j'‖₀ ∨ j' = 0`. -/
theorem alg10Search_case2_spec {m n : Nat} (M : Fin m → Fin n → ZMod 3) (k : Nat)
    (hsep : ∀ w w' : Fin n → ZMod 3,
      zmodHammingWeight w ≤ 16 * k → zmodHammingWeight w' ≤ 16 * k → w ≠ w' →
      zmodMatVecMul M w ≠ zmodMatVecMul M w')
    (syn : Nat → Fin m → ZMod 3) (a : Nat → Fin n → ZMod 3) :
    ∀ u : Nat,
      (∀ j : Nat, j ≤ u → syn j = zmodMatVecMul M (a j) ∧ zmodHammingWeight (a j) ≤ 16 * k) →
      ∃ j' : Nat, j' ≤ u ∧ alg10Search M k syn u = a j' ∧
        (k ≤ zmodHammingWeight (a j') ∨ j' = 0)
  | 0, hrec => by
      have ⟨hs0, hw0⟩ := hrec 0 le_rfl
      refine ⟨0, le_rfl, ?_, Or.inr rfl⟩
      dsimp only [alg10Search]
      rw [hs0]
      exact knpw17_corollary4_sparse_recovery (by decide) M (16 * k) hsep (a 0) hw0
  | u + 1, hrec => by
      have ⟨hs, hw⟩ := hrec (u + 1) le_rfl
      have hwu : recoverKSparse (by decide) M (16 * k) (syn (u + 1)) = a (u + 1) := by
        rw [hs]
        exact knpw17_corollary4_sparse_recovery (by decide) M (16 * k) hsep (a (u + 1)) hw
      dsimp only [alg10Search]
      rw [hwu, zmodWeightNat_eq]
      by_cases hk1 : k ≤ zmodHammingWeight (a (u + 1))
      · exact ⟨u + 1, le_rfl, by simp [hk1], Or.inl hk1⟩
      · have hsub := alg10Search_case2_spec M k hsep syn a u
          fun j hj => hrec j (Nat.le_succ_of_le hj)
        rcases hsub with ⟨j', hj', heq, hdisj⟩
        simp only [hk1, ↓reduceIte]
        exact ⟨j', Nat.le_succ_of_le hj', heq, hdisj⟩

/-- **KNPW17 Algorithm 10 (`Appendix A.1`) Correctness Theorem:**
For `1 ≤ k` and `32 * k ≤ n`, let `L = Nat.log 2 (n / k)` and let `M` be a separating `F_3`
matrix for sparsity `16 * k` with `m = 32 * k * Nat.clog 3 (3 * (3 * n / (32 * k) + 1))` rows
from `knpw17_lemma9_linear_sketch_f3`. Sending `(v_0, ..., v_L)` over `F_3` uses
`c = 2 * (L + 1) * m ≤ 64 * k * (Nat.log 2 (n / k) + 1) ^ 2` bits and solves `URKRel n k` with
error at most `2 * Real.exp (-4 * k) + Real.exp (-(k : ℝ) / 4)`. -/
theorem knpw17_alg10_protocol_correct {n k : Nat} (hk : 1 ≤ k) (hkn : 32 * k ≤ n) :
    let L := Nat.log 2 (n / k)
    let m := 2 * (16 * k) * Nat.clog 3 (3 * (3 * n / (2 * (16 * k)) + 1))
    let c := 2 * (L + 1) * m
    c ≤ 64 * k * (Nat.log 2 (n / k) + 1) ^ 2 ∧
      HasOneWayRandRelCost (URKRel n k) c (2 * Real.exp (-4 * (k : ℝ)) + Real.exp (-(k : ℝ) / 4)) := by
  classical
  let L := Nat.log 2 (n / k)
  let m := 2 * (16 * k) * Nat.clog 3 (3 * (3 * n / (2 * (16 * k)) + 1))
  let c := 2 * (L + 1) * m
  have hc_bound : c ≤ 64 * k * (Nat.log 2 (n / k) + 1) ^ 2 := by
    have hq_ge : 32 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    have hL_ge : 5 ≤ L := by
      have hlog5 : Nat.log 2 32 ≤ L := Nat.log_mono_right hq_ge
      have hval : Nat.log 2 32 = 5 := by decide
      omega
    have hlt_n : n < k * 2 ^ (L + 1) := by
      have hdiv_lt : n / k < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) (n / k)
      by_contra hge
      push Not at hge
      have hle := (Nat.le_div_iff_mul_le hk).mpr (by linarith : 2 ^ (L + 1) * k ≤ n)
      omega
    have harg_le : 3 * (3 * n / (2 * (16 * k)) + 1) ≤ 3 ^ (L + 1) := by
      have h3n_lt : 3 * n / (2 * (16 * k)) < 3 * 2 ^ (L + 1) / 32 + 1 := by
        refine (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * (16 * k))).mpr ?_
        have h1 : 3 * n < 3 * k * 2 ^ (L + 1) := by nlinarith
        have hdiv_mod := Nat.div_add_mod (3 * 2 ^ (L + 1)) 32
        have hmod_le : (3 * 2 ^ (L + 1)) % 32 < 32 := Nat.mod_lt _ (by decide)
        have h2 : 3 * 2 ^ (L + 1) < 32 * (3 * 2 ^ (L + 1) / 32 + 1) := by omega
        have h3 : 3 * k * 2 ^ (L + 1) ≤ (3 * 2 ^ (L + 1) / 32 + 1) * (2 * (16 * k)) := by
          calc
            3 * k * 2 ^ (L + 1) = k * (3 * 2 ^ (L + 1)) := by ring
            _ ≤ k * (32 * (3 * 2 ^ (L + 1) / 32 + 1)) := Nat.mul_le_mul_left k h2.le
            _ = (3 * 2 ^ (L + 1) / 32 + 1) * (2 * (16 * k)) := by ring
        omega
      have h2pow_ge : 64 ≤ 2 ^ (L + 1) := by
        calc
          64 = 2 ^ (5 + 1) := by decide
          _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : 3 * (3 * n / (2 * (16 * k)) + 1) ≤ 2 ^ (L + 1) := by
        have hq := Nat.div_mul_le_self (3 * 2 ^ (L + 1)) 32
        omega
      have h2 : 2 ^ (L + 1) ≤ 3 ^ (L + 1) := Nat.pow_le_pow_left (by decide) _
      exact le_trans h1 h2
    have hclog_le : Nat.clog 3 (3 * (3 * n / (2 * (16 * k)) + 1)) ≤ L + 1 := by
      calc
        Nat.clog 3 (3 * (3 * n / (2 * (16 * k)) + 1))
            ≤ Nat.clog 3 (3 ^ (L + 1)) := Nat.clog_mono_right 3 harg_le
        _ = L + 1 := Nat.clog_pow 3 (L + 1) (by decide)
    calc
      c = 2 * (L + 1) * (2 * (16 * k) * Nat.clog 3 (3 * (3 * n / (2 * (16 * k)) + 1))) := rfl
      _ = 64 * k * ((L + 1) * Nat.clog 3 (3 * (3 * n / (2 * (16 * k)) + 1))) := by ring
      _ ≤ 64 * k * ((L + 1) * (L + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hclog_le)
      _ = 64 * k * (Nat.log 2 (n / k) + 1) ^ 2 := by
          dsimp only [L]; ring
  refine ⟨hc_bound, ?_⟩
  obtain ⟨M, hsep⟩ := knpw17_lemma9_linear_sketch_f3 (n := n) (k := 16 * k)
    (by omega) (by omega)
  change ∀ w w' : Fin n → ZMod 3,
    zmodHammingWeight w ≤ 16 * k → zmodHammingWeight w' ≤ 16 * k → w ≠ w' →
    zmodMatVecMul M w ≠ zmodMatVecMul M w' at hsep
  let seeds := Fintype.card (HashSampleSpace n L)
  have hseeds_pos : 0 < seeds := Fintype.card_pos
  let eqH : Fin seeds ≃ HashSampleSpace n L := (Fintype.equivFin (HashSampleSpace n L)).symm
  let B := 3 ^ m
  have hB_pos : 0 < B := pow_pos (by decide) m
  have hpow_le : B ^ (L + 1) ≤ 2 ^ c := by
    calc
      B ^ (L + 1) = (3 ^ m) ^ (L + 1) := rfl
      _ = 3 ^ ((L + 1) * m) := by rw [← pow_mul, mul_comm m (L + 1)]
      _ ≤ (2 ^ 2) ^ ((L + 1) * m) := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ c := by rw [← pow_mul]; dsimp only [c]; ring
  let aliceMsg : HashSampleSpace n L → Assignment n → Fin (2 ^ c) := fun ω x =>
    let coords : Fin (L + 1) → Nat := fun j =>
      encodeZMod3 m (zmodMatVecMul M (assignMaskedZMod3 x fun i => hashHit j i ω))
    ⟨encodeTuple B (L + 1) coords,
      lt_of_lt_of_le (encodeTuple_lt hB_pos (L + 1) coords fun j => encodeZMod3_lt m _) hpow_le⟩
  let bobOut : HashSampleSpace n L → Fin (2 ^ c) → Assignment n → Finset (Fin n) :=
    fun ω msg y =>
      let tuple := decodeTuple B (L + 1) msg.1
      let syn : Nat → Fin m → ZMod 3 := fun j =>
        if hj : j < L + 1 then
          decodeZMod3 m (tuple ⟨j, hj⟩) -
            zmodMatVecMul M (assignMaskedZMod3 y fun i => hashHit ⟨j, hj⟩ i ω)
        else 0
      takeKSupport k (alg10Search M k syn L)
  let P : OneWayRandRelProtocol (Assignment n) (Assignment n) (Finset (Fin n)) c :=
    { seeds := seeds
      μ := fun _ => (seeds : ℝ)⁻¹
      μ_nonneg := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
      μ_sum := by
        have hs_ne : (seeds : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hseeds_pos.ne'
        simp [Finset.sum_const, nsmul_eq_mul, hs_ne]
      alice := fun r x => aliceMsg (eqH r) x
      bob := fun r msg y => bobOut (eqH r) msg y }
  refine ⟨P, fun x y ⟨S0, hS0⟩ => ?_⟩
  have hne : x ≠ y := hS0.1
  let d := (diffSet x y).card
  have hd_pos : 0 < d := by
    have ⟨i0, hi0⟩ := Function.ne_iff.mp hne
    exact Finset.card_pos.mpr ⟨i0, mem_diffSet.mpr hi0⟩
  have hd_le_n : d ≤ n := by
    calc
      d ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Finset.card_fin n
  let aVec : HashSampleSpace n L → Fin (L + 1) → Fin n → ZMod 3 := fun ω j =>
    assignMaskedZMod3 x (fun i => hashHit j i ω) -
      assignMaskedZMod3 y (fun i => hashHit j i ω)
  have hsyn_eq : ∀ (ω : HashSampleSpace n L) (j : Nat) (hj : j < L + 1),
      decodeZMod3 m (decodeTuple B (L + 1) (aliceMsg ω x).1 ⟨j, hj⟩) -
          zmodMatVecMul M (assignMaskedZMod3 y fun i => hashHit ⟨j, hj⟩ i ω) =
        zmodMatVecMul M (aVec ω ⟨j, hj⟩) := by
    intro ω j hj
    dsimp only [aliceMsg]
    rw [decodeTuple_encode hB_pos (L + 1) _ (fun ℓ => encodeZMod3_lt m _), decodeZMod3_encode]
    exact zmodMatVecMul_sub M _ _
  have haVec_supp : ∀ (ω : HashSampleSpace n L) (j : Fin (L + 1)),
      zmodSupport (aVec ω j) ⊆ diffSet x y := by
    intro ω j i hi
    dsimp only [aVec] at hi
    rw [zmodSupport_assignMaskedZMod3_sub] at hi
    exact (Finset.mem_filter.mp hi).1
  have haVec_zero : ∀ ω : HashSampleSpace n L,
      zmodSupport (aVec ω 0) = diffSet x y ∧
      zmodHammingWeight (aVec ω 0) = d := by
    intro ω
    have hs : zmodSupport (aVec ω 0) = diffSet x y := by
      dsimp only [aVec]
      rw [zmodSupport_assignMaskedZMod3_sub]
      ext i
      simp [hashHit_zero]
    exact ⟨hs, by unfold zmodHammingWeight; rw [hs]⟩
  have hn_lt_L : n < 2 * k * 2 ^ L := by
    have hdiv_lt : n / k < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) (n / k)
    have h1 : n < k * 2 ^ (L + 1) := by
      by_contra hge
      push Not at hge
      have hle := (Nat.le_div_iff_mul_le hk).mpr (by linarith : 2 ^ (L + 1) * k ≤ n)
      omega
    rw [Nat.pow_succ] at h1
    linarith
  have hd_lt_L : d < 2 * k * 2 ^ L := lt_of_le_of_lt hd_le_n hn_lt_L
  let Sstar := (Finset.range (L + 1)).filter fun j => 2 * k * 2 ^ j ≤ d
  let jStar : Nat :=
    if h : 2 * k ≤ d then
      have h0mem : 0 ∈ Sstar := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos L),
        by simpa using h⟩
      Sstar.max' ⟨0, h0mem⟩
    else 0
  have hjStar_lt_L : jStar < L := by
    by_cases h2k : 2 * k ≤ d
    · have h0mem : 0 ∈ Sstar := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos L),
        by simpa using h2k⟩
      have hj_eq : jStar = Sstar.max' ⟨0, h0mem⟩ := by simp [jStar, h2k]
      have hmax_mem : jStar ∈ Sstar := by rw [hj_eq]; exact Finset.max'_mem Sstar ⟨0, h0mem⟩
      have hle_L : jStar ≤ L := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hmax_mem).1
        omega
      have hcond : 2 * k * 2 ^ jStar ≤ d := (Finset.mem_filter.mp hmax_mem).2
      by_contra hge
      have heq : jStar = L := by omega
      rw [heq] at hcond
      exact absurd hcond (not_le_of_gt hd_lt_L)
    · simp only [jStar, h2k, ↓reduceDIte]
      have hq_ge : 32 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
      have hlog5 : Nat.log 2 32 ≤ L := Nat.log_mono_right hq_ge
      have hval : Nat.log 2 32 = 5 := by decide
      omega
  have hjStar_upper : d < 4 * k * 2 ^ jStar := by
    by_cases h2k : 2 * k ≤ d
    · have h0mem : 0 ∈ Sstar := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos L),
        by simpa using h2k⟩
      have hj_eq : jStar = Sstar.max' ⟨0, h0mem⟩ := by simp [jStar, h2k]
      have hnot : ¬ (jStar + 1 ∈ Sstar) := by
        intro hmem
        have := Finset.le_max' Sstar (jStar + 1) hmem
        omega
      have hrange : jStar + 1 ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
      have hfail : ¬ (2 * k * 2 ^ (jStar + 1) ≤ d) := fun hc =>
        hnot (Finset.mem_filter.mpr ⟨hrange, hc⟩)
      rw [Nat.pow_succ] at hfail
      have h2_eq : 2 * k * (2 ^ jStar * 2) = 4 * k * 2 ^ jStar := by ring
      omega
    · simp only [jStar, h2k, ↓reduceDIte, pow_zero, mul_one]
      omega
  have hjStar_lower : 2 * k ≤ d → 2 * k * 2 ^ jStar ≤ d := by
    intro h2k
    have h0mem : 0 ∈ Sstar := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos L),
      by simpa using h2k⟩
    have hj_eq : jStar = Sstar.max' ⟨0, h0mem⟩ := by simp [jStar, h2k]
    rw [hj_eq]
    exact (Finset.mem_filter.mp (Finset.max'_mem Sstar ⟨0, h0mem⟩)).2
  let E : HashSampleSpace n L → Prop := fun ω =>
    ∀ j : Fin (L + 1), jStar ≤ j.1 → zmodHammingWeight (aVec ω j) ≤ 16 * k
  let F : HashSampleSpace n L → Prop := fun ω =>
    d < 2 * k ∨ k ≤ zmodHammingWeight (aVec ω ⟨jStar, by omega⟩)
  have hgood_sol : ∀ ω : HashSampleSpace n L, E ω → F ω →
      URKRel n k x y (bobOut ω (aliceMsg ω x) y) := by
    intro ω hE hF
    dsimp only [bobOut]
    let syn : Nat → Fin m → ZMod 3 := fun j =>
      if hj : j < L + 1 then
        decodeZMod3 m (decodeTuple B (L + 1) (aliceMsg ω x).1 ⟨j, hj⟩) -
          zmodMatVecMul M (assignMaskedZMod3 y fun i => hashHit ⟨j, hj⟩ i ω)
      else 0
    let aFun : Nat → Fin n → ZMod 3 := fun j =>
      if hj : j < L + 1 then aVec ω ⟨j, hj⟩ else 0
    by_cases h2k : 2 * k ≤ d
    · have hFj : k ≤ zmodHammingWeight (aFun jStar) := by
        have hjlt : jStar < L + 1 := by omega
        simp only [aFun, hjlt, ↓reduceDIte]
        rcases hF with hlt | hkge
        · omega
        · exact hkge
      have hrec : ∀ j : Nat, jStar ≤ j → j ≤ L →
          syn j = zmodMatVecMul M (aFun j) ∧ zmodHammingWeight (aFun j) ≤ 16 * k := by
        intro j hj1 hj2
        have hjlt : j < L + 1 := by omega
        refine ⟨?_, ?_⟩
        · simp only [syn, aFun, hjlt, ↓reduceDIte]
          exact hsyn_eq ω j hjlt
        · simp only [aFun, hjlt, ↓reduceDIte]
          exact hE ⟨j, hjlt⟩ hj1
      obtain ⟨j', hj'1, hj'2, hsearch, hkj'⟩ :=
        alg10Search_case1_spec M k jStar hsep syn aFun L (by omega) hFj hrec
      rw [hsearch]
      have ⟨hsub_w, hcard_w⟩ := takeKSupport_spec k (aFun j')
      have ha_supp : zmodSupport (aFun j') ⊆ diffSet x y := by
        have hjlt : j' < L + 1 := by omega
        simp only [aFun, hjlt, ↓reduceDIte]
        exact haVec_supp ω ⟨j', hjlt⟩
      refine ⟨hne, le_trans hsub_w ha_supp, ?_⟩
      rw [hcard_w]
      have hmin1 : min k (zmodHammingWeight (aFun j')) = k := min_eq_left hkj'
      have hmin2 : min k d = k := min_eq_left (by omega)
      rw [hmin1, hmin2]
    · have hjs0 : jStar = 0 := by simp only [jStar, h2k, ↓reduceDIte]
      have hrec : ∀ j : Nat, j ≤ L →
          syn j = zmodMatVecMul M (aFun j) ∧ zmodHammingWeight (aFun j) ≤ 16 * k := by
        intro j hj
        have hjlt : j < L + 1 := by omega
        refine ⟨?_, ?_⟩
        · simp only [syn, aFun, hjlt, ↓reduceDIte]
          exact hsyn_eq ω j hjlt
        · simp only [aFun, hjlt, ↓reduceDIte]
          exact hE ⟨j, hjlt⟩ (by omega)
      obtain ⟨j', hj'2, hsearch, hdisj⟩ := alg10Search_case2_spec M k hsep syn aFun L hrec
      rw [hsearch]
      have ⟨hsub_w, hcard_w⟩ := takeKSupport_spec k (aFun j')
      have ha_supp : zmodSupport (aFun j') ⊆ diffSet x y := by
        have hjlt : j' < L + 1 := by omega
        simp only [aFun, hjlt, ↓reduceDIte]
        exact haVec_supp ω ⟨j', hjlt⟩
      refine ⟨hne, le_trans hsub_w ha_supp, ?_⟩
      rw [hcard_w]
      rcases hdisj with hkge | rfl
      · have hsub_d : zmodHammingWeight (aFun j') ≤ d := by
          change (zmodSupport (aFun j')).card ≤ (diffSet x y).card
          exact Finset.card_le_card ha_supp
        have hmin1 : min k (zmodHammingWeight (aFun j')) = k := min_eq_left hkge
        have hmin2 : min k d = k := min_eq_left (le_trans hkge hsub_d)
        rw [hmin1, hmin2]
      · have hzero : zmodHammingWeight (aFun 0) = d := by
          have hzlt : 0 < L + 1 := Nat.succ_pos L
          simp only [aFun, hzlt, ↓reduceDIte]
          exact (haVec_zero ω).2
        rw [hzero]
  let D := PNP.IK10MomentMethodChernoffCore.unifProbDist (HashSampleSpace n L)
  have hd_card : Fintype.card (diffSet x y) = d := Fintype.card_coe (diffSet x y)
  let eDiff : Fin d ≃ diffSet x y := (Fintype.equivFinOfCardEq hd_card).symm
  have hhit_eq : ∀ (j : Fin (L + 1)) (ω : HashSampleSpace n L),
      zmodHammingWeight (aVec ω j) =
        PNP.IK10MomentMethodChernoffCore.hitCount (fun t ω' => hashHit j (eDiff t).1 ω') ω := by
    intro j ω
    have heq_set :
        zmodSupport (aVec ω j) =
          (PNP.IK10MomentMethodChernoffCore.hitSet
            (fun t ω' => hashHit j (eDiff t).1 ω') ω).image (fun t => (eDiff t).1) := by
      ext i
      dsimp only [aVec]
      rw [zmodSupport_assignMaskedZMod3_sub, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro ⟨hi_diff, hhash⟩
        refine ⟨eDiff.symm ⟨i, hi_diff⟩, ?_, ?_⟩
        · simp only [PNP.IK10MomentMethodChernoffCore.hitSet, Finset.mem_filter,
            Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          exact hhash
        · simp
      · rintro ⟨t, ht, rfl⟩
        simp only [PNP.IK10MomentMethodChernoffCore.hitSet, Finset.mem_filter,
          Finset.mem_univ, true_and] at ht
        exact ⟨(eDiff t).2, ht⟩
    unfold zmodHammingWeight PNP.IK10MomentMethodChernoffCore.hitCount
    rw [heq_set, Finset.card_image_of_injective]
    intro t1 t2 h12
    exact eDiff.injective (Subtype.ext h12)
  have hF_fail : PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => ¬ F ω) ≤
      Real.exp (-(k : ℝ) / 4) := by
    by_cases h2k : 2 * k ≤ d
    · have h2k_j : 2 * k * 2 ^ jStar ≤ d := hjStar_lower h2k
      by_cases hjz : jStar = 0
      · have hnone : ∀ ω, ¬ ¬ F ω := by
          intro ω hnot
          apply hnot
          right
          have hzero : zmodHammingWeight (aVec ω ⟨jStar, by omega⟩) = d := by
            have heq : (⟨jStar, by omega⟩ : Fin (L + 1)) = 0 :=
              Fin.ext hjz
            rw [heq]
            exact (haVec_zero ω).2
          omega
        have hzero_p : PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => ¬ F ω) = 0 := by
          unfold PNP.IK10MomentMethodChernoffCore.probEvent
          refine Finset.sum_eq_zero fun ω _ => ?_
          simp [hnone ω]
        rw [hzero_p]
        exact (Real.exp_pos _).le
      · have hjpos : 1 ≤ jStar := Nat.pos_of_ne_zero hjz
        let jF : Fin (L + 1) := ⟨jStar, by omega⟩
        let XF : Fin d → HashSampleSpace n L → Bool := fun t ω => hashHit jF (eDiff t).1 ω
        let δF : ℝ := 1 / ((2 ^ jStar : Nat) : ℝ)
        let γF : ℝ := (k : ℝ) / (d : ℝ)
        have hδ_pos : 0 < δF := div_pos zero_lt_one (Nat.cast_pos.mpr (pow_pos (by decide) _))
        have hδ_le_half : δF ≤ 1 / 2 := by
          dsimp only [δF]
          have hpow2 : (2 : ℝ) ≤ ((2 ^ jStar : Nat) : ℝ) := by
            exact_mod_cast (by
              calc
                2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ jStar := Nat.pow_le_pow_right (by decide) hjpos)
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        have hδ_lt1 : δF < 1 := lt_of_le_of_lt hδ_le_half (by norm_num)
        have hd_r_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        have hγ_pos : 0 < γF := div_pos (Nat.cast_pos.mpr hk) hd_r_pos
        have hγ_le_half_δ : γF ≤ δF / 2 := by
          dsimp only [γF, δF]
          have hpow_pos : (0 : ℝ) < ((2 ^ jStar : Nat) : ℝ) :=
            Nat.cast_pos.mpr (pow_pos (by decide) _)
          rw [div_div, div_le_div_iff₀ hd_r_pos (by positivity)]
          exact_mod_cast (by linarith : k * (2 ^ jStar * 2) ≤ 1 * d)
        have hγδ : γF < δF := lt_of_le_of_lt hγ_le_half_δ (by linarith)
        have hmono_ev : PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => ¬ F ω) ≤
            PNP.IK10MomentMethodChernoffCore.probEvent D
              (fun ω => (PNP.IK10MomentMethodChernoffCore.hitCount XF ω : ℝ) ≤ γF * (d : ℝ)) := by
          refine PNP.IK10MomentMethodChernoffCore.probEvent_mono D fun ω hnot => ?_
          have hlt_k : zmodHammingWeight (aVec ω jF) < k := by
            by_contra hkge
            exact hnot (Or.inr (Nat.le_of_not_lt hkge))
          rw [hhit_eq jF ω] at hlt_k
          have hγd : γF * (d : ℝ) = (k : ℝ) := by
            dsimp only [γF]; field_simp [hd_r_pos.ne']
          rw [hγd]
          exact_mod_cast hlt_k.le
        have hComp : PNP.IK10MomentMethodChernoffCore.HasAllSubsetProdBound
            D (fun t ω => !XF t ω) (1 - δF) :=
          hashHit_not_hasAllSubsetProdBound jF (diffSet x y) eDiff
        have hkl := PNP.IK10MomentMethodChernoffCore.ik10_chernoff_kl_lower D XF
          hγ_pos hγδ hδ_lt1 hComp
        have hkl_lb := klDiv_lower_ge_sq_div hγ_pos hγδ.le hδ_lt1
        have hexp_ge : (k : ℝ) / 4 ≤ (d : ℝ) * PNP.IK10MomentMethodChernoffCore.klDiv γF δF := by
          have hdiff_ge : δF / 2 ≤ δF - γF := by linarith
          have hsq_ge : (δF / 2) ^ 2 / (2 * δF) ≤ (δF - γF) ^ 2 / (2 * δF) :=
            div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hdiff_ge 2) (by positivity)
          have hsimp : (δF / 2) ^ 2 / (2 * δF) = δF / 8 := by
            field_simp [hδ_pos.ne']
            ring
          have hdδ_ge : (2 * (k : ℝ)) ≤ (d : ℝ) * δF := by
            dsimp only [δF]
            rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.mpr (pow_pos (by decide) _))]
            exact_mod_cast h2k_j
          calc
            (k : ℝ) / 4 = (2 * (k : ℝ)) / 8 := by ring
            _ ≤ ((d : ℝ) * δF) / 8 := div_le_div_of_nonneg_right hdδ_ge (by norm_num)
            _ = (d : ℝ) * (δF / 8) := by ring
            _ = (d : ℝ) * ((δF / 2) ^ 2 / (2 * δF)) := by rw [hsimp]
            _ ≤ (d : ℝ) * ((δF - γF) ^ 2 / (2 * δF)) :=
                mul_le_mul_of_nonneg_left hsq_ge hd_r_pos.le
            _ ≤ (d : ℝ) * PNP.IK10MomentMethodChernoffCore.klDiv γF δF :=
                mul_le_mul_of_nonneg_left hkl_lb hd_r_pos.le
        refine le_trans hmono_ev (le_trans hkl (Real.exp_le_exp.mpr ?_))
        linarith
    · have hnone : ∀ ω, ¬ ¬ F ω := fun ω hnot => hnot (Or.inl (Nat.lt_of_not_le h2k))
      have hzero_p : PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => ¬ F ω) = 0 := by
        unfold PNP.IK10MomentMethodChernoffCore.probEvent
        refine Finset.sum_eq_zero fun ω _ => ?_
        simp [hnone ω]
      rw [hzero_p]
      exact (Real.exp_pos _).le
  let topLevels : Finset (Fin (L + 1)) := Finset.univ.filter fun j : Fin (L + 1) => jStar ≤ j.1
  have hE_level : ∀ j ∈ topLevels,
      PNP.IK10MomentMethodChernoffCore.probEvent D
          (fun ω => ¬ (zmodHammingWeight (aVec ω j) ≤ 16 * k)) ≤
        Real.exp (-4 * (k : ℝ)) * (Real.exp (-8 * (k : ℝ))) ^ (j.1 - jStar) := by
    intro j hj
    have hj_ge : jStar ≤ j.1 := (Finset.mem_filter.mp hj).2
    by_cases hdn : d ≤ 16 * k
    · have hnone : ∀ ω, ¬ ¬ (zmodHammingWeight (aVec ω j) ≤ 16 * k) := by
        intro ω hnot
        apply hnot
        have hsub : zmodHammingWeight (aVec ω j) ≤ d :=
          Finset.card_le_card (haVec_supp ω j)
        omega
      have hzero_p : PNP.IK10MomentMethodChernoffCore.probEvent D
          (fun ω => ¬ (zmodHammingWeight (aVec ω j) ≤ 16 * k)) = 0 := by
        unfold PNP.IK10MomentMethodChernoffCore.probEvent
        refine Finset.sum_eq_zero fun ω _ => ?_
        simp [hnone ω]
      rw [hzero_p]
      exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _)
    · have hd16 : 16 * k < d := Nat.lt_of_not_le hdn
      have hj_pos : 1 ≤ j.1 := by
        by_contra hj0
        have hjz : j.1 = 0 := by omega
        have hjstar0 : jStar = 0 := by omega
        rw [hjstar0] at hjStar_upper
        simp at hjStar_upper
        omega
      let Xj : Fin d → HashSampleSpace n L → Bool := fun t ω => hashHit j (eDiff t).1 ω
      let δj : ℝ := 1 / ((2 ^ j.1 : Nat) : ℝ)
      let γj : ℝ := (16 * (k : ℝ)) / (d : ℝ)
      have hd_r_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hδ_pos : 0 < δj := div_pos zero_lt_one (Nat.cast_pos.mpr (pow_pos (by decide) _))
      have hγ_pos : 0 < γj := div_pos (by positivity) hd_r_pos
      have hγ_lt1 : γj < 1 := by
        dsimp only [γj]
        rw [div_lt_one hd_r_pos]
        exact_mod_cast hd16
      let r := j.1 - jStar
      have hj_eq_r : j.1 = jStar + r := by omega
      have hratio_ge : 4 * (2 : ℝ) ^ r ≤ γj / δj := by
        dsimp only [γj, δj]
        have h2j_eq : (2 : ℝ) ^ j.1 = (2 : ℝ) ^ jStar * (2 : ℝ) ^ r := by
          rw [hj_eq_r, pow_add]
        have h2j_cast : ((2 ^ j.1 : Nat) : ℝ) = (2 : ℝ) ^ jStar * (2 : ℝ) ^ r := by
          rw [← h2j_eq]
          norm_cast
        rw [div_div_eq_mul_div, div_one, h2j_cast, div_mul_eq_mul_div,
          le_div_iff₀ hd_r_pos]
        have hd_lt_r : (d : ℝ) < 4 * (k : ℝ) * (2 : ℝ) ^ jStar := by
          exact_mod_cast hjStar_upper
        have hpos_r : 0 ≤ (2 : ℝ) ^ r := pow_nonneg (by norm_num) _
        nlinarith
      have hδ_lt_γ : δj < γj := by
        have h4ge : (4 : ℝ) ≤ 4 * (2 : ℝ) ^ r := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
          linarith
        have hgt1 : 1 < γj / δj := by linarith
        rwa [lt_div_iff₀ hδ_pos, one_mul] at hgt1
      have hmono_ev :
          PNP.IK10MomentMethodChernoffCore.probEvent D
              (fun ω => ¬ (zmodHammingWeight (aVec ω j) ≤ 16 * k)) ≤
            PNP.IK10MomentMethodChernoffCore.probEvent D
              (fun ω => γj * (d : ℝ) ≤ (PNP.IK10MomentMethodChernoffCore.hitCount Xj ω : ℝ)) := by
        refine PNP.IK10MomentMethodChernoffCore.probEvent_mono D fun ω hnot => ?_
        have hlt : 16 * k < zmodHammingWeight (aVec ω j) := Nat.lt_of_not_le hnot
        rw [hhit_eq j ω] at hlt
        have hγd : γj * (d : ℝ) = 16 * (k : ℝ) := by
          dsimp only [γj]; field_simp [hd_r_pos.ne']
        rw [hγd]
        exact_mod_cast hlt.le
      have hAll : PNP.IK10MomentMethodChernoffCore.HasAllSubsetProdBound D Xj δj :=
        hashHit_hasAllSubsetProdBound j (diffSet x y) eDiff
      have hkl := PNP.IK10MomentMethodChernoffCore.ik10_chernoff_kl_upper D Xj
        hδ_pos hδ_lt_γ hγ_lt1 hAll
      have hkl_lb := klDiv_upper_ge_log_ratio hδ_pos hδ_lt_γ hγ_lt1
      have ⟨hlog4, hlog2⟩ := log_four_sub_one_ge_quarter
      have hlog_ratio : 1 / 4 + (r : ℝ) / 2 ≤ Real.log (γj / δj) - 1 := by
        have h42_pos : 0 < 4 * (2 : ℝ) ^ r := by positivity
        have hle := Real.log_le_log h42_pos hratio_ge
        rw [Real.log_mul (by norm_num) (pow_ne_zero r (by norm_num)), Real.log_pow] at hle
        nlinarith
      have hexp_ge : 4 * (k : ℝ) + 8 * (k : ℝ) * (r : ℝ) ≤
          (d : ℝ) * PNP.IK10MomentMethodChernoffCore.klDiv γj δj := by
        have hdk : (d : ℝ) * γj = 16 * (k : ℝ) := by
          dsimp only [γj]; field_simp [hd_r_pos.ne']
        calc
          4 * (k : ℝ) + 8 * (k : ℝ) * (r : ℝ) = (16 * (k : ℝ)) * (1 / 4 + (r : ℝ) / 2) := by ring
          _ ≤ (16 * (k : ℝ)) * (Real.log (γj / δj) - 1) :=
              mul_le_mul_of_nonneg_left hlog_ratio (by positivity)
          _ = (d : ℝ) * (γj * (Real.log (γj / δj) - 1)) := by
              rw [← mul_assoc, hdk]
          _ ≤ (d : ℝ) * PNP.IK10MomentMethodChernoffCore.klDiv γj δj :=
              mul_le_mul_of_nonneg_left hkl_lb hd_r_pos.le
      have hexp_eq :
          Real.exp (-4 * (k : ℝ)) * (Real.exp (-8 * (k : ℝ))) ^ r =
            Real.exp (-(4 * (k : ℝ) + 8 * (k : ℝ) * (r : ℝ))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      rw [hexp_eq]
      refine le_trans hmono_ev (le_trans hkl (Real.exp_le_exp.mpr ?_))
      linarith
  have hE_fail : PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => ¬ E ω) ≤
      2 * Real.exp (-4 * (k : ℝ)) := by
    have hunion := probEvent_finset_exists_le D topLevels (fun ω => ¬ E ω)
      (fun j ω => ¬ (zmodHammingWeight (aVec ω j) ≤ 16 * k))
      (fun ω hnot => by
        by_contra hall
        push Not at hall
        apply hnot
        intro j hj
        exact hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    have hsum1 :
        ∑ j ∈ topLevels, PNP.IK10MomentMethodChernoffCore.probEvent D
            (fun ω => ¬ (zmodHammingWeight (aVec ω j) ≤ 16 * k)) ≤
          ∑ j ∈ topLevels, Real.exp (-4 * (k : ℝ)) * (Real.exp (-8 * (k : ℝ))) ^ (j.1 - jStar) :=
      Finset.sum_le_sum hE_level
    have hsum2 :
        ∑ j ∈ topLevels, Real.exp (-4 * (k : ℝ)) * (Real.exp (-8 * (k : ℝ))) ^ (j.1 - jStar) =
          Real.exp (-4 * (k : ℝ)) *
            ∑ r ∈ Finset.range (L + 1 - jStar), (Real.exp (-8 * (k : ℝ))) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j.1 - jStar) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_range.mpr (by omega)
      · intro j1 hj1 j2 hj2 heq
        have h1 := (Finset.mem_filter.mp hj1).2
        have h2 := (Finset.mem_filter.mp hj2).2
        exact Fin.ext (by omega)
      · intro r hr
        have hr_lt := Finset.mem_range.mp hr
        refine ⟨⟨jStar + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · show jStar ≤ jStar + r; omega
        · show (jStar + r) - jStar = r; omega
      · intro _ _; rfl
    have he8 : Real.exp (-8 * (k : ℝ)) ≤ 1 / 2 := by
      have he1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have h8k : (1 : ℝ) ≤ 8 * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have h1 : Real.exp (-8 * (k : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have h3 : (Real.exp 1)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      exact le_trans h1 (h2 ▸ h3)
    have hgeom : ∑ r ∈ Finset.range (L + 1 - jStar), (Real.exp (-8 * (k : ℝ))) ^ r ≤ 2 := by
      refine le_trans (Finset.sum_le_sum fun r _ =>
        pow_le_pow_left₀ (Real.exp_pos _).le he8 r) (geom_half_sum_le_two _)
    calc
      PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => ¬ E ω)
          ≤ ∑ j ∈ topLevels, Real.exp (-4 * (k : ℝ)) *
              (Real.exp (-8 * (k : ℝ))) ^ (j.1 - jStar) := le_trans hunion hsum1
      _ = Real.exp (-4 * (k : ℝ)) *
            ∑ r ∈ Finset.range (L + 1 - jStar), (Real.exp (-8 * (k : ℝ))) ^ r := hsum2
      _ ≤ Real.exp (-4 * (k : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
      _ = 2 * Real.exp (-4 * (k : ℝ)) := by ring
  have hbad_sum : PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => ¬ E ω ∨ ¬ F ω) ≤
      2 * Real.exp (-4 * (k : ℝ)) + Real.exp (-(k : ℝ) / 4) :=
    le_trans (PNP.IK10MomentMethodChernoffCore.probEvent_or_le D _ _) (add_le_add hE_fail hF_fail)
  have hsucc_prob :
      1 - (2 * Real.exp (-4 * (k : ℝ)) + Real.exp (-(k : ℝ) / 4)) ≤
        P.successProbRel (URKRel n k) x y := by
    have hmono :
        PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => E ω ∧ F ω) ≤
          P.successProbRel (URKRel n k) x y := by
      unfold OneWayRandRelProtocol.successProbRel P
      dsimp only
      have hbi := Fintype.sum_equiv eqH
        (fun r => (seeds : ℝ)⁻¹ * if URKRel n k x y (bobOut (eqH r) (aliceMsg (eqH r) x) y)
          then (1 : ℝ) else 0)
        (fun ω => (seeds : ℝ)⁻¹ * if URKRel n k x y (bobOut ω (aliceMsg ω x) y) then (1 : ℝ) else 0)
        (fun _ => rfl)
      rw [hbi]
      unfold PNP.IK10MomentMethodChernoffCore.probEvent D
        PNP.IK10MomentMethodChernoffCore.unifProbDist
      dsimp only
      refine Finset.sum_le_sum fun ω _ => ?_
      change (if E ω ∧ F ω then (seeds : ℝ)⁻¹ else 0) ≤
        (seeds : ℝ)⁻¹ * if URKRel n k x y (bobOut ω (aliceMsg ω x) y) then 1 else 0
      split_ifs with hEF hsol
      · rw [mul_one]
      · exact absurd (hgood_sol ω hEF.1 hEF.2) hsol
      · rw [mul_one]; exact inv_nonneg.mpr (Nat.cast_nonneg _)
      · simp
    have hcomp :
        1 - PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => ¬ E ω ∨ ¬ F ω) ≤
          PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => E ω ∧ F ω) := by
      have hnot := PNP.IK10MomentMethodChernoffCore.probEvent_not D (fun ω => E ω ∧ F ω)
      have hev_eq :
          PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => ¬ (E ω ∧ F ω)) =
            PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => ¬ E ω ∨ ¬ F ω) := by
        congr 1
        funext ω
        exact propext not_and_or
      linarith
    linarith
  exact hsucc_prob

/-- Deterministic `n`-bit fallback protocol for `URKRel n k` when `n < 32 * t`. -/
theorem urK_trivial_n_bits_ub (n k : Nat) :
    HasOneWayRandRelCost (URKRel n k) n 0 := by
  classical
  have hpow_sum : ∀ m : Nat, ∑ i : Fin m, 2 ^ i.1 = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih, Nat.pow_succ']
        have hm1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
        omega
  have hrange_lt : ∀ m : Nat, ∑ j ∈ Finset.range m, 2 ^ j < 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, Nat.pow_succ']
        omega
  let encodeAssign : Assignment n → Fin (2 ^ n) := fun x =>
    ⟨Finset.univ.sum (fun i : Fin n => if x i then 2 ^ i.1 else 0), by
      have hsum_eq :
          ∑ i : Fin n, (if x i then 2 ^ i.1 else 0) ≤ ∑ i : Fin n, 2 ^ i.1 :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
      have hpow := hpow_sum n
      have hp1 : 0 < 2 ^ n := pow_pos (by decide) n
      omega⟩
  let decodeAssign : Fin (2 ^ n) → Assignment n := fun code i =>
    (code.1 / 2 ^ i.1) % 2 = 1
  have hdec : ∀ x : Assignment n, decodeAssign (encodeAssign x) = x := by
    intro x
    funext i
    dsimp only [decodeAssign]
    have hpow_i :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1),
            if x j then 2 ^ j.1 else 0) < 2 ^ i.1 := by
      have hsub :
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1),
              if x j then 2 ^ j.1 else 0) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1), 2 ^ j.1 :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      have hbij :
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1), 2 ^ j.1) =
            ∑ m ∈ Finset.range i.1, 2 ^ m := by
        refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j1 _ j2 _ heq
          exact Fin.ext heq
        · intro m hm
          have hm_lt := Finset.mem_range.mp hm
          refine ⟨⟨m, lt_trans hm_lt i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩, rfl⟩
        · intro _ _; rfl
      exact lt_of_le_of_lt (hsub.trans_eq hbij) (hrange_lt i.1)
    have hsplit_lh :
        ∑ j : Fin n, (if x j then 2 ^ j.1 else 0) =
          (Finset.univ.filter fun j : Fin n => j.1 < i.1).sum
              (fun j => if x j then 2 ^ j.1 else 0) +
            (if x i then 2 ^ i.1 else 0) +
            (Finset.univ.filter fun j : Fin n => i.1 < j.1).sum
              (fun j => if x j then 2 ^ j.1 else 0) := by
      have hp1 :
          (Finset.univ : Finset (Fin n)) =
            (Finset.univ.filter fun j : Fin n => j.1 < i.1) ∪
              ({i} ∪ Finset.univ.filter fun j : Fin n => i.1 < j.1) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          true_and, true_iff]
        rcases lt_trichotomy j.1 i.1 with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl (Fin.ext h2))
        · exact Or.inr (Or.inr h3)
      have hd1 : Disjoint (Finset.univ.filter fun j : Fin n => j.1 < i.1)
          ({i} ∪ Finset.univ.filter fun j : Fin n => i.1 < j.1) := by
        rw [Finset.disjoint_left]
        intro j hj h2
        have hlt := (Finset.mem_filter.mp hj).2
        rcases Finset.mem_union.mp h2 with hj1 | hgt
        · rw [Finset.mem_singleton.mp hj1] at hlt
          exact lt_irrefl _ hlt
        · have hgt' := (Finset.mem_filter.mp hgt).2
          omega
      have hd2 : Disjoint ({i} : Finset (Fin n)) (Finset.univ.filter fun j : Fin n => i.1 < j.1) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_filter]
        intro hgt
        omega
      conv_lhs => rw [hp1, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
      ring
    have hhi_mul :
        ∃ q : Nat,
          (Finset.univ.filter fun j : Fin n => i.1 < j.1).sum
              (fun j => if x j then 2 ^ j.1 else 0) =
            2 ^ (i.1 + 1) * q := by
      have hdvd : ∀ j ∈ (Finset.univ.filter fun j : Fin n => i.1 < j.1),
          2 ^ (i.1 + 1) ∣ (if x j then 2 ^ j.1 else 0) := by
        intro j hj
        have hgt := (Finset.mem_filter.mp hj).2
        split_ifs
        · exact Nat.pow_dvd_pow 2 hgt
        · exact dvd_zero _
      obtain ⟨q, hq⟩ := Finset.dvd_sum hdvd
      exact ⟨q, hq⟩
    obtain ⟨q, hq⟩ := hhi_mul
    let lo := (Finset.univ.filter fun j : Fin n => j.1 < i.1).sum
      (fun j => if x j then 2 ^ j.1 else 0)
    have hpow_pos : 0 < 2 ^ i.1 := pow_pos (by decide) _
    have hcode_val :
        (encodeAssign x).1 = (lo + if x i then 2 ^ i.1 else 0) + 2 ^ (i.1 + 1) * q :=
      hsplit_lh.trans (by rw [hq])
    rw [hcode_val]
    cases hx : x i
    · have hnum : lo + 0 + 2 ^ (i.1 + 1) * q = lo + 2 ^ i.1 * (2 * q) := by
        rw [Nat.pow_succ']; ring
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hnum, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hpow_i, Nat.zero_add]
      simp
    · have hnum : lo + 2 ^ i.1 + 2 ^ (i.1 + 1) * q = lo + 2 ^ i.1 * (2 * q + 1) := by
        rw [Nat.pow_succ']; ring
      simp only [↓reduceIte]
      rw [hnum, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hpow_i, Nat.zero_add]
      simp
  let P : OneWayRandRelProtocol (Assignment n) (Assignment n) (Finset (Fin n)) n :=
    { seeds := 1
      μ := fun _ => 1
      μ_nonneg := fun _ => zero_le_one
      μ_sum := by simp
      alice := fun _ x => encodeAssign x
      bob := fun _ code y =>
        let x' := decodeAssign code
        (((List.finRange n).filter fun i => decide (x' i ≠ y i)).take k).toFinset }
  refine ⟨P, fun x y ⟨_, hne, _, _⟩ => ?_⟩
  let xs := (List.finRange n).filter fun i => decide (x i ≠ y i)
  have hnd : xs.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
  have hlen : xs.length = (diffSet x y).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp [xs, mem_diffSet]
  have hsol : URKRel n k x y (xs.take k).toFinset := by
    refine ⟨hne, ?_, ?_⟩
    · intro i hi
      have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hi)
      simp only [xs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
      exact mem_diffSet.mpr hmem
    · rw [List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take, hlen]
  have hsol_dec :
      URKRel n k x y
        (((List.finRange n).filter fun i => decide (decodeAssign (encodeAssign x) i ≠ y i)).take
          k).toFinset := by
    rw [hdec x]
    exact hsol
  unfold OneWayRandRelProtocol.successProbRel P
  dsimp only
  rw [Fin.sum_univ_one, one_mul]
  simp only [hsol_dec, ↓reduceIte, sub_zero, le_rfl]

/-- Reducing `URKRel n k'` to `URKRel n k` whenever `k ≤ k'` with zero extra communication. -/
theorem urK_monotone_k {n k k' c : Nat} {δ : ℝ} (hk : k ≤ k')
    (h : HasOneWayRandRelCost (URKRel n k') c δ) :
    HasOneWayRandRelCost (URKRel n k) c δ := by
  classical
  rcases h with ⟨P, hsol⟩
  refine ⟨⟨P.seeds, P.μ, P.μ_nonneg, P.μ_sum, P.alice, fun r msg y =>
    ((P.bob r msg y).toList.take k).toFinset⟩, ?_⟩
  intro x y ⟨S0, hne, _, _⟩
  have hsome : ∃ S', URKRel n k' x y S' := by
    have ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq
      (show min k' (diffSet x y).card ≤ (diffSet x y).card from min_le_right _ _)
    exact ⟨S', hne, hS'_sub, hS'_card⟩
  refine le_trans (hsol x y hsome) ?_
  unfold OneWayRandRelProtocol.successProbRel
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    refine ⟨hne, ?_, ?_⟩
    · intro i hi
      have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hi)
      exact h1.2.1 (Finset.mem_toList.mp hmem)
    · rw [List.toFinset_card_of_nodup ((P.bob r (P.alice r x) y).nodup_toList.sublist (List.take_sublist _ _)),
        List.length_take, Finset.length_toList, h1.2.2]
      omega
  · simpa using P.μ_nonneg r
  · exact le_rfl

/-- **KNPW17 Appendix A.1 Tight Upper Bound (`O(min{n, t log^2(n/t)})`):**
For every `1 ≤ k`, `1 ≤ n`, and `0 < δ ≤ 1`, setting `t = max k (Nat.ceil (4 * (log(1/δ) + 2)))`,
there exists a one-way randomized protocol for `URKRel n k` (and hence for `URSubsetKRel n k`,
`URSubsetSizeKRel n k`, and for `k = 1`, `URRel n`) with communication cost
`c ≤ min n (64 * t * (Nat.log 2 (n / t) + 1) ^ 2)` and failure probability at most `δ`. -/
theorem knpw17_appendixA1_urK_ub {n k : Nat} (hk : 1 ≤ k) (_hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) :
    let t := max k (Nat.ceil (4 * (Real.log (1 / δ) + 2)))
    ∃ c, c ≤ min n (64 * t * (Nat.log 2 (n / t) + 1) ^ 2) ∧
      HasOneWayRandRelCost (URKRel n k) c δ ∧
      HasOneWayRandRelCost (URSubsetKRel n k) c δ ∧
      HasOneWayRandRelCost (URSubsetSizeKRel n k) c δ := by
  intro t
  have ht_ge_k : k ≤ t := le_max_left _ _
  have ht_pos : 1 ≤ t := le_trans hk ht_ge_k
  by_cases h32 : 32 * t ≤ n
  · obtain ⟨hc_le, hprot⟩ := knpw17_alg10_protocol_correct ht_pos h32
    have hprot_k := urK_monotone_k ht_ge_k hprot
    have h_err : 2 * Real.exp (-4 * (t : ℝ)) + Real.exp (-(t : ℝ) / 4) ≤ δ := by
      have hceil_le : 4 * (Real.log (1 / δ) + 2) ≤ (t : ℝ) := by
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast (le_max_right k _))
      have h4_le : Real.exp (-4 * (t : ℝ)) ≤ Real.exp (-(t : ℝ) / 4) := by
        apply Real.exp_le_exp.mpr
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        linarith
      have hexp_t : Real.exp (-(t : ℝ) / 4) ≤ δ * (Real.exp 2)⁻¹ := by
        have heq : δ * (Real.exp 2)⁻¹ = Real.exp (-(Real.log (1 / δ) + 2)) := by
          rw [Real.exp_neg, Real.exp_add, one_div, Real.log_inv, Real.exp_neg,
            Real.exp_log hδ0, mul_inv, inv_inv]
        rw [heq]
        apply Real.exp_le_exp.mpr
        linarith
      have he2_ge4 : (4 : ℝ) ≤ Real.exp 2 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hsq]
        nlinarith
      have hinv_le : (Real.exp 2)⁻¹ ≤ 1 / 4 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 2) (by norm_num)]
        linarith
      have h3_le : 3 * Real.exp (-(t : ℝ) / 4) ≤ δ := by
        calc
          3 * Real.exp (-(t : ℝ) / 4) ≤ 3 * (δ * (Real.exp 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hexp_t (by norm_num)
          _ ≤ 3 * (δ * (1 / 4)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le hδ0.le) (by norm_num)
          _ ≤ δ := by linarith
      linarith
    let c : Nat :=
      2 * (Nat.log 2 (n / t) + 1) * (2 * (16 * t) * Nat.clog 3 (3 * (3 * n / (2 * (16 * t)) + 1)))
    have hprot_δ : HasOneWayRandRelCost (URKRel n k) c δ := by
      rcases hprot_k with ⟨P, hP⟩
      exact ⟨P, fun x y hex => le_trans (by linarith) (hP x y hex)⟩
    by_cases hcn : c ≤ n
    · have ⟨hsub1, hsub2⟩ := urK_reduces_to_urSubsetK hprot_δ
      exact ⟨c, le_min hcn hc_le, hprot_δ, hsub1, hsub2⟩
    · have htriv0 := urK_trivial_n_bits_ub n k
      have htriv : HasOneWayRandRelCost (URKRel n k) n δ := by
        rcases htriv0 with ⟨P, hP⟩
        exact ⟨P, fun x y hex => le_trans (by linarith) (hP x y hex)⟩
      have ⟨hsub1, hsub2⟩ := urK_reduces_to_urSubsetK htriv
      exact ⟨n, le_min le_rfl (le_trans (by omega) hc_le), htriv, hsub1, hsub2⟩
  · have htriv0 := urK_trivial_n_bits_ub n k
    have htriv : HasOneWayRandRelCost (URKRel n k) n δ := by
      rcases htriv0 with ⟨P, hP⟩
      exact ⟨P, fun x y hex => le_trans (by linarith) (hP x y hex)⟩
    have ⟨hsub1, hsub2⟩ := urK_reduces_to_urSubsetK htriv
    have hpow_ge1 : 1 ≤ (Nat.log 2 (n / t) + 1) ^ 2 := by
      exact Nat.one_le_pow _ _ (by omega)
    have hn_le_bd : n ≤ 64 * t * (Nat.log 2 (n / t) + 1) ^ 2 := by
      calc
        n ≤ 32 * t := by omega
        _ ≤ 64 * t := by omega
        _ = 64 * t * 1 := (Nat.mul_one _).symm
        _ ≤ 64 * t * (Nat.log 2 (n / t) + 1) ^ 2 := Nat.mul_le_mul_left _ hpow_ge1
    exact ⟨n, le_min le_rfl hn_le_bd, htriv, hsub1, hsub2⟩

end PNP.KNPW17UniversalRelationSketchCore

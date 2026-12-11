/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PNP.GGR13PseudodeterministicQueryAndClassCore
import PNP.CriticalBlockSensitivityCore
import PNP.RandomizedQueryAndCommCore
import PNP.GIP21PseudodetSearchAndFind1Core

/-!
# CDM '23 Multi-Output Query Measures, Tight Cubic Derandomization (`54 · q³`), & Lifting Functor

This module formalizes Section 3 and Claim 5.1 of Arkadev Chattopadhyay, Yogesh Dahiya, and
Meena Mahajan, *"Query Complexity of Search Problems"* (*MFCS 2023*, LIPIcs Vol. 272, Art. 34,
`https://doi.org/10.4230/LIPIcs.MFCS.2023.34`; ECCC `TR23-039`,
`https://eccc.weizmann.ac.il/report/2023/039/`; *Computational Complexity* 34, 2025,
`https://doi.org/10.1007/s00037-025-00266-7`), sharpening Goldreich–Goldwasser–Ron's (`ITCS 2013`,
`https://doi.org/10.1145/2422436.2422453`) quartic `162 · q⁴` total search derandomization to an
output-independent cubic bound `54 · q³`:

1. **Multi-Output Query Complexity Measures (`Section 1`):**
   - Defines sensitivity (`sensAt`, `sens`), polar sensitivity (`polarSensAt`, `polarSens`),
     block sensitivity (`bsAt`, `bs`), polar block sensitivity (`polarBsAt`, `polarBs` for `0`-blocks
     and `1`-blocks), certificate complexity (`certAt`, `cert`), color-indexed certificates
     (`colorCert`), and the top-two color-certificate order statistics `rho1` and `rho2`, with the
     exact `[CDM23-E2]` empty-fiber (`colorCert f y = 0` when `f⁻¹(y) = ∅`) and `m ≤ 1 → rho2 f = 0`
     guards built directly into the definitions.
2. **Multi-Output Measure Relations (`Section 2`, Theorem 3.1(1)–(4), `[CDM23-E1]`, `[CDM23-E2]`):**
   - `cert_le_sens_mul_bs` (`Theorem 3.1(1)`): `C(f) ≤ s(f) · bs(f)`.
   - `sens_le_bs` and `bs_le_three_mul_randDT` (`Theorem 3.1(2)`): `s(f) ≤ bs(f) ≤ 3 · R_{1/3}^{dt}(f)`
     (plus promise-domain version `bs_le_three_mul_randDT_on_dom`), replacing the published
     non-integer `2k/3 + 1` formula with the exact integer-safe inequality
     `(k - d) / (2k) ≥ (2k + 1) / (6k) > 1/3` for all `3 * d < k` (`[CDM23-E1]`).
   - `cert_le_detDT`, `detDT_le_rho1_mul_rho2`, and `detDT_le_cert_sq` (`Theorem 3.1(3)`):
     `C(f) ≤ D^{dt}(f) ≤ ρ₁(f) · ρ₂(f) ≤ C(f)²` for all `f : Assignment n → Fin m`.
   - `detDT_le_two_mul_cert_mul_bs` (`Theorem 3.1(4)`): `D^{dt}(f) ≤ 2 · C(f) · bs(f)` via the
     `2 · bs(f)`-round adaptive certificate-querying algorithm.
3. **Output-Independent Cubic Total Search Derandomization (`Section 3`, Theorem 3.2):**
   - `detDT_multioutput_le_54_randDT_cube`: `D^{dt}(f) ≤ 54 · R_{1/3}^{dt}(f)³`.
   - `totalSearch_detDT_le_54_pseudodet_cube`: `D^{dt}(S) ≤ 54 · psD_{1/3}^{dt}(S)³` for every total
     search relation `S`.
   - `cdm23_sharpens_ggr13_total_pseudodet_det_query_54_q3`: direct sharpening of
     `GGR13PseudodeterministicQueryAndClassCore.ggr13_total_pseudodet_det_query_o_q4` from
     `162 · q⁴` to `54 · q³` on `GGR13.PseudodetQueryAlg` and `GGR13.DetQueryTree`.
4. **Conditional Multi-Output Lifting Functor (`Section 4`, Claim 5.1):**
   - Defines an abstract compositional `QueryModel n` (instantiated on `QueryDT` here and on
     `AndDT` / `ParityDT` in companion modules), proves the surjective range-capping inequality
     `2 · |Im(f)| ≤ 3 · RSize` (`|Im(f)| ≤ 2 · RSize`), and proves both depth lifting
     (`claim5_1_depth_lift`) and size lifting (`claim5_1_size_lift`) with zero external black-boxes.
-/

set_option autoImplicit false

namespace PNP.CDM23MultiOutputQueryCubicTheorem

open scoped BigOperators
open Finset

open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtLeaves dtLeaves_pos
  dtLeaves_le_two_pow_dtDepth dtComputeFn dtSolvesRel HasDTDepth HasRelDTDepth)
open PNP.RandomizedQueryAndCommCore (FinDist InputDist RandDT dtDistErr HasRandDTDepth
  HasDistDTDepth)
open PNP.CriticalBlockSensitivityCore (flipBlock flipBlock_empty flipBlock_of_mem
  flipBlock_of_not_mem flipBlock_singleton IsTotal Solves BlocksDisjoint HasSensitiveBlocks
  sensitive_block_nonempty blocksDisjoint_singleton queried card_queried_le eval_eq_of_agree)
open PNP.GGR13PseudodeterministicQueryAndClassCore (DetQueryTree PseudodetQueryAlg
  extendPartial PartialConsistent)
open PNP.GIP21PseudodetSearchAndFind1Core (PromiseSearchRel SolvesPromise HasPseudodetSearchDT
  dtBind dtBind_eval dtBind_depth_le ggr13_pseudodetQueryAlg_to_hasPseudodetSearchDT)

/-! ## Section 1: Multi-Output Combinatorial Measures & Partial-Assignment Helpers -/

section Measures

variable {n : Nat} {Out : Type}

/-- Flipping a block `B` twice recovers the original assignment. -/
@[simp] theorem flipBlock_flipBlock_self (x : Assignment n) (B : Finset (Fin n)) :
    flipBlock (flipBlock x B) B = x := by
  funext i
  by_cases hi : i ∈ B <;> simp [flipBlock, hi]

/-- Flipping `{i}` after flipping `B` (for `i ∈ B`) equals flipping `B.erase i`. -/
theorem flipBlock_erase_eq (x : Assignment n) (B : Finset (Fin n)) {i : Fin n} (hi : i ∈ B) :
    flipBlock (flipBlock x B) {i} = flipBlock x (B.erase i) := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [flipBlock, hi]
  · simp [flipBlock, hji]

/-- Difference set `{i | x i ≠ y i}` between two Boolean assignments. -/
def diffSet (x y : Assignment n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => x i ≠ y i

/-- Flipping `x` on `diffSet x y` produces `y`. -/
theorem flipBlock_diffSet (x y : Assignment n) : flipBlock x (diffSet x y) = y := by
  funext i
  by_cases h : x i ≠ y i
  · have hm : i ∈ diffSet x y := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    rw [flipBlock_of_mem hm]
    cases hxi : x i <;> cases hyi : y i <;> simp_all
  · have hm : i ∉ diffSet x y := fun hmem => h (Finset.mem_filter.mp hmem).2
    rw [flipBlock_of_not_mem hm]
    exact not_ne_iff.mp h

/-- Block `B` is sensitive for `f` at `x` when `f (flipBlock x B) ≠ f x`. -/
def IsSensBlock (f : Assignment n → Out) (x : Assignment n) (B : Finset (Fin n)) : Prop :=
  f (flipBlock x B) ≠ f x

/-- Block `B` is a minimal sensitive block for `f` at `x`. -/
def IsMinSensBlock (f : Assignment n → Out) (x : Assignment n) (B : Finset (Fin n)) : Prop :=
  IsSensBlock f x B ∧ ∀ i ∈ B, ¬ IsSensBlock f x (B.erase i)

/-- Block `B` is a sensitive `b`-block (`0`-block when `b = false`, `1`-block when `b = true`) for
`f` at `x`: every coordinate in `B` has value `b` in `x` and flipping `B` changes `f`. -/
def IsPolarSensBlock (f : Assignment n → Out) (x : Assignment n) (b : Bool)
    (B : Finset (Fin n)) : Prop :=
  (∀ i ∈ B, x i = b) ∧ f (flipBlock x B) ≠ f x

/-- Every sensitive `b`-block is sensitive and nonempty. -/
theorem IsPolarSensBlock.nonempty {f : Assignment n → Out} {x : Assignment n} {b : Bool}
    {B : Finset (Fin n)} (h : IsPolarSensBlock f x b B) : B.Nonempty :=
  sensitive_block_nonempty h.2

/-- Local sensitivity `s(f, x)`: number of sensitive single-bit coordinates at `x`. -/
noncomputable def sensAt (f : Assignment n → Out) (x : Assignment n) : Nat := by
  classical
  exact (Finset.univ.filter fun i : Fin n => f (flipBlock x {i}) ≠ f x).card

/-- Local `b`-sensitivity `s_b(f, x)`: number of sensitive coordinates `i` with `x i = b`. -/
noncomputable def polarSensAt (f : Assignment n → Out) (b : Bool) (x : Assignment n) : Nat := by
  classical
  exact (Finset.univ.filter fun i : Fin n => x i = b ∧ f (flipBlock x {i}) ≠ f x).card

/-- Global sensitivity `s(f) = max_x s(f, x)`. -/
noncomputable def sens (f : Assignment n → Out) : Nat :=
  Finset.univ.sup (sensAt f)

/-- Global polar `b`-sensitivity `s_b(f) = max_x s_b(f, x)` (`s_0` for `false`, `s_1` for `true`). -/
noncomputable def polarSens (f : Assignment n → Out) (b : Bool) : Nat :=
  Finset.univ.sup (polarSensAt f b)

/-- `f` has `k` pairwise disjoint sensitive `b`-blocks at `x` (`bs_b(f, x) ≥ k`). -/
def HasPolarSensBlocks (f : Assignment n → Out) (b : Bool) (x : Assignment n) (k : Nat) : Prop :=
  ∃ B : Fin k → Finset (Fin n), BlocksDisjoint B ∧ ∀ i, IsPolarSensBlock f x b (B i)

/-- Any `k` pairwise disjoint sensitive `b`-blocks are also `k` pairwise disjoint sensitive blocks. -/
theorem HasPolarSensBlocks.toHasSensitiveBlocks {f : Assignment n → Out} {b : Bool}
    {x : Assignment n} {k : Nat} (h : HasPolarSensBlocks f b x k) :
    HasSensitiveBlocks f x k := by
  obtain ⟨B, hdisj, hpol⟩ := h
  exact ⟨B, hdisj, fun i => (hpol i).2⟩

/-- At most `n` pairwise disjoint sensitive `b`-blocks fit into `n` coordinates. -/
theorem HasPolarSensBlocks.le {f : Assignment n → Out} {b : Bool}
    {x : Assignment n} {k : Nat} (h : HasPolarSensBlocks f b x k) : k ≤ n :=
  h.toHasSensitiveBlocks.le

/-- Local block sensitivity `bs(f, x)`: largest `k ≤ n` with `HasSensitiveBlocks f x k`. -/
noncomputable def bsAt (f : Assignment n → Out) (x : Assignment n) : Nat := by
  classical
  exact Nat.findGreatest (fun k => HasSensitiveBlocks f x k) n

/-- Global block sensitivity `bs(f) = max_x bs(f, x)`. -/
noncomputable def bs (f : Assignment n → Out) : Nat :=
  Finset.univ.sup (bsAt f)

/-- Local polar block sensitivity `bs_b(f, x)`: largest `k ≤ n` with `HasPolarSensBlocks f b x k`. -/
noncomputable def polarBsAt (f : Assignment n → Out) (b : Bool) (x : Assignment n) : Nat := by
  classical
  exact Nat.findGreatest (fun k => HasPolarSensBlocks f b x k) n

/-- Global polar block sensitivity `bs_b(f) = max_x bs_b(f, x)`. -/
noncomputable def polarBs (f : Assignment n → Out) (b : Bool) : Nat :=
  Finset.univ.sup (polarBsAt f b)

/-- `sensAt f x ≤ sens f`. -/
theorem sensAt_le_sens (f : Assignment n → Out) (x : Assignment n) : sensAt f x ≤ sens f :=
  Finset.le_sup (f := sensAt f) (Finset.mem_univ x)

/-- `polarSensAt f b x ≤ polarSens f b`. -/
theorem polarSensAt_le_polarSens (f : Assignment n → Out) (b : Bool) (x : Assignment n) :
    polarSensAt f b x ≤ polarSens f b :=
  Finset.le_sup (f := polarSensAt f b) (Finset.mem_univ x)

/-- `bsAt f x ≤ bs f`. -/
theorem bsAt_le_bs (f : Assignment n → Out) (x : Assignment n) : bsAt f x ≤ bs f :=
  Finset.le_sup (f := bsAt f) (Finset.mem_univ x)

/-- `polarBsAt f b x ≤ polarBs f b`. -/
theorem polarBsAt_le_polarBs (f : Assignment n → Out) (b : Bool) (x : Assignment n) :
    polarBsAt f b x ≤ polarBs f b :=
  Finset.le_sup (f := polarBsAt f b) (Finset.mem_univ x)

/-- `HasSensitiveBlocks f x k` implies `k ≤ bsAt f x`. -/
theorem le_bsAt_of_hasSensitiveBlocks {f : Assignment n → Out} {x : Assignment n} {k : Nat}
    (h : HasSensitiveBlocks f x k) : k ≤ bsAt f x := by
  classical
  exact Nat.le_findGreatest h.le h

/-- `HasSensitiveBlocks f x (bsAt f x)` always holds. -/
theorem hasSensitiveBlocks_bsAt (f : Assignment n → Out) (x : Assignment n) :
    HasSensitiveBlocks f x (bsAt f x) := by
  classical
  by_cases h0 : bsAt f x = 0
  · rw [h0]
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · exact Nat.findGreatest_of_ne_zero (by unfold bsAt; rfl) h0

/-- `HasPolarSensBlocks f b x k` implies `k ≤ polarBsAt f b x`. -/
theorem le_polarBsAt_of_hasPolarSensBlocks {f : Assignment n → Out} {b : Bool} {x : Assignment n}
    {k : Nat} (h : HasPolarSensBlocks f b x k) : k ≤ polarBsAt f b x := by
  classical
  exact Nat.le_findGreatest h.le h

/-- `HasPolarSensBlocks f b x (polarBsAt f b x)` always holds. -/
theorem hasPolarSensBlocks_polarBsAt (f : Assignment n → Out) (b : Bool) (x : Assignment n) :
    HasPolarSensBlocks f b x (polarBsAt f b x) := by
  classical
  by_cases h0 : polarBsAt f b x = 0
  · rw [h0]
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · exact Nat.findGreatest_of_ne_zero (by unfold polarBsAt; rfl) h0

/-- `sensAt f x ≤ bsAt f x`. -/
theorem sensAt_le_bsAt (f : Assignment n → Out) (x : Assignment n) : sensAt f x ≤ bsAt f x := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => f (flipBlock x {i}) ≠ f x
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  refine le_bsAt_of_hasSensitiveBlocks ⟨fun j => {(e j).1}, ?_, ?_⟩
  · exact blocksDisjoint_singleton (fun j => (e j).1) fun j₁ j₂ h =>
      e.injective (Subtype.ext h)
  · intro j
    exact (Finset.mem_filter.mp (e j).2).2

/-- `polarSensAt f b x ≤ polarBsAt f b x`. -/
theorem polarSensAt_le_polarBsAt (f : Assignment n → Out) (b : Bool) (x : Assignment n) :
    polarSensAt f b x ≤ polarBsAt f b x := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n => x i = b ∧ f (flipBlock x {i}) ≠ f x
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  refine le_polarBsAt_of_hasPolarSensBlocks ⟨fun j => {(e j).1}, ?_, ?_⟩
  · exact blocksDisjoint_singleton (fun j => (e j).1) fun j₁ j₂ h =>
      e.injective (Subtype.ext h)
  · intro j
    have hm := (Finset.mem_filter.mp (e j).2).2
    exact ⟨fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hm.1, hm.2⟩

/-- `polarSens f b ≤ polarBs f b`. -/
theorem polarSens_le_polarBs (f : Assignment n → Out) (b : Bool) :
    polarSens f b ≤ polarBs f b :=
  Finset.sup_le fun x _ => (polarSensAt_le_polarBsAt f b x).trans (polarBsAt_le_polarBs f b x)

/-- `s(f) ≤ bs(f)` (first inequality of Theorem 3.1(2)). -/
theorem sens_le_bs (f : Assignment n → Out) : sens f ≤ bs f :=
  Finset.sup_le fun x _ => (sensAt_le_bsAt f x).trans (bsAt_le_bs f x)

/-- There exists an input `x` achieving `bs f`. -/
theorem exists_bsAt_eq_bs (f : Assignment n → Out) : ∃ x : Assignment n, bsAt f x = bs f := by
  have hne : (Finset.univ : Finset (Assignment n)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ hne (bsAt f)
  exact ⟨x, hx.symm⟩

/-- There exists an input `x` achieving `polarBs f b`. -/
theorem exists_polarBsAt_eq_polarBs (f : Assignment n → Out) (b : Bool) :
    ∃ x : Assignment n, polarBsAt f b x = polarBs f b := by
  have hne : (Finset.univ : Finset (Assignment n)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ hne (polarBsAt f b)
  exact ⟨x, hx.symm⟩

/-- `S : Finset (Fin n)` is an `f`-certificate for input `x`. -/
def IsCert (f : Assignment n → Out) (x : Assignment n) (S : Finset (Fin n)) : Prop :=
  ∀ y : Assignment n, (∀ i ∈ S, y i = x i) → f y = f x

/-- `f` admits a certificate of size at most `c` at `x`. -/
def HasCertAt (f : Assignment n → Out) (x : Assignment n) (c : Nat) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ c ∧ IsCert f x S

/-- Every input `x` has a trivial certificate of size `n` (all coordinates). -/
theorem hasCertAt_n (f : Assignment n → Out) (x : Assignment n) : HasCertAt f x n := by
  refine ⟨Finset.univ, by simp, fun y hy => ?_⟩
  have hxy : y = x := funext fun i => hy i (Finset.mem_univ i)
  rw [hxy]

/-- Minimum certificate complexity `C(f, x)` of `f` at `x`. -/
noncomputable def certAt (f : Assignment n → Out) (x : Assignment n) : Nat := by
  classical
  exact Nat.find (⟨n, hasCertAt_n f x⟩ : ∃ c, HasCertAt f x c)

/-- Every input `x` admits a certificate of size at most `certAt f x`. -/
theorem exists_cert_at (f : Assignment n → Out) (x : Assignment n) :
    HasCertAt f x (certAt f x) := by
  classical
  exact Nat.find_spec (⟨n, hasCertAt_n f x⟩ : ∃ c, HasCertAt f x c)

/-- Upper bound criterion for `certAt f x`. -/
theorem certAt_le {f : Assignment n → Out} {x : Assignment n} {c : Nat}
    (h : HasCertAt f x c) : certAt f x ≤ c := by
  classical
  exact Nat.find_min' (⟨n, hasCertAt_n f x⟩ : ∃ k, HasCertAt f x k) h

/-- Global certificate complexity `C(f) = max_x C(f, x)`. -/
noncomputable def cert (f : Assignment n → Out) : Nat :=
  Finset.univ.sup (certAt f)

/-- `certAt f x ≤ cert f`. -/
theorem certAt_le_cert (f : Assignment n → Out) (x : Assignment n) : certAt f x ≤ cert f :=
  Finset.le_sup (f := certAt f) (Finset.mem_univ x)

/-- Color-indexed certificate complexity `C_y(f) = max_{x ∈ f⁻¹(y)} C(f, x)`, with empty-fiber
guard `C_y(f) = 0` when `f⁻¹(y) = ∅` (`[CDM23-E2]`). -/
noncomputable def colorCert (f : Assignment n → Out) (y : Out) : Nat := by
  classical
  exact (Finset.univ.filter fun x : Assignment n => f x = y).sup (certAt f)

/-- `[CDM23-E2]` Empty-fiber guard: if `y` is not in the range of `f`, then `colorCert f y = 0`. -/
theorem colorCert_empty_fiber (f : Assignment n → Out) (y : Out) (h : ∀ x, f x ≠ y) :
    colorCert f y = 0 := by
  classical
  unfold colorCert
  have hempty : (Finset.univ.filter fun x : Assignment n => f x = y) = ∅ := by
    ext x
    simp [h x]
  rw [hempty, Finset.sup_empty]
  rfl

/-- `colorCert f y ≤ cert f` for every output `y`. -/
theorem colorCert_le_cert (f : Assignment n → Out) (y : Out) : colorCert f y ≤ cert f := by
  classical
  unfold colorCert
  exact Finset.sup_le fun x _ => certAt_le_cert f x

/-- Largest color certificate `ρ₁(f) = max_{y : Fin m} C_y(f)`. -/
noncomputable def rho1 {m : Nat} (f : Assignment n → Fin m) : Nat :=
  Finset.univ.sup (colorCert f)

/-- Second-largest color certificate `ρ₂(f) = max_{i ≠ j} min(C_i(f), C_j(f))`, automatically
returning `0` whenever `m ≤ 1` or at most one color has positive certificate (`[CDM23-E2]`). -/
noncomputable def rho2 {m : Nat} (f : Assignment n → Fin m) : Nat :=
  (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≠ p.2).sup
    fun p => min (colorCert f p.1) (colorCert f p.2)

/-- `[CDM23-E2]` Range-size guard: when `m ≤ 1`, `rho2 f = 0`. -/
theorem rho2_eq_zero_of_le_one {m : Nat} (hm : m ≤ 1) (f : Assignment n → Fin m) :
    rho2 f = 0 := by
  unfold rho2
  have hempty : (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≠ p.2) = ∅ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_not]
    exact Fin.ext (by omega)
  rw [hempty, Finset.sup_empty]
  rfl

/-- `rho1 f ≤ cert f`. -/
theorem rho1_le_cert {m : Nat} (f : Assignment n → Fin m) : rho1 f ≤ cert f :=
  Finset.sup_le fun y _ => colorCert_le_cert f y

/-- `rho2 f ≤ rho1 f`. -/
theorem rho2_le_rho1 {m : Nat} (f : Assignment n → Fin m) : rho2 f ≤ rho1 f := by
  unfold rho2 rho1
  refine Finset.sup_le fun p _ => ?_
  exact (Nat.min_le_left _ _).trans (Finset.le_sup (f := colorCert f) (Finset.mem_univ p.1))

/-- `rho2 f ≤ cert f`. -/
theorem rho2_le_cert {m : Nat} (f : Assignment n → Fin m) : rho2 f ≤ cert f :=
  (rho2_le_rho1 f).trans (rho1_le_cert f)

end Measures

/-! ## Section 2: Multi-Output Measure Relations (Theorem 3.1(1)–(4)) -/

section Theorem3_1

variable {n : Nat} {Out : Type}

-- Every sensitive block contains a minimal sensitive sub-block.
private theorem exists_minSensBlock_subset {f : Assignment n → Out} {x : Assignment n}
    {B : Finset (Fin n)} (hB : IsSensBlock f x B) :
    ∃ M : Finset (Fin n), M ⊆ B ∧ IsMinSensBlock f x M := by
  classical
  have hrec : ∀ k : Nat, ∀ S : Finset (Fin n), S.card = k → S ⊆ B → IsSensBlock f x S →
      ∃ M : Finset (Fin n), M ⊆ B ∧ IsMinSensBlock f x M := by
    intro k
    induction k with
    | zero =>
        intro S hk hSB hS
        refine ⟨S, hSB, hS, fun i hi => ?_⟩
        rw [Finset.card_eq_zero.mp hk] at hi
        cases hi
    | succ k ih =>
        intro S hk hSB hS
        by_cases hmin : ∀ i ∈ S, ¬ IsSensBlock f x (S.erase i)
        · exact ⟨S, hSB, hS, hmin⟩
        · push Not at hmin
          obtain ⟨i, hiS, hiSens⟩ := hmin
          have hc := Finset.card_erase_add_one hiS
          exact ih (S.erase i) (by omega) ((Finset.erase_subset i S).trans hSB) hiSens
  exact hrec B.card B rfl Finset.Subset.rfl hB

/-- Every minimal sensitive block `B` for `f` at `x` has size at most `s(f, x^B) ≤ s(f)`. -/
theorem minSensBlock_card_le_sens {f : Assignment n → Out} {x : Assignment n}
    {B : Finset (Fin n)} (hmin : IsMinSensBlock f x B) :
    B.card ≤ sens f := by
  classical
  let xB := flipBlock x B
  have hsub : B ⊆ Finset.univ.filter fun i : Fin n => f (flipBlock xB {i}) ≠ f xB := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rw [show flipBlock xB {i} = flipBlock x (B.erase i) from flipBlock_erase_eq x B hi]
    have heq : f (flipBlock x (B.erase i)) = f x := not_ne_iff.mp (hmin.2 i hi)
    rw [heq]
    exact Ne.symm hmin.1
  calc B.card ≤ (Finset.univ.filter fun i : Fin n => f (flipBlock xB {i}) ≠ f xB).card :=
        Finset.card_le_card hsub
    _ = sensAt f xB := rfl
    _ ≤ sens f := sensAt_le_sens f xB

/-- **CDM '23 Theorem 3.1(1) (`cert_le_sens_mul_bs`):**
For every multi-output function `f : Assignment n → Out`, `C(f, a) ≤ s(f) · bs(f, a)` and hence
`C(f) ≤ s(f) · bs(f)`. -/
theorem cert_le_sens_mul_bs (f : Assignment n → Out) : cert f ≤ sens f * bs f := by
  classical
  refine Finset.sup_le fun a _ => ?_
  let Good (Bs : List (Finset (Fin n))) : Prop :=
    Bs.Pairwise Disjoint ∧ ∀ B ∈ Bs, IsMinSensBlock f a B
  have hlen_le : ∀ Bs : List (Finset (Fin n)), Good Bs → Bs.length ≤ bsAt f a := by
    intro Bs ⟨hpw, hmin⟩
    refine le_bsAt_of_hasSensitiveBlocks ⟨fun i => Bs[i.val], ?_, ?_⟩
    · intro i j hij
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp hpw j.val i.val j.isLt i.isLt hgt).symm
    · intro i
      exact (hmin Bs[i.val] (List.getElem_mem i.isLt)).1
  let kMax := Nat.findGreatest (fun k => ∃ Bs : List (Finset (Fin n)), Bs.length = k ∧ Good Bs)
    (bsAt f a)
  have hex0 : ∃ Bs : List (Finset (Fin n)), Bs.length = 0 ∧ Good Bs :=
    ⟨[], rfl, List.Pairwise.nil, fun _ h => nomatch h⟩
  have hkMax_spec : ∃ Bs : List (Finset (Fin n)), Bs.length = kMax ∧ Good Bs := by
    by_cases h0 : kMax = 0
    · rw [h0]; exact hex0
    · exact Nat.findGreatest_of_ne_zero rfl h0
  obtain ⟨Bs, hBs_len, hpw, hmin⟩ := hkMax_spec
  let U : Finset (Fin n) := Bs.foldl (· ∪ ·) ∅
  have hsub_U : ∀ B ∈ Bs, B ⊆ U := by
    have hgen : ∀ (xs : List (Finset (Fin n))) (init : Finset (Fin n)),
        init ⊆ xs.foldl (· ∪ ·) init ∧ ∀ B ∈ xs, B ⊆ xs.foldl (· ∪ ·) init := by
      intro xs
      induction xs with
      | nil => intro init; exact ⟨Finset.Subset.rfl, fun _ h => nomatch h⟩
      | cons B₀ xs ih =>
          intro init
          have ih' := ih (init ∪ B₀)
          refine ⟨Finset.subset_union_left.trans ih'.1, fun B hB => ?_⟩
          rcases List.mem_cons.mp hB with rfl | hm
          · exact Finset.subset_union_right.trans ih'.1
          · exact ih'.2 B hm
    exact (hgen Bs ∅).2
  have hU_card : U.card ≤ sens f * bsAt f a := by
    have hfold : ∀ (xs : List (Finset (Fin n))) (init : Finset (Fin n)),
        (∀ B ∈ xs, B.card ≤ sens f) →
        (xs.foldl (· ∪ ·) init).card ≤ init.card + sens f * xs.length := by
      intro xs
      induction xs with
      | nil => intro init _; simp
      | cons B₀ xs ih =>
          intro init hbd
          simp only [List.foldl_cons, List.length_cons]
          have ih' := ih (init ∪ B₀) fun B hB => hbd B (List.mem_cons_of_mem B₀ hB)
          have hu := Finset.card_union_le init B₀
          have hb0 := hbd B₀ List.mem_cons_self
          rw [Nat.mul_succ]
          omega
    have h1 := hfold Bs ∅ fun B hB => minSensBlock_card_le_sens (hmin B hB)
    simp only [Finset.card_empty, Nat.zero_add] at h1
    have h2 : Bs.length ≤ bsAt f a := hlen_le Bs ⟨hpw, hmin⟩
    exact h1.trans (Nat.mul_le_mul_left (sens f) h2)
  have hU_cert : IsCert f a U := by
    intro b hagree
    by_contra hne
    let D := diffSet a b
    have hDsens : IsSensBlock f a D := by
      dsimp only [IsSensBlock, D]
      rw [flipBlock_diffSet]
      exact hne
    have hDdisj : ∀ B ∈ Bs, Disjoint B D := by
      intro B hB
      rw [Finset.disjoint_left]
      intro i hiB hiD
      have hne_i : a i ≠ b i := (Finset.mem_filter.mp hiD).2
      exact hne_i (hagree i (hsub_U B hB hiB)).symm
    obtain ⟨M, hMD, hMmin⟩ := exists_minSensBlock_subset hDsens
    have hGood' : Good (M :: Bs) :=
      ⟨List.pairwise_cons.mpr ⟨fun B hB => (hDdisj B hB).symm.mono_left hMD, hpw⟩,
       fun B hB => by
         rcases List.mem_cons.mp hB with rfl | hBm
         · exact hMmin
         · exact hmin B hBm⟩
    have hle_bs : (M :: Bs).length ≤ bsAt f a := hlen_le (M :: Bs) hGood'
    have hle_max : (M :: Bs).length ≤ kMax :=
      Nat.le_findGreatest hle_bs ⟨M :: Bs, rfl, hGood'⟩
    simp only [List.length_cons, hBs_len] at hle_max
    omega
  exact (certAt_le ⟨U, hU_card, hU_cert⟩).trans (Nat.mul_le_mul_left (sens f) (bsAt_le_bs f a))

/-- **`[CDM23-E1]` Exact Integer-Safe Yao Error Margin:**
For all integers `k, d : Nat` with `3 * d < k`, the unqueried block fraction satisfies
`(k - d) / (2 * k) ≥ (2 * k + 1) / (6 * k) > 1 / 3` (whereas at `k = 4, d = 1`, the published
non-integer expression `2 * k / 3 + 1 = 11 / 3` exceeds `k - d = 3`). -/
theorem cdm23_e1_exact_yao_margin {k d : Nat} (h : 3 * d < k) :
    ((2 * k + 1 : ℝ) / (6 * k : ℝ) ≤ ((k - d : Nat) : ℝ) / (2 * k : ℝ)) ∧
    ((1 : ℝ) / 3 < ((k - d : Nat) : ℝ) / (2 * k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd_le : d ≤ k := by omega
  have hsub : ((k - d : Nat) : ℝ) = (k : ℝ) - (d : ℝ) := Nat.cast_sub hd_le
  have h3d : 3 * (d : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 * d + 1 ≤ k)
  constructor
  · rw [div_le_div_iff₀ (by linarith) (by linarith), hsub]
    nlinarith
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith), hsub]
    nlinarith

/-- Explicit `[CDM23-E1]` numerical witness at `k = 4, d = 1`: `k - d = 3 < 2k/3 + 1 = 11/3`,
while `(k - d) / (2k) = 3 / 8 > 1 / 3`. -/
theorem cdm23_e1_k4_d1_witness :
    3 * 1 < 4 ∧
    ((4 - 1 : ℚ) < (2 * 4 : ℚ) / 3 + 1) ∧
    ((1 : ℚ) / 3 < (4 - 1 : ℚ) / (2 * 4)) := by
  norm_num

/-- Direct Yao averaging principle (easy direction) over any promise domain `Dom`:
if a finite strategy distribution `T` achieves expected cost `≤ ε` on every `x ∈ Dom`, then for
every input distribution `μ` supported in `Dom`, some support strategy of `T` achieves
distributional cost `≤ ε`. -/
theorem yao_easy_on_dom {α : Type} (T : FinDist α) (Dom : Assignment n → Prop)
    (μ : InputDist (Assignment n)) (hsupp : ∀ x, 0 < μ.prob x → Dom x)
    (cost : α → Assignment n → ℝ) (ε : ℝ)
    (hT : ∀ x, Dom x → T.expect (fun t => cost t x) ≤ ε) :
    ∃ t : α, (∃ e ∈ T.entries, e.2 = t) ∧ μ.expect (fun x => cost t x) ≤ ε := by
  have havg : T.expect (fun t => μ.expect (fun x => cost t x)) ≤ ε := by
    have hswap : T.expect (fun t => μ.expect (fun x => cost t x)) =
        μ.expect (fun x => T.expect (fun t => cost t x)) := by
      dsimp only [InputDist.expect]
      rw [T.expect_finset_sum]
      exact Finset.sum_congr rfl fun x _ => T.expect_const_mul (μ.prob x) (fun t => cost t x)
    rw [hswap]
    calc ∑ x : Assignment n, μ.prob x * T.expect (fun t => cost t x)
        ≤ ∑ x : Assignment n, μ.prob x * ε := by
          refine Finset.sum_le_sum fun x _ => ?_
          rcases eq_or_lt_of_le (μ.nonneg x) with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hT x (hsupp x hpos)) (le_of_lt hpos)
      _ = (∑ x : Assignment n, μ.prob x) * ε := (Finset.sum_mul _ _ _).symm
      _ = ε := by rw [μ.sum_one, one_mul]
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ (L : List (ℝ × α)), (∀ e ∈ L, 0 ≤ e.1) → 0 < (L.map Prod.fst).sum →
      (∀ e ∈ L, ε < μ.expect (fun x => cost e.2 x)) →
      (L.map Prod.fst).sum * ε < (L.map fun e => e.1 * μ.expect (fun x => cost e.2 x)).sum := by
    intro L
    induction L with
    | nil => intro _ hpos _; simp at hpos
    | cons e rest ih =>
        intro hnn hpos hgt
        simp only [List.map_cons, List.sum_cons] at hpos ⊢
        have henn : 0 ≤ e.1 := hnn e List.mem_cons_self
        have hegt : ε < μ.expect (fun x => cost e.2 x) := hgt e List.mem_cons_self
        have hrnn : ∀ y ∈ rest, 0 ≤ y.1 := fun y hy => hnn y (List.mem_cons_of_mem e hy)
        have hrgt : ∀ y ∈ rest, ε < μ.expect (fun x => cost y.2 x) :=
          fun y hy => hgt y (List.mem_cons_of_mem e hy)
        have hrle : (rest.map Prod.fst).sum * ε ≤
            (rest.map fun y => y.1 * μ.expect (fun x => cost y.2 x)).sum := by
          clear ih hpos henn hegt hnn hgt
          induction rest with
          | nil => simp
          | cons y ys ihy =>
              simp only [List.map_cons, List.sum_cons, add_mul]
              have h1 := mul_le_mul_of_nonneg_left
                (le_of_lt (hrgt y List.mem_cons_self)) (hrnn y List.mem_cons_self)
              have h2 := ihy (fun z hz => hrnn z (List.mem_cons_of_mem y hz))
                (fun z hz => hrgt z (List.mem_cons_of_mem y hz))
              linarith
        by_cases he0 : e.1 = 0
        · have hrpos : 0 < (rest.map Prod.fst).sum := by linarith
          have ih' := ih hrnn hrpos hrgt
          rw [he0, zero_mul, zero_add, zero_add]
          exact ih'
        · have hepos : 0 < e.1 := lt_of_le_of_ne henn (Ne.symm he0)
          have h1 : e.1 * ε < e.1 * μ.expect (fun x => cost e.2 x) :=
            mul_lt_mul_of_pos_left hegt hepos
          linarith
  have hlt := hstrict T.entries T.nonneg (by rw [T.sum_one]; norm_num)
    fun e he => hnone e.2 ⟨e, he, rfl⟩
  rw [T.sum_one, one_mul] at hlt
  exact not_lt_of_ge havg hlt

/-- Construct the hard Yao distribution `μ` on `a` (mass `1/2`) and `a ⊕ 1_{B_i}` (mass `1/(2k)`
each) for `k ≥ 1` pairwise disjoint nonempty blocks `B : Fin k → Finset (Fin n)`. -/
noncomputable def yaoBlockDist {k : Nat} (hk : 1 ≤ k) (a : Assignment n)
    (B : Fin k → Finset (Fin n)) (hdisj : BlocksDisjoint B) (hne : ∀ i, (B i).Nonempty) :
    InputDist (Assignment n) := by
  classical
  let pts : Fin k → Assignment n := fun i => flipBlock a (B i)
  have hpts_ne_a : ∀ i : Fin k, pts i ≠ a := by
    intro i heq
    obtain ⟨u, hu⟩ := hne i
    have hu_eq := congrFun heq u
    simp only [pts, flipBlock, hu, ↓reduceIte] at hu_eq
    cases hau : a u <;> rw [hau] at hu_eq <;> cases hu_eq
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    by_contra hne_ij
    obtain ⟨u, hu⟩ := hne i
    have hu_not : u ∉ B j := Finset.disjoint_left.mp (hdisj i j hne_ij) hu
    have hu_eq := congrFun hij u
    simp only [pts, flipBlock, hu, hu_not, ↓reduceIte] at hu_eq
    cases hau : a u <;> rw [hau] at hu_eq <;> cases hu_eq
  refine
    { prob := fun x =>
        if x = a then (1 : ℝ) / 2
        else if x ∈ Finset.univ.image pts then (1 : ℝ) / (2 * (k : ℝ))
        else 0
      nonneg := by
        intro x
        split_ifs
        · norm_num
        · positivity
        · norm_num
      sum_one := by
        have ha_not : a ∉ Finset.univ.image pts := by
          intro hmem
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          exact hpts_ne_a i hi
        have hdisj_img : Disjoint ({a} : Finset (Assignment n)) (Finset.univ.image pts) := by
          rw [Finset.disjoint_singleton_left]; exact ha_not
        have hsum_img : ∑ x ∈ Finset.univ.image pts,
            (if x = a then (1 : ℝ) / 2
             else if x ∈ Finset.univ.image pts then (1 : ℝ) / (2 * (k : ℝ))
             else 0) = (1 : ℝ) / 2 := by
          have hcongr : ∀ x ∈ Finset.univ.image pts,
              (if x = a then (1 : ℝ) / 2
               else if x ∈ Finset.univ.image pts then (1 : ℝ) / (2 * (k : ℝ))
               else 0) = (1 : ℝ) / (2 * (k : ℝ)) := by
            intro x hx
            have hxa : x ≠ a := fun h => ha_not (h ▸ hx)
            simp [hxa, hx]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
            Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hk_ne]
        have hsum_univ : ∑ x : Assignment n,
            (if x = a then (1 : ℝ) / 2
             else if x ∈ Finset.univ.image pts then (1 : ℝ) / (2 * (k : ℝ))
             else 0) =
            ∑ x ∈ ({a} : Finset (Assignment n)) ∪ Finset.univ.image pts,
              (if x = a then (1 : ℝ) / 2
               else if x ∈ Finset.univ.image pts then (1 : ℝ) / (2 * (k : ℝ))
               else 0) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
          have hxa : x ≠ a := fun h => hx (Finset.mem_union_left _ (by simp [h]))
          have hxi : x ∉ Finset.univ.image pts := fun h => hx (Finset.mem_union_right _ h)
          simp [hxa, hxi]
        rw [hsum_univ, Finset.sum_union hdisj_img, Finset.sum_singleton, hsum_img]
        simp only [↓reduceIte]
        norm_num }

/-- **Promise-Domain Block Sensitivity Lower Bound (`bs_le_three_mul_randDT_on_dom`):**
If `f : Assignment n → Out` has `k` pairwise disjoint sensitive blocks at `a` whose flipped
neighbors all lie in `Dom`, and a depth-`≤ d` randomized decision tree `T` computes `f` with error
`≤ 1 / 3` on `Dom`, then `k ≤ 3 * d` (incorporating `[CDM23-E1]`). -/
theorem bs_le_three_mul_randDT_on_dom {f : Assignment n → Out} {Dom : Assignment n → Prop}
    {a : Assignment n} {k d : Nat} (ha : Dom a)
    (B : Fin k → Finset (Fin n)) (hdisj : BlocksDisjoint B)
    (hdom : ∀ i, Dom (flipBlock a (B i))) (hsens : ∀ i, f (flipBlock a (B i)) ≠ f a)
    (T : RandDT n Out) (hdepth : T.depth ≤ d) (herr : ∀ x, Dom x → T.fnErrProb f x ≤ 1 / 3) :
    k ≤ 3 * d := by
  classical
  by_contra hlt
  have h3d : 3 * d < k := Nat.lt_of_not_le hlt
  have hk1 : 1 ≤ k := by omega
  have hne : ∀ i, (B i).Nonempty := fun i => sensitive_block_nonempty (hsens i)
  let μ := yaoBlockDist hk1 a B hdisj hne
  have hsupp : ∀ x, 0 < μ.prob x → Dom x := by
    intro x hpos
    dsimp only [μ, yaoBlockDist] at hpos
    split_ifs at hpos with h1 h2
    · rwa [h1]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      exact hdom i
    · linarith
  have hT_cost : ∀ x, Dom x →
      T.expect (fun t => if t.eval x = f x then (0 : ℝ) else 1) ≤ 1 / 3 := fun x hx =>
    herr x hx
  obtain ⟨t, ⟨e, he_mem, rfl⟩, hdist⟩ :=
    yao_easy_on_dom T Dom μ hsupp (fun t x => if t.eval x = f x then (0 : ℝ) else 1) (1 / 3) hT_cost
  have ht_depth : dtDepth e.2 ≤ d := (T.dtDepth_le_depth e he_mem).trans hdepth
  let Q : Finset (Fin n) := queried e.2 a
  have hQ_card : Q.card ≤ d := (card_queried_le e.2 a).trans ht_depth
  let hit : Finset (Fin k) := Finset.univ.filter fun i : Fin k => ∃ u ∈ B i, u ∈ Q
  have hhit_le : hit.card ≤ d := by
    have hex : ∀ i ∈ hit, ∃ u ∈ B i, u ∈ Q := fun i hi => (Finset.mem_filter.mp hi).2
    let pick : Fin k → Fin n := fun i =>
      if hi : i ∈ hit then Classical.choose (hex i hi)
      else ⟨0, by
        obtain ⟨u, _⟩ := hne ⟨0, by omega⟩
        exact lt_of_le_of_lt (Nat.zero_le _) u.isLt⟩
    have hcard := Finset.card_le_card_of_injOn pick
      (fun i hi => by
        have hi' : i ∈ hit := hi
        dsimp only [pick]
        simp only [hi', ↓reduceDIte]
        exact (Classical.choose_spec (hex i hi')).2)
      (fun i₁ hi₁ i₂ hi₂ heq => by
        have hi₁' : i₁ ∈ hit := hi₁
        have hi₂' : i₂ ∈ hit := hi₂
        dsimp only [pick] at heq
        simp only [hi₁', hi₂', ↓reduceDIte] at heq
        by_contra hne_ij
        have h1 := (Classical.choose_spec (hex i₁ hi₁')).1
        have h2 := (Classical.choose_spec (hex i₂ hi₂')).1
        exact Finset.disjoint_left.mp (hdisj i₁ i₂ hne_ij) h1 (heq ▸ h2))
    exact hcard.trans hQ_card
  let miss : Finset (Fin k) := Finset.univ.filter fun i : Fin k => ¬ ∃ u ∈ B i, u ∈ Q
  have hmiss_card : k - d ≤ miss.card := by
    have hpart : hit.card + miss.card = k := by
      have hd : Disjoint hit miss := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
      rw [← Finset.card_union_of_disjoint hd]
      have hu : hit ∪ miss = Finset.univ := by
        ext i
        simp only [hit, miss, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        by_cases hm : ∃ u ∈ B i, u ∈ Q
        · exact Or.inl hm
        · exact Or.inr hm
      rw [hu, Finset.card_univ, Fintype.card_fin]
    omega
  have hmiss_eval : ∀ i ∈ miss, e.2.eval (flipBlock a (B i)) = e.2.eval a := by
    intro i hi
    have hni : ¬ ∃ u ∈ B i, u ∈ Q := (Finset.mem_filter.mp hi).2
    refine eval_eq_of_agree e.2 a (flipBlock a (B i)) fun u hu => ?_
    have hu_not : u ∉ B i := fun huB => hni ⟨u, huB, hu⟩
    exact flipBlock_of_not_mem hu_not
  have hpts_ne_a : ∀ i : Fin k, flipBlock a (B i) ≠ a := by
    intro i heq
    obtain ⟨u, hu⟩ := hne i
    have hu_eq := congrFun heq u
    simp only [flipBlock, hu, ↓reduceIte] at hu_eq
    cases hau : a u <;> rw [hau] at hu_eq <;> cases hu_eq
  have hpts_inj : Function.Injective (fun i : Fin k => flipBlock a (B i)) := by
    intro i j hij
    by_contra hne_ij
    obtain ⟨u, hu⟩ := hne i
    have hu_not : u ∉ B j := Finset.disjoint_left.mp (hdisj i j hne_ij) hu
    have hu_eq := congrFun hij u
    simp only [flipBlock, hu, hu_not, ↓reduceIte] at hu_eq
    cases hau : a u <;> rw [hau] at hu_eq <;> cases hu_eq
  by_cases ha_eq : e.2.eval a = f a
  · let imgMiss : Finset (Assignment n) := miss.image (fun i => flipBlock a (B i))
    have hge_sum : ∑ x ∈ imgMiss, μ.prob x * (if e.2.eval x = f x then (0 : ℝ) else 1) ≤
        μ.expect (fun x => if e.2.eval x = f x then (0 : ℝ) else 1) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => ?_
      refine mul_nonneg (μ.nonneg x) ?_
      split_ifs <;> norm_num
    have heval_img : ∑ x ∈ imgMiss, μ.prob x * (if e.2.eval x = f x then (0 : ℝ) else 1) =
        (miss.card : ℝ) / (2 * (k : ℝ)) := by
      have hterm : ∀ x ∈ imgMiss,
          μ.prob x * (if e.2.eval x = f x then (0 : ℝ) else 1) = 1 / (2 * (k : ℝ)) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        have hne_f : e.2.eval (flipBlock a (B i)) ≠ f (flipBlock a (B i)) := by
          rw [hmiss_eval i hi, ha_eq]
          exact (hsens i).symm
        have hmem_all : flipBlock a (B i) ∈ Finset.univ.image (fun j => flipBlock a (B j)) :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have hprob : μ.prob (flipBlock a (B i)) = 1 / (2 * (k : ℝ)) := by
          dsimp only [μ, yaoBlockDist]
          simp [hpts_ne_a i, hmem_all]
        simp [hne_f, hprob]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_image_of_injective _ hpts_inj, nsmul_eq_mul, mul_one_div]
    have hmargin := (cdm23_e1_exact_yao_margin h3d).2
    have hmono : ((k - d : Nat) : ℝ) / (2 * (k : ℝ)) ≤ (miss.card : ℝ) / (2 * (k : ℝ)) := by
      have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
      exact div_le_div_of_nonneg_right (by exact_mod_cast hmiss_card) (le_of_lt hk_pos)
    linarith
  · have hge_a : μ.prob a * (if e.2.eval a = f a then (0 : ℝ) else 1) ≤
        μ.expect (fun x => if e.2.eval x = f x then (0 : ℝ) else 1) := by
      refine Finset.single_le_sum
        (f := fun x => μ.prob x * (if e.2.eval x = f x then (0 : ℝ) else 1))
        (fun x _ => mul_nonneg (μ.nonneg x) (by split_ifs <;> norm_num)) (Finset.mem_univ a)
    have hpa : μ.prob a = 1 / 2 := by
      dsimp only [μ, yaoBlockDist]; simp
    simp only [ha_eq, ↓reduceIte, mul_one, hpa] at hge_a
    linarith

/-- **CDM '23 Theorem 3.1(2) (`bs_le_three_mul_randDT`):**
For every multi-output function `f : Assignment n → Out`, `HasRandDTDepth f (1 / 3) d` implies
`bs f ≤ 3 * d` (hence `s(f) ≤ bs(f) ≤ 3 · R_{1/3}^{dt}(f)`). -/
theorem bs_le_three_mul_randDT {f : Assignment n → Out} {d : Nat}
    (h : HasRandDTDepth f (1 / 3) d) : bs f ≤ 3 * d := by
  obtain ⟨T, hdep, herr⟩ := h
  obtain ⟨a, ha⟩ := exists_bsAt_eq_bs f
  rw [← ha]
  obtain ⟨B, hdisj, hsens⟩ := hasSensitiveBlocks_bsAt f a
  exact bs_le_three_mul_randDT_on_dom (Dom := fun _ => True) trivial B hdisj
    (fun _ => trivial) hsens T hdep (fun x _ => herr x)

/-- First inequality of **CDM '23 Theorem 3.1(3) (`cert_le_detDT`):**
`HasDTDepth f d` implies `C(f) ≤ d`. -/
theorem cert_le_detDT {f : Assignment n → Out} {d : Nat} (h : HasDTDepth f d) : cert f ≤ d := by
  obtain ⟨t, hdep, hcomp⟩ := h
  refine Finset.sup_le fun x _ => certAt_le ⟨queried t x, (card_queried_le t x).trans hdep, ?_⟩
  intro y hy
  rw [← hcomp y, ← hcomp x]
  exact eval_eq_of_agree t x y hy

-- Partial-assignment update helper for subcube inductions.
private def updateOpt (ρ : Fin n → Option Bool) (i : Fin n) (b : Bool) : Fin n → Option Bool :=
  fun j => if j = i then some b else ρ j

private theorem consistent_updateOpt {ρ : Fin n → Option Bool} {x : Assignment n} {i : Fin n}
    (hcon : PartialConsistent ρ x) : PartialConsistent (updateOpt ρ i (x i)) x := by
  intro j b hj
  dsimp only [updateOpt] at hj
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte, Option.some.injEq] at hj; exact hj
  · simp only [hji, ↓reduceIte] at hj; exact hcon j b hj

private theorem consistent_extendPartial (ρ : Fin n → Option Bool) :
    PartialConsistent ρ (extendPartial ρ) := by
  intro i b h
  simp [extendPartial, h]

-- Build a `QueryDT` querying all coordinates in `qs`, updating `ρ`, and running continuation `k`.
private def queryListDT {α : Type} :
    List (Fin n) → (Fin n → Option Bool) → ((Fin n → Option Bool) → QueryDT n α) → QueryDT n α
  | [], ρ, k => k ρ
  | i :: rest, ρ, k =>
      .branch i fun b => queryListDT rest (updateOpt ρ i b) k

private theorem queryListDT_depth_le {α : Type} (qs : List (Fin n)) (ρ : Fin n → Option Bool)
    (k : (Fin n → Option Bool) → QueryDT n α) {d : Nat} (hk : ∀ ρ', dtDepth (k ρ') ≤ d) :
    dtDepth (queryListDT qs ρ k) ≤ qs.length + d := by
  induction qs generalizing ρ with
  | nil => simp only [queryListDT, List.length_nil, Nat.zero_add]; exact hk ρ
  | cons i rest ih =>
      simp only [queryListDT, dtDepth, List.length_cons]
      have h0 := ih (updateOpt ρ i false)
      have h1 := ih (updateOpt ρ i true)
      omega

private theorem queryListDT_eval {α : Type} (qs : List (Fin n)) (ρ : Fin n → Option Bool)
    (k : (Fin n → Option Bool) → QueryDT n α) (x : Assignment n) (hcon : PartialConsistent ρ x) :
    ∃ ρ' : Fin n → Option Bool,
      PartialConsistent ρ' x ∧
      (∀ i : Fin n, ρ i ≠ none → ρ' i = ρ i) ∧
      (∀ i ∈ qs, ρ' i = some (x i)) ∧
      (∀ i : Fin n, i ∉ qs → ρ' i = ρ i) ∧
      (queryListDT qs ρ k).eval x = (k ρ').eval x := by
  induction qs generalizing ρ with
  | nil =>
      exact ⟨ρ, hcon, fun _ _ => rfl, fun _ h => False.elim (List.not_mem_nil h),
        fun _ _ => rfl, rfl⟩
  | cons i rest ih =>
      have hcon' := consistent_updateOpt (i := i) hcon
      obtain ⟨ρ', hcon', hpres, hmem, hout, hev⟩ := ih (updateOpt ρ i (x i)) hcon'
      refine ⟨ρ', hcon', fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji
          cases hρj : ρ j with
          | none => exact absurd hρj hj
          | some b =>
              have hxb := hcon j b hρj
              have hupd : updateOpt ρ j (x j) j = some b := by simp [updateOpt, hxb]
              rw [hpres j (by simp [hupd]), hupd]
        · have hupd : updateOpt ρ i (x i) j = ρ j := by simp [updateOpt, hji]
          rw [hpres j (by rw [hupd]; exact hj), hupd]
      · rcases List.mem_cons.mp hj with rfl | hr
        · exact (hpres j (by simp [updateOpt])).trans (by simp [updateOpt])
        · exact hmem j hr
      · have hji : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
        have hjr : j ∉ rest := fun h => hj (List.mem_cons_of_mem i h)
        rw [hout j hjr]
        simp [updateOpt, hji]
      · exact hev

/-- Subcube certificate predicate: `S` consists of unfixed coordinates of `ρ` and certifies `f` at
`x` among all assignments consistent with `ρ`. -/
def IsSubcubeCert (f : Assignment n → Out) (ρ : Fin n → Option Bool) (x : Assignment n)
    (S : Finset (Fin n)) : Prop :=
  (∀ i ∈ S, ρ i = none) ∧
  ∀ y : Assignment n, PartialConsistent ρ y → (∀ i ∈ S, y i = x i) → f y = f x

-- Trivial subcube certificate witness of size ≤ n for any `x` consistent with `ρ`.
private theorem exists_subcubeCert_n (f : Assignment n → Out) (ρ : Fin n → Option Bool)
    (x : Assignment n) (hx : PartialConsistent ρ x) :
    ∃ c : Nat, ∃ S : Finset (Fin n), S.card ≤ c ∧ IsSubcubeCert f ρ x S := by
  classical
  refine ⟨n, Finset.univ.filter fun i => ρ i = none,
    (Finset.card_le_univ _).trans (by simp),
    fun i hi => (Finset.mem_filter.mp hi).2,
    fun y hy hagree => ?_⟩
  have hxy : y = x := funext fun i => by
    cases hρi : ρ i with
    | none => exact hagree i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hρi⟩)
    | some b => rw [hy i b hρi, hx i b hρi]
  rw [hxy]

-- Minimum subcube certificate size when `x` is consistent with `ρ` (`0` outside the subcube).
private noncomputable def subcubeCertAt (f : Assignment n → Out) (ρ : Fin n → Option Bool)
    (x : Assignment n) : Nat := by
  classical
  exact if hx : PartialConsistent ρ x then Nat.find (exists_subcubeCert_n f ρ x hx) else 0

private theorem exists_subcubeCert_at (f : Assignment n → Out) {ρ : Fin n → Option Bool}
    {x : Assignment n} (hx : PartialConsistent ρ x) :
    ∃ S : Finset (Fin n), S.card ≤ subcubeCertAt f ρ x ∧ IsSubcubeCert f ρ x S := by
  classical
  unfold subcubeCertAt
  simp only [hx, ↓reduceDIte]
  exact Nat.find_spec (exists_subcubeCert_n f ρ x hx)

private theorem subcubeCertAt_le (f : Assignment n → Out) {ρ : Fin n → Option Bool}
    {x : Assignment n} (hx : PartialConsistent ρ x) {c : Nat}
    (h : ∃ S : Finset (Fin n), S.card ≤ c ∧ IsSubcubeCert f ρ x S) :
    subcubeCertAt f ρ x ≤ c := by
  classical
  unfold subcubeCertAt
  simp only [hx, ↓reduceDIte]
  exact Nat.find_min' (exists_subcubeCert_n f ρ x hx) h

private noncomputable def subcubeColorCert {m : Nat} (f : Assignment n → Fin m)
    (ρ : Fin n → Option Bool) (y : Fin m) : Nat := by
  classical
  exact (Finset.univ.filter fun x : Assignment n => PartialConsistent ρ x ∧ f x = y).sup
    (subcubeCertAt f ρ)

private noncomputable def subcubeRho1 {m : Nat} (f : Assignment n → Fin m)
    (ρ : Fin n → Option Bool) : Nat :=
  Finset.univ.sup (subcubeColorCert f ρ)

private noncomputable def subcubeRho2 {m : Nat} (f : Assignment n → Fin m)
    (ρ : Fin n → Option Bool) : Nat :=
  (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≠ p.2).sup
    fun p => min (subcubeColorCert f ρ p.1) (subcubeColorCert f ρ p.2)

-- Empty partial assignment matches global `certAt`, `colorCert`, `rho1`, `rho2`.
private theorem subcubeCertAt_empty (f : Assignment n → Out) (x : Assignment n) :
    subcubeCertAt f (fun _ => none) x = certAt f x := by
  have hx : PartialConsistent (fun _ : Fin n => (none : Option Bool)) x :=
    fun _ _ h => nomatch h
  apply le_antisymm
  · obtain ⟨S, hSc, hS⟩ := exists_cert_at f x
    exact subcubeCertAt_le f hx ⟨S, hSc, fun _ _ => rfl, fun y _ h => hS y h⟩
  · obtain ⟨S, hSc, _, hS⟩ := exists_subcubeCert_at f hx
    exact certAt_le ⟨S, hSc, fun y h => hS y (fun _ _ h' => nomatch h') h⟩

private theorem subcubeColorCert_empty {m : Nat} (f : Assignment n → Fin m) (y : Fin m) :
    subcubeColorCert f (fun _ => none) y = colorCert f y := by
  classical
  unfold subcubeColorCert colorCert
  refine Finset.sup_congr ?_ fun x _ => subcubeCertAt_empty f x
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro _ _ _ h; cases h

-- On any subcube `ρ` with `subcubeRho2 f ρ = 0`, `f` is constant across consistent assignments.
private theorem subcube_const_of_rho2_zero {m : Nat} (f : Assignment n → Fin m)
    (ρ : Fin n → Option Bool) (h0 : subcubeRho2 f ρ = 0)
    {x y : Assignment n} (hx : PartialConsistent ρ x) (hy : PartialConsistent ρ y) :
    f x = f y := by
  by_contra hne
  have hpos_cert : ∀ z : Assignment n, PartialConsistent ρ z →
      (∃ w : Assignment n, PartialConsistent ρ w ∧ f w ≠ f z) →
      1 ≤ subcubeCertAt f ρ z := by
    intro z hz ⟨w, hw, hne_w⟩
    obtain ⟨S, hSc, _, hS⟩ := exists_subcubeCert_at f hz
    by_contra hle0
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have heq : f w = f z := hS w hw fun i hi => by rw [hS0] at hi; cases hi
    exact hne_w heq
  have hx1 : 1 ≤ subcubeCertAt f ρ x := hpos_cert x hx ⟨y, hy, Ne.symm hne⟩
  have hy1 : 1 ≤ subcubeCertAt f ρ y := hpos_cert y hy ⟨x, hx, hne⟩
  have hcx : 1 ≤ subcubeColorCert f ρ (f x) := by
    classical
    refine hx1.trans (Finset.le_sup (f := subcubeCertAt f ρ) ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, rfl⟩
  have hcy : 1 ≤ subcubeColorCert f ρ (f y) := by
    classical
    refine hy1.trans (Finset.le_sup (f := subcubeCertAt f ρ) ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy, rfl⟩
  have hmin1 : 1 ≤ min (subcubeColorCert f ρ (f x)) (subcubeColorCert f ρ (f y)) :=
    le_min hcx hcy
  have hle_rho2 : min (subcubeColorCert f ρ (f x)) (subcubeColorCert f ρ (f y)) ≤
      subcubeRho2 f ρ := by
    unfold subcubeRho2
    exact Finset.le_sup (f := fun p : Fin m × Fin m =>
      min (subcubeColorCert f ρ p.1) (subcubeColorCert f ρ p.2))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (f x, f y), hne⟩)
  omega

-- Inductive proof of `D^{dt}(f_ρ) ≤ subcubeRho1 f ρ * k` for `subcubeRho2 f ρ ≤ k`.
private theorem subcube_detDT_le_rho1_mul_rho2 {m : Nat} (f : Assignment n → Fin m) :
    ∀ (k : Nat) (ρ : Fin n → Option Bool), subcubeRho2 f ρ ≤ k →
      ∃ t : QueryDT n (Fin m), dtDepth t ≤ subcubeRho1 f ρ * k ∧
        ∀ x : Assignment n, PartialConsistent ρ x → t.eval x = f x := by
  classical
  intro k
  induction k with
  | zero =>
      intro ρ hk
      have h0 : subcubeRho2 f ρ = 0 := Nat.le_zero.mp hk
      refine ⟨.leaf (f (extendPartial ρ)), by simp [dtDepth], fun x hx => ?_⟩
      exact subcube_const_of_rho2_zero f ρ h0 (consistent_extendPartial ρ) hx
  | succ k ih =>
      intro ρ hk
      by_cases h0 : subcubeRho2 f ρ = 0
      · refine ⟨.leaf (f (extendPartial ρ)), by simp [dtDepth], fun x hx => ?_⟩
        exact subcube_const_of_rho2_zero f ρ h0 (consistent_extendPartial ρ) hx
      · -- Since `rho2 > 0`, `m ≥ 1` and there is a color `i*` attaining `rho1 ≥ rho2 ≥ 1`.
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := by omega
          subst hm0'
          exact (f (fun _ => false)).elim0
        have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
          ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
        obtain ⟨iStar, _, hiStar_eq⟩ := Finset.exists_mem_eq_sup Finset.univ huniv_ne
          (subcubeColorCert f ρ)
        have hiStar_val : subcubeColorCert f ρ iStar = subcubeRho1 f ρ := hiStar_eq.symm
        have hrho2_le_rho1 : subcubeRho2 f ρ ≤ subcubeRho1 f ρ := by
          unfold subcubeRho2 subcubeRho1
          refine Finset.sup_le fun p _ => ?_
          exact (Nat.min_le_left _ _).trans
            (Finset.le_sup (f := subcubeColorCert f ρ) (Finset.mem_univ p.1))
        have hiStar_pos : 0 < subcubeColorCert f ρ iStar := by omega
        -- Fiber `f⁻¹(iStar) ∩ Subcube(ρ)` must be nonempty since its sup is > 0.
        have hfiber_ne :
            (Finset.univ.filter fun x : Assignment n => PartialConsistent ρ x ∧ f x = iStar).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hz : subcubeColorCert f ρ iStar = 0 := by
            unfold subcubeColorCert; rw [hemp, Finset.sup_empty]; rfl
          omega
        obtain ⟨a, ha_mem⟩ := hfiber_ne
        have ha_con : PartialConsistent ρ a := (Finset.mem_filter.mp ha_mem).2.1
        have ha_val : f a = iStar := (Finset.mem_filter.mp ha_mem).2.2
        obtain ⟨B, hBcard, hBfree, hBcert⟩ := exists_subcubeCert_at f ha_con
        have hBcard_le : B.card ≤ subcubeRho1 f ρ := by
          have h1 : subcubeCertAt f ρ a ≤ subcubeColorCert f ρ iStar :=
            Finset.le_sup (f := subcubeCertAt f ρ) ha_mem
          omega
        -- For every extension `ρ'` agreeing with `ρ` and fixing `B`, `rho2` drops by `≥ 1`.
        have hstep : ∀ ρ' : Fin n → Option Bool,
            (∀ i : Fin n, ρ i ≠ none → ρ' i = ρ i) →
            (∀ i ∈ B, ρ' i ≠ none) →
            subcubeRho1 f ρ' ≤ subcubeRho1 f ρ ∧ subcubeRho2 f ρ' ≤ k := by
          intro ρ' hpres hfixB
          have hcon_back : ∀ x : Assignment n, PartialConsistent ρ' x → PartialConsistent ρ x := by
            intro x hx i b hρi
            have hne : ρ i ≠ none := by simp [hρi]
            exact hx i b (by rw [hpres i hne, hρi])
          have hcert_mono : ∀ x : Assignment n, PartialConsistent ρ' x →
              subcubeCertAt f ρ' x ≤ subcubeCertAt f ρ x := by
            intro x hx'
            have hx := hcon_back x hx'
            obtain ⟨S, hSc, hSfree, hScert⟩ := exists_subcubeCert_at f hx
            refine subcubeCertAt_le f hx' ⟨S.filter fun i => ρ' i = none,
              (Finset.card_le_card (Finset.filter_subset _ _)).trans hSc,
              fun i hi => (Finset.mem_filter.mp hi).2, fun y hy' hagree => ?_⟩
            refine hScert y (hcon_back y hy') fun i hiS => ?_
            cases hρ'i : ρ' i with
            | none => exact hagree i (Finset.mem_filter.mpr ⟨hiS, hρ'i⟩)
            | some b => rw [hy' i b hρ'i, hx' i b hρ'i]
          have hcolor_mono : ∀ j : Fin m, subcubeColorCert f ρ' j ≤ subcubeColorCert f ρ j := by
            intro j
            unfold subcubeColorCert
            refine Finset.sup_le fun x hx => ?_
            have hx' := (Finset.mem_filter.mp hx).2.1
            have hxj := (Finset.mem_filter.mp hx).2.2
            exact (hcert_mono x hx').trans (Finset.le_sup (f := subcubeCertAt f ρ)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcon_back x hx', hxj⟩))
          have hrho1_le : subcubeRho1 f ρ' ≤ subcubeRho1 f ρ :=
            Finset.sup_le fun j _ => (hcolor_mono j).trans
              (Finset.le_sup (f := subcubeColorCert f ρ) (Finset.mem_univ j))
          -- For every `j ≠ iStar`, every `j`-certificate intersects `B`, so `C_j` drops by `≥ 1`.
          have hcolor_drop : ∀ j : Fin m, j ≠ iStar →
              subcubeColorCert f ρ' j ≤ subcubeColorCert f ρ j - 1 := by
            intro j hne_j
            unfold subcubeColorCert
            refine Finset.sup_le fun x hx => ?_
            have hx' := (Finset.mem_filter.mp hx).2.1
            have hxj := (Finset.mem_filter.mp hx).2.2
            have hx_ρ := hcon_back x hx'
            obtain ⟨S, hSc, hSfree, hScert⟩ := exists_subcubeCert_at f hx_ρ
            -- `S ∩ B` must be nonempty, else hybrid `z` agrees with `a` on `B` and `x` on `S`.
            have hinter : ∃ u ∈ S, u ∈ B := by
              by_contra hdisj
              push Not at hdisj
              let z : Assignment n := fun i => if i ∈ B then a i else x i
              have hz_con : PartialConsistent ρ z := by
                intro i b hρi
                by_cases hiB : i ∈ B
                · simp only [z, hiB, ↓reduceIte]; exact ha_con i b hρi
                · simp only [z, hiB, ↓reduceIte]; exact hx_ρ i b hρi
              have hza : f z = iStar := by
                rw [← ha_val]
                exact hBcert z hz_con fun i hiB => by simp [z, hiB]
              have hzx : f z = j := by
                rw [← hxj]
                exact hScert z hz_con fun i hiS => by simp [z, hdisj i hiS]
              exact hne_j (hzx.symm.trans hza)
            obtain ⟨u, huS, huB⟩ := hinter
            let S' := S.filter fun i => ρ' i = none
            have hu_not_S' : u ∉ S' := by
              intro hmem
              exact hfixB u huB (Finset.mem_filter.mp hmem).2
            have hS'_sub : S' ⊆ S.erase u := fun i hi =>
              Finset.mem_erase.mpr ⟨fun heq => hu_not_S' (heq ▸ hi), (Finset.mem_filter.mp hi).1⟩
            have hS'_card : S'.card ≤ subcubeCertAt f ρ x - 1 := by
              have hc1 := Finset.card_le_card hS'_sub
              have hc2 := Finset.card_erase_add_one huS
              omega
            have hle_x : subcubeCertAt f ρ' x ≤ subcubeCertAt f ρ x - 1 := by
              refine subcubeCertAt_le f hx' ⟨S', hS'_card, fun i hi => (Finset.mem_filter.mp hi).2,
                fun y hy' hagree => ?_⟩
              refine hScert y (hcon_back y hy') fun i hiS => ?_
              cases hρ'i : ρ' i with
              | none => exact hagree i (Finset.mem_filter.mpr ⟨hiS, hρ'i⟩)
              | some b => rw [hy' i b hρ'i, hx' i b hρ'i]
            have hle_sup : subcubeCertAt f ρ x ≤
                (Finset.univ.filter fun w : Assignment n =>
                  PartialConsistent ρ w ∧ f w = j).sup (subcubeCertAt f ρ) :=
              Finset.le_sup (f := subcubeCertAt f ρ)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_ρ, hxj⟩)
            omega
          have hrho2_le : subcubeRho2 f ρ' ≤ k := by
            unfold subcubeRho2
            refine Finset.sup_le fun p hp => ?_
            have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            by_cases h1 : p.1 = iStar
            · have h2 : p.2 ≠ iStar := fun h => hp_ne (h1.trans h.symm)
              have hd2 := hcolor_drop p.2 h2
              have hle_old : subcubeColorCert f ρ p.2 ≤ subcubeRho2 f ρ := by
                have hmin_eq : min (subcubeColorCert f ρ iStar) (subcubeColorCert f ρ p.2) =
                    subcubeColorCert f ρ p.2 := by
                  have hle_i : subcubeColorCert f ρ p.2 ≤ subcubeColorCert f ρ iStar := by
                    rw [hiStar_val]
                    exact Finset.le_sup (f := subcubeColorCert f ρ) (Finset.mem_univ p.2)
                  exact min_eq_right hle_i
                rw [← hmin_eq]
                exact Finset.le_sup
                  (f := fun q : Fin m × Fin m =>
                    min (subcubeColorCert f ρ q.1) (subcubeColorCert f ρ q.2))
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ (iStar, p.2), by dsimp; exact Ne.symm h2⟩)
              exact (Nat.min_le_right _ _).trans (by omega)
            · have hd1 := hcolor_drop p.1 h1
              have hle_old : subcubeColorCert f ρ p.1 ≤ subcubeRho2 f ρ := by
                have hmin_eq : min (subcubeColorCert f ρ iStar) (subcubeColorCert f ρ p.1) =
                    subcubeColorCert f ρ p.1 := by
                  have hle_i : subcubeColorCert f ρ p.1 ≤ subcubeColorCert f ρ iStar := by
                    rw [hiStar_val]
                    exact Finset.le_sup (f := subcubeColorCert f ρ) (Finset.mem_univ p.1)
                  exact min_eq_right hle_i
                rw [← hmin_eq]
                exact Finset.le_sup
                  (f := fun q : Fin m × Fin m =>
                    min (subcubeColorCert f ρ q.1) (subcubeColorCert f ρ q.2))
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ (iStar, p.1), by dsimp; exact Ne.symm h1⟩)
              exact (Nat.min_le_left _ _).trans (by omega)
          exact ⟨hrho1_le, hrho2_le⟩
        -- Build the continuation tree for each branch `ρ'`.
        let cont : (Fin n → Option Bool) → QueryDT n (Fin m) := fun ρ' =>
          if h : subcubeRho1 f ρ' ≤ subcubeRho1 f ρ ∧ subcubeRho2 f ρ' ≤ k then
            Classical.choose (ih ρ' h.2)
          else .leaf iStar
        refine ⟨queryListDT B.toList ρ cont, ?_, ?_⟩
        · have hcont_dep : ∀ ρ', dtDepth (cont ρ') ≤ subcubeRho1 f ρ * k := by
            intro ρ'
            dsimp only [cont]
            split_ifs with h
            · have hspec := (Classical.choose_spec (ih ρ' h.2)).1
              exact hspec.trans (Nat.mul_le_mul_right k h.1)
            · simp [dtDepth]
          have hd := queryListDT_depth_le B.toList ρ cont hcont_dep
          rw [Finset.length_toList] at hd
          rw [Nat.mul_succ]
          omega
        · intro x hx
          obtain ⟨ρ', hcon', hpres, hmemB, _, hev⟩ := queryListDT_eval B.toList ρ cont x hx
          rw [hev]
          have hfixB : ∀ i ∈ B, ρ' i ≠ none := fun i hi => by
            rw [hmemB i (Finset.mem_toList.mpr hi)]; simp
          have hst := hstep ρ' hpres hfixB
          dsimp only [cont]
          split_ifs
          exact (Classical.choose_spec (ih ρ' hst.2)).2 x hcon'

/-- **CDM '23 Theorem 3.1(3) (`detDT_le_rho1_mul_rho2`):**
For every `f : Assignment n → Fin m`, `D^{dt}(f) ≤ ρ₁(f) · ρ₂(f)` (with `[CDM23-E2]` guards). -/
theorem detDT_le_rho1_mul_rho2 {m : Nat} (f : Assignment n → Fin m) :
    HasDTDepth f (rho1 f * rho2 f) := by
  have hr1 : subcubeRho1 f (fun _ => none) = rho1 f := by
    unfold subcubeRho1 rho1
    exact Finset.sup_congr rfl fun y _ => subcubeColorCert_empty f y
  have hr2 : subcubeRho2 f (fun _ => none) = rho2 f := by
    unfold subcubeRho2 rho2
    exact Finset.sup_congr rfl fun p _ => by
      rw [subcubeColorCert_empty, subcubeColorCert_empty]
  obtain ⟨t, hdep, hev⟩ := subcube_detDT_le_rho1_mul_rho2 f (rho2 f) (fun _ => none) (le_of_eq hr2)
  rw [hr1] at hdep
  exact ⟨t, hdep, fun x => hev x fun _ _ h => nomatch h⟩

/-- Quadratic certificate upper bound of **CDM '23 Theorem 3.1(3) (`detDT_le_cert_sq`):**
`D^{dt}(f) ≤ C(f)²` for every `f : Assignment n → Fin m`. -/
theorem detDT_le_cert_sq {m : Nat} (f : Assignment n → Fin m) :
    HasDTDepth f (cert f * cert f) := by
  obtain ⟨t, hdep, hcomp⟩ := detDT_le_rho1_mul_rho2 f
  exact ⟨t, hdep.trans (Nat.mul_le_mul (rho1_le_cert f) (rho2_le_cert f)), hcomp⟩

-- Record of one adaptive round in Theorem 3.1(4): chosen `(x, C)` and newly queried coordinates `U`.
private structure CertRound (n : Nat) where
  x : Assignment n
  C : Finset (Fin n)
  U : Finset (Fin n)

-- Adaptive `rem`-round certificate-querying tree for Theorem 3.1(4).
private noncomputable def buildCertRoundTree (f : Assignment n → Out) :
    Nat → (Fin n → Option Bool) → QueryDT n Out
  | 0, ρ => .leaf (f (extendPartial ρ))
  | rem + 1, ρ => by
      classical
      exact if h : ∃ x : Assignment n, PartialConsistent ρ x ∧
          ∃ C : Finset (Fin n), C.card ≤ cert f ∧ IsCert f x C ∧ ∃ i ∈ C, ρ i = none then
        let x := Classical.choose h
        let C := Classical.choose (Classical.choose_spec h).2
        let U := C.filter fun i => ρ i = none
        queryListDT U.toList ρ (fun ρ' => buildCertRoundTree f rem ρ')
      else .leaf (f (extendPartial ρ))

private theorem buildCertRoundTree_depth_le (f : Assignment n → Out) :
    ∀ (rem : Nat) (ρ : Fin n → Option Bool),
      dtDepth (buildCertRoundTree f rem ρ) ≤ rem * cert f
  | 0, _ => by simp [buildCertRoundTree, dtDepth]
  | rem + 1, ρ => by
      classical
      dsimp only [buildCertRoundTree]
      split_ifs with h
      · set x := Classical.choose h
        set C := Classical.choose (Classical.choose_spec h).2
        have hCcard : C.card ≤ cert f := (Classical.choose_spec (Classical.choose_spec h).2).1
        set U := C.filter fun i => ρ i = none
        have hUcard : U.card ≤ cert f :=
          (Finset.card_le_card (Finset.filter_subset _ C)).trans hCcard
        have hd := queryListDT_depth_le U.toList ρ (fun ρ' => buildCertRoundTree f rem ρ')
          (fun ρ' => buildCertRoundTree_depth_le f rem ρ')
        rw [Finset.length_toList] at hd
        rw [Nat.add_one_mul]
        omega
      · simp [dtDepth]

-- Execution trace of `buildCertRoundTree f rem ρ` on input `y`.
private theorem buildCertRoundTree_trace (f : Assignment n → Out) (y : Assignment n) :
    ∀ (rem : Nat) (ρ : Fin n → Option Bool), PartialConsistent ρ y →
      (buildCertRoundTree f rem ρ).eval y = f y ∨
      ∃ (ρFinal : Fin n → Option Bool) (rounds : List (CertRound n)),
        rounds.length = rem ∧
        PartialConsistent ρFinal y ∧
        (∀ i : Fin n, ρ i ≠ none → ρFinal i = ρ i) ∧
        (buildCertRoundTree f rem ρ).eval y = f (extendPartial ρFinal) ∧
        (∀ r ∈ rounds, ∀ i ∈ r.U, ρ i = none ∧ ρFinal i = some (y i)) ∧
        (rounds.Pairwise fun r₁ r₂ => Disjoint r₁.U r₂.U) ∧
        (∀ r ∈ rounds, ∀ z : Assignment n, PartialConsistent ρFinal z →
          f (flipBlock z (r.U.filter fun i => z i ≠ r.x i)) = f r.x) := by
  classical
  intro rem
  induction rem with
  | zero =>
      intro ρ hcon
      right
      refine ⟨ρ, [], rfl, hcon, fun _ _ => rfl, rfl,
        fun _ h => False.elim (List.not_mem_nil h),
        List.Pairwise.nil, fun _ h => False.elim (List.not_mem_nil h)⟩
  | succ rem ih =>
      intro ρ hcon
      dsimp only [buildCertRoundTree]
      split_ifs with h
      · set x := Classical.choose h
        have hx_con : PartialConsistent ρ x := (Classical.choose_spec h).1
        set C := Classical.choose (Classical.choose_spec h).2
        have hCspec := Classical.choose_spec (Classical.choose_spec h).2
        have hCcert : IsCert f x C := hCspec.2.1
        set U := C.filter fun i => ρ i = none
        obtain ⟨ρ', hcon', hpres', hmemU, houtU, hev⟩ :=
          queryListDT_eval U.toList ρ (fun ρ'' => buildCertRoundTree f rem ρ'') y hcon
        rw [hev]
        rcases ih ρ' hcon' with hok | ⟨ρFinal, rounds, hlen, hconF, hpresF, hevF, hUin, hpw, hflip⟩
        · exact Or.inl hok
        · right
          let r0 : CertRound n := ⟨x, C, U⟩
          refine ⟨ρFinal, r0 :: rounds, by simp [hlen], hconF,
            fun i hi => by rw [hpresF i (by rw [hpres' i hi]; exact hi), hpres' i hi],
            hevF, ?_, ?_, ?_⟩
          · intro r hr i hi
            rcases List.mem_cons.mp hr with rfl | hr_tail
            · have hiNone : ρ i = none := (Finset.mem_filter.mp hi).2
              have hiSome' : ρ' i = some (y i) := hmemU i (Finset.mem_toList.mpr hi)
              have hiSomeF : ρFinal i = some (y i) := by
                rw [hpresF i (by simp [hiSome']), hiSome']
              exact ⟨hiNone, hiSomeF⟩
            · obtain ⟨hiNone', hiSomeF⟩ := hUin r hr_tail i hi
              have hiNotU : i ∉ U := fun hiU => by
                have hs := hmemU i (Finset.mem_toList.mpr hiU)
                rw [hs] at hiNone'; cases hiNone'
              have hiNone : ρ i = none := by
                rw [← houtU i (fun hm => hiNotU (Finset.mem_toList.mp hm))]; exact hiNone'
              exact ⟨hiNone, hiSomeF⟩
          · refine List.pairwise_cons.mpr ⟨fun r hr => ?_, hpw⟩
            rw [Finset.disjoint_left]
            intro i hiU0 hiUr
            have hs := hmemU i (Finset.mem_toList.mpr hiU0)
            have hn := (hUin r hr i hiUr).1
            rw [hs] at hn; cases hn
          · intro r hr z hzF
            rcases List.mem_cons.mp hr with rfl | hr_tail
            · -- Show `flipBlock z (U.filter (z i ≠ x i))` agrees with `x` on all of `C`.
              refine hCcert _ fun i hiC => ?_
              cases hρi : ρ i with
              | some b =>
                  have hiNotU : i ∉ U := fun hiU => by
                    have hn := (Finset.mem_filter.mp hiU).2
                    rw [hρi] at hn; cases hn
                  have hiNotF : i ∉ U.filter fun j => z j ≠ x j :=
                    fun hm => hiNotU (Finset.mem_filter.mp hm).1
                  rw [flipBlock_of_not_mem hiNotF]
                  have hρ'i : ρ' i = some b := by rw [hpres' i (by simp [hρi]), hρi]
                  have hρFi : ρFinal i = some b := by rw [hpresF i (by simp [hρ'i]), hρ'i]
                  rw [hzF i b hρFi, hx_con i b hρi]
              | none =>
                  have hiU : i ∈ U := Finset.mem_filter.mpr ⟨hiC, hρi⟩
                  by_cases hzx : z i ≠ x i
                  · have hiF : i ∈ U.filter fun j => z j ≠ x j :=
                      Finset.mem_filter.mpr ⟨hiU, hzx⟩
                    rw [flipBlock_of_mem hiF]
                    cases hzi : z i <;> cases hxi : x i <;> simp_all
                  · have hiNotF : i ∉ U.filter fun j => z j ≠ x j :=
                      fun hm => hzx (Finset.mem_filter.mp hm).2
                    rw [flipBlock_of_not_mem hiNotF]
                    exact not_ne_iff.mp hzx
            · exact hflip r hr_tail z hzF
      · left
        -- No consistent input has a certificate of size ≤ cert f with an unqueried variable.
        obtain ⟨Cy, hCy_card, hCy_cert⟩ := exists_cert_at f y
        have hCy_fixed : ∀ i ∈ Cy, ρ i ≠ none := by
          intro i hiCy hnone
          exact h ⟨y, hcon, Cy, hCy_card.trans (certAt_le_cert f y), hCy_cert, i, hiCy, hnone⟩
        refine hCy_cert (extendPartial ρ) fun i hiCy => ?_
        cases hρi : ρ i with
        | none => exact absurd hρi (hCy_fixed i hiCy)
        | some b => simp [extendPartial, hρi, hcon i b hρi]

/-- **CDM '23 Theorem 3.1(4) (`detDT_le_two_mul_cert_mul_bs`):**
For every multi-output function `f : Assignment n → Out`, `D^{dt}(f) ≤ 2 · C(f) · bs(f)`. -/
theorem detDT_le_two_mul_cert_mul_bs (f : Assignment n → Out) :
    HasDTDepth f (2 * cert f * bs f) := by
  classical
  let b := bs f
  let T := buildCertRoundTree f (2 * b) (fun _ => none)
  refine ⟨T, ?_, fun y => ?_⟩
  · have hd := buildCertRoundTree_depth_le f (2 * b) (fun _ => none)
    have hmul : 2 * b * cert f = 2 * cert f * b := by ring
    dsimp only [T, b] at hd ⊢
    rw [← hmul]
    exact hd
  · rcases buildCertRoundTree_trace f y (2 * b) (fun _ => none) (fun _ _ h => nomatch h) with
      hok | ⟨ρF, rounds, hlen, hconFy, _, hev, hUin, hpw, hflip⟩
    · exact hok
    · rw [hev]
      let z := extendPartial ρF
      have hconFz : PartialConsistent ρF z := consistent_extendPartial ρF
      by_contra hne
      have hne_yz : f y ≠ f z := Ne.symm hne
      let My : Finset (Fin rounds.length) :=
        Finset.univ.filter fun idx => f rounds[idx.val].x ≠ f y
      let Mz : Finset (Fin rounds.length) :=
        Finset.univ.filter fun idx => f rounds[idx.val].x ≠ f z
      have hcover : My ∪ Mz = Finset.univ := by
        ext idx
        simp only [My, Mz, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases hfy : f rounds[idx.val].x = f y
        · exact Or.inr (by rw [hfy]; exact hne_yz)
        · exact Or.inl hfy
      have hsum_ge : 2 * b ≤ My.card + Mz.card := by
        have hu := Finset.card_union_le My Mz
        rw [hcover, Finset.card_univ, Fintype.card_fin] at hu
        omega
      -- Helper: any `M` of size `≥ b` of rounds differing from `f w` (`w ∈ {y, z}`, other `w'`)
      -- yields `b + 1` pairwise disjoint sensitive blocks at `w`, contradicting `bsAt f w ≤ b`.
      have hcontra : ∀ (w w' : Assignment n),
          PartialConsistent ρF w → PartialConsistent ρF w' → f w' ≠ f w →
          ∀ M : Finset (Fin rounds.length),
            (∀ idx ∈ M, f rounds[idx.val].x ≠ f w) →
            b ≤ M.card → False := by
        intro w w' hconFw hconFw' hne_w M hM hMb
        let eM : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
        let Bdiff := diffSet w w'
        let B : Fin (M.card + 1) → Finset (Fin n) := fun j =>
          if hj : j.val < M.card then
            let idx := (eM ⟨j.val, hj⟩).val
            rounds[idx.val].U.filter fun i => w i ≠ rounds[idx.val].x i
          else Bdiff
        have hdisj : BlocksDisjoint B := by
          intro j₁ j₂ hjne
          dsimp only [B]
          split_ifs with h1 h2 h2
          · have hidx_ne : (eM ⟨j₁.val, h1⟩).val ≠ (eM ⟨j₂.val, h2⟩).val := fun heq =>
              hjne (Fin.ext (Fin.mk.inj (eM.injective (Subtype.ext heq))))
            have hval_ne : (eM ⟨j₁.val, h1⟩).val.val ≠ (eM ⟨j₂.val, h2⟩).val.val :=
              fun heq => hidx_ne (Fin.ext heq)
            have hUdisj : Disjoint rounds[(eM ⟨j₁.val, h1⟩).val.val].U
                rounds[(eM ⟨j₂.val, h2⟩).val.val].U := by
              rcases lt_or_gt_of_ne hval_ne with hlt | hgt
              · exact List.pairwise_iff_getElem.mp hpw _ _ _ _ hlt
              · exact (List.pairwise_iff_getElem.mp hpw _ _ _ _ hgt).symm
            exact hUdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          · rw [Finset.disjoint_left]
            intro i hi1 hi2
            have hiU : i ∈ rounds[(eM ⟨j₁.val, h1⟩).val.val].U := (Finset.mem_filter.mp hi1).1
            have hsome := (hUin _ (List.getElem_mem _) i hiU).2
            have hwi := hconFw i (y i) hsome
            have hw'i := hconFw' i (y i) hsome
            exact (Finset.mem_filter.mp hi2).2 (hwi.trans hw'i.symm)
          · rw [Finset.disjoint_left]
            intro i hi1 hi2
            have hiU : i ∈ rounds[(eM ⟨j₂.val, h2⟩).val.val].U := (Finset.mem_filter.mp hi2).1
            have hsome := (hUin _ (List.getElem_mem _) i hiU).2
            have hwi := hconFw i (y i) hsome
            have hw'i := hconFw' i (y i) hsome
            exact (Finset.mem_filter.mp hi1).2 (hwi.trans hw'i.symm)
          · exact absurd (Fin.ext (by omega)) hjne
        have hsens : ∀ j : Fin (M.card + 1), f (flipBlock w (B j)) ≠ f w := by
          intro j
          dsimp only [B]
          split_ifs with hj
          · set idx := (eM ⟨j.val, hj⟩).val
            rw [hflip rounds[idx.val] (List.getElem_mem idx.isLt) w hconFw]
            exact hM idx (eM ⟨j.val, hj⟩).property
          · dsimp only [Bdiff]
            rw [flipBlock_diffSet]
            exact hne_w
        have hle := (le_bsAt_of_hasSensitiveBlocks ⟨B, hdisj, hsens⟩).trans (bsAt_le_bs f w)
        omega
      by_cases hMy : b ≤ My.card
      · exact hcontra y z hconFy hconFz hne My (fun idx h => (Finset.mem_filter.mp h).2) hMy
      · exact hcontra z y hconFz hconFy hne_yz Mz (fun idx h => (Finset.mem_filter.mp h).2)
          (by omega)

end Theorem3_1

/-! ## Section 3: Tight Cubic Derandomization (`54 · q³`) & `GGR '13` Sharpening (Theorem 3.2) -/

section Theorem3_2

variable {n : Nat} {Out : Type}

/-- **CDM '23 Theorem 3.2(1) (`detDT_multioutput_le_54_randDT_cube`):**
For every multi-output function `f : Assignment n → Out`, `HasRandDTDepth f (1 / 3) q` implies
`HasDTDepth f (54 * q ^ 3)` (output-independent cubic derandomization). -/
theorem detDT_multioutput_le_54_randDT_cube {f : Assignment n → Out} {q : Nat}
    (h : HasRandDTDepth f (1 / 3) q) :
    HasDTDepth f (54 * q ^ 3) := by
  have hbs : bs f ≤ 3 * q := bs_le_three_mul_randDT h
  have hsens : sens f ≤ 3 * q := (sens_le_bs f).trans hbs
  have hcert : cert f ≤ 9 * q ^ 2 := by
    calc cert f ≤ sens f * bs f := cert_le_sens_mul_bs f
      _ ≤ (3 * q) * (3 * q) := Nat.mul_le_mul hsens hbs
      _ = 9 * q ^ 2 := by ring
  obtain ⟨t, hdep, hcomp⟩ := detDT_le_two_mul_cert_mul_bs f
  have hbound : 2 * cert f * bs f ≤ 54 * q ^ 3 := by
    calc 2 * cert f * bs f ≤ 2 * (9 * q ^ 2) * (3 * q) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcert) hbs
      _ = 54 * q ^ 3 := by ring
  exact ⟨t, hdep.trans hbound, hcomp⟩

/-- **CDM '23 Theorem 3.2(2) (`totalSearch_detDT_le_54_pseudodet_cube`):**
For every total search relation `Rel : Assignment n → Out → Prop`, if `Rel` admits a `q`-query
pseudodeterministic decision tree with error `≤ 1 / 3`, then `Rel` admits a deterministic
decision tree of depth at most `54 * q ^ 3` (`D^{dt}(S) ≤ 54 · psD_{1/3}^{dt}(S)³`). -/
theorem totalSearch_detDT_le_54_pseudodet_cube {Rel : Assignment n → Out → Prop}
    (htot : IsTotal Rel) {q : Nat}
    (h : HasPseudodetSearchDT (PromiseSearchRel.ofTotal Rel htot) (1 / 3) q) :
    HasRelDTDepth Rel (54 * q ^ 3) := by
  obtain ⟨f, hf_solves, T, hdep, herr⟩ := h
  obtain ⟨t, ht_dep, ht_comp⟩ :=
    detDT_multioutput_le_54_randDT_cube ⟨T, hdep, fun x => herr x trivial⟩
  exact ⟨t, ht_dep, fun x => by rw [ht_comp x]; exact hf_solves x trivial⟩

/-- Convert a `QueryDT n Out` of depth at most `d` into a `GGR '13` `DetQueryTree n Out d`. -/
def queryDTToDetQueryTree :
    (t : QueryDT n Out) → {d : Nat} → dtDepth t ≤ d → DetQueryTree n Out d
  | .leaf a, d, _ => .leaf a d
  | .branch v k, 0, h => absurd h (by simp [dtDepth])
  | .branch v k, d + 1, h =>
      .query v
        (queryDTToDetQueryTree (k false) (by
          simp only [dtDepth] at h; omega))
        (queryDTToDetQueryTree (k true) (by
          simp only [dtDepth] at h; omega))

/-- `queryDTToDetQueryTree` preserves evaluation identically. -/
theorem queryDTToDetQueryTree_eval :
    ∀ (t : QueryDT n Out) {d : Nat} (h : dtDepth t ≤ d) (O : Assignment n),
      (queryDTToDetQueryTree t h).eval O = t.eval O
  | .leaf _, _, _, _ => rfl
  | .branch v k, 0, h, _ => absurd h (by simp [dtDepth])
  | .branch v k, d + 1, h, O => by
      dsimp only [queryDTToDetQueryTree, DetQueryTree.eval, PNP.QueryTFNP.QueryDT.eval]
      cases hOv : O v
      · simp [queryDTToDetQueryTree_eval (k false)]
      · simp [queryDTToDetQueryTree_eval (k true)]

/-- **Direct Sharpening of `GGR '13` (`162 · q⁴ → 54 · q³`):**
Every total `q`-query `GGR13.PseudodetQueryAlg` over `Fin n → Bool` admits a deterministic
adaptive `DetQueryTree n Out (54 * q ^ 3)` solving `Rel` on every oracle `O`, strictly sharpening
`GGR13PseudodeterministicQueryAndClassCore.ggr13_total_pseudodet_det_query_o_q4`. -/
theorem cdm23_sharpens_ggr13_total_pseudodet_det_query_54_q3 [DecidableEq Out]
    {Rel : Assignment n → Out → Prop} {q : Nat}
    (A : PseudodetQueryAlg n Out Rel q) :
    ∃ T : DetQueryTree n Out (54 * q ^ 3),
      ∀ O : Assignment n, (T.queries O).card ≤ 54 * q ^ 3 ∧ Rel O (T.eval O) := by
  have hps := ggr13_pseudodetQueryAlg_to_hasPseudodetSearchDT A
  obtain ⟨t, ht_dep, ht_solves⟩ :=
    totalSearch_detDT_le_54_pseudodet_cube (fun x => ⟨A.canon x, (A.canon_spec x).1⟩) hps
  refine ⟨queryDTToDetQueryTree t ht_dep, fun O => ⟨DetQueryTree.queries_card_le _ O, ?_⟩⟩
  rw [queryDTToDetQueryTree_eval t ht_dep O]
  exact ht_solves O

/-- Quantitative strict sharpening check: `54 * q ^ 3 < 162 * q ^ 4` for every `q ≥ 1`. -/
theorem cdm23_cubic_strictly_beats_ggr13_quartic {q : Nat} (hq : 1 ≤ q) :
    54 * q ^ 3 < 162 * q ^ 4 := by
  have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q hq
  have hmul : 162 * q ^ 4 = (3 * q) * (54 * q ^ 3) := by ring
  rw [hmul]
  nlinarith

end Theorem3_2

/-! ## Section 4: Conditional Multi-Output Depth & Size Lifting Functor (Claim 5.1) -/

section Claim5_1

/-- Abstract compositional query tree model over `n`-bit Boolean assignments supporting leaf
relabelling, sequential composition (`bind`), depth/leaf-size bounds, and finite output-range
capping by leaf count. Instantiated by standard `QueryDT`, `AndDT`, and `ParityDT`. -/
structure QueryModel (n : Nat) where
  -- Tree type parameterized by output alphabet `α`.
  Tree : Type → Type
  -- Deterministic evaluation of a tree on an `n`-bit Boolean assignment.
  eval : {α : Type} → Tree α → Assignment n → α
  -- Worst-case query depth of a tree.
  depth : {α : Type} → Tree α → Nat
  -- Leaf-count size of a tree.
  leaves : {α : Type} → Tree α → Nat
  -- Zero-query constant leaf tree.
  leaf : {α : Type} → α → Tree α
  -- Post-compose leaf outputs without changing query structure.
  mapLeaf : {α β : Type} → (α → β) → Tree α → Tree β
  -- Sequential composition replacing each leaf `a` by continuation tree `k a`.
  bind : {α β : Type} → Tree α → (α → Tree β) → Tree β
  -- Evaluation of a constant leaf.
  eval_leaf : ∀ {α : Type} (a : α) (x : Assignment n), eval (leaf a) x = a
  -- Depth of a constant leaf is `0`.
  depth_leaf : ∀ {α : Type} (a : α), depth (leaf a) = 0
  -- Leaf count of a constant leaf is `1`.
  leaves_leaf : ∀ {α : Type} (a : α), leaves (leaf a) = 1
  -- Evaluation of `mapLeaf`.
  eval_mapLeaf : ∀ {α β : Type} (g : α → β) (t : Tree α) (x : Assignment n),
    eval (mapLeaf g t) x = g (eval t x)
  -- `mapLeaf` does not increase depth.
  depth_mapLeaf : ∀ {α β : Type} (g : α → β) (t : Tree α), depth (mapLeaf g t) ≤ depth t
  -- `mapLeaf` does not increase leaf count.
  leaves_mapLeaf : ∀ {α β : Type} (g : α → β) (t : Tree α), leaves (mapLeaf g t) ≤ leaves t
  -- Evaluation of `bind`.
  eval_bind : ∀ {α β : Type} (t : Tree α) (k : α → Tree β) (x : Assignment n),
    eval (bind t k) x = eval (k (eval t x)) x
  -- Additive depth bound for `bind`.
  depth_bind : ∀ {α β : Type} (t : Tree α) (k : α → Tree β) {d₂ : Nat},
    (∀ a, depth (k a) ≤ d₂) → depth (bind t k) ≤ depth t + d₂
  -- Multiplicative size bound for `bind`.
  leaves_bind : ∀ {α β : Type} (t : Tree α) (k : α → Tree β) {s₂ : Nat},
    (∀ a, leaves (k a) ≤ s₂) → leaves (bind t k) ≤ leaves t * s₂
  -- Binary branching leaf bound `leaves t ≤ 2 ^ depth t`.
  leaves_le_two_pow_depth : ∀ {α : Type} (t : Tree α), leaves t ≤ 2 ^ depth t
  -- Number of distinct outputs a tree can produce is at most its leaf count.
  range_card_le_leaves : ∀ {α : Type} [DecidableEq α] (t : Tree α),
    (Finset.univ.image fun x : Assignment n => eval t x).card ≤ leaves t

/-- Deterministic depth bound in `M : QueryModel n` for a function `f`. -/
def HasDetModelDepth {n : Nat} (M : QueryModel n) {α : Type} (f : Assignment n → α) (d : Nat) :
    Prop :=
  ∃ t : M.Tree α, M.depth t ≤ d ∧ ∀ x, M.eval t x = f x

/-- Deterministic leaf-size bound in `M : QueryModel n` for a function `f`. -/
def HasDetModelSize {n : Nat} (M : QueryModel n) {α : Type} (f : Assignment n → α) (s : Nat) :
    Prop :=
  ∃ t : M.Tree α, M.leaves t ≤ s ∧ ∀ x, M.eval t x = f x

/-- Deterministic depth bound in `M : QueryModel n` for a search relation `Rel`. -/
def HasDetRelModelDepth {n : Nat} (M : QueryModel n) {α : Type}
    (Rel : Assignment n → α → Prop) (d : Nat) : Prop :=
  ∃ t : M.Tree α, M.depth t ≤ d ∧ ∀ x, Rel x (M.eval t x)

/-- Deterministic leaf-size bound in `M : QueryModel n` for a search relation `Rel`. -/
def HasDetRelModelSize {n : Nat} (M : QueryModel n) {α : Type}
    (Rel : Assignment n → α → Prop) (s : Nat) : Prop :=
  ∃ t : M.Tree α, M.leaves t ≤ s ∧ ∀ x, Rel x (M.eval t x)

/-- Randomized depth bound in `M : QueryModel n` for a function `f` at error `ε`. -/
def HasRandModelDepth {n : Nat} (M : QueryModel n) {α : Type} (f : Assignment n → α)
    (ε : ℝ) (d : Nat) : Prop := by
  classical
  exact ∃ T : FinDist (M.Tree α),
    (∀ e ∈ T.entries, M.depth e.2 ≤ d) ∧
    ∀ x : Assignment n, T.expect (fun t => if M.eval t x = f x then 0 else 1) ≤ ε

/-- Randomized leaf-size bound in `M : QueryModel n` for a function `f` at error `ε`. -/
def HasRandModelSize {n : Nat} (M : QueryModel n) {α : Type} (f : Assignment n → α)
    (ε : ℝ) (s : Nat) : Prop := by
  classical
  exact ∃ T : FinDist (M.Tree α),
    (∀ e ∈ T.entries, M.leaves e.2 ≤ s) ∧
    ∀ x : Assignment n, T.expect (fun t => if M.eval t x = f x then 0 else 1) ≤ ε

/-- Pseudodeterministic depth bound in `M : QueryModel n` for a total search relation `Rel`. -/
def HasPseudodetModelDepth {n : Nat} (M : QueryModel n) {α : Type}
    (Rel : Assignment n → α → Prop) (ε : ℝ) (d : Nat) : Prop :=
  ∃ f : Assignment n → α, Solves Rel f ∧ HasRandModelDepth M f ε d

/-- Pseudodeterministic leaf-size bound in `M : QueryModel n` for a total search relation `Rel`. -/
def HasPseudodetModelSize {n : Nat} (M : QueryModel n) {α : Type}
    (Rel : Assignment n → α → Prop) (ε : ℝ) (s : Nat) : Prop :=
  ∃ f : Assignment n → α, Solves Rel f ∧ HasRandModelSize M f ε s

/-- **Surjective Range-Capping Lemma (`claim5_1_surjective_range_cap`):**
If a randomized tree distribution `T` in `M : QueryModel n` computes `f : Assignment n → Out` with
error `≤ 1 / 3` and every tree in the support of `T` has at most `s` leaves, then the image of `f`
satisfies `2 * |Im(f)| ≤ 3 * s` and in particular `|Im(f)| ≤ 2 * s`. -/
theorem claim5_1_surjective_range_cap {n : Nat} (M : QueryModel n) {Out : Type} [DecidableEq Out]
    (f : Assignment n → Out) (s : Nat) (h : HasRandModelSize M f (1 / 3) s) :
    let Img := Finset.univ.image f
    2 * Img.card ≤ 3 * s ∧ Img.card ≤ 2 * s := by
  classical
  obtain ⟨T, hleaves, herr⟩ := h
  intro Img
  have hge_y : ∀ y ∈ Img,
      (2 : ℝ) / 3 ≤ T.expect (fun t => if y ∈ Finset.univ.image (M.eval t) then 1 else 0) := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    have h1 : T.expect (fun t => if M.eval t x = f x then (1 : ℝ) else 0) +
        T.expect (fun t => if M.eval t x = f x then (0 : ℝ) else 1) = 1 := by
      have hadd : ∀ (g₁ g₂ : M.Tree Out → ℝ),
          T.expect (fun t => g₁ t + g₂ t) = T.expect g₁ + T.expect g₂ := by
        intro g₁ g₂
        dsimp only [FinDist.expect]
        induction T.entries with
        | nil => simp
        | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [← hadd]
      have hconst1 : T.expect (fun t =>
          (if M.eval t x = f x then (1 : ℝ) else 0) +
          (if M.eval t x = f x then (0 : ℝ) else 1)) = T.expect (fun _ => 1) :=
        T.expect_congr fun e _ => by split_ifs <;> norm_num
      rw [hconst1, T.expect_const]
    have h2 : (2 : ℝ) / 3 ≤ T.expect (fun t => if M.eval t x = f x then (1 : ℝ) else 0) := by
      have hx : T.expect (fun t => if M.eval t x = f x then (0 : ℝ) else 1) ≤ 1 / 3 := by
        have hcongr : T.expect (fun t => if M.eval t x = f x then (0 : ℝ) else 1) =
            T.expect (fun t => @ite ℝ (M.eval t x = f x) (Classical.propDecidable _) 0 1) :=
          T.expect_congr fun e _ => by by_cases h : M.eval e.2 x = f x <;> simp [h]
        rw [hcongr]
        exact herr x
      linarith
    refine h2.trans (T.expect_le_expect fun e _ => ?_)
    by_cases heq : M.eval e.2 x = f x
    · have hmem : f x ∈ Finset.univ.image (M.eval e.2) :=
        Finset.mem_image.mpr ⟨x, Finset.mem_univ x, heq⟩
      simp [heq, hmem]
    · simp only [heq, ↓reduceIte]
      split_ifs <;> norm_num
  have hsum_lo : ((2 : ℝ) / 3) * (Img.card : ℝ) ≤
      T.expect (fun t => ∑ y ∈ Img, if y ∈ Finset.univ.image (M.eval t) then (1 : ℝ) else 0) := by
    rw [T.expect_finset_sum]
    calc ((2 : ℝ) / 3) * (Img.card : ℝ)
        = ∑ _y ∈ Img, ((2 : ℝ) / 3) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ Img, T.expect (fun t => if y ∈ Finset.univ.image (M.eval t) then 1 else 0) :=
          Finset.sum_le_sum hge_y
  have hsum_hi :
      T.expect (fun t => ∑ y ∈ Img, if y ∈ Finset.univ.image (M.eval t) then (1 : ℝ) else 0) ≤
      (s : ℝ) := by
    rw [← T.expect_const (s : ℝ)]
    refine T.expect_le_expect fun e he => ?_
    have hcard_le : (∑ y ∈ Img, if y ∈ Finset.univ.image (M.eval e.2) then (1 : ℝ) else 0) ≤
        ((Finset.univ.image (M.eval e.2)).card : ℝ) := by
      have hflt : (∑ y ∈ Img, if y ∈ Finset.univ.image (M.eval e.2) then (1 : ℝ) else 0) =
          ((Img.filter fun y => y ∈ Finset.univ.image (M.eval e.2)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hflt]
      exact_mod_cast Finset.card_le_card fun y hy => (Finset.mem_filter.mp hy).2
    exact hcard_le.trans (by exact_mod_cast (M.range_card_le_leaves e.2).trans (hleaves e he))
  have hreal : (2 : ℝ) * (Img.card : ℝ) ≤ 3 * (s : ℝ) := by linarith
  have hnat : 2 * Img.card ≤ 3 * s := by exact_mod_cast hreal
  exact ⟨hnat, by omega⟩

-- Sequentially evaluate `j` Boolean trees and assemble their `j`-bit natural number.
private def evalBitsTree {n : Nat} (M : QueryModel n) :
    (j : Nat) → (Fin j → M.Tree Bool) → M.Tree Nat
  | 0, _ => M.leaf 0
  | j + 1, ts =>
      M.bind (evalBitsTree M j fun i => ts i.castSucc) fun acc =>
        M.mapLeaf (fun b => acc + if b then 2 ^ j else 0) (ts (Fin.last j))

private theorem evalBitsTree_eval {n : Nat} (M : QueryModel n) :
    ∀ (j : Nat) (ts : Fin j → M.Tree Bool) (x : Assignment n),
      M.eval (evalBitsTree M j ts) x =
        ∑ i : Fin j, if M.eval (ts i) x then 2 ^ i.val else 0
  | 0, _, _ => by simp [evalBitsTree, M.eval_leaf]
  | j + 1, ts, x => by
      dsimp only [evalBitsTree]
      rw [M.eval_bind, M.eval_mapLeaf, evalBitsTree_eval M j, Fin.sum_univ_castSucc]
      rfl

private theorem evalBitsTree_depth_le {n : Nat} (M : QueryModel n) (D : Nat) :
    ∀ (j : Nat) (ts : Fin j → M.Tree Bool),
      (∀ i, M.depth (ts i) ≤ D) → M.depth (evalBitsTree M j ts) ≤ j * D
  | 0, _, _ => by simp [evalBitsTree, M.depth_leaf]
  | j + 1, ts, hD => by
      dsimp only [evalBitsTree]
      have ih := evalBitsTree_depth_le M D j (fun i => ts i.castSucc) (fun i => hD i.castSucc)
      have hb := M.depth_bind (evalBitsTree M j fun i => ts i.castSucc)
        (fun acc => M.mapLeaf (fun b => acc + if b then 2 ^ j else 0) (ts (Fin.last j)))
        (d₂ := D) fun _ => (M.depth_mapLeaf _ _).trans (hD (Fin.last j))
      rw [Nat.add_one_mul]
      omega

private theorem evalBitsTree_leaves_le {n : Nat} (M : QueryModel n) (S : Nat) :
    ∀ (j : Nat) (ts : Fin j → M.Tree Bool),
      (∀ i, M.leaves (ts i) ≤ S) → M.leaves (evalBitsTree M j ts) ≤ S ^ j
  | 0, _, _ => by simp [evalBitsTree, M.leaves_leaf]
  | j + 1, ts, hS => by
      dsimp only [evalBitsTree]
      have ih := evalBitsTree_leaves_le M S j (fun i => ts i.castSucc) (fun i => hS i.castSucc)
      have hb := M.leaves_bind (evalBitsTree M j fun i => ts i.castSucc)
        (fun acc => M.mapLeaf (fun b => acc + if b then 2 ^ j else 0) (ts (Fin.last j)))
        (s₂ := S) fun _ => (M.leaves_mapLeaf _ _).trans (hS (Fin.last j))
      rw [Nat.pow_succ]
      exact hb.trans (Nat.mul_le_mul_right S ih)

-- Exact binary bit reconstruction for any `N < 2 ^ j`.
private theorem sum_testBit_pow_eq :
    ∀ (j N : Nat), N < 2 ^ j →
      (∑ i : Fin j, if Nat.testBit N i.val then 2 ^ i.val else 0) = N
  | 0, N, hN => by
      simp only [Nat.pow_zero] at hN
      simp [show N = 0 by omega]
  | j + 1, N, hN => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc]
      have hmod_lt : N % 2 ^ j < 2 ^ j := Nat.mod_lt N (Nat.two_pow_pos j)
      have hcongr : (∑ i : Fin j, if Nat.testBit N i.val then 2 ^ i.val else 0) =
          ∑ i : Fin j, if Nat.testBit (N % 2 ^ j) i.val then 2 ^ i.val else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.testBit_mod_two_pow]
        simp [i.isLt]
      rw [hcongr, sum_testBit_pow_eq j (N % 2 ^ j) hmod_lt]
      have hdiv_lt : N / 2 ^ j < 2 := by
        rw [Nat.pow_succ] at hN
        exact Nat.div_lt_of_lt_mul hN
      have hcases : N / 2 ^ j = 0 ∨ N / 2 ^ j = 1 := by
        cases hq : N / 2 ^ j with
        | zero => exact Or.inl rfl
        | succ k =>
            cases k with
            | zero => exact Or.inr rfl
            | succ k' => rw [hq] at hdiv_lt; omega
      have hbit : Nat.testBit N j = decide (N / 2 ^ j = 1) := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        rcases hcases with h0 | h1
        · simp [h0]
        · simp [h1]
      simp only [Fin.val_last]
      rw [hbit]
      have hdivmod := Nat.div_add_mod N (2 ^ j)
      rcases hcases with h0 | h1
      · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [h0, Nat.mul_zero, Nat.zero_add] at hdivmod
        exact hdivmod
      · simp only [h1, decide_true, ↓reduceIte]
        rw [h1, Nat.mul_one] at hdivmod
        omega

-- Lift Boolean randomized depth bound along post-composition `g : Out → Bool`.
private theorem hasRandModelDepth_comp {n : Nat} (M : QueryModel n) {α : Type}
    {f : Assignment n → α} {ε : ℝ} {d : Nat} (h : HasRandModelDepth M f ε d) (g : α → Bool) :
    HasRandModelDepth M (fun x => g (f x)) ε d := by
  classical
  obtain ⟨T, hdep, herr⟩ := h
  refine ⟨T.map (M.mapLeaf g), ?_, ?_⟩
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact (M.depth_mapLeaf g e₀.2).trans (hdep e₀ he₀)
  · intro x
    rw [FinDist.expect_map]
    refine (T.expect_le_expect fun e _ => ?_).trans (herr x)
    rw [M.eval_mapLeaf]
    by_cases heq : M.eval e.2 x = f x
    · simp [heq]
    · simp only [heq, ↓reduceIte]; split_ifs <;> norm_num

-- Lift Boolean randomized size bound along post-composition `g : Out → Bool`.
private theorem hasRandModelSize_comp {n : Nat} (M : QueryModel n) {α : Type}
    {f : Assignment n → α} {ε : ℝ} {s : Nat} (h : HasRandModelSize M f ε s) (g : α → Bool) :
    HasRandModelSize M (fun x => g (f x)) ε s := by
  classical
  obtain ⟨T, hsz, herr⟩ := h
  refine ⟨T.map (M.mapLeaf g), ?_, ?_⟩
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact (M.leaves_mapLeaf g e₀.2).trans (hsz e₀ he₀)
  · intro x
    rw [FinDist.expect_map]
    refine (T.expect_le_expect fun e _ => ?_).trans (herr x)
    rw [M.eval_mapLeaf]
    by_cases heq : M.eval e.2 x = f x
    · simp [heq]
    · simp only [heq, ↓reduceIte]; split_ifs <;> norm_num

/-- **CDM '23 Claim 5.1(1) (Conditional Depth Lifting Functor, `claim5_1_depth_lift`):**
If every Boolean function `g : Assignment n → Bool` with `R_{1/3}^M(g) ≤ r` satisfies
`D^M(g) ≤ q r n`, then every total search relation `Rel : Assignment n → Fin m → Prop` with
`psD_{1/3}^M(Rel) ≤ r` satisfies `D^M(Rel) ≤ min (Nat.clog 2 m) (r + 1) * q r n`. -/
theorem claim5_1_depth_lift {n m r : Nat} (M : QueryModel n) (q : Nat → Nat → Nat)
    (hBool : ∀ g : Assignment n → Bool, HasRandModelDepth M g (1 / 3) r →
      HasDetModelDepth M g (q r n))
    (Rel : Assignment n → Fin m → Prop) (hRel : HasPseudodetModelDepth M Rel (1 / 3) r) :
    HasDetRelModelDepth M Rel (min (Nat.clog 2 m) (r + 1) * q r n) := by
  classical
  obtain ⟨f, hf_solves, hf_rand⟩ := hRel
  have hf_size : HasRandModelSize M f (1 / 3) (2 ^ r) := by
    obtain ⟨T, hdep, herr⟩ := hf_rand
    exact ⟨T, fun e he => (M.leaves_le_two_pow_depth e.2).trans
      (Nat.pow_le_pow_right (by decide) (hdep e he)), herr⟩
  let Img : Finset (Fin m) := Finset.univ.image f
  have hcap : Img.card ≤ 2 * 2 ^ r := (claim5_1_surjective_range_cap M f (2 ^ r) hf_size).2
  have hImg_le_m : Img.card ≤ m :=
    (Finset.card_le_univ Img).trans (by simp)
  let k := Nat.clog 2 Img.card
  have hk_le_m : k ≤ Nat.clog 2 m := Nat.clog_mono_right 2 hImg_le_m
  have hk_le_r1 : k ≤ r + 1 := by
    have hpow : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    calc k ≤ Nat.clog 2 (2 ^ (r + 1)) := Nat.clog_mono_right 2 (by omega)
      _ = r + 1 := Nat.clog_pow 2 (r + 1) (by decide)
  have hk_le_min : k ≤ min (Nat.clog 2 m) (r + 1) := le_min hk_le_m hk_le_r1
  let e : Fin Img.card ≃ Img := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let idxOf : Assignment n → Nat := fun x =>
    (e.symm ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩).val
  let dec : Nat → Fin m := fun v =>
    if hv : v < Img.card then (e ⟨v, hv⟩).val else f (fun _ => false)
  have hbit_det : ∀ j : Fin k,
      ∃ t : M.Tree Bool, M.depth t ≤ q r n ∧ ∀ x, M.eval t x = Nat.testBit (idxOf x) j.val := by
    intro j
    let g : Fin m → Bool := fun y =>
      if hy : y ∈ Img then Nat.testBit (e.symm ⟨y, hy⟩).val j.val else false
    have hrand_g := hasRandModelDepth_comp M hf_rand g
    obtain ⟨t, ht_dep, ht_ev⟩ := hBool (fun x => g (f x)) hrand_g
    refine ⟨t, ht_dep, fun x => ?_⟩
    rw [ht_ev x]
    have hfx : f x ∈ Img := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    simp [g, hfx, idxOf]
  let ts : Fin k → M.Tree Bool := fun j => Classical.choose (hbit_det j)
  let Tfinal : M.Tree (Fin m) := M.mapLeaf dec (evalBitsTree M k ts)
  refine ⟨Tfinal, ?_, fun x => ?_⟩
  · have h1 := (M.depth_mapLeaf dec _).trans
      (evalBitsTree_depth_le M (q r n) k ts fun j => (Classical.choose_spec (hbit_det j)).1)
    exact h1.trans (Nat.mul_le_mul_right (q r n) hk_le_min)
  · dsimp only [Tfinal]
    rw [M.eval_mapLeaf, evalBitsTree_eval]
    have hcongr : (∑ i : Fin k, if M.eval (ts i) x then 2 ^ i.val else 0) =
        ∑ i : Fin k, if Nat.testBit (idxOf x) i.val then 2 ^ i.val else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [(Classical.choose_spec (hbit_det i)).2 x]
    rw [hcongr]
    have hlt : idxOf x < 2 ^ k :=
      lt_of_lt_of_le (e.symm ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩).isLt
        (Nat.le_pow_clog (by decide : 1 < 2) Img.card)
    rw [sum_testBit_pow_eq k (idxOf x) hlt]
    have hdec : dec (idxOf x) = f x := by
      have hlt_img : idxOf x < Img.card :=
        (e.symm ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩).isLt
      simp only [dec, hlt_img, ↓reduceDIte, idxOf, Fin.eta, Equiv.apply_symm_apply]
    rw [hdec]
    exact hf_solves x

/-- **CDM '23 Claim 5.1(2) (Conditional Size Lifting Functor, `claim5_1_size_lift`):**
If every Boolean function `g : Assignment n → Bool` with `RSize_{1/3}^M(g) ≤ s` satisfies
`DSize^M(g) ≤ Q s n`, then every total search relation `Rel : Assignment n → Fin m → Prop` with
`psDSize_{1/3}^M(Rel) ≤ s` satisfies
`DSize^M(Rel) ≤ (Q s n) ^ min (Nat.clog 2 m) (Nat.clog 2 (2 * s))`. -/
theorem claim5_1_size_lift {n m s : Nat} (M : QueryModel n) (Q : Nat → Nat → Nat)
    (hBool : ∀ g : Assignment n → Bool, HasRandModelSize M g (1 / 3) s →
      HasDetModelSize M g (Q s n))
    (Rel : Assignment n → Fin m → Prop) (hRel : HasPseudodetModelSize M Rel (1 / 3) s) :
    HasDetRelModelSize M Rel ((Q s n) ^ min (Nat.clog 2 m) (Nat.clog 2 (2 * s))) := by
  classical
  obtain ⟨f, hf_solves, hf_size⟩ := hRel
  let Img : Finset (Fin m) := Finset.univ.image f
  have hcap : Img.card ≤ 2 * s := (claim5_1_surjective_range_cap M f s hf_size).2
  have hImg_le_m : Img.card ≤ m := (Finset.card_le_univ Img).trans (by simp)
  let k := Nat.clog 2 Img.card
  have hk_le_min : k ≤ min (Nat.clog 2 m) (Nat.clog 2 (2 * s)) :=
    le_min (Nat.clog_mono_right 2 hImg_le_m) (Nat.clog_mono_right 2 hcap)
  have hQ_pos : 1 ≤ Q s n := by
    have hconst : HasRandModelSize M (fun _ : Assignment n => false) (1 / 3) s :=
      hasRandModelSize_comp M hf_size (fun _ => false)
    obtain ⟨t, ht_sz, _⟩ := hBool (fun _ => false) hconst
    have hne : (Finset.univ.image (M.eval t)).Nonempty :=
      ⟨M.eval t (fun _ => false), Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, rfl⟩⟩
    exact (Nat.succ_le_of_lt (Finset.card_pos.mpr hne)).trans
      ((M.range_card_le_leaves t).trans ht_sz)
  let e : Fin Img.card ≃ Img := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let idxOf : Assignment n → Nat := fun x =>
    (e.symm ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩).val
  let dec : Nat → Fin m := fun v =>
    if hv : v < Img.card then (e ⟨v, hv⟩).val else f (fun _ => false)
  have hbit_det : ∀ j : Fin k,
      ∃ t : M.Tree Bool, M.leaves t ≤ Q s n ∧ ∀ x, M.eval t x = Nat.testBit (idxOf x) j.val := by
    intro j
    let g : Fin m → Bool := fun y =>
      if hy : y ∈ Img then Nat.testBit (e.symm ⟨y, hy⟩).val j.val else false
    have hrand_g := hasRandModelSize_comp M hf_size g
    obtain ⟨t, ht_sz, ht_ev⟩ := hBool (fun x => g (f x)) hrand_g
    refine ⟨t, ht_sz, fun x => ?_⟩
    rw [ht_ev x]
    have hfx : f x ∈ Img := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    simp [g, hfx, idxOf]
  let ts : Fin k → M.Tree Bool := fun j => Classical.choose (hbit_det j)
  let Tfinal : M.Tree (Fin m) := M.mapLeaf dec (evalBitsTree M k ts)
  refine ⟨Tfinal, ?_, fun x => ?_⟩
  · have h1 := (M.leaves_mapLeaf dec _).trans
      (evalBitsTree_leaves_le M (Q s n) k ts fun j => (Classical.choose_spec (hbit_det j)).1)
    exact h1.trans (Nat.pow_le_pow_right hQ_pos hk_le_min)
  · dsimp only [Tfinal]
    rw [M.eval_mapLeaf, evalBitsTree_eval]
    have hcongr : (∑ i : Fin k, if M.eval (ts i) x then 2 ^ i.val else 0) =
        ∑ i : Fin k, if Nat.testBit (idxOf x) i.val then 2 ^ i.val else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [(Classical.choose_spec (hbit_det i)).2 x]
    rw [hcongr]
    have hlt : idxOf x < 2 ^ k :=
      lt_of_lt_of_le (e.symm ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩).isLt
        (Nat.le_pow_clog (by decide : 1 < 2) Img.card)
    rw [sum_testBit_pow_eq k (idxOf x) hlt]
    have hdec : dec (idxOf x) = f x := by
      have hlt_img : idxOf x < Img.card :=
        (e.symm ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩).isLt
      simp only [dec, hlt_img, ↓reduceDIte, idxOf, Fin.eta, Equiv.apply_symm_apply]
    rw [hdec]
    exact hf_solves x

/-- Leaf-relabelling map on standard `QueryDT n α`. -/
def dtMapLeaf {n : Nat} {α β : Type} (g : α → β) : QueryDT n α → QueryDT n β
  | .leaf a => .leaf (g a)
  | .branch v k => .branch v fun b => dtMapLeaf g (k b)

/-- `dtMapLeaf` preserves evaluation. -/
theorem dtMapLeaf_eval {n : Nat} {α β : Type} (g : α → β) (t : QueryDT n α) (x : Assignment n) :
    (dtMapLeaf g t).eval x = g (t.eval x) := by
  induction t with
  | leaf _ => rfl
  | branch v k ih => exact ih (x v)

/-- `dtMapLeaf` preserves worst-case depth. -/
theorem dtMapLeaf_depth {n : Nat} {α β : Type} (g : α → β) (t : QueryDT n α) :
    dtDepth (dtMapLeaf g t) = dtDepth t := by
  induction t with
  | leaf _ => rfl
  | branch v k ih => simp [dtMapLeaf, dtDepth, ih false, ih true]

/-- `dtMapLeaf` preserves leaf count. -/
theorem dtMapLeaf_leaves {n : Nat} {α β : Type} (g : α → β) (t : QueryDT n α) :
    dtLeaves (dtMapLeaf g t) = dtLeaves t := by
  induction t with
  | leaf _ => rfl
  | branch v k ih => simp [dtMapLeaf, dtLeaves, ih false, ih true]

/-- Multiplicative leaf-count bound for `dtBind`. -/
theorem dtBind_leaves_le {n : Nat} {α β : Type} (t : QueryDT n α)
    (k : α → QueryDT n β) {s₂ : Nat} (hk : ∀ a, dtLeaves (k a) ≤ s₂) :
    dtLeaves (dtBind t k) ≤ dtLeaves t * s₂ := by
  induction t with
  | leaf a => simp only [dtBind, dtLeaves, Nat.one_mul]; exact hk a
  | branch v cont ih =>
      simp only [dtBind, dtLeaves, Nat.add_mul]
      exact Nat.add_le_add (ih false) (ih true)

/-- The image of a `QueryDT n α` has cardinality at most its leaf count. -/
theorem dtRange_card_le_leaves {n : Nat} {α : Type} [DecidableEq α] (t : QueryDT n α) :
    (Finset.univ.image fun x : Assignment n => t.eval x).card ≤ dtLeaves t := by
  induction t with
  | leaf a =>
      have hsub : (Finset.univ.image fun x : Assignment n =>
          (PNP.QueryTFNP.QueryDT.leaf a : QueryDT n α).eval x) ⊆ {a} := by
        intro y hy
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_singleton_self a
      exact (Finset.card_le_card hsub).trans (by simp [dtLeaves])
  | branch v k ih =>
      have hsub : (Finset.univ.image fun x : Assignment n =>
          (PNP.QueryTFNP.QueryDT.branch v k : QueryDT n α).eval x) ⊆
          (Finset.univ.image fun x : Assignment n => (k false).eval x) ∪
          (Finset.univ.image fun x : Assignment n => (k true).eval x) := by
        intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        cases hxv : x v
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, by
              dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hxv]⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, by
              dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hxv]⟩)
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (ih false) (ih true)))

/-- Concrete `QueryModel n` instance for standard Boolean coordinate decision trees `QueryDT n`. -/
def queryDTModel (n : Nat) : QueryModel n where
  Tree := QueryDT n
  eval := fun t x => t.eval x
  depth := dtDepth
  leaves := dtLeaves
  leaf := PNP.QueryTFNP.QueryDT.leaf
  mapLeaf := dtMapLeaf
  bind := dtBind
  eval_leaf := fun _ _ => rfl
  depth_leaf := fun _ => rfl
  leaves_leaf := fun _ => rfl
  eval_mapLeaf := dtMapLeaf_eval
  depth_mapLeaf := fun g t => le_of_eq (dtMapLeaf_depth g t)
  leaves_mapLeaf := fun g t => le_of_eq (dtMapLeaf_leaves g t)
  eval_bind := dtBind_eval
  depth_bind := dtBind_depth_le
  leaves_bind := dtBind_leaves_le
  leaves_le_two_pow_depth := dtLeaves_le_two_pow_dtDepth
  range_card_le_leaves := dtRange_card_le_leaves

end Claim5_1

end PNP.CDM23MultiOutputQueryCubicTheorem

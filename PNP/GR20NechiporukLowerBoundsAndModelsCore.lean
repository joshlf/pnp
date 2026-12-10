/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GR20ComparatorCircuitLowerBoundsCore
import PNP.DeMorganGeneralizedKhrapchenkoCore

/-!
# Generalized Nechiporuk Method, `Ω((n / log n)^{3/2})` Comparator Lower Bounds, & Model Comparisons

This module completes the main lower bounds and model-separation theorems of Anna Gál and
Robert Robere, *Lower Bounds for (Non-Monotone) Comparator Circuits* (*ITCS 2020*, LIPIcs Vol. 151,
pp. 58:1–58:13, `doi:10.4230/LIPIcs.ITCS.2020.58`), building directly on
`PNP.GR20ComparatorCircuitLowerBoundsCore`, `PNP.ComparatorCircuitValueRobustnessCore`,
`PNP.Hastad98FormulaShrinkCore`, and `PNP.DeMorganGeneralizedKhrapchenkoCore`:

1. **Generalized Wire-Based Nechiporuk Method (`Section 1`):**
   - Defines `restrictInput`, `subfunc`, `subfuncSet`, `subfuncCount`, and `blockWireCount`.
   - Proves the per-block wire-elimination bound (`nechiporuk_block_bound`), combining Repaired
     Proposition 4 (`[GR20-E1]`), constant-wire isolation, explicit retention of unconnected
     non-constant wires (`[GR20-E2]`), and Repaired Lemma 6 (`[GR20-E2]`): for every block `S` with
     `w_S` wires, `w_S = 0 → N(f, S) ≤ 2` and `1 ≤ w_S → N(f, S) ≤ 2 + w_S ^ (w_S ^ 2)`.
   - Proves pure-`ℕ` Nechiporuk aggregation (`nechiporuk_wire_lb_nat`, `nechiporuk_gate_lb_nat`)
     and bridges both directly to live `ComparatorCircuitValueRobustnessCore.CompCircuit`
     (`compCircuit_nechiporuk_lb_nat`).
2. **Theorem 1 — Element Distinctness `ED_{m, k}` (`Section 2`):**
   - Defines `elemDistinct m k` and `elemDistinctWord m k`, proves the exact binomial subfunction
     lower bound `Nat.choose (2 ^ k) (m - 1) ≤ subfuncCount (elemDistinct m k) (edBlock m k i)`,
     and proves the elementary binomial power bound `m ^ (m - 1) ≤ Nat.choose (m ^ 2) (m - 1)`.
   - Derives **Theorem 1** for `m = 2^r`, `k = 2*r`, `n = 2 * r * 2^r` (`r ≥ 2`):
     - Division-free `ℕ` bound: `n ^ 3 ≤ 16 * (Nat.clog 2 n) ^ 3 * w ^ 2` (and same for `s + 1`);
     - Explicit real-valued `Ω((n / log n)^{3/2})` lower bound (`theorem1_elemDistinct_real_lb`
       and `theorem1_compCircuit_real_lb` for live `CompCircuit`).
3. **Indirect Storage Access `ISA_k` (`Section 3`):**
   - Defines `isaFn k` and `isaWord k` on `n = 2^k + (2^k / k) * k + k` bits (`k ≥ 4`), proves
     `2 ^ (2 ^ k) ≤ subfuncCount (isaFn k) (isaBlock k i)`, and derives both division-free `ℕ` and
     real `Ω((n / log n)^{3/2})` comparator wire/gate lower bounds (`isa_comparator_lb_nat`,
     `isa_comparator_real_lb`).
4. **Formula/BP Simulation, `Parity_n` Separation, Monotone Impossibility, & §5 Restriction
   Resistance (`Section 4`):**
   - Compiles every `Hastad98FormulaShrinkCore.DMFormula n` into a comparator circuit with
     `≤ totalLeaves` wires and `≤ totalLeaves - 1` gates (`dmFormulaToCompCircuit`), proving
     comparator lower bounds imply De Morgan formula lower bounds.
   - Constructs an explicit `2*n`-wire, `4*(n-1)`-gate non-monotone comparator circuit
     `parityCompCircuit n` for `Parity_n` (GR '20 Figure 1 right), and pairs it with Khrapchenko's
     `n^2 ≤ minLeafSize (parityFn n)` (`DeMorganGeneralizedKhrapchenkoCore`) to prove an
     unconditional `O(n)` vs `Ω(n²)` separation between comparator circuits and De Morgan formulas.
   - Compiles every acyclic deterministic branching program `DetBP n S` into a `3*S`-wire,
     `4*S`-gate comparator circuit (`detBPToCompCircuit`).
   - Proves monotone vs non-monotone comparator impossibility for `Parity_n` and `ED_{m, k}`, and
     formalizes GR '20 §5's restriction-resistance contrast on `Parity_n` (`≥ n - t` unrestricted
     wires survive any `t`-variable restriction).
-/

set_option autoImplicit false

namespace PNP.GR20NechiporukLowerBoundsAndModelsCore

open scoped BigOperators
open PNP.ComparatorCircuitValueRobustnessCore
open PNP.GR20ComparatorCircuitLowerBoundsCore
open PNP.Hastad98FormulaShrinkCore
open PNP.Hastad98RestrictionShrink2Core (flipBit flipBit_self flipBit_of_ne)
open PNP.DeMorganGeneralizedKhrapchenkoCore
open PNP.OracleCircuit (Word)
open Finset

/-! ## Section 1: Generalized Wire-Based Nechiporuk Method for Non-Monotone Comparator Circuits -/

/-- Combines free variables `y` inside block `S` with fixed assignment `α` outside `S`. -/
def restrictInput {n : Nat} (S : Finset (Fin n)) (α y : Fin n → Bool) : Fin n → Bool :=
  fun v => if v ∈ S then y v else α v

/-- Subfunction of `f` on block `S` obtained by fixing all variables outside `S` to `α`. -/
def subfunc {n : Nat} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) (α : Fin n → Bool) :
    (Fin n → Bool) → Bool :=
  fun y => f (restrictInput S α y)

/-- Finite set of all distinct subfunctions of `f` on variable block `S`. -/
def subfuncSet {n : Nat} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    Finset ((Fin n → Bool) → Bool) :=
  Finset.univ.image (subfunc f S)

/-- Exact count `N(f, S)` of distinct subfunctions of `f` on variable block `S`. -/
def subfuncCount {n : Nat} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : Nat :=
  (subfuncSet f S).card

/-- Returns `true` iff wire label `l` mentions a variable belonging to block `S`. -/
def wireMentions {n : Nat} (S : Finset (Fin n)) : WireLabel n → Bool
  | .const _ => false
  | .pos v => decide (v ∈ S)
  | .neg v => decide (v ∈ S)

/-- Set of wires in `C` whose initial label mentions a variable in block `S`. -/
def blockWires {n w : Nat} (C : SeqCompCircuit n w) (S : Finset (Fin n)) : Finset (Fin w) :=
  Finset.univ.filter fun k => wireMentions S (C.inits k) = true

/-- Number `w_S` of wires in `C` labeled by literals from variable block `S`. -/
def blockWireCount {n w : Nat} (C : SeqCompCircuit n w) (S : Finset (Fin n)) : Nat :=
  (blockWires C S).card

/-- Disjoint variable blocks induce pairwise disjoint wire sets in any comparator circuit. -/
theorem disjoint_blockWires {n w : Nat} (C : SeqCompCircuit n w) {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) : Disjoint (blockWires C S₁) (blockWires C S₂) := by
  dsimp only [blockWires]
  rw [Finset.disjoint_filter]
  intro k _ h1 h2
  cases hl : C.inits k with
  | const b => rw [hl] at h1; exact Bool.noConfusion h1
  | pos v =>
    rw [hl] at h1 h2
    simp only [wireMentions, decide_eq_true_eq] at h1 h2
    exact Finset.disjoint_left.mp hdisj h1 h2
  | neg v =>
    rw [hl] at h1 h2
    simp only [wireMentions, decide_eq_true_eq] at h1 h2
    exact Finset.disjoint_left.mp hdisj h1 h2

/-- For any family of pairwise disjoint variable blocks `S : Fin m → Finset (Fin n)`, the sum of
per-block wire counts is at most the total wire count `w`. -/
theorem sum_blockWireCount_le {n w m : Nat} (C : SeqCompCircuit n w) (S : Fin m → Finset (Fin n))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) :
    ∑ i : Fin m, blockWireCount C (S i) ≤ w := by
  have hpw : Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun i => blockWires C (S i)) := by
    intro i _ j _ hij
    exact disjoint_blockWires C (hdisj hij)
  calc ∑ i : Fin m, blockWireCount C (S i)
      = (Finset.univ.biUnion fun i => blockWires C (S i)).card :=
        (Finset.card_biUnion (fun i _ j _ hij => hpw (Set.mem_univ i) (Set.mem_univ j) hij)).symm
    _ ≤ (Finset.univ : Finset (Fin w)).card := Finset.card_le_univ _
    _ = w := Finset.card_fin w

/-- **Per-Block Wire-Elimination Theorem (`Gál–Robere '20` §4, incorporating `[GR20-E1]` &
`[GR20-E2]`):** For any `w`-wire comparator circuit `C` computing `f` and any variable block `S`
with `wi = blockWireCount C S`:
- If `wi = 0`, then `subfuncCount f S ≤ 2`;
- If `1 ≤ wi`, then `subfuncCount f S ≤ 2 + wi * (wi * (wi - 1) + 1) ^ (wi * (wi - 1) / 2)` and
  `subfuncCount f S ≤ 2 + wi ^ (wi ^ 2)`. -/
theorem nechiporuk_block_bound {n w : Nat} {f : (Fin n → Bool) → Bool}
    (C : SeqCompCircuit n w) (hCf : ∀ x, C.eval x = f x) (S : Finset (Fin n)) :
    let wi := blockWireCount C S
    (wi = 0 → subfuncCount f S ≤ 2) ∧
    (1 ≤ wi →
      subfuncCount f S ≤ 2 + wi * (wi * (wi - 1) + 1) ^ (wi * (wi - 1) / 2) ∧
      subfuncCount f S ≤ 2 + wi ^ (wi ^ 2)) := by
  intro wi
  let B := blockWires C S
  let e : Fin wi ≃o B := B.orderIsoOfFin rfl
  let IS : Fin wi → WireLabel n := fun r => C.inits (e r).1
  let consts : Finset ((Fin n → Bool) → Bool) := {fun _ => false, fun _ => true}
  have hconsts_card : consts.card ≤ 2 := Finset.card_le_two
  have hmem_case : ∀ α : Fin n → Bool,
      subfunc f S α ∈ consts ∨
      (∃ _ : 1 ≤ wi, subfunc f S α ∈ computableWithLabeling IS) := by
    intro α
    let Cα := C.restrict S α
    have hCα_eval : ∀ y, Cα.eval y = subfunc f S α y := fun y => by
      dsimp only [Cα, subfunc, restrictInput]
      rw [C.eval_restrict S α y, hCf]
      rfl
    obtain ⟨C', hI', _, hU', hev'⟩ := proposition4_remove_useless_gates Cα
    have hout_const : ∀ k : Fin w, k ∉ B → (C'.inits k).isConst = true := by
      intro k hk
      rw [hI']
      dsimp only [Cα, SeqCompCircuit.restrict]
      cases hl : C.inits k with
      | const b => rfl
      | pos v =>
        have hv : v ∉ S := fun hmem => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
          simp only [hl, wireMentions, decide_eq_true_eq]
          exact hmem⟩)
        simp [WireLabel.restrict, hv, WireLabel.isConst]
      | neg v =>
        have hv : v ∉ S := fun hmem => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
          simp only [hl, wireMentions, decide_eq_true_eq]
          exact hmem⟩)
        simp [WireLabel.restrict, hv, WireLabel.isConst]
    by_cases houtB : C'.outWire ∈ B
    · right
      have hwi_pos : 1 ≤ wi := Finset.card_pos.mpr ⟨C'.outWire, houtB⟩
      refine ⟨hwi_pos, ?_⟩
      obtain ⟨Cproj, hIproj, _, hev_proj⟩ :=
        retain_nonconst_wires_projection C' hU' B hout_const houtB
      simp only [computableWithLabeling, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Cproj, ?_, fun y => (hev_proj y).trans ((hev' y).trans (hCα_eval y))⟩
      rw [hIproj]
      funext r
      rw [hI']
      dsimp only [Cα, SeqCompCircuit.restrict, IS]
      have hmem : wireMentions S (C.inits (e r).1) = true := (Finset.mem_filter.mp (e r).2).2
      change WireLabel.restrict S α (C.inits (e r).1) = C.inits (e r).1
      cases hl : C.inits (e r).1 with
      | const b => rw [hl] at hmem; exact Bool.noConfusion hmem
      | pos v =>
        rw [hl] at hmem
        simp only [wireMentions, decide_eq_true_eq] at hmem
        simp [WireLabel.restrict, hmem]
      | neg v =>
        rw [hl] at hmem
        simp only [wireMentions, decide_eq_true_eq] at hmem
        simp [WireLabel.restrict, hmem]
    · left
      have hc := hout_const C'.outWire houtB
      cases hl : C'.inits C'.outWire with
      | const b =>
        have hconst_fn : subfunc f S α = fun _ => b := by
          funext y
          rw [← hCα_eval y, ← hev' y]
          exact (allGatesUseful_no_const_wire C' hU').2 C'.outWire b hl y
        rw [hconst_fn]
        cases b <;> simp [consts]
      | pos _ => rw [hl] at hc; exact Bool.noConfusion hc
      | neg _ => rw [hl] at hc; exact Bool.noConfusion hc
  constructor
  · intro hwi0
    have hsub : subfuncSet f S ⊆ consts := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨α, _, rfl⟩
      rcases hmem_case α with hc | ⟨hpos, _⟩
      · exact hc
      · omega
    exact le_trans (Finset.card_le_card hsub) hconsts_card
  · intro hwi1
    have hsub : subfuncSet f S ⊆ consts ∪ computableWithLabeling IS := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨α, _, rfl⟩
      rcases hmem_case α with hc | ⟨_, hcomp⟩
      · exact Finset.mem_union_left _ hc
      · exact Finset.mem_union_right _ hcomp
    have hcard : subfuncCount f S ≤ 2 + (computableWithLabeling IS).card := by
      calc subfuncCount f S
          ≤ (consts ∪ computableWithLabeling IS).card := Finset.card_le_card hsub
        _ ≤ consts.card + (computableWithLabeling IS).card := Finset.card_union_le _ _
        _ ≤ 2 + (computableWithLabeling IS).card := Nat.add_le_add_right hconsts_card _
    have hl6 := lemma6_fixed_labeling_count hwi1 IS
    exact ⟨le_trans hcard (Nat.add_le_add_left hl6.1 2),
      le_trans hcard (Nat.add_le_add_left hl6.2.2 2)⟩

/-- Pure-`ℕ` single-block Nechiporuk inversion: if `2 ≤ E ≤ n` and `2 ^ (E + 1) ≤ 2 + wi ^ (wi ^ 2)`
(with `1 ≤ wi`), then `E ≤ Nat.clog 2 n * wi ^ 2`. -/
theorem nechiporuk_single_block_nat {n E wi : Nat} (hE2 : 2 ≤ E) (hEn : E ≤ n)
    (hbound : 2 ^ (E + 1) ≤ 2 + wi ^ (wi ^ 2)) :
    E ≤ Nat.clog 2 n * wi ^ 2 := by
  have h2E : 2 ≤ 2 ^ E := by
    have : 2 ^ 1 ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hpow : 2 ^ E ≤ wi ^ (wi ^ 2) := by
    have hsucc : 2 ^ (E + 1) = 2 ^ E + 2 ^ E := by rw [Nat.pow_succ]; ring
    omega
  have hclog_pos : 1 ≤ Nat.clog 2 n := by
    have : 1 < n := by omega
    exact Nat.clog_pos (by decide) this
  by_cases hle : wi ≤ n
  · have hwi_le : wi ≤ 2 ^ Nat.clog 2 n := le_trans hle (Nat.le_pow_clog (by decide) n)
    have hchain : 2 ^ E ≤ 2 ^ (Nat.clog 2 n * wi ^ 2) := by
      calc 2 ^ E
          ≤ wi ^ (wi ^ 2) := hpow
        _ ≤ (2 ^ Nat.clog 2 n) ^ (wi ^ 2) := Nat.pow_le_pow_left hwi_le _
        _ = 2 ^ (Nat.clog 2 n * wi ^ 2) := (Nat.pow_mul 2 _ _).symm
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hchain
  · have hwi_ge_n : n ≤ wi := by omega
    have hwi_le_sq : wi ≤ wi ^ 2 := by nlinarith
    calc E
        ≤ n := hEn
      _ ≤ wi := hwi_ge_n
      _ ≤ wi ^ 2 := hwi_le_sq
      _ = 1 * wi ^ 2 := (Nat.one_mul _).symm
      _ ≤ Nat.clog 2 n * wi ^ 2 := Nat.mul_le_mul_right _ hclog_pos

/-- Pure-`ℕ` square-sum aggregation (avoids square roots and real Cauchy–Schwarz):
if `∀ i : Fin m, E ≤ B * (a i) ^ 2`, then `m ^ 2 * E ≤ B * (∑ i : Fin m, a i) ^ 2`. -/
theorem sum_sq_lb_of_pointwise {m E B : Nat} (a : Fin m → Nat)
    (h : ∀ i : Fin m, E ≤ B * (a i) ^ 2) :
    m ^ 2 * E ≤ B * (∑ i : Fin m, a i) ^ 2 := by
  have hpair : ∀ i j : Fin m, E ≤ B * a i * a j := by
    intro i j
    have hsq : E ^ 2 ≤ (B * a i * a j) ^ 2 := by
      have hi := h i; have hj := h j
      have hid : (B * a i * a j) ^ 2 = (B * (a i) ^ 2) * (B * (a j) ^ 2) := by ring
      rw [hid, pow_two]
      exact Nat.mul_le_mul hi hj
    by_contra hlt
    push Not at hlt
    have := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    omega
  have hsum : ∑ i : Fin m, ∑ j : Fin m, E ≤ ∑ i : Fin m, ∑ j : Fin m, B * a i * a j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
  have hlhs : ∑ _i : Fin m, ∑ _j : Fin m, E = m ^ 2 * E := by
    simp [pow_two, Nat.mul_assoc]
  have hrhs : ∑ i : Fin m, ∑ j : Fin m, B * a i * a j = B * (∑ i : Fin m, a i) ^ 2 := by
    rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs, hrhs] at hsum
  exact hsum

/-- **Generalized Nechiporuk Wire & Gate Lower Bound (`Gál–Robere '20`, pure `ℕ` form):**
If `f : (Fin n → Bool) → Bool` has `m` pairwise disjoint variable blocks `S : Fin m → Finset (Fin n)`
each admitting at least `2 ^ (E + 1)` distinct subfunctions (`2 ≤ E ≤ n`), then every comparator
circuit `C` computing `f` with `w` wires and `s` gates satisfies:
`m ^ 2 * E ≤ Nat.clog 2 n * w ^ 2` AND `m ^ 2 * E ≤ Nat.clog 2 n * (s + 1) ^ 2`. -/
theorem nechiporuk_comparator_lb_nat {n w m E : Nat} {f : (Fin n → Bool) → Bool}
    (S : Fin m → Finset (Fin n)) (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hE2 : 2 ≤ E) (hEn : E ≤ n)
    (hsub : ∀ i : Fin m, 2 ^ (E + 1) ≤ subfuncCount f (S i))
    (C : SeqCompCircuit n w) (hCf : ∀ x, C.eval x = f x) :
    m ^ 2 * E ≤ Nat.clog 2 n * w ^ 2 ∧
    m ^ 2 * E ≤ Nat.clog 2 n * (C.gateCount + 1) ^ 2 := by
  have hwire_gen : ∀ {w' : Nat} (D : SeqCompCircuit n w'), (∀ x, D.eval x = f x) →
      m ^ 2 * E ≤ Nat.clog 2 n * w' ^ 2 := by
    intro w' D hDf
    have hpt : ∀ i : Fin m, E ≤ Nat.clog 2 n * (blockWireCount D (S i)) ^ 2 := by
      intro i
      have hb := nechiporuk_block_bound D hDf (S i)
      have hsub_i := hsub i
      by_cases h0 : blockWireCount D (S i) = 0
      · have hle2 := hb.1 h0
        have hgt2 : 2 < 2 ^ (E + 1) := by
          have : 2 ^ 3 ≤ 2 ^ (E + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        omega
      · have hpos : 1 ≤ blockWireCount D (S i) := by omega
        exact nechiporuk_single_block_nat hE2 hEn (le_trans hsub_i (hb.2 hpos).2)
    have hagg := sum_sq_lb_of_pointwise (fun i => blockWireCount D (S i)) hpt
    have hsum_le := sum_blockWireCount_le D S hdisj
    exact le_trans hagg (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum_le 2))
  refine ⟨hwire_gen C hCf, ?_⟩
  obtain ⟨w', C', hw'le, hs'le, hC'f⟩ := exists_connected_equiv_circuit C
  have hw' := hwire_gen C' (fun x => (hC'f x).trans (hCf x))
  have hle : w' ≤ C.gateCount + 1 := by omega
  exact le_trans hw' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))

/-- **Direct Bridge to Live `ComparatorCircuitValueRobustnessCore.CompCircuit`:**
Any well-formed live `CompCircuit` computing `f` on `finToWord x` obeys the exact same Nechiporuk
wire and gate lower bounds. -/
theorem compCircuit_nechiporuk_lb_nat {n m E : Nat} {f : (Fin n → Bool) → Bool}
    (S : Fin m → Finset (Fin n)) (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hE2 : 2 ≤ E) (hEn : E ≤ n)
    (hsub : ∀ i : Fin m, 2 ^ (E + 1) ≤ subfuncCount f (S i))
    (C : CompCircuit) (hW : C.WellFormed) (hvar : C.varCount = n)
    (hCf : ∀ x : Fin n → Bool, C.eval (finToWord x) = f x) :
    m ^ 2 * E ≤ Nat.clog 2 n * C.numWires ^ 2 ∧
    m ^ 2 * E ≤ Nat.clog 2 n * (C.gateCount + 1) ^ 2 := by
  subst hvar
  let Cseq := compCircuitToSeq C hW
  have hlb := nechiporuk_comparator_lb_nat S hdisj hE2 hEn hsub Cseq
    (fun x => (compCircuitToSeq_eval C hW x).trans (hCf x))
  rw [compCircuitToSeq_gateCount C hW] at hlb
  exact hlb

/-! ## Section 2: Theorem 1 — Element Distinctness `ED_{m, k}` (`Ω((n / log n)^{3/2})`) -/

/-- Decodes `k` bits `b : Fin k → Bool` into a natural number `< 2 ^ k` (little-endian). -/
def bitsToNat : ∀ {k : Nat}, (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, b => (if b ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) + 2 * bitsToNat (fun j : Fin k => b j.succ)

/-- `bitsToNat b` is strictly less than `2 ^ k`. -/
theorem bitsToNat_lt : ∀ {k : Nat} (b : Fin k → Bool), bitsToNat b < 2 ^ k
  | 0, _ => by simp [bitsToNat]
  | k + 1, b => by
    have ih := bitsToNat_lt (fun j : Fin k => b j.succ)
    dsimp only [bitsToNat]
    rw [Nat.pow_succ]
    cases b ⟨0, Nat.zero_lt_succ k⟩ <;> simp <;> omega

/-- Encodes a natural number `v` into its `k`-bit little-endian Boolean vector. -/
def natToBits (k v : Nat) : Fin k → Bool :=
  fun j => decide ((v / 2 ^ j.1) % 2 = 1)

/-- Decoding the `k`-bit encoding of any `v < 2 ^ k` recovers `v` identically. -/
theorem bitsToNat_natToBits : ∀ (k v : Nat), v < 2 ^ k → bitsToNat (natToBits k v) = v
  | 0, v, hv => by simp at hv; simpa [bitsToNat] using hv.symm
  | k + 1, v, hv => by
    have hv2 : v / 2 < 2 ^ k := by rw [Nat.pow_succ] at hv; omega
    have hshift : (fun j : Fin k => natToBits (k + 1) v j.succ) = natToBits k (v / 2) := by
      funext j
      dsimp only [natToBits, Fin.val_succ]
      simp only [Nat.pow_succ', Nat.div_div_eq_div_mul]
    dsimp only [bitsToNat]
    rw [hshift, bitsToNat_natToBits k (v / 2) hv2]
    dsimp only [natToBits]
    simp only [pow_zero, Nat.div_one]
    have hmod := Nat.div_add_mod v 2
    by_cases hm : v % 2 = 1
    · simp only [hm, decide_true, ↓reduceIte]; omega
    · have hm0 : v % 2 = 0 := by omega
      simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- Index in `Fin (m * k)` of bit `j : Fin k` inside block `i : Fin m`. -/
def edIndex {m k : Nat} (i : Fin m) (j : Fin k) : Fin (m * k) :=
  ⟨i.1 * k + j.1, by
    have h1 : (i.1 + 1) * k ≤ m * k := Nat.mul_le_mul_right k i.2
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

/-- The `i`-th variable block of `ED_{m, k}` (the `k` bits encoding the `i`-th integer). -/
def edBlock (m k : Nat) (i : Fin m) : Finset (Fin (m * k)) :=
  Finset.univ.image fun j : Fin k => edIndex i j

/-- Distinct blocks `i₁ ≠ i₂` of `ED_{m, k}` are pairwise disjoint. -/
theorem edBlock_pairwise_disjoint (m k : Nat) :
    Pairwise fun i₁ i₂ : Fin m => Disjoint (edBlock m k i₁) (edBlock m k i₂) := by
  intro i₁ i₂ hne
  rw [Finset.disjoint_left]
  intro idx h1 h2
  rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨j₂, _, heq⟩
  have hval := congrArg Fin.val heq
  dsimp only [edIndex] at hval
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.2
  have hdiv1 : (i₁.1 * k + j₁.1) / k = i₁.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt j₁.2, Nat.add_zero]
  have hdiv2 : (i₂.1 * k + j₂.1) / k = i₂.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt j₂.2, Nat.add_zero]
  have hi : i₁.1 = i₂.1 := by rw [← hdiv1, ← hdiv2, hval]
  exact hne (Fin.ext hi)

/-- Decoded integer value `< 2 ^ k` in block `i : Fin m` of input `x : Fin (m * k) → Bool`. -/
def edBlockVal {m k : Nat} (x : Fin (m * k) → Bool) (i : Fin m) : Fin (2 ^ k) :=
  ⟨bitsToNat (fun j : Fin k => x (edIndex i j)), bitsToNat_lt _⟩

/-- **Element Distinctness (`ED_{m, k}`, `Gál–Robere '20` §4):**
Takes `m` blocks of `k` bits each (`m * k` bits total) representing `m` integers in `{0, ..., 2^k - 1}`
and outputs `true` iff all `m` integers are pairwise distinct. -/
def elemDistinct (m k : Nat) (x : Fin (m * k) → Bool) : Bool :=
  decide (∀ i j : Fin m, i ≠ j → edBlockVal x i ≠ edBlockVal x j)

/-- Word-level `Element Distinctness` predicate matching `ComparatorCircuitValueRobustnessCore.CompCircuit`. -/
def elemDistinctWord (m k : Nat) (w : Word) : Bool :=
  elemDistinct m k (fun idx => OracleCircuit.lookup w idx.1)

/-- `elemDistinctWord m k (finToWord x) = elemDistinct m k x` identically. -/
theorem elemDistinctWord_finToWord (m k : Nat) (x : Fin (m * k) → Bool) :
    elemDistinctWord m k (finToWord x) = elemDistinct m k x := by
  dsimp only [elemDistinctWord]
  congr 1; funext idx
  exact lookup_finToWord x idx.2

/-- Exact binomial subfunction lower bound for `ED_{m, k}`: for all `m ≥ 2`, `k ≥ 1`, `m - 1 ≤ 2 ^ k`,
and every block `i : Fin m`, `ED_{m, k}` has at least `Nat.choose (2 ^ k) (m - 1)` distinct
subfunctions on `edBlock m k i`. -/
theorem elemDistinct_subfuncCount_ge {m k : Nat} (_hm : 2 ≤ m) (hk : 1 ≤ k) (_hfit : m - 1 ≤ 2 ^ k)
    (i : Fin m) :
    Nat.choose (2 ^ k) (m - 1) ≤ subfuncCount (elemDistinct m k) (edBlock m k i) := by
  let others : Finset (Fin m) := Finset.univ.erase i
  have hothers_card : others.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  let eO : Fin (m - 1) ≃o others := others.orderIsoOfFin hothers_card
  let P := (Finset.univ : Finset (Fin (2 ^ k))).powersetCard (m - 1)
  have hP_card : P.card = Nat.choose (2 ^ k) (m - 1) := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  -- Assign each subset `A` of size `m - 1` bijectively to the `m - 1` blocks in `others`.
  let mkAlpha (A : Finset (Fin (2 ^ k))) (hA : A.card = m - 1) : Fin (m * k) → Bool :=
    let eA : Fin (m - 1) ≃o A := A.orderIsoOfFin hA
    fun idx =>
      let blk : Fin m := ⟨idx.1 / k,
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.2 (Nat.mul_comm m k))⟩
      let bit : Fin k := ⟨idx.1 % k, Nat.mod_lt idx.1 (by omega)⟩
      if hb : blk ∈ others then
        let pos : Fin (m - 1) := eO.symm ⟨blk, hb⟩
        natToBits k (eA pos).1.1 bit
      else false
  have hmk_val : ∀ (A : Finset (Fin (2 ^ k))) (hA : A.card = m - 1) (b : Fin m) (hb : b ∈ others),
      edBlockVal (mkAlpha A hA) b = (A.orderIsoOfFin hA (eO.symm ⟨b, hb⟩)).1 := by
    intro A hA b hb
    apply Fin.ext
    dsimp only [edBlockVal]
    have hbits : (fun j : Fin k => mkAlpha A hA (edIndex b j)) =
        natToBits k (A.orderIsoOfFin hA (eO.symm ⟨b, hb⟩)).1.1 := by
      funext j
      dsimp only [mkAlpha, edIndex]
      have hdiv : (b.1 * k + j.1) / k = b.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.2, Nat.add_zero]
      have hmod : (b.1 * k + j.1) % k = j.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      have hblk_eq : (⟨(b.1 * k + j.1) / k,
          Nat.div_lt_of_lt_mul
            (Nat.lt_of_lt_of_eq (edIndex b j).2 (Nat.mul_comm m k))⟩ : Fin m) = b :=
        Fin.ext hdiv
      have hbit_eq : (⟨(b.1 * k + j.1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
        Fin.ext hmod
      simp only [hblk_eq, hbit_eq, hb, ↓reduceDIte]
    rw [hbits, bitsToNat_natToBits k _ (A.orderIsoOfFin hA (eO.symm ⟨b, hb⟩)).1.2]
  have hsub_eval : ∀ (A : Finset (Fin (2 ^ k))) (hA : A.card = m - 1) (y : Fin (m * k) → Bool),
      subfunc (elemDistinct m k) (edBlock m k i) (mkAlpha A hA) y =
        decide (edBlockVal y i ∉ A) := by
    intro A hA y
    let z := restrictInput (edBlock m k i) (mkAlpha A hA) y
    have hzi : edBlockVal z i = edBlockVal y i := by
      apply Fin.ext; dsimp only [edBlockVal, z, restrictInput]
      congr 1; funext j
      have hm : edIndex i j ∈ edBlock m k i := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      simp [hm]
    have hzb : ∀ (b : Fin m) (hbi : b ≠ i),
        edBlockVal z b =
          (A.orderIsoOfFin hA (eO.symm ⟨b, Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ b⟩⟩)).1 := by
      intro b hbi
      have hdisj_b : ∀ j : Fin k, edIndex b j ∉ edBlock m k i := fun j hm =>
        Finset.disjoint_left.mp (edBlock_pairwise_disjoint m k hbi)
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) hm
      have heq_b : edBlockVal z b = edBlockVal (mkAlpha A hA) b := by
        apply Fin.ext; dsimp only [edBlockVal, z, restrictInput]
        congr 1; funext j; simp [hdisj_b j]
      rw [heq_b, hmk_val A hA b (Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ b⟩)]
    dsimp only [subfunc, elemDistinct]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · intro hdist hmemA
      let pos := (A.orderIsoOfFin hA).symm ⟨edBlockVal y i, hmemA⟩
      let b : Fin m := (eO pos).1
      have hbi : b ≠ i := (Finset.mem_erase.mp (eO pos).2).1
      have hneq := hdist i b hbi.symm
      rw [hzi, hzb b hbi] at hneq
      have heq_pos : eO.symm ⟨b, Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ b⟩⟩ = pos := by
        apply eO.injective
        rw [OrderIso.apply_symm_apply]
      rw [heq_pos, OrderIso.apply_symm_apply] at hneq
      exact hneq rfl
    · intro hnotA a b hab
      by_cases hai : a = i
      · subst hai
        rw [hzi, hzb b hab.symm]
        intro heq
        exact hnotA (heq ▸ (A.orderIsoOfFin hA _).2)
      · by_cases hbi : b = i
        · subst hbi
          rw [hzi, hzb a hai]
          intro heq
          exact hnotA (heq.symm ▸ (A.orderIsoOfFin hA _).2)
        · rw [hzb a hai, hzb b hbi]
          intro heq
          have hsub_eq : (A.orderIsoOfFin hA (eO.symm ⟨a, Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩⟩)) =
              (A.orderIsoOfFin hA (eO.symm ⟨b, Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ b⟩⟩)) :=
            Subtype.ext heq
          have heq_eO := eO.symm.injective ((A.orderIsoOfFin hA).injective hsub_eq)
          exact hab (congrArg Subtype.val heq_eO)
  -- Inject `P` into `subfuncSet`!
  let enc : Finset (Fin (2 ^ k)) → ((Fin (m * k) → Bool) → Bool) := fun A =>
    if hA : A.card = m - 1 then subfunc (elemDistinct m k) (edBlock m k i) (mkAlpha A hA)
    else fun _ => false
  have hsub_img : P.image enc ⊆ subfuncSet (elemDistinct m k) (edBlock m k i) := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨A, hAP, rfl⟩
    have hA : A.card = m - 1 := (Finset.mem_powersetCard.mp hAP).2
    dsimp only [enc]
    rw [dite_eq_left hA]
    exact Finset.mem_image.mpr ⟨mkAlpha A hA, Finset.mem_univ _, rfl⟩
  have hinj : Set.InjOn enc P := by
    intro A hAP B hBP heq
    have hA : A.card = m - 1 := (Finset.mem_powersetCard.mp hAP).2
    have hB : B.card = m - 1 := (Finset.mem_powersetCard.mp hBP).2
    dsimp only [enc] at heq
    rw [dite_eq_left hA, dite_eq_left hB] at heq
    ext u
    -- Construct a test input `y_u` whose `i`-th block equals `u`.
    let yu : Fin (m * k) → Bool := fun idx => natToBits k u.1 ⟨idx.1 % k, Nat.mod_lt _ (by omega)⟩
    have hyu_val : edBlockVal yu i = u := by
      apply Fin.ext; dsimp only [edBlockVal]
      have hbits : (fun j : Fin k => yu (edIndex i j)) = natToBits k u.1 := by
        funext j
        dsimp only [yu, edIndex]
        have hmod : (i.1 * k + j.1) % k = j.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        have hfin : (⟨(i.1 * k + j.1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := Fin.ext hmod
        rw [hfin]
      rw [hbits, bitsToNat_natToBits k u.1 u.2]
    have hpt := congrFun heq yu
    rw [hsub_eval A hA yu, hsub_eval B hB yu, hyu_val] at hpt
    have hiff : (u ∉ A) ↔ (u ∉ B) := by
      rw [← decide_eq_true_eq (p := u ∉ A), ← decide_eq_true_eq (p := u ∉ B), hpt]
    exact not_iff_not.mp hiff
  calc Nat.choose (2 ^ k) (m - 1)
      = P.card := hP_card.symm
    _ = (P.image enc).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ subfuncCount (elemDistinct m k) (edBlock m k i) := Finset.card_le_card hsub_img

/-- Elementary `Nat` binomial lower bound: for all `t ≤ N`, `N ^ t ≤ t ^ t * Nat.choose N t`. -/
theorem pow_le_pow_mul_choose {N t : Nat} (ht : t ≤ N) :
    N ^ t ≤ t ^ t * Nat.choose N t := by
  have hprod : N ^ t * Nat.factorial t ≤ t ^ t * Nat.descFactorial N t := by
    have haux : ∀ (a : Nat), a ≤ t →
        N ^ a * (∏ j ∈ Finset.range a, (t - j)) ≤ t ^ a * (∏ j ∈ Finset.range a, (N - j)) := by
      intro a
      induction a with
      | zero => intro _; simp
      | succ a ih =>
        intro ha
        rw [Nat.pow_succ, Nat.pow_succ, Finset.prod_range_succ, Finset.prod_range_succ]
        have hih := ih (by omega)
        have hstep : N * (t - a) ≤ t * (N - a) := by
          have ha_t : a ≤ t := by omega
          have ha_N : a ≤ N := by omega
          zify [ha_t, ha_N]
          nlinarith
        calc N ^ a * N * ((∏ x ∈ Finset.range a, (t - x)) * (t - a))
            = (N ^ a * ∏ x ∈ Finset.range a, (t - x)) * (N * (t - a)) := by ring
          _ ≤ (t ^ a * ∏ x ∈ Finset.range a, (N - x)) * (t * (N - a)) := Nat.mul_le_mul hih hstep
          _ = t ^ a * t * ((∏ x ∈ Finset.range a, (N - x)) * (N - a)) := by ring
    have hfull := haux t le_rfl
    have hfac : ∏ j ∈ Finset.range t, (t - j) = Nat.factorial t := by
      have hgen : ∀ m : Nat, ∏ j ∈ Finset.range m, (m - j) = Nat.factorial m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, Nat.mul_comm]
          congr 1
          rw [← ihm]
          refine Finset.prod_congr rfl fun j _ => by omega
      exact hgen t
    have hdesc : ∏ j ∈ Finset.range t, (N - j) = Nat.descFactorial N t := by
      have hgen : ∀ a : Nat, ∏ j ∈ Finset.range a, (N - j) = Nat.descFactorial N a := by
        intro a
        induction a with
        | zero => simp
        | succ a iha =>
          rw [Finset.prod_range_succ, Nat.descFactorial_succ, iha, Nat.mul_comm]
      exact hgen t
    rwa [hfac, hdesc] at hfull
  have hdesc_eq : Nat.descFactorial N t = Nat.choose N t * Nat.factorial t :=
    (Nat.choose_eq_descFactorial_div_factorial N t ▸
      (Nat.div_mul_cancel (Nat.factorial_dvd_descFactorial N t)).symm)
  rw [hdesc_eq, ← Nat.mul_assoc] at hprod
  exact Nat.le_of_mul_le_mul_right hprod (Nat.factorial_pos t)

/-- Specialized binomial power bound for `ED`: for all `m ≥ 1`, `m ^ (m - 1) ≤ Nat.choose (m ^ 2) (m - 1)`. -/
theorem pow_le_choose_sq {m : Nat} (hm : 1 ≤ m) :
    m ^ (m - 1) ≤ Nat.choose (m ^ 2) (m - 1) := by
  have ht : m - 1 ≤ m ^ 2 := by
    have : m ≤ m ^ 2 := by nlinarith
    omega
  have h1 := pow_le_pow_mul_choose ht
  have h2 : (m - 1) ^ (m - 1) ≤ m ^ (m - 1) := Nat.pow_le_pow_left (by omega) _
  have h3 : (m ^ 2) ^ (m - 1) ≤ m ^ (m - 1) * Nat.choose (m ^ 2) (m - 1) :=
    le_trans h1 (Nat.mul_le_mul_right _ h2)
  have h4 : (m ^ 2) ^ (m - 1) = m ^ (m - 1) * m ^ (m - 1) := by
    rw [pow_two, Nat.mul_pow]
  rw [h4] at h3
  exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos hm)

/-- **Theorem 1 (`Gál–Robere '20`, Division-Free `ℕ` Form):**
For every `r ≥ 2`, setting `m = 2 ^ r`, `k = 2 * r`, `n = m * k = 2 * r * 2 ^ r`, every
non-monotone comparator circuit `C` computing `elemDistinct m k` with `w` wires and `s` gates
satisfies `n ^ 3 ≤ 16 * (Nat.clog 2 n) ^ 3 * w ^ 2` and `n ^ 3 ≤ 16 * (Nat.clog 2 n) ^ 3 * (s + 1) ^ 2`. -/
theorem theorem1_elemDistinct_lb_nat {r w : Nat} (hr : 2 ≤ r)
    (C : SeqCompCircuit (2 ^ r * (2 * r)) w)
    (hCf : ∀ x, C.eval x = elemDistinct (2 ^ r) (2 * r) x) :
    let n := 2 ^ r * (2 * r)
    n ^ 3 ≤ 16 * (Nat.clog 2 n) ^ 3 * w ^ 2 ∧
    n ^ 3 ≤ 16 * (Nat.clog 2 n) ^ 3 * (C.gateCount + 1) ^ 2 := by
  let m := 2 ^ r
  let k := 2 * r
  let n := m * k
  have hm4 : 4 ≤ m := by
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    simpa [m] using this
  have h2k : 2 ^ k = m ^ 2 := by
    dsimp only [m, k]; rw [Nat.mul_comm 2 r, Nat.pow_mul, pow_two, ← pow_two]
  let E := r * (m - 1) - 1
  have hE2 : 2 ≤ E := by
    dsimp only [E]
    have hm1 : 3 ≤ m - 1 := by omega
    have : 6 ≤ r * (m - 1) := by nlinarith
    omega
  have hEn : E ≤ n := by
    dsimp only [E, n, k]
    have : r * (m - 1) ≤ r * m := Nat.mul_le_mul_left r (Nat.sub_le m 1)
    have : r * m ≤ m * (2 * r) := by nlinarith
    omega
  have hsub : ∀ i : Fin m, 2 ^ (E + 1) ≤ subfuncCount (elemDistinct m k) (edBlock m k i) := by
    intro i
    have hfit : m - 1 ≤ 2 ^ k := by
      rw [h2k]
      have : m ≤ m ^ 2 := by nlinarith
      omega
    have hch := elemDistinct_subfuncCount_ge (by omega) (by omega) hfit i
    have hpw := pow_le_choose_sq (by omega : 1 ≤ m)
    rw [← h2k] at hpw
    have hEeq : E + 1 = r * (m - 1) := by dsimp only [E]; omega
    have hm_pow : m ^ (m - 1) = 2 ^ (E + 1) := by
      rw [hEeq]; dsimp only [m]; rw [← Nat.pow_mul]
    exact le_trans (hm_pow ▸ hpw) hch
  have hlb := nechiporuk_comparator_lb_nat (edBlock m k) (edBlock_pairwise_disjoint m k)
    hE2 hEn hsub C hCf
  have h4E : n ≤ 4 * E := by
    dsimp only [E, n, k]
    have hrm1 : r * (m - 1) + r = r * m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq]
      ring
    have hge : 1 ≤ r * (m - 1) := by
      have : 3 ≤ m - 1 := by omega
      nlinarith
    have h4 : 4 * (r * (m - 1) - 1) + 4 = 4 * (r * (m - 1)) := by omega
    have hrm : 4 * r + 4 ≤ 2 * (r * m) := by nlinarith
    have hn_eq : m * (2 * r) = 2 * (r * m) := by ring
    omega
  have hr_le : r ≤ Nat.clog 2 n := by
    have h2r_le : 2 ^ r ≤ n := by
      dsimp only [n, m, k]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hcl := Nat.le_pow_clog (by decide : 1 < 2) n
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le_trans h2r_le hcl)
  have hscale : ∀ u : Nat, m ^ 2 * E ≤ Nat.clog 2 n * u ^ 2 →
      n ^ 3 ≤ 16 * (Nat.clog 2 n) ^ 3 * u ^ 2 := by
    intro u hu
    have h1 : n ^ 2 * (4 * E) ≤ 16 * r ^ 2 * Nat.clog 2 n * u ^ 2 := by
      have hn2 : n ^ 2 = 4 * r ^ 2 * m ^ 2 := by dsimp only [n, k]; ring
      rw [hn2]
      calc 4 * r ^ 2 * m ^ 2 * (4 * E)
          = 16 * r ^ 2 * (m ^ 2 * E) := by ring
        _ ≤ 16 * r ^ 2 * (Nat.clog 2 n * u ^ 2) := Nat.mul_le_mul_left _ hu
        _ = 16 * r ^ 2 * Nat.clog 2 n * u ^ 2 := by ring
    have h2 : n ^ 3 ≤ n ^ 2 * (4 * E) := by
      rw [show n ^ 3 = n ^ 2 * n by ring]
      exact Nat.mul_le_mul_left _ h4E
    have h3 : 16 * r ^ 2 * Nat.clog 2 n * u ^ 2 ≤ 16 * (Nat.clog 2 n) ^ 3 * u ^ 2 := by
      have hr2 : r ^ 2 ≤ (Nat.clog 2 n) ^ 2 := Nat.pow_le_pow_left hr_le 2
      calc 16 * r ^ 2 * Nat.clog 2 n * u ^ 2
          ≤ 16 * (Nat.clog 2 n) ^ 2 * Nat.clog 2 n * u ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hr2))
        _ = 16 * (Nat.clog 2 n) ^ 3 * u ^ 2 := by ring
    exact le_trans h2 (le_trans h1 h3)
  exact ⟨hscale w hlb.1, hscale (C.gateCount + 1) hlb.2⟩

/-- Elementary upper bound relating integer ceiling logarithm `Nat.clog 2 n` to `Real.log n`:
for every `n ≥ 4`, `(Nat.clog 2 n : ℝ) ≤ 3 * Real.log (n : ℝ)`. -/
theorem nat_clog2_le_three_mul_real_log {n : Nat} (hn : 4 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 3 * Real.log (n : ℝ) := by
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9; linarith
  have hc_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n :=
    Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have hpow_real : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by
    exact_mod_cast hpow_lt
  have hlog_lt : ((Nat.clog 2 n - 1 : Nat) : ℝ) * Real.log 2 < Real.log (n : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 n - 1) := by positivity
    have := Real.log_lt_log hpos hpow_real
    rwa [Real.log_pow] at this
  have hlog4 : (1 : ℝ) < Real.log (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : Nat) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) h4
    linarith
  have hcast : ((Nat.clog 2 n - 1 : Nat) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hc_pos
  rw [hcast] at hlog_lt
  have hnonneg : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast hc_pos
    linarith
  have hmul : ((Nat.clog 2 n : ℝ) - 1) * ((1 : ℝ) / 2) ≤ ((Nat.clog 2 n : ℝ) - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (le_of_lt hlog2) hnonneg
  linarith

/-- Converts any division-free `ℕ` bound `n ^ 3 ≤ K * (Nat.clog 2 n) ^ 3 * u ^ 2` (`n ≥ 4`,
`K ≤ cInv ^ 2 / 27`) into an explicit real `Ω((n / log n)^{3/2})` bound
`(1 / cInv) * ((n : ℝ) / Real.log n) ^ ((3 : ℝ) / 2) ≤ (u : ℝ)`. -/
theorem real_three_halves_lb_of_nat {n K cInv u : Nat} (hn : 4 ≤ n) (hcInv : 1 ≤ cInv)
    (hK : 27 * K ≤ cInv ^ 2) (hnat : n ^ 3 ≤ K * (Nat.clog 2 n) ^ 3 * u ^ 2) :
    (1 / (cInv : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (u : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.log_pos (by linarith)
  have hcInv_pos : (0 : ℝ) < (cInv : ℝ) := by positivity
  have hclog_le := nat_clog2_le_three_mul_real_log hn
  have hnat_r : ((n : ℝ) ^ 3) ≤ (K : ℝ) * ((Nat.clog 2 n : ℝ) ^ 3) * ((u : ℝ) ^ 2) := by
    exact_mod_cast hnat
  have hstep1 : ((n : ℝ) ^ 3) ≤ (cInv : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 * (u : ℝ) ^ 2 := by
    have hclog3 : (Nat.clog 2 n : ℝ) ^ 3 ≤ (3 * Real.log (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hclog_le 3
    have hK_r : (27 : ℝ) * (K : ℝ) ≤ (cInv : ℝ) ^ 2 := by exact_mod_cast hK
    calc (n : ℝ) ^ 3
        ≤ (K : ℝ) * (Nat.clog 2 n : ℝ) ^ 3 * (u : ℝ) ^ 2 := hnat_r
      _ ≤ (K : ℝ) * (3 * Real.log (n : ℝ)) ^ 3 * (u : ℝ) ^ 2 := by
          gcongr
      _ = ((27 : ℝ) * (K : ℝ)) * (Real.log (n : ℝ)) ^ 3 * (u : ℝ) ^ 2 := by ring
      _ ≤ (cInv : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 * (u : ℝ) ^ 2 := by
          gcongr
  have hdiv : ((n : ℝ) / Real.log (n : ℝ)) ^ (3 : Nat) ≤ ((cInv : ℝ) * (u : ℝ)) ^ (2 : Nat) := by
    rw [div_pow, div_le_iff₀ (pow_pos hlog_pos 3)]
    calc (n : ℝ) ^ 3
        ≤ (cInv : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 * (u : ℝ) ^ 2 := hstep1
      _ = ((cInv : ℝ) * (u : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by ring
  have hq_nonneg : (0 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by positivity
  have hcu_nonneg : (0 : ℝ) ≤ (cInv : ℝ) * (u : ℝ) := by positivity
  have hsq : (((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ (2 : Nat) ≤
      ((cInv : ℝ) * (u : ℝ)) ^ (2 : Nat) := by
    rw [← Real.rpow_natCast (((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) 2,
      ← Real.rpow_mul hq_nonneg]
    norm_num
    simpa [Real.rpow_natCast] using hdiv
  have hroot : ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (cInv : ℝ) * (u : ℝ) := by
    have h1 : Real.sqrt ((((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2) ≤
        Real.sqrt (((cInv : ℝ) * (u : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (Real.rpow_nonneg hq_nonneg _), Real.sqrt_sq hcu_nonneg] at h1
    exact h1
  rw [one_div, inv_mul_le_iff₀ hcInv_pos]
  exact hroot

/-- **Theorem 1 (`Gál–Robere '20`, Explicit Real `Ω((n / log n)^{3/2})` Form):**
For every `r ≥ 2` (`m = 2^r`, `k = 2*r`, `n = 2 * r * 2^r`) and every non-monotone comparator
circuit `C` computing `elemDistinct m k`, both its wire count `w` and `C.gateCount + 1` are at
least `(1 / 21) * (n / Real.log n) ^ (3 / 2)`! -/
theorem theorem1_elemDistinct_real_lb {r w : Nat} (hr : 2 ≤ r)
    (C : SeqCompCircuit (2 ^ r * (2 * r)) w)
    (hCf : ∀ x, C.eval x = elemDistinct (2 ^ r) (2 * r) x) :
    let n := 2 ^ r * (2 * r)
    (1 / (21 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (w : ℝ) ∧
    (1 / (21 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((C.gateCount + 1 : Nat) : ℝ) := by
  have hnat := theorem1_elemDistinct_lb_nat hr C hCf
  have hn4 : 4 ≤ 2 ^ r * (2 * r) := by
    have : 4 ≤ 2 ^ r := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hr; simpa using this
    nlinarith
  exact ⟨real_three_halves_lb_of_nat hn4 (by decide) (by decide : 27 * 16 ≤ 21 ^ 2) hnat.1,
    real_three_halves_lb_of_nat hn4 (by decide) (by decide : 27 * 16 ≤ 21 ^ 2) hnat.2⟩

/-- **Theorem 1 Bridged Directly to Live `ComparatorCircuitValueRobustnessCore.CompCircuit`:**
For every `r ≥ 2` and every well-formed live `CompCircuit` computing `elemDistinctWord (2^r) (2*r)`,
both `C.numWires` and `C.gateCount + 1` are at least `(1 / 21) * (n / Real.log n) ^ (3 / 2)`. -/
theorem theorem1_compCircuit_real_lb {r : Nat} (hr : 2 ≤ r)
    (C : CompCircuit) (hW : C.WellFormed) (hvar : C.varCount = 2 ^ r * (2 * r))
    (hCf : ∀ x : Fin (2 ^ r * (2 * r)) → Bool, C.eval (finToWord x) = elemDistinct (2 ^ r) (2 * r) x) :
    let n := 2 ^ r * (2 * r)
    (1 / (21 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (C.numWires : ℝ) ∧
    (1 / (21 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((C.gateCount + 1 : Nat) : ℝ) := by
  have haux : ∀ (n : Nat) (hn : n = 2 ^ r * (2 * r)) (Cseq : SeqCompCircuit n C.numWires),
      Cseq.gateCount = C.gateCount →
      (∀ x : Fin n → Bool, Cseq.eval x = C.eval (finToWord x)) →
      let N := 2 ^ r * (2 * r)
      (1 / (21 : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) ≤ (C.numWires : ℝ) ∧
      (1 / (21 : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((C.gateCount + 1 : Nat) : ℝ) := by
    intro n hn Cseq hgc hev
    subst hn
    have hlb := theorem1_elemDistinct_real_lb hr Cseq (fun x => (hev x).trans (hCf x))
    rw [hgc] at hlb
    exact hlb
  exact haux C.varCount hvar (compCircuitToSeq C hW)
    (compCircuitToSeq_gateCount C hW) (compCircuitToSeq_eval C hW)

/-- Kernel-checked choice-free witness on `elemDistinct 3 2`: `(0, 1, 2)` is distinct (`true`),
while `(0, 1, 0)` has a collision (`false`). -/
theorem elemDistinct_small_witness :
    elemDistinct 3 2 (fun i =>
      if i.1 = 2 ∨ i.1 = 5 then true else false) = true ∧
    elemDistinct 3 2 (fun i =>
      if i.1 = 2 then true else false) = false := by
  decide

/-! ## Section 3: Indirect Storage Access `ISA_k` (`Ω((n / log n)^{3/2})`, `Gál–Robere '20` §4) -/

/-- Total input length `n = 2 ^ k + (2 ^ k / k) * k + k` of `ISA_k`. -/
def isaLen (k : Nat) : Nat := 2 ^ k + (2 ^ k / k) * k + k

/-- Number of pointer blocks `m = 2 ^ k / k` of `ISA_k`. -/
def isaNumBlocks (k : Nat) : Nat := 2 ^ k / k

/-- Index in `Fin (isaLen k)` of bit `j : Fin k` in pointer block `i : Fin (isaNumBlocks k)`. -/
def isaPtrIndex {k : Nat} (i : Fin (isaNumBlocks k)) (j : Fin k) : Fin (isaLen k) :=
  ⟨2 ^ k + i.1 * k + j.1, by
    dsimp only [isaLen, isaNumBlocks]
    have h1 : (i.1 + 1) * k ≤ (2 ^ k / k) * k := Nat.mul_le_mul_right k i.2
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

/-- The `i`-th pointer variable block of `ISA_k`. -/
def isaBlock (k : Nat) (i : Fin (isaNumBlocks k)) : Finset (Fin (isaLen k)) :=
  Finset.univ.image fun j : Fin k => isaPtrIndex i j

/-- Distinct pointer blocks of `ISA_k` are pairwise disjoint. -/
theorem isaBlock_pairwise_disjoint (k : Nat) :
    Pairwise fun i₁ i₂ : Fin (isaNumBlocks k) => Disjoint (isaBlock k i₁) (isaBlock k i₂) := by
  intro i₁ i₂ hne
  rw [Finset.disjoint_left]
  intro idx h1 h2
  rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨j₂, _, heq⟩
  have hval := congrArg Fin.val heq
  dsimp only [isaPtrIndex] at hval
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.2
  have hsub : i₁.1 * k + j₁.1 = i₂.1 * k + j₂.1 := by omega
  have hdiv1 : (i₁.1 * k + j₁.1) / k = i₁.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt j₁.2, Nat.add_zero]
  have hdiv2 : (i₂.1 * k + j₂.1) / k = i₂.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt j₂.2, Nat.add_zero]
  exact hne (Fin.ext (by rw [← hdiv1, ← hdiv2, hsub]))

/-- **Indirect Storage Access (`ISA_k`, Wegener [29] / `Gál–Robere '20` §4):**
Splits input `x` of length `2^k + (2^k / k) * k + k` into data table `T` (`2^k` bits),
`m = 2^k / k` pointer blocks `y_0, ..., y_{m-1}` (`k` bits each), and selector `z` (`k` bits);
outputs `T[y_z]` if `z < m`, else `false`. -/
def isaFn (k : Nat) (x : Fin (isaLen k) → Bool) : Bool :=
  let z := bitsToNat (fun j : Fin k => x ⟨2 ^ k + (2 ^ k / k) * k + j.1, by dsimp [isaLen]; omega⟩)
  if hz : z < isaNumBlocks k then
    let addr := bitsToNat (fun j : Fin k => x (isaPtrIndex ⟨z, hz⟩ j))
    x ⟨addr, lt_of_lt_of_le (bitsToNat_lt _) (by dsimp [isaLen]; omega)⟩
  else false

/-- Every pointer block `isaBlock k i` of `ISA_k` admits all `2 ^ (2 ^ k)` Boolean subfunctions. -/
theorem isa_subfuncCount_ge {k : Nat} (hk : 1 ≤ k) (i : Fin (isaNumBlocks k)) :
    2 ^ (2 ^ k) ≤ subfuncCount (isaFn k) (isaBlock k i) := by
  let mkAlpha (T : Fin (2 ^ k) → Bool) : Fin (isaLen k) → Bool := fun idx =>
    if h1 : idx.1 < 2 ^ k then T ⟨idx.1, h1⟩
    else if h2 : 2 ^ k + (2 ^ k / k) * k ≤ idx.1 then
      natToBits k i.1 ⟨idx.1 - (2 ^ k + (2 ^ k / k) * k), by
        have hlt := idx.2; dsimp only [isaLen] at hlt; omega⟩
    else false
  have hhi_lt : i.1 < 2 ^ k := lt_of_lt_of_le i.2 (Nat.div_le_self _ _)
  have hsub_eval : ∀ (T : Fin (2 ^ k) → Bool) (y : Fin (isaLen k) → Bool),
      subfunc (isaFn k) (isaBlock k i) (mkAlpha T) y =
        T ⟨bitsToNat (fun j : Fin k => y (isaPtrIndex i j)), bitsToNat_lt _⟩ := by
    intro T y
    let inp := restrictInput (isaBlock k i) (mkAlpha T) y
    have hnot_table : ∀ a : Fin (2 ^ k), (⟨a.1, lt_of_lt_of_le a.2 (by dsimp [isaLen]; omega)⟩ :
        Fin (isaLen k)) ∉ isaBlock k i := by
      intro a hm
      rcases Finset.mem_image.mp hm with ⟨j, _, heq⟩
      have := congrArg Fin.val heq; dsimp [isaPtrIndex] at this; omega
    have hnot_sel : ∀ j : Fin k, (⟨2 ^ k + (2 ^ k / k) * k + j.1, by dsimp [isaLen]; omega⟩ :
        Fin (isaLen k)) ∉ isaBlock k i := by
      intro j hm
      rcases Finset.mem_image.mp hm with ⟨j', _, heq⟩
      have hval := congrArg Fin.val heq; dsimp [isaPtrIndex] at hval
      have h1 : (i.1 + 1) * k ≤ (2 ^ k / k) * k := Nat.mul_le_mul_right k i.2
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hz_eq : bitsToNat (fun j : Fin k =>
        inp ⟨2 ^ k + (2 ^ k / k) * k + j.1, by dsimp [isaLen]; omega⟩) = i.1 := by
      have hbits : (fun j : Fin k =>
          inp ⟨2 ^ k + (2 ^ k / k) * k + j.1, by dsimp [isaLen]; omega⟩) = natToBits k i.1 := by
        funext j
        dsimp only [inp, restrictInput]
        simp only [hnot_sel j, ↓reduceIte]
        dsimp only [mkAlpha]
        have h1 : ¬ (2 ^ k + (2 ^ k / k) * k + j.1 < 2 ^ k) := by omega
        have h2 : 2 ^ k + (2 ^ k / k) * k ≤ 2 ^ k + (2 ^ k / k) * k + j.1 := by omega
        rw [dite_eq_right h1, dite_eq_left h2]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hbits, bitsToNat_natToBits k i.1 hhi_lt]
    dsimp only [subfunc, isaFn]
    change (if hz : bitsToNat (fun j : Fin k =>
        inp ⟨2 ^ k + (2 ^ k / k) * k + j.1, by dsimp [isaLen]; omega⟩) < isaNumBlocks k then
      inp ⟨bitsToNat (fun j : Fin k => inp (isaPtrIndex ⟨_, hz⟩ j)), _⟩ else false) = _
    simp only [hz_eq, i.2, ↓reduceDIte]
    have hptr : (fun j : Fin k => inp (isaPtrIndex ⟨i.1, i.2⟩ j)) =
        fun j : Fin k => y (isaPtrIndex i j) := by
      funext j
      dsimp only [inp, restrictInput]
      have hm : isaPtrIndex i j ∈ isaBlock k i := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      simp [hm]
    have haddr_eq : bitsToNat (fun j : Fin k => inp (isaPtrIndex ⟨i.1, i.2⟩ j)) =
        bitsToNat (fun j : Fin k => y (isaPtrIndex i j)) :=
      congrArg bitsToNat hptr
    let addr : Fin (2 ^ k) := ⟨bitsToNat (fun j : Fin k => y (isaPtrIndex i j)), bitsToNat_lt _⟩
    have hfin_eq : (⟨bitsToNat (fun j : Fin k => inp (isaPtrIndex ⟨i.1, i.2⟩ j)),
        lt_of_lt_of_le (bitsToNat_lt _) (by dsimp [isaLen]; omega)⟩ : Fin (isaLen k)) =
        ⟨addr.1, lt_of_lt_of_le addr.2 (by dsimp [isaLen]; omega)⟩ :=
      Fin.ext haddr_eq
    rw [hfin_eq]
    dsimp only [inp, restrictInput]
    simp only [hnot_table addr, ↓reduceIte]
    dsimp only [mkAlpha]
    rw [dite_eq_left addr.2]
  have hinj : Function.Injective (fun T : Fin (2 ^ k) → Bool => subfunc (isaFn k) (isaBlock k i) (mkAlpha T)) := by
    intro T₁ T₂ heq
    funext a
    let ya : Fin (isaLen k) → Bool := fun idx =>
      natToBits k a.1 ⟨(idx.1 - 2 ^ k) % k, Nat.mod_lt _ (by omega)⟩
    have hya : bitsToNat (fun j : Fin k => ya (isaPtrIndex i j)) = a.1 := by
      have hbits : (fun j : Fin k => ya (isaPtrIndex i j)) = natToBits k a.1 := by
        funext j
        dsimp only [ya, isaPtrIndex]
        have hsub : 2 ^ k + i.1 * k + j.1 - 2 ^ k = i.1 * k + j.1 := by omega
        have hmod : (2 ^ k + i.1 * k + j.1 - 2 ^ k) % k = j.1 := by
          rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        congr 1; exact Fin.ext hmod
      rw [hbits, bitsToNat_natToBits k a.1 a.2]
    have hpt := congrFun heq ya
    dsimp only at hpt
    rw [hsub_eval T₁ ya, hsub_eval T₂ ya] at hpt
    have hfin : (⟨bitsToNat (fun j : Fin k => ya (isaPtrIndex i j)), bitsToNat_lt _⟩ : Fin (2 ^ k)) = a :=
      Fin.ext hya
    rwa [hfin] at hpt
  have hsub_img : Finset.univ.image (fun T : Fin (2 ^ k) → Bool =>
      subfunc (isaFn k) (isaBlock k i) (mkAlpha T)) ⊆ subfuncSet (isaFn k) (isaBlock k i) := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨T, _, rfl⟩
    exact Finset.mem_image.mpr ⟨mkAlpha T, Finset.mem_univ _, rfl⟩
  calc 2 ^ (2 ^ k)
      = (Finset.univ : Finset (Fin (2 ^ k) → Bool)).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    _ = (Finset.univ.image (fun T : Fin (2 ^ k) → Bool =>
          subfunc (isaFn k) (isaBlock k i) (mkAlpha T))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ subfuncCount (isaFn k) (isaBlock k i) := Finset.card_le_card hsub_img

/-- **Indirect Storage Access (`ISA_k`) `Ω((n / log n)^{3/2})` Lower Bound (`Gál–Robere '20` §4):**
For every `k ≥ 4`, `n = isaLen k`, every comparator circuit `C` computing `isaFn k` with `w` wires
and `s` gates satisfies `n ^ 3 ≤ 144 * (Nat.clog 2 n) ^ 3 * w ^ 2` (and same for `s + 1`), hence
`(1 / 63) * (n / Real.log n) ^ (3 / 2) ≤ w` and `≤ s + 1`. -/
theorem isa_comparator_lb {k w : Nat} (hk : 4 ≤ k)
    (C : SeqCompCircuit (isaLen k) w) (hCf : ∀ x, C.eval x = isaFn k x) :
    let n := isaLen k
    n ^ 3 ≤ 144 * (Nat.clog 2 n) ^ 3 * w ^ 2 ∧
    n ^ 3 ≤ 144 * (Nat.clog 2 n) ^ 3 * (C.gateCount + 1) ^ 2 ∧
    (1 / (63 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (w : ℝ) ∧
    (1 / (63 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((C.gateCount + 1 : Nat) : ℝ) := by
  let n := isaLen k
  let m := isaNumBlocks k
  let E := 2 ^ k - 1
  have h2k_ge : 16 ≤ 2 ^ k := by
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have h2k_gt_k : 2 * k ≤ 2 ^ k := by
    have haux : ∀ t : Nat, 4 ≤ t → 2 * t ≤ 2 ^ t := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases ht4 : t = 3
        · subst ht4; decide
        · have := ih (by omega); rw [Nat.pow_succ]; omega
    exact haux k hk
  have hE2 : 2 ≤ E := by dsimp only [E]; omega
  have hEn : E ≤ n := by dsimp only [E, n, isaLen]; omega
  have hsub : ∀ i : Fin m, 2 ^ (E + 1) ≤ subfuncCount (isaFn k) (isaBlock k i) := by
    intro i
    have hE1 : E + 1 = 2 ^ k := by dsimp only [E]; omega
    rw [hE1]
    exact isa_subfuncCount_ge (by omega) i
  have hlb := nechiporuk_comparator_lb_nat (isaBlock k) (isaBlock_pairwise_disjoint k)
    hE2 hEn hsub C hCf
  have hn_le : n ≤ 3 * 2 ^ k := by
    dsimp only [n, isaLen]
    have hdiv : (2 ^ k / k) * k ≤ 2 ^ k := Nat.div_mul_le_self (2 ^ k) k
    omega
  have h4E : n ≤ 4 * E := by
    dsimp only [E]
    omega
  have hmk_ge : 2 ^ k ≤ 2 * (m * k) := by
    dsimp only [m, isaNumBlocks]
    have hdm := Nat.div_add_mod (2 ^ k) k
    have hmod : 2 ^ k % k < k := Nat.mod_lt _ (by omega)
    have h1 : 1 ≤ 2 ^ k / k := Nat.div_pos (by omega) (by omega)
    have hmul : k ≤ (2 ^ k / k) * k := Nat.le_mul_of_pos_left k h1
    rw [Nat.mul_comm] at hdm
    omega
  have hn_le_6mk : n ≤ 6 * (m * k) := by omega
  have hk_le : k ≤ Nat.clog 2 n := by
    have h2k_le : 2 ^ k ≤ n := by dsimp only [n, isaLen]; omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (le_trans h2k_le (Nat.le_pow_clog (by decide) n))
  have hscale : ∀ u : Nat, m ^ 2 * E ≤ Nat.clog 2 n * u ^ 2 →
      n ^ 3 ≤ 144 * (Nat.clog 2 n) ^ 3 * u ^ 2 := by
    intro u hu
    have h1 : n ^ 2 ≤ 36 * k ^ 2 * m ^ 2 := by
      have := Nat.pow_le_pow_left hn_le_6mk 2
      calc n ^ 2 ≤ (6 * (m * k)) ^ 2 := this
        _ = 36 * k ^ 2 * m ^ 2 := by ring
    have h2 : n ^ 3 ≤ 144 * k ^ 2 * (m ^ 2 * E) := by
      calc n ^ 3 = n ^ 2 * n := by ring
        _ ≤ (36 * k ^ 2 * m ^ 2) * (4 * E) := Nat.mul_le_mul h1 h4E
        _ = 144 * k ^ 2 * (m ^ 2 * E) := by ring
    have h3 : 144 * k ^ 2 * (m ^ 2 * E) ≤ 144 * (Nat.clog 2 n) ^ 3 * u ^ 2 := by
      have hk2 : k ^ 2 ≤ (Nat.clog 2 n) ^ 2 := Nat.pow_le_pow_left hk_le 2
      calc 144 * k ^ 2 * (m ^ 2 * E)
          ≤ 144 * k ^ 2 * (Nat.clog 2 n * u ^ 2) := Nat.mul_le_mul_left _ hu
        _ = 144 * k ^ 2 * Nat.clog 2 n * u ^ 2 := by ring
        _ ≤ 144 * (Nat.clog 2 n) ^ 2 * Nat.clog 2 n * u ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 144 hk2))
        _ = 144 * (Nat.clog 2 n) ^ 3 * u ^ 2 := by ring
    exact le_trans h2 h3
  have hw_nat := hscale w hlb.1
  have hs_nat := hscale (C.gateCount + 1) hlb.2
  have hn4 : 4 ≤ n := by dsimp only [n, isaLen]; omega
  exact ⟨hw_nat, hs_nat,
    real_three_halves_lb_of_nat hn4 (by decide) (by decide : 27 * 144 ≤ 63 ^ 2) hw_nat,
    real_three_halves_lb_of_nat hn4 (by decide) (by decide : 27 * 144 ≤ 63 ^ 2) hs_nat⟩

/-! ## Section 4: Formula/BP Simulation, `Parity_n` Separation, Monotone Impossibility, & §5 Resistance -/

/-- Total leaf count (constants plus literal leaves) of a `DMFormula n`. Always `≥ 1`. -/
def dmTotalLeaves {n : Nat} : DMFormula n → Nat
  | .const _ => 1
  | .lit _ _ => 1
  | .and a b => dmTotalLeaves a + dmTotalLeaves b
  | .or a b => dmTotalLeaves a + dmTotalLeaves b

/-- Every `DMFormula n` has `1 ≤ dmTotalLeaves φ`. -/
theorem dmTotalLeaves_pos {n : Nat} : ∀ φ : DMFormula n, 1 ≤ dmTotalLeaves φ
  | .const _ => le_rfl
  | .lit _ _ => le_rfl
  | .and a _ => Nat.le_trans (dmTotalLeaves_pos a) (Nat.le_add_right _ _)
  | .or a _ => Nat.le_trans (dmTotalLeaves_pos a) (Nat.le_add_right _ _)

/-- Disjoint parallel composition of two `SeqCompCircuit`s followed by one comparator gate linking
their output wires (`isOr = false` outputs `∧`, `isOr = true` outputs `∨`). -/
def combineSeqComp {n w₁ w₂ : Nat} (isOr : Bool)
    (C₁ : SeqCompCircuit n w₁) (C₂ : SeqCompCircuit n w₂) : SeqCompCircuit n (w₁ + w₂) where
  inits k := if hk : k.1 < w₁ then C₁.inits ⟨k.1, hk⟩ else C₂.inits ⟨k.1 - w₁, by omega⟩
  gates :=
    C₁.gates.map (CompGate.mapWires fun i => ⟨i.1, Nat.lt_add_right w₂ i.2⟩) ++
    C₂.gates.map (CompGate.mapWires fun j => ⟨w₁ + j.1, Nat.add_lt_add_left j.2 w₁⟩) ++
    [⟨⟨C₁.outWire.1, Nat.lt_add_right w₂ C₁.outWire.2⟩,
      ⟨w₁ + C₂.outWire.1, Nat.add_lt_add_left C₂.outWire.2 w₁⟩⟩]
  outWire := if isOr then ⟨w₁ + C₂.outWire.1, Nat.add_lt_add_left C₂.outWire.2 w₁⟩
             else ⟨C₁.outWire.1, Nat.lt_add_right w₂ C₁.outWire.2⟩

private theorem evalList_map_left_block {w₁ w₂ : Nat} (gs : List (CompGate w₁))
    (u : Fin (w₁ + w₂) → Bool) :
    (∀ i : Fin w₁,
      CompGate.evalList (gs.map (CompGate.mapWires fun k => ⟨k.1, Nat.lt_add_right w₂ k.2⟩)) u
        ⟨i.1, Nat.lt_add_right w₂ i.2⟩ =
      CompGate.evalList gs (fun k => u ⟨k.1, Nat.lt_add_right w₂ k.2⟩) i) ∧
    (∀ j : Fin w₂,
      CompGate.evalList (gs.map (CompGate.mapWires fun k => ⟨k.1, Nat.lt_add_right w₂ k.2⟩)) u
        ⟨w₁ + j.1, Nat.add_lt_add_left j.2 w₁⟩ =
      u ⟨w₁ + j.1, Nat.add_lt_add_left j.2 w₁⟩) := by
  induction gs generalizing u with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons g rest ih =>
    simp only [List.map_cons, CompGate.evalList_cons]
    let g' := g.mapWires (fun k : Fin w₁ => (⟨k.1, Nat.lt_add_right w₂ k.2⟩ : Fin (w₁ + w₂)))
    have hih := ih (g'.apply u)
    have hL : (fun k : Fin w₁ => g'.apply u ⟨k.1, Nat.lt_add_right w₂ k.2⟩) =
        g.apply (fun k => u ⟨k.1, Nat.lt_add_right w₂ k.2⟩) := by
      funext k; dsimp only [CompGate.apply, g', CompGate.mapWires]
      by_cases h1 : k = g.andWire
      · subst h1; simp
      · have h1' : (⟨k.1, Nat.lt_add_right w₂ k.2⟩ : Fin (w₁ + w₂)) ≠
            ⟨g.andWire.1, Nat.lt_add_right w₂ g.andWire.2⟩ := fun h => h1 (Fin.ext (by simpa using congrArg Fin.val h))
        by_cases h2 : k = g.orWire
        · subst h2; simp [h1, h1']
        · have h2' : (⟨k.1, Nat.lt_add_right w₂ k.2⟩ : Fin (w₁ + w₂)) ≠
              ⟨g.orWire.1, Nat.lt_add_right w₂ g.orWire.2⟩ := fun h => h2 (Fin.ext (by simpa using congrArg Fin.val h))
          simp [h1, h1', h2, h2']
    have hR : ∀ j : Fin w₂, g'.apply u ⟨w₁ + j.1, Nat.add_lt_add_left j.2 w₁⟩ =
        u ⟨w₁ + j.1, Nat.add_lt_add_left j.2 w₁⟩ := by
      intro j
      apply CompGate.apply_other
      · intro h; have := congrArg Fin.val h; dsimp [g', CompGate.mapWires] at this; omega
      · intro h; have := congrArg Fin.val h; dsimp [g', CompGate.mapWires] at this; omega
    exact ⟨fun i => by rw [hih.1 i, hL], fun j => by rw [hih.2 j, hR j]⟩

private theorem evalList_map_right_block {w₁ w₂ : Nat} (gs : List (CompGate w₂))
    (u : Fin (w₁ + w₂) → Bool) :
    (∀ i : Fin w₁,
      CompGate.evalList (gs.map (CompGate.mapWires fun k => ⟨w₁ + k.1, Nat.add_lt_add_left k.2 w₁⟩)) u
        ⟨i.1, Nat.lt_add_right w₂ i.2⟩ =
      u ⟨i.1, Nat.lt_add_right w₂ i.2⟩) ∧
    (∀ j : Fin w₂,
      CompGate.evalList (gs.map (CompGate.mapWires fun k => ⟨w₁ + k.1, Nat.add_lt_add_left k.2 w₁⟩)) u
        ⟨w₁ + j.1, Nat.add_lt_add_left j.2 w₁⟩ =
      CompGate.evalList gs (fun k => u ⟨w₁ + k.1, Nat.add_lt_add_left k.2 w₁⟩) j) := by
  induction gs generalizing u with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons g rest ih =>
    simp only [List.map_cons, CompGate.evalList_cons]
    let g' := g.mapWires (fun k : Fin w₂ => (⟨w₁ + k.1, Nat.add_lt_add_left k.2 w₁⟩ : Fin (w₁ + w₂)))
    have hih := ih (g'.apply u)
    have hL : ∀ i : Fin w₁, g'.apply u ⟨i.1, Nat.lt_add_right w₂ i.2⟩ =
        u ⟨i.1, Nat.lt_add_right w₂ i.2⟩ := by
      intro i
      apply CompGate.apply_other
      · intro h; have := congrArg Fin.val h; dsimp [g', CompGate.mapWires] at this; omega
      · intro h; have := congrArg Fin.val h; dsimp [g', CompGate.mapWires] at this; omega
    have hR : (fun k : Fin w₂ => g'.apply u ⟨w₁ + k.1, Nat.add_lt_add_left k.2 w₁⟩) =
        g.apply (fun k => u ⟨w₁ + k.1, Nat.add_lt_add_left k.2 w₁⟩) := by
      funext k; dsimp only [CompGate.apply, g', CompGate.mapWires]
      by_cases h1 : k = g.andWire
      · subst h1; simp
      · have h1' : (⟨w₁ + k.1, Nat.add_lt_add_left k.2 w₁⟩ : Fin (w₁ + w₂)) ≠
            ⟨w₁ + g.andWire.1, Nat.add_lt_add_left g.andWire.2 w₁⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; exact h1 (Fin.ext (by omega))
        by_cases h2 : k = g.orWire
        · subst h2; simp [h1, h1']
        · have h2' : (⟨w₁ + k.1, Nat.add_lt_add_left k.2 w₁⟩ : Fin (w₁ + w₂)) ≠
              ⟨w₁ + g.orWire.1, Nat.add_lt_add_left g.orWire.2 w₁⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; exact h2 (Fin.ext (by omega))
          simp [h1, h1', h2, h2']
    exact ⟨fun i => by rw [hih.1 i, hL i], fun j => by rw [hih.2 j, hR]⟩

/-- Exact evaluation of `combineSeqComp`. -/
theorem combineSeqComp_eval {n w₁ w₂ : Nat} (isOr : Bool)
    (C₁ : SeqCompCircuit n w₁) (C₂ : SeqCompCircuit n w₂) (x : Fin n → Bool) :
    (combineSeqComp isOr C₁ C₂).eval x =
      if isOr then (C₁.eval x || C₂.eval x) else (C₁.eval x && C₂.eval x) := by
  let u0 := (combineSeqComp isOr C₁ C₂).initVec x
  have hu0L : (fun i : Fin w₁ => u0 ⟨i.1, Nat.lt_add_right w₂ i.2⟩) = C₁.initVec x := by
    funext i; dsimp only [u0, SeqCompCircuit.initVec, combineSeqComp]; simp [i.2]
  have hu0R : (fun j : Fin w₂ => u0 ⟨w₁ + j.1, Nat.add_lt_add_left j.2 w₁⟩) = C₂.initVec x := by
    funext j; dsimp only [u0, SeqCompCircuit.initVec, combineSeqComp]
    have hnot : ¬ (w₁ + j.1 < w₁) := by omega
    rw [dite_eq_right hnot]; simp
  let u1 := CompGate.evalList
    (C₁.gates.map (CompGate.mapWires fun i => ⟨i.1, Nat.lt_add_right w₂ i.2⟩)) u0
  have h1 := evalList_map_left_block C₁.gates u0
  let u2 := CompGate.evalList
    (C₂.gates.map (CompGate.mapWires fun j => ⟨w₁ + j.1, Nat.add_lt_add_left j.2 w₁⟩)) u1
  have h2 := evalList_map_right_block C₂.gates u1
  have hu2_left : u2 ⟨C₁.outWire.1, Nat.lt_add_right w₂ C₁.outWire.2⟩ = C₁.eval x := by
    dsimp only [u2]
    rw [h2.1 C₁.outWire]
    dsimp only [u1]
    rw [h1.1 C₁.outWire, hu0L]; rfl
  have hu2_right : u2 ⟨w₁ + C₂.outWire.1, Nat.add_lt_add_left C₂.outWire.2 w₁⟩ = C₂.eval x := by
    dsimp only [u2]
    rw [h2.2 C₂.outWire]
    have hu1R : (fun k : Fin w₂ => u1 ⟨w₁ + k.1, Nat.add_lt_add_left k.2 w₁⟩) = C₂.initVec x := by
      funext k; dsimp only [u1]; rw [h1.2 k]; exact congrFun hu0R k
    rw [hu1R]; rfl
  have hne : (⟨C₁.outWire.1, Nat.lt_add_right w₂ C₁.outWire.2⟩ : Fin (w₁ + w₂)) ≠
      ⟨w₁ + C₂.outWire.1, Nat.add_lt_add_left C₂.outWire.2 w₁⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  let glast : CompGate (w₁ + w₂) :=
    ⟨⟨C₁.outWire.1, Nat.lt_add_right w₂ C₁.outWire.2⟩,
     ⟨w₁ + C₂.outWire.1, Nat.add_lt_add_left C₂.outWire.2 w₁⟩⟩
  have hev_eq : (combineSeqComp isOr C₁ C₂).evalVec x = glast.apply u2 := by
    dsimp only [SeqCompCircuit.evalVec, u2, u1, u0]
    conv_lhs =>
      arg 1
      dsimp only [combineSeqComp]
    simp only [CompGate.evalList_append, CompGate.evalList_cons, CompGate.evalList_nil, glast]
  dsimp only [SeqCompCircuit.eval]
  rw [hev_eq]
  cases isOr
  · dsimp only [combineSeqComp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change glast.apply u2 glast.andWire = _
    rw [CompGate.apply_andWire]
    exact congrArg₂ (· && ·) hu2_left hu2_right
  · dsimp only [combineSeqComp]
    simp only [↓reduceIte]
    change glast.apply u2 glast.orWire = _
    rw [CompGate.apply_orWire _ hne]
    exact congrArg₂ (· || ·) hu2_left hu2_right

/-- Compiles any De Morgan formula `φ : DMFormula n` into an exact comparator circuit with
`dmTotalLeaves φ` wires and `dmTotalLeaves φ - 1` gates. -/
def dmFormulaToCompCircuit {n : Nat} : (φ : DMFormula n) → SeqCompCircuit n (dmTotalLeaves φ)
  | .const b => { inits := fun _ => .const b, gates := [], outWire := ⟨0, Nat.zero_lt_one⟩ }
  | .lit i pos =>
    { inits := fun _ => if pos then .pos i else .neg i, gates := [], outWire := ⟨0, Nat.zero_lt_one⟩ }
  | .and a b => combineSeqComp false (dmFormulaToCompCircuit a) (dmFormulaToCompCircuit b)
  | .or a b => combineSeqComp true (dmFormulaToCompCircuit a) (dmFormulaToCompCircuit b)

/-- Exact semantic preservation and gate count `dmTotalLeaves φ - 1` for `dmFormulaToCompCircuit`. -/
theorem dmFormulaToCompCircuit_spec {n : Nat} :
    ∀ φ : DMFormula n,
      (dmFormulaToCompCircuit φ).gateCount = dmTotalLeaves φ - 1 ∧
      ∀ x : Fin n → Bool, (dmFormulaToCompCircuit φ).eval x = φ.eval x
  | .const _ => ⟨rfl, fun _ => rfl⟩
  | .lit _ pos => ⟨rfl, fun _ => by cases pos <;> rfl⟩
  | .and a b => by
    have ⟨hga, hea⟩ := dmFormulaToCompCircuit_spec a
    have ⟨hgb, heb⟩ := dmFormulaToCompCircuit_spec b
    have hpa := dmTotalLeaves_pos a
    have hpb := dmTotalLeaves_pos b
    refine ⟨?_, fun x => ?_⟩
    · dsimp only [dmFormulaToCompCircuit, combineSeqComp, SeqCompCircuit.gateCount, dmTotalLeaves]
      simp only [List.length_append, List.length_map, List.length_singleton]
      dsimp only [SeqCompCircuit.gateCount] at hga hgb
      omega
    · dsimp only [dmFormulaToCompCircuit, DMFormula.eval, dmTotalLeaves]
      rw [combineSeqComp_eval false, hea x, heb x]
      simp only [Bool.false_eq_true, ↓reduceIte]
  | .or a b => by
    have ⟨hga, hea⟩ := dmFormulaToCompCircuit_spec a
    have ⟨hgb, heb⟩ := dmFormulaToCompCircuit_spec b
    have hpa := dmTotalLeaves_pos a
    have hpb := dmTotalLeaves_pos b
    refine ⟨?_, fun x => ?_⟩
    · dsimp only [dmFormulaToCompCircuit, combineSeqComp, SeqCompCircuit.gateCount, dmTotalLeaves]
      simp only [List.length_append, List.length_map, List.length_singleton]
      dsimp only [SeqCompCircuit.gateCount] at hga hgb
      omega
    · dsimp only [dmFormulaToCompCircuit, DMFormula.eval, dmTotalLeaves]
      rw [combineSeqComp_eval true, hea x, heb x]
      simp only [↓reduceIte]

/-! ### Linear-Size `O(n)` Non-Monotone Comparator Circuit for `Parity_n` vs. `Ω(n²)` Formulas -/

/-- `n`-variable Boolean Parity function (`x_0 ⊕ x_1 ⊕ ... ⊕ x_{n-1}`). -/
def parityFn (n : Nat) (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i)) false

/-- 4-gate dual-rail XOR gadget on wires `(p0, n0, p1, n1)` (GR '20 Fig. 1 right):
maps `(a, ¬a, b, ¬b) ↦ (0, ¬(a ⊕ b), a ⊕ b, 1)`. -/
def dualRailXorGates {w : Nat} (p0 n0 p1 n1 : Fin w) : List (CompGate w) :=
  [⟨p0, p1⟩, ⟨n0, n1⟩, ⟨p0, n0⟩, ⟨p1, n1⟩]

/-- Exact verification of the 4-gate dual-rail XOR gadget on four pairwise distinct wires. -/
theorem evalList_dualRailXor {w : Nat} {p0 n0 p1 n1 : Fin w}
    (h1 : p0 ≠ n0) (h2 : p0 ≠ p1) (h3 : p0 ≠ n1) (h4 : n0 ≠ p1) (h5 : n0 ≠ n1) (h6 : p1 ≠ n1)
    (v : Fin w → Bool) (a b : Bool)
    (hp0 : v p0 = a) (hn0 : v n0 = !a) (hp1 : v p1 = b) (hn1 : v n1 = !b) :
    let u := CompGate.evalList (dualRailXorGates p0 n0 p1 n1) v
    u p1 = xor a b ∧ u n0 = !(xor a b) ∧
    ∀ k : Fin w, k ≠ p0 → k ≠ n0 → k ≠ p1 → k ≠ n1 → u k = v k := by
  dsimp only [dualRailXorGates, CompGate.evalList_cons, CompGate.evalList_nil]
  refine ⟨?_, ?_, fun k hk1 hk2 hk3 hk4 => ?_⟩
  · simp only [CompGate.apply, h4, h6, h1.symm, h2.symm, h3.symm, h4.symm,
      h5.symm, h6.symm, ↓reduceIte, hp0, hn0, hp1, hn1]
    cases a <;> cases b <;> decide
  · simp only [CompGate.apply, h1, h3, h4, h5, h1.symm, h3.symm, h6.symm,
      ↓reduceIte, hp0, hn0, hp1, hn1]
    cases a <;> cases b <;> decide
  · simp only [CompGate.apply, hk1, hk2, hk3, hk4, ↓reduceIte]

/-- Explicit `2 * n`-wire, `4 * (n - 1)`-gate non-monotone comparator circuit for `Parity_n`
(`n ≥ 1`, GR '20 Figure 1 right): wires `2*i` hold `x_i`, wires `2*i + 1` hold `¬x_i`. At step `i`,
wire `2*i` carries the running parity `acc`, wire `1` carries `¬acc`, and `dualRailXorGates`
produces `acc ⊕ x_{i+1}` on wire `2*(i+1)` and `¬(acc ⊕ x_{i+1})` back on wire `1`. -/
def parityCompCircuit (n : Nat) (hn : 1 ≤ n) : SeqCompCircuit n (2 * n) where
  inits k := if k.1 % 2 = 0 then .pos ⟨k.1 / 2, by omega⟩ else .neg ⟨k.1 / 2, by omega⟩
  gates :=
    (List.range (n - 1)).flatMap fun i =>
      if hi : i + 1 < n then
        dualRailXorGates ⟨2 * i, by omega⟩ ⟨1, by omega⟩
          ⟨2 * (i + 1), by omega⟩ ⟨2 * (i + 1) + 1, by omega⟩
      else []
  outWire := ⟨2 * (n - 1), by omega⟩

/-- Exact gate count `4 * (n - 1)` of `parityCompCircuit n hn`. -/
theorem parityCompCircuit_gateCount (n : Nat) (hn : 1 ≤ n) :
    (parityCompCircuit n hn).gateCount = 4 * (n - 1) := by
  dsimp only [SeqCompCircuit.gateCount, parityCompCircuit]
  rw [List.length_flatMap]
  have hmap : ((List.range (n - 1)).map fun i =>
      (if hi : i + 1 < n then
        dualRailXorGates (⟨2 * i, by omega⟩ : Fin (2 * n)) ⟨1, by omega⟩
          ⟨2 * (i + 1), by omega⟩ ⟨2 * (i + 1) + 1, by omega⟩
      else []).length) = List.replicate (n - 1) 4 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      have hlt : i + 1 < n := by omega
      rw [dite_eq_left hlt]; rfl
  rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- `parityCompCircuit n hn` computes `parityFn n x` identically for every `x : Fin n → Bool`. -/
theorem parityCompCircuit_eval (n : Nat) (hn : 1 ≤ n) (x : Fin n → Bool) :
    (parityCompCircuit n hn).eval x = parityFn n x := by
  have hinv : ∀ (m : Nat) (hm : m < n),
      let gs := (List.range m).flatMap fun i =>
        if hi : i + 1 < n then
          dualRailXorGates (⟨2 * i, by omega⟩ : Fin (2 * n)) ⟨1, by omega⟩
            ⟨2 * (i + 1), by omega⟩ ⟨2 * (i + 1) + 1, by omega⟩
        else []
      let u := CompGate.evalList gs ((parityCompCircuit n hn).initVec x)
      let p := ((List.finRange n).take (m + 1)).foldl (fun acc i => xor acc (x i)) false
      u ⟨2 * m, by omega⟩ = p ∧
      u ⟨1, by omega⟩ = !p ∧
      (∀ k : Fin (2 * n), 2 * (m + 1) ≤ k.1 → u k = (parityCompCircuit n hn).initVec x k) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0_lt : 0 < (List.finRange n).length := by simp; omega
      have htake1 : (List.finRange n).take 1 = [⟨0, hm⟩] := by
        rw [List.take_succ_eq_append_getElem h0_lt, List.take_zero, List.nil_append,
          List.getElem_finRange]
        rfl
      refine ⟨?_, ?_, fun _ _ => rfl⟩
      · simp [htake1, SeqCompCircuit.initVec, parityCompCircuit, WireLabel.eval]
      · simp [htake1, SeqCompCircuit.initVec, parityCompCircuit, WireLabel.eval]
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      have hfm : ((List.range (m + 1)).flatMap fun i =>
          if hi : i + 1 < n then
            dualRailXorGates (⟨2 * i, by omega⟩ : Fin (2 * n)) ⟨1, by omega⟩
              ⟨2 * (i + 1), by omega⟩ ⟨2 * (i + 1) + 1, by omega⟩
          else []) =
        ((List.range m).flatMap fun i =>
          if hi : i + 1 < n then
            dualRailXorGates (⟨2 * i, by omega⟩ : Fin (2 * n)) ⟨1, by omega⟩
              ⟨2 * (i + 1), by omega⟩ ⟨2 * (i + 1) + 1, by omega⟩
          else []) ++
        dualRailXorGates (⟨2 * m, by omega⟩ : Fin (2 * n)) ⟨1, by omega⟩
          ⟨2 * (m + 1), by omega⟩ ⟨2 * (m + 1) + 1, by omega⟩ := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, dite_eq_left hm]
      rw [hfm, CompGate.evalList_append]
      have htake_succ : ((List.finRange n).take (m + 2)).foldl (fun acc i => xor acc (x i)) false =
          xor (((List.finRange n).take (m + 1)).foldl (fun acc i => xor acc (x i)) false)
            (x ⟨m + 1, hm⟩) := by
        have hm1_lt : m + 1 < (List.finRange n).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hm1_lt, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, List.getElem_finRange]
        rfl
      rw [htake_succ]
      set u0 := CompGate.evalList ((List.range m).flatMap fun i =>
          if hi : i + 1 < n then
            dualRailXorGates (⟨2 * i, by omega⟩ : Fin (2 * n)) ⟨1, by omega⟩
              ⟨2 * (i + 1), by omega⟩ ⟨2 * (i + 1) + 1, by omega⟩
          else []) ((parityCompCircuit n hn).initVec x)
      have hp1 : u0 ⟨2 * (m + 1), by omega⟩ = x ⟨m + 1, hm⟩ := by
        rw [hprev.2.2 ⟨2 * (m + 1), by omega⟩ le_rfl]
        dsimp only [SeqCompCircuit.initVec, parityCompCircuit]
        have hmod : (2 * (m + 1)) % 2 = 0 := by omega
        have hdiv : (2 * (m + 1)) / 2 = m + 1 := by omega
        simp only [hmod, ↓reduceIte, WireLabel.eval]
        congr 1; exact Fin.ext hdiv
      have hn1 : u0 ⟨2 * (m + 1) + 1, by omega⟩ = !(x ⟨m + 1, hm⟩) := by
        rw [hprev.2.2 ⟨2 * (m + 1) + 1, by omega⟩ (by show 2 * (m + 1) ≤ 2 * (m + 1) + 1; omega)]
        dsimp only [SeqCompCircuit.initVec, parityCompCircuit]
        have hmod : (2 * (m + 1) + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * (m + 1) + 1) / 2 = m + 1 := by omega
        simp only [hmod, ↓reduceIte, WireLabel.eval]
        congr 2; exact Fin.ext hdiv
      have hne1 : (⟨2 * m, by omega⟩ : Fin (2 * n)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨2 * m, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * (m + 1), by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne3 : (⟨2 * m, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * (m + 1) + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne4 : (⟨1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * (m + 1), by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne5 : (⟨1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * (m + 1) + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne6 : (⟨2 * (m + 1), by omega⟩ : Fin (2 * n)) ≠ ⟨2 * (m + 1) + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hstep := evalList_dualRailXor hne1 hne2 hne3 hne4 hne5 hne6 u0
        (((List.finRange n).take (m + 1)).foldl (fun acc i => xor acc (x i)) false)
        (x ⟨m + 1, hm⟩) hprev.1 hprev.2.1 hp1 hn1
      refine ⟨hstep.1, hstep.2.1, fun k hk => ?_⟩
      have hk1 : k ≠ ⟨2 * m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hk2 : k ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hk3 : k ≠ ⟨2 * (m + 1), by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hk4 : k ≠ ⟨2 * (m + 1) + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [hstep.2.2 k hk1 hk2 hk3 hk4, hprev.2.2 k (by omega)]
  have hfull := (hinv (n - 1) (by omega)).1
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub, List.take_of_length_le (by simp)] at hfull
  exact hfull

/-- Kernel-checked choice-free witness: `parityCompCircuit 3` has `6` wires and `8` gates and
agrees with `a ⊕ b ⊕ c` on all `8` Boolean inputs. -/
theorem parity_three_witness :
    (parityCompCircuit 3 (by decide)).gateCount = 8 ∧
    ∀ a b c : Bool,
      (parityCompCircuit 3 (by decide)).eval
        (fun i => if i.1 = 0 then a else if i.1 = 1 then b else c) = xor (xor a b) c := by
  decide

/-- Flipping any single bit `i : Fin n` complements `parityFn n x`. -/
theorem parityFn_flipBit {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    parityFn n (flipBit x i) = !(parityFn n x) := by
  have hfold_init : ∀ (f : Fin n → Bool) (l : List (Fin n)) (b : Bool),
      l.foldl (fun acc a => xor acc (f a)) b = xor b (l.foldl (fun acc a => xor acc (f a)) false) := by
    intro f l
    induction l with
    | nil => intro b; simp
    | cons a rest ih =>
      intro b
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor b (f a)), ih (f a), Bool.xor_assoc]
  dsimp only [parityFn]
  have hgen : ∀ (l : List (Fin n)), l.Nodup →
      l.foldl (fun acc j => xor acc (flipBit x i j)) false =
      if i ∈ l then !(l.foldl (fun acc j => xor acc (x j)) false)
      else l.foldl (fun acc j => xor acc (x j)) false := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hnd
      have ⟨hanot, hnd_rest⟩ := List.nodup_cons.mp hnd
      simp only [List.foldl_cons, Bool.false_xor]
      rw [hfold_init (flipBit x i) rest, hfold_init x rest, ih hnd_rest]
      by_cases hia : i = a
      · subst hia
        simp only [List.mem_cons, true_or, ↓reduceIte, hanot, flipBit_self]
        cases x i <;> cases rest.foldl (fun acc j => xor acc (x j)) false <;> decide
      · have hfb : flipBit x i a = x a := flipBit_of_ne x (Ne.symm hia)
        rw [hfb]
        by_cases hm : i ∈ rest
        · simp only [List.mem_cons, hia, false_or, hm, ↓reduceIte]
          cases x a <;> cases rest.foldl (fun acc j => xor acc (x j)) false <;> decide
        · simp [hia, hm]
  simp only [hgen (List.finRange n) (List.nodup_finRange n), List.mem_finRange, ↓reduceIte]

/-- **Khrapchenko Quadratic Formula Lower Bound for `Parity_n`:**
For every `n ≥ 1`, `n ^ 2 ≤ minLeafSize (parityFn n)` (derived directly via
`DeMorganGeneralizedKhrapchenkoCore.classicalKhrapchenko_le_minLeafSize`). -/
theorem parity_khrapchenko_lb {n : Nat} (hn : 1 ≤ n) :
    n ^ 2 ≤ minLeafSize (parityFn n) := by
  let A : Finset (Fin n → Bool) := Finset.univ.filter fun x => parityFn n x = true
  let B : Finset (Fin n → Bool) := Finset.univ.filter fun x => parityFn n x = false
  have hAB_card : A.card = B.card := by
    refine Finset.card_bij (fun x _ => flipBit x ⟨0, hn⟩) ?_ ?_ ?_
    · intro x hx
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [parityFn_flipBit, hx]; rfl
    · intro x₁ _ x₂ _ heq
      have h1 : flipBit (flipBit x₁ ⟨0, hn⟩) ⟨0, hn⟩ = x₁ := by
        funext j; by_cases hj : j = ⟨0, hn⟩
        · subst hj; simp [flipBit_self]
        · simp [flipBit_of_ne _ hj]
      have h2 : flipBit (flipBit x₂ ⟨0, hn⟩) ⟨0, hn⟩ = x₂ := by
        funext j; by_cases hj : j = ⟨0, hn⟩
        · subst hj; simp [flipBit_self]
        · simp [flipBit_of_ne _ hj]
      rw [← h1, ← h2, heq]
    · intro y hy
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨flipBit y ⟨0, hn⟩, ?_, ?_⟩
      · rw [parityFn_flipBit, hy]; rfl
      · funext j; by_cases hj : j = ⟨0, hn⟩
        · subst hj; simp [flipBit_self]
        · simp [flipBit_of_ne _ hj]
  have hsum_card : A.card + B.card = 2 ^ n := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have hunion : A ∪ B = Finset.univ := by
      ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      cases parityFn n x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hA_pos : 0 < A.card := by
    have h2 : 2 ≤ 2 ^ n := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hn; simpa using this
    omega
  -- Inject `A × Fin n` into `khrapchenkoPairs A B` via `(a, i) ↦ (a, flipBit a i)`.
  let fpair : (Fin n → Bool) × Fin n → (Fin n → Bool) × (Fin n → Bool) :=
    fun p => (p.1, flipBit p.1 p.2)
  have hsub : (A ×ˢ (Finset.univ : Finset (Fin n))).image fpair ⊆ khrapchenkoPairs A B := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨a, i⟩, hai, rfl⟩
    have ha : a ∈ A := (Finset.mem_product.mp hai).1
    have haT : parityFn n a = true := (Finset.mem_filter.mp ha).2
    have hb : flipBit a i ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [parityFn_flipBit, haT]; rfl
    have hdist : DeMorganGeneralizedKhrapchenkoCore.hammingDist a (flipBit a i) = 1 :=
      (hammingDist_eq_one_iff a (flipBit a i)).mpr ⟨i, rfl⟩
    simp only [khrapchenkoPairs, Finset.mem_filter, Finset.mem_product, fpair]
    exact ⟨⟨ha, hb⟩, hdist⟩
  have hinj : Set.InjOn fpair ((A ×ˢ (Finset.univ : Finset (Fin n)) : Finset _) : Set _) := by
    intro ⟨a₁, i₁⟩ _ ⟨a₂, i₂⟩ _ heq
    have ha : a₁ = a₂ := congrArg Prod.fst heq
    subst ha
    have hfb : flipBit a₁ i₁ = flipBit a₁ i₂ := congrArg Prod.snd heq
    have hi : i₁ = i₂ := by
      by_contra hne
      have hpt := congrFun hfb i₁
      rw [flipBit_self, flipBit_of_ne a₁ hne] at hpt
      cases h : a₁ i₁ <;> rw [h] at hpt <;> exact Bool.noConfusion hpt
    exact Prod.ext rfl hi
  have hkp_ge : A.card * n ≤ (khrapchenkoPairs A B).card := by
    calc A.card * n
        = (A ×ˢ (Finset.univ : Finset (Fin n))).card := by rw [Finset.card_product, Finset.card_fin]
      _ = ((A ×ˢ (Finset.univ : Finset (Fin n))).image fpair).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (khrapchenkoPairs A B).card := Finset.card_le_card hsub
  have hkh := classicalKhrapchenko_le_minLeafSize (parityFn n) A B
    (fun a ha => (Finset.mem_filter.mp ha).2)
    (fun b hb => (Finset.mem_filter.mp hb).2)
  have hA_r : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_pos
  have hkp_r : ((A.card : ℝ) * (n : ℝ)) ≤ ((khrapchenkoPairs A B).card : ℝ) := by
    exact_mod_cast hkp_ge
  have hsq_r : ((A.card : ℝ) * (n : ℝ)) ^ 2 ≤ ((minLeafSize (parityFn n) : ℝ)) * (A.card : ℝ) ^ 2 := by
    calc ((A.card : ℝ) * (n : ℝ)) ^ 2
        ≤ ((khrapchenkoPairs A B).card : ℝ) ^ 2 := by gcongr
      _ ≤ (minLeafSize (parityFn n) : ℝ) * (A.card : ℝ) * (B.card : ℝ) := hkh
      _ = (minLeafSize (parityFn n) : ℝ) * (A.card : ℝ) ^ 2 := by rw [hAB_card]; ring
  have hreal : (n : ℝ) ^ 2 ≤ (minLeafSize (parityFn n) : ℝ) := by
    nlinarith [sq_pos_of_pos hA_r]
  exact_mod_cast hreal

/-- **Unconditional `O(n)` vs. `Ω(n²)` Comparator-vs-Formula Separation (`Gál–Robere '20` §1):**
For every `n ≥ 1`, `Parity_n` has a live `CompCircuit` of `2 * n` wires and `≤ 4 * (n - 1)` gates,
whereas every De Morgan formula computing `Parity_n` requires at least `n ^ 2` leaves. -/
theorem parity_formula_vs_comparator_separation {n : Nat} (hn : 1 ≤ n) :
    (∃ C : CompCircuit,
      C.WellFormed ∧ C.varCount = n ∧ C.numWires = 2 * n ∧ C.gateCount ≤ 4 * (n - 1) ∧
      ∀ x : Fin n → Bool, C.eval (finToWord x) = parityFn n x) ∧
    n ^ 2 ≤ minLeafSize (parityFn n) := by
  let Cseq := parityCompCircuit n hn
  have hsp := Cseq.toCompCircuit_spec
  refine ⟨⟨Cseq.toCompCircuit, hsp.1, hsp.2.1, hsp.2.2.1, ?_, fun x => ?_⟩,
    parity_khrapchenko_lb hn⟩
  · exact le_trans hsp.2.2.2.1 (le_of_eq (parityCompCircuit_gateCount n hn))
  · exact (hsp.2.2.2.2 x).trans (parityCompCircuit_eval n hn x)

/-! ### Linear-Size Simulation of Deterministic Branching Programs (`Gál–Robere '20` §1) -/

/-- Acyclic deterministic branching program on `n` Boolean inputs with `S ≥ 2` topologically
ordered nodes (`0` = start, `S - 2` = reject sink, `S - 1` = accept sink, internal nodes `< S - 2`
branching strictly forward). -/
structure DetBP (n S : Nat) where
  -- At least two sink nodes (`S - 2` reject, `S - 1` accept).
  hS : 2 ≤ S
  -- Input variable queried at each internal node `u < S - 2`.
  varIdx : Fin (S - 2) → Fin n
  -- Target node when queried bit is `false` (strictly forward).
  next0 : Fin (S - 2) → Fin S
  -- Target node when queried bit is `true` (strictly forward).
  next1 : Fin (S - 2) → Fin S
  -- Acyclicity: `next0 u` is strictly greater than `u`.
  next0_gt : ∀ u : Fin (S - 2), u.1 < (next0 u).1
  -- Acyclicity: `next1 u` is strictly greater than `u`.
  next1_gt : ∀ u : Fin (S - 2), u.1 < (next1 u).1

namespace DetBP

/-- Advances the unique active token of `B` on input `x` past all internal nodes `< m`. -/
def advanceTo {n S : Nat} (B : DetBP n S) (x : Fin n → Bool) : Nat → Fin S
  | 0 => ⟨0, by have := B.hS; omega⟩
  | m + 1 =>
    let c := B.advanceTo x m
    if hc : c.1 = m ∧ m < S - 2 then
      if x (B.varIdx ⟨m, hc.2⟩) then B.next1 ⟨m, hc.2⟩ else B.next0 ⟨m, hc.2⟩
    else c

/-- After `m ≤ S - 2` steps, the active node index satisfies `m ≤ (B.advanceTo x m).1`. -/
theorem advanceTo_ge {n S : Nat} (B : DetBP n S) (x : Fin n → Bool) :
    ∀ m : Nat, m ≤ S - 2 → m ≤ (B.advanceTo x m).1
  | 0, _ => Nat.zero_le _
  | m + 1, hm => by
    have hprev := B.advanceTo_ge x m (by omega)
    dsimp only [advanceTo]
    by_cases hc : (B.advanceTo x m).1 = m ∧ m < S - 2
    · rw [dite_eq_left hc]
      split_ifs
      · exact B.next1_gt ⟨m, hc.2⟩
      · exact B.next0_gt ⟨m, hc.2⟩
    · rw [dite_eq_right hc]
      omega

/-- Boolean output of `DetBP` `B` on input `x`: `true` iff the active token reaches accept sink
`S - 1` after processing all `S - 2` internal nodes. -/
def eval {n S : Nat} (B : DetBP n S) (x : Fin n → Bool) : Bool :=
  decide ((B.advanceTo x (S - 2)).1 = S - 1)

/-- 4-gate demux-and-merge gadget for one internal BP node `u`:
splits reachability bit `r_u` into `(r_u ∧ ¬x_i, r_u ∧ x_i)` using literal pair `(¬x_i, x_i)` and
OR-merges into `next0 u` and `next1 u`. -/
def nodeGates {n S : Nat} (B : DetBP n S) (u : Fin (S - 2)) : List (CompGate (3 * S)) :=
  let hS := B.hS
  let wU : Fin (3 * S) := ⟨u.1, by omega⟩
  let wNeg : Fin (3 * S) := ⟨S + 2 * u.1, by omega⟩
  let wPos : Fin (3 * S) := ⟨S + 2 * u.1 + 1, by omega⟩
  let w0 : Fin (3 * S) := ⟨(B.next0 u).1, by have := (B.next0 u).2; omega⟩
  let w1 : Fin (3 * S) := ⟨(B.next1 u).1, by have := (B.next1 u).2; omega⟩
  [⟨wU, wNeg⟩, ⟨wNeg, wPos⟩, ⟨wU, w0⟩, ⟨wNeg, w1⟩]

/-- Compiles any acyclic `DetBP n S` into a `3 * S`-wire, `4 * (S - 2)`-gate non-monotone
comparator circuit (`Gál–Robere '20` §1). -/
def toCompCircuit {n S : Nat} (B : DetBP n S) : SeqCompCircuit n (3 * S) where
  inits k :=
    if k.1 = 0 then .const true
    else if k.1 < S then .const false
    else
      let idx := (k.1 - S) / 2
      if hidx : idx < S - 2 then
        if (k.1 - S) % 2 = 0 then .neg (B.varIdx ⟨idx, hidx⟩) else .pos (B.varIdx ⟨idx, hidx⟩)
      else .const false
  gates := (List.finRange (S - 2)).flatMap B.nodeGates
  outWire := ⟨S - 1, by have := B.hS; omega⟩

/-- Exact gate count `4 * (S - 2)` of `B.toCompCircuit`. -/
theorem toCompCircuit_gateCount {n S : Nat} (B : DetBP n S) :
    B.toCompCircuit.gateCount = 4 * (S - 2) := by
  dsimp only [SeqCompCircuit.gateCount, toCompCircuit]
  rw [List.length_flatMap]
  have hmap : ((List.finRange (S - 2)).map fun u => (B.nodeGates u).length) =
      List.replicate (S - 2) 4 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp [nodeGates]
  rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- Exact simulation theorem (`Gál–Robere '20` §1): every acyclic deterministic branching program
`B : DetBP n S` is simulated identically by `B.toCompCircuit` using `3 * S` wires and
`4 * (S - 2)` comparator gates. -/
theorem toCompCircuit_eval {n S : Nat} (B : DetBP n S) (x : Fin n → Bool) :
    B.toCompCircuit.eval x = B.eval x := by
  have hS := B.hS
  have hinv : ∀ (m : Nat) (hm : m ≤ S - 2),
      let u := CompGate.evalList (((List.finRange (S - 2)).take m).flatMap B.nodeGates)
        (B.toCompCircuit.initVec x)
      (∀ v : Fin S, m ≤ v.1 → u ⟨v.1, by have := v.2; omega⟩ = decide (v = B.advanceTo x m)) ∧
      (∀ k : Fin (3 * S), S + 2 * m ≤ k.1 → u k = B.toCompCircuit.initVec x k) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun v _ => ?_, fun _ _ => rfl⟩
      simp only [List.take_zero, List.flatMap_nil, CompGate.evalList_nil,
        SeqCompCircuit.initVec, toCompCircuit, advanceTo]
      by_cases hv0 : v.1 = 0
      · have hvf : v = ⟨0, by omega⟩ := Fin.ext hv0
        simp [hvf, WireLabel.eval]
      · have hne : v ≠ ⟨0, by omega⟩ := fun h => hv0 (congrArg Fin.val h)
        simp [hv0, v.2, hne, WireLabel.eval]
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hm_lt : m < (List.finRange (S - 2)).length := by simp; omega
      have htake : ((List.finRange (S - 2)).take (m + 1)).flatMap B.nodeGates =
          ((List.finRange (S - 2)).take m).flatMap B.nodeGates ++ B.nodeGates ⟨m, by omega⟩ := by
        rw [List.take_succ_eq_append_getElem hm_lt, List.flatMap_append, List.flatMap_singleton,
          List.getElem_finRange]
        rfl
      dsimp only at hprev ⊢
      rw [htake, CompGate.evalList_append]
      set u0 := CompGate.evalList (((List.finRange (S - 2)).take m).flatMap B.nodeGates)
        (B.toCompCircuit.initVec x)
      let uNode : Fin (S - 2) := ⟨m, by omega⟩
      let wU : Fin (3 * S) := ⟨m, by omega⟩
      let wNeg : Fin (3 * S) := ⟨S + 2 * m, by omega⟩
      let wPos : Fin (3 * S) := ⟨S + 2 * m + 1, by omega⟩
      let w0 : Fin (3 * S) := ⟨(B.next0 uNode).1, by have := (B.next0 uNode).2; omega⟩
      let w1 : Fin (3 * S) := ⟨(B.next1 uNode).1, by have := (B.next1 uNode).2; omega⟩
      have h_wNeg : u0 wNeg = !(x (B.varIdx uNode)) := by
        rw [hprev.2 wNeg le_rfl]
        dsimp only [SeqCompCircuit.initVec, toCompCircuit, wNeg]
        have h1 : ¬ (S + 2 * m = 0) := by omega
        have h2 : ¬ (S + 2 * m < S) := by omega
        have hsub : S + 2 * m - S = 2 * m := by omega
        have hdiv : (S + 2 * m - S) / 2 = m := by omega
        have hmod : (S + 2 * m - S) % 2 = 0 := by omega
        have hlt : (S + 2 * m - S) / 2 < S - 2 := by omega
        simp only [h1, h2, hlt, hmod, ↓reduceIte, ↓reduceDIte, WireLabel.eval]
        exact congrArg (fun idx => !(x (B.varIdx idx))) (Fin.ext hdiv)
      have h_wPos : u0 wPos = x (B.varIdx uNode) := by
        rw [hprev.2 wPos (by show S + 2 * m ≤ S + 2 * m + 1; omega)]
        dsimp only [SeqCompCircuit.initVec, toCompCircuit, wPos]
        have h1 : ¬ (S + 2 * m + 1 = 0) := by omega
        have h2 : ¬ (S + 2 * m + 1 < S) := by omega
        have hdiv : (S + 2 * m + 1 - S) / 2 = m := by omega
        have hmod : (S + 2 * m + 1 - S) % 2 ≠ 0 := by omega
        have hlt : (S + 2 * m + 1 - S) / 2 < S - 2 := by omega
        simp only [h1, h2, hlt, hmod, ↓reduceIte, ↓reduceDIte, WireLabel.eval]
        exact congrArg (fun idx => x (B.varIdx idx)) (Fin.ext hdiv)
      have hgt0 : m < (B.next0 uNode).1 := B.next0_gt uNode
      have hgt1 : m < (B.next1 uNode).1 := B.next1_gt uNode
      have hne_UN : wU ≠ wNeg := fun h => by have := congrArg Fin.val h; dsimp [wU, wNeg] at this; omega
      have hne_UP : wU ≠ wPos := fun h => by have := congrArg Fin.val h; dsimp [wU, wPos] at this; omega
      have hne_NP : wNeg ≠ wPos := fun h => by have := congrArg Fin.val h; dsimp [wNeg, wPos] at this; omega
      have hne_U0 : wU ≠ w0 := fun h => by have := congrArg Fin.val h; dsimp [wU, w0] at this; omega
      have hne_U1 : wU ≠ w1 := fun h => by have := congrArg Fin.val h; dsimp [wU, w1] at this; omega
      have hne_N0 : wNeg ≠ w0 := fun h => by
        have hv := congrArg Fin.val h; have h2 := (B.next0 uNode).2; dsimp [wNeg, w0] at hv; omega
      have hne_N1 : wNeg ≠ w1 := fun h => by
        have hv := congrArg Fin.val h; have h2 := (B.next1 uNode).2; dsimp [wNeg, w1] at hv; omega
      have hne_P0 : wPos ≠ w0 := fun h => by
        have hv := congrArg Fin.val h; have h2 := (B.next0 uNode).2; dsimp [wPos, w0] at hv; omega
      have hne_P1 : wPos ≠ w1 := fun h => by
        have hv := congrArg Fin.val h; have h2 := (B.next1 uNode).2; dsimp [wPos, w1] at hv; omega
      -- Compute after the 2 demux gates `⟨wU, wNeg⟩, ⟨wNeg, wPos⟩`:
      let g1 : CompGate (3 * S) := ⟨wU, wNeg⟩
      let g2 : CompGate (3 * S) := ⟨wNeg, wPos⟩
      let g3 : CompGate (3 * S) := ⟨wU, w0⟩
      let g4 : CompGate (3 * S) := ⟨wNeg, w1⟩
      have hng : B.nodeGates uNode = [g1, g2, g3, g4] := rfl
      rw [hng]
      simp only [CompGate.evalList_cons, CompGate.evalList_nil]
      set r := u0 wU
      set b := x (B.varIdx uNode)
      set u2 := g2.apply (g1.apply u0)
      have hu2_U : u2 wU = (r && !b) := by
        dsimp only [u2, g2, g1, CompGate.apply]
        simp only [hne_UN, hne_UP, ↓reduceIte, h_wNeg]
        rfl
      have hu2_N : u2 wNeg = (r && b) := by
        dsimp only [u2, g2, g1, CompGate.apply]
        simp only [hne_UN.symm, hne_UP.symm, hne_NP.symm, ↓reduceIte, h_wNeg, h_wPos]
        change ((r || !b) && b) = (r && b)
        cases r <;> cases b <;> rfl
      have hu2_other : ∀ k : Fin (3 * S), k ≠ wU → k ≠ wNeg → k ≠ wPos → u2 k = u0 k := by
        intro k hk1 hk2 hk3
        dsimp only [u2, g2, g1]
        rw [CompGate.apply_other _ _ hk2 hk3, CompGate.apply_other _ _ hk1 hk2]
      have hr_eq : r = decide ((⟨m, by omega⟩ : Fin S) = B.advanceTo x m) :=
        hprev.1 ⟨m, by omega⟩ le_rfl
      refine ⟨fun v hv => ?_, fun k hk => ?_⟩
      · let wV : Fin (3 * S) := ⟨v.1, by have := v.2; omega⟩
        have hwV_U : wV ≠ wU := fun h => by
          have hv' := congrArg Fin.val h; dsimp [wV, wU] at hv'; omega
        have hwV_N : wV ≠ wNeg := fun h => by
          have hv' := congrArg Fin.val h; have h2 := v.2; dsimp [wV, wNeg] at hv'; omega
        have hwV_P : wV ≠ wPos := fun h => by
          have hv' := congrArg Fin.val h; have h2 := v.2; dsimp [wV, wPos] at hv'; omega
        let u3 := g3.apply u2
        have hu3_N : u3 wNeg = (r && b) := by
          dsimp only [u3]
          rw [CompGate.apply_other g3 u2 hne_UN.symm hne_N0, hu2_N]
        have hu2_V : u2 wV = decide (v = B.advanceTo x m) := by
          rw [hu2_other wV hwV_U hwV_N hwV_P, hprev.1 v (by omega)]
        have hu3_V : u3 wV = ((r && !b && decide (wV = w0)) || u2 wV) := by
          by_cases h0 : wV = w0
          · have hg3 : u3 wV = (u2 wU || u2 wV) := by
              dsimp only [u3]; rw [h0]; exact CompGate.apply_orWire g3 hne_U0 u2
            rw [hg3, hu2_U, decide_eq_true h0]
            simp
          · dsimp only [u3]
            rw [CompGate.apply_other g3 u2 hwV_U h0, decide_eq_false h0]
            simp
        -- Compute `g4.apply (g3.apply u2) wV`:
        have hstep_v : g4.apply u3 wV =
            ((r && b && decide (wV = w1)) || (r && !b && decide (wV = w0)) || u2 wV) := by
          by_cases h1 : wV = w1
          · have hg4 : g4.apply u3 wV = (u3 wNeg || u3 wV) := by
              rw [h1]; exact CompGate.apply_orWire g4 hne_N1 u3
            rw [hg4, hu3_N, hu3_V, decide_eq_true h1]
            simp [Bool.or_assoc]
          · rw [CompGate.apply_other g4 u3 hwV_N h1, hu3_V, decide_eq_false h1]
            simp
        change g4.apply u3 wV = decide (v = B.advanceTo x (m + 1))
        rw [hstep_v, hu2_V]
        have hw0_iff : decide (wV = w0) = decide (v = B.next0 uNode) := by
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
          exact ⟨fun h => Fin.ext (congrArg (Fin.val : Fin (3 * S) → Nat) h),
            fun h => Fin.ext (congrArg (Fin.val : Fin S → Nat) h)⟩
        have hw1_iff : decide (wV = w1) = decide (v = B.next1 uNode) := by
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
          exact ⟨fun h => Fin.ext (congrArg (Fin.val : Fin (3 * S) → Nat) h),
            fun h => Fin.ext (congrArg (Fin.val : Fin S → Nat) h)⟩
        rw [hw0_iff, hw1_iff]
        by_cases hcm : (B.advanceTo x m).1 = m
        · have hcm_all : (B.advanceTo x m).1 = m ∧ m < S - 2 := ⟨hcm, by omega⟩
          have hadv : B.advanceTo x (m + 1) = if b then B.next1 uNode else B.next0 uNode := by
            dsimp only [advanceTo]
            rw [dite_eq_left hcm_all]
          have hreq : r = true := by
            rw [hr_eq, decide_eq_true_eq]; exact Fin.ext hcm.symm
          have hv_ne : v ≠ B.advanceTo x m := fun h => by
            have := congrArg Fin.val h; omega
          simp only [hadv, hreq, decide_eq_false hv_ne]
          cases b <;> simp
        · have hnot : ¬ ((B.advanceTo x m).1 = m ∧ m < S - 2) := fun h => hcm h.1
          have hadv : B.advanceTo x (m + 1) = B.advanceTo x m := by
            dsimp only [advanceTo]
            rw [dite_eq_right hnot]
          have hrfalse : r = false := by
            rw [hr_eq, decide_eq_false_iff_not]; intro h; exact hcm (congrArg Fin.val h).symm
          simp only [hadv, hrfalse, Bool.false_and, Bool.false_or]
      · have hk1 : k ≠ wU := fun h => by have := congrArg Fin.val h; dsimp [wU] at this; omega
        have hk2 : k ≠ wNeg := fun h => by have := congrArg Fin.val h; dsimp [wNeg] at this; omega
        have hk3 : k ≠ wPos := fun h => by have := congrArg Fin.val h; dsimp [wPos] at this; omega
        have hk4 : k ≠ w0 := fun h => by
          have hv' := congrArg Fin.val h; have h2 := (B.next0 uNode).2; dsimp [w0] at hv'; omega
        have hk5 : k ≠ w1 := fun h => by
          have hv' := congrArg Fin.val h; have h2 := (B.next1 uNode).2; dsimp [w1] at hv'; omega
        rw [CompGate.apply_other g4 _ hk2 hk5, CompGate.apply_other g3 _ hk1 hk4,
          hu2_other k hk1 hk2 hk3, hprev.2 k (by omega)]
  have hfull := (hinv (S - 2) le_rfl).1 ⟨S - 1, by omega⟩ (by show S - 2 ≤ S - 1; omega)
  rw [List.take_of_length_le (by simp)] at hfull
  change CompGate.evalList ((List.finRange (S - 2)).flatMap B.nodeGates)
      (B.toCompCircuit.initVec x) ⟨S - 1, by omega⟩ = B.eval x
  rw [hfull]
  dsimp only [eval]
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  exact ⟨fun h => (congrArg Fin.val h).symm, fun h => Fin.ext h.symm⟩

end DetBP

/-! ### Monotone vs. Non-Monotone Impossibility & §5 Restriction-Resistance -/

/-- **Monotone vs. Non-Monotone Separation (Parity):** For every `n ≥ 2`, no monotone comparator
circuit of any size can compute `parityFn n` (in contrast with `parityCompCircuit n` of `2n` wires
and `4(n-1)` gates). -/
theorem monotone_cannot_compute_parity {n w : Nat} (hn : 2 ≤ n) (C : SeqCompCircuit n w)
    (hM : C.IsMonotone) : ¬ (∀ x : Fin n → Bool, C.eval x = parityFn n x) := by
  intro hC
  let x₁ : Fin n → Bool := fun i => decide (i.1 = 0)
  let x₂ : Fin n → Bool := fun i => decide (i.1 = 0 ∨ i.1 = 1)
  have hle : ∀ i : Fin n, x₁ i ≤ x₂ i := by
    intro i; dsimp only [x₁, x₂]; by_cases h : i.1 = 0 <;> simp [h]
  have hmono := C.eval_monotone_of_isMonotone hM hle
  rw [hC x₁, hC x₂] at hmono
  have hx1_eq : x₁ = flipBit (fun _ => false) ⟨0, by omega⟩ := by
    funext i; dsimp only [x₁]
    by_cases h : i = ⟨0, by omega⟩
    · subst h; simp [flipBit_self]
    · have hne : i.1 ≠ 0 := fun hv => h (Fin.ext hv)
      simp [hne, flipBit_of_ne _ h]
  have hx2_eq : x₂ = flipBit x₁ ⟨1, by omega⟩ := by
    funext i; dsimp only [x₂, x₁]
    by_cases h : i = ⟨1, by omega⟩
    · subst h; simp [flipBit_self]
    · have hne : i.1 ≠ 1 := fun hv => h (Fin.ext hv)
      simp [hne, flipBit_of_ne _ h]
  have hp0 : parityFn n (fun _ => false) = false := by
    dsimp only [parityFn]
    have haux : ∀ l : List (Fin n), l.foldl (fun acc _ => xor acc false) false = false := by
      intro l; induction l with | nil => rfl | cons _ rest _ => simp
    exact haux (List.finRange n)
  have hp1 : parityFn n x₁ = true := by
    rw [hx1_eq, parityFn_flipBit, hp0]; rfl
  have hp2 : parityFn n x₂ = false := by
    rw [hx2_eq, parityFn_flipBit, hp1]; rfl
  rw [hp1, hp2] at hmono
  revert hmono
  decide

/-- **Monotone vs. Non-Monotone Separation (Element Distinctness):** For every `m ≥ 2`, `k ≥ 1`,
`m ≤ 2 ^ k`, no monotone comparator circuit of any size can compute `elemDistinct m k`. -/
theorem monotone_cannot_compute_elemDistinct {m k w : Nat} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hfit : m ≤ 2 ^ k) (C : SeqCompCircuit (m * k) w) (hM : C.IsMonotone) :
    ¬ (∀ x : Fin (m * k) → Bool, C.eval x = elemDistinct m k x) := by
  intro hC
  let xDist : Fin (m * k) → Bool := fun idx =>
    natToBits k (idx.1 / k) ⟨idx.1 % k, Nat.mod_lt _ (by omega)⟩
  let xAllOne : Fin (m * k) → Bool := fun _ => true
  have hle : ∀ idx : Fin (m * k), xDist idx ≤ xAllOne idx := fun _ => by simp [xAllOne]
  have hmono := C.eval_monotone_of_isMonotone hM hle
  rw [hC xDist, hC xAllOne] at hmono
  have hdist_true : elemDistinct m k xDist = true := by
    dsimp only [elemDistinct]; rw [decide_eq_true_eq]
    intro i j hij heq
    have hval : ∀ b : Fin m, (edBlockVal xDist b).1 = b.1 := by
      intro b; dsimp only [edBlockVal]
      have hbits : (fun r : Fin k => xDist (edIndex b r)) = natToBits k b.1 := by
        funext r; dsimp only [xDist, edIndex]
        have hdiv : (b.1 * k + r.1) / k = b.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.2, Nat.add_zero]
        have hmod : (b.1 * k + r.1) % k = r.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
        have hfin : (⟨(b.1 * k + r.1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = r := Fin.ext hmod
        rw [hdiv, hfin]
      rw [hbits, bitsToNat_natToBits k b.1 (lt_of_lt_of_le b.2 hfit)]
    have h1 := congrArg Fin.val heq
    rw [hval i, hval j] at h1
    exact hij (Fin.ext h1)
  have hall_false : elemDistinct m k xAllOne = false := by
    dsimp only [elemDistinct]; rw [decide_eq_false_iff_not]
    intro h
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    exact h ⟨0, by omega⟩ ⟨1, by omega⟩ h01 rfl
  rw [hdist_true, hall_false] at hmono
  revert hmono
  decide

/-- **Section 5 Restriction-Resistance Theorem (`Gál–Robere '20`, §5):**
For any variable subset `S ⊆ Fin n` left free and any assignment `α` fixing all variables outside
`S`, every comparator circuit `C` computing the restricted function `subfunc (parityFn n) S α`
must contain at least `S.card` wires mentioning variables in `S` (at least one wire per surviving
variable), witnessing linear shrinkage exponent `Γ = 1` (contrasting with De Morgan formula
shrinkage `Γ ≥ 3/2` in `Hastad98FormulaShrinkCore`). -/
theorem parity_restriction_wire_resistance {n w : Nat} (S : Finset (Fin n)) (α : Fin n → Bool)
    (C : SeqCompCircuit n w) (hC : ∀ y : Fin n → Bool, C.eval y = subfunc (parityFn n) S α y) :
    S.card ≤ blockWireCount C S := by
  have heach : ∀ i ∈ S, ∃ k ∈ blockWires C S, C.inits k = .pos i ∨ C.inits k = .neg i := by
    intro i hi
    by_contra hnone
    push Not at hnone
    -- If no wire mentions `i`, then `C.initVec` (and hence `C.eval`) is invariant under `flipBit y i`.
    have hinv : C.initVec (flipBit (fun _ => false) i) = C.initVec (fun _ => false) := by
      funext k
      dsimp only [SeqCompCircuit.initVec]
      cases hl : C.inits k with
      | const _ => rfl
      | pos v =>
        have hvi : v ≠ i := by
          rintro rfl
          have hkB : k ∈ blockWires C S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
            simp only [hl, wireMentions, decide_eq_true_eq]
            exact hi⟩
          exact (hnone k hkB).1 hl
        simp [WireLabel.eval, flipBit_of_ne _ hvi]
      | neg v =>
        have hvi : v ≠ i := by
          rintro rfl
          have hkB : k ∈ blockWires C S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
            simp only [hl, wireMentions, decide_eq_true_eq]
            exact hi⟩
          exact (hnone k hkB).2 hl
        simp [WireLabel.eval, flipBit_of_ne _ hvi]
    have heval_eq : C.eval (flipBit (fun _ => false) i) = C.eval (fun _ => false) := by
      dsimp only [SeqCompCircuit.eval, SeqCompCircuit.evalVec]
      rw [hinv]
    rw [hC, hC] at heval_eq
    dsimp only [subfunc] at heval_eq
    have hpatch : restrictInput S α (flipBit (fun _ => false) i) =
        flipBit (restrictInput S α (fun _ => false)) i := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [restrictInput, hi, flipBit_self]
      · simp [restrictInput, flipBit_of_ne _ hji]
    rw [hpatch, parityFn_flipBit] at heval_eq
    cases h : parityFn n (restrictInput S α (fun _ => false)) <;>
      rw [h] at heval_eq <;> exact Bool.noConfusion heval_eq
  -- Map each wire in `blockWires C S` to the unique variable `v ∈ S` it mentions.
  let wireVar : Fin w → Option (Fin n) := fun k =>
    match C.inits k with
    | .const _ => none
    | .pos v => some v
    | .neg v => some v
  have hsurj : S.image some ⊆ (blockWires C S).image wireVar := by
    intro o ho
    rcases Finset.mem_image.mp ho with ⟨i, hi, rfl⟩
    rcases heach i hi with ⟨k, hkB, hpos | hneg⟩
    · exact Finset.mem_image.mpr ⟨k, hkB, by simp [wireVar, hpos]⟩
    · exact Finset.mem_image.mpr ⟨k, hkB, by simp [wireVar, hneg]⟩
  calc S.card
      = (S.image some).card := (Finset.card_image_of_injective S (Option.some_injective (Fin n))).symm
    _ ≤ ((blockWires C S).image wireVar).card := Finset.card_le_card hsurj
    _ ≤ (blockWires C S).card := Finset.card_image_le

end PNP.GR20NechiporukLowerBoundsAndModelsCore


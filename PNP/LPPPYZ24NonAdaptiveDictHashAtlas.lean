/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LPPPYZ24NonContractiveExpanderCore
import PNP.LPPPYZ24NonAdaptiveDictAndHashCore
import PNP.LPPPYZ24NonAdaptiveCellProbeLBCore
import PNP.BMRS02BipartiteExpanderStorageCore
import PNP.BMRS02BitprobeMembershipCore
import PNP.GM07SuccinctCellProbeCore
import PNP.MNSW98AsymmetricCommCore
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.HHL20SignRankVsDiscrepancyAtlas
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Optimal Non-Adaptive Cell-Probe Dictionaries & Hashing (`LPPPYZ24`)

This zero-direct-Mathlib synthesis atlas unifies our four-module formalization of
Kasper Green Larsen, Rasmus Pagh, Giuseppe Persiano, Toniann Pitassi, Kevin Yeo, and Or Zamir,
*"Optimal Non-Adaptive Cell Probe Dictionaries and Hashing"* (*ICALP 2024*, LIPIcs Vol. 297,
Art. 104, pp. 104:1–104:12, `https://doi.org/10.4230/LIPIcs.ICALP.2024.104`;
`https://arxiv.org/abs/2308.16042`; `ECCC` report `2020/003`), verified in Lean 4 using only
the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `PNP.LPPPYZ24NonContractiveExpanderCore`: defines `(K, A)`-expanders, `(≤ Kmax)`-non-contractive
   graphs (`IsNonContractive`), and `(≤ n, 2)`-expanders (`IsLeKTwoExpander`) on
   `BipartiteGraph u s t`, proves `Lemma 9` (`t ≥ ⌈log₂(u/n) / log₂(s/n)⌉ + 5`), mechanizes the
   refutations of `s = 2n` and `+ 4 .. + 7` in published `Lemma 12` (`lemma12_s_eq_2n_refutation`,
   `lemma12_plus4_to_plus7_refutation`), proves repaired `Lemma 12` (`s ≥ 4n`, `+ 8`), proves
   Hall's Marriage Theorem (`Theorem 7`, `hall_marriage_iff`), and constructs the concrete
   `(u = 6, n = 2, s = 4, t = 2)` witness `witnessGraph642`.
2. `PNP.LPPPYZ24NonAdaptiveDictAndHashCore`: defines `NonAdaptCellProbeDS` with exact bridges to
   `GM07SuccinctCellProbeCore.SuccinctDS`, `MNSW98AsymmetricCommCore.CellProbeDS`, and
   `BMRS02BitprobeMembershipCore.DetNonAdaptiveBitprobeScheme`, proves `Lemma 8` and `Theorem 1`
   non-adaptive static dictionaries (`Θ(log u)`-bit cells), and proves `Lemma 10`, `Lemma 11`,
   and `Theorem 3` exact `n`-wise independent hashing (`p ≥ 6u > 2eu`).
3. `PNP.LPPPYZ24NonAdaptiveCellProbeLB`: bridges `1`-bit non-adaptive schemes to
   `BMRS02BitprobeMembershipCore.detScheme_support_bound_lb`, establishes the non-adaptive
   cell-sampling averaging lemma (`exists_resolved_cell_sample`), and proves `Theorem 2` for
   membership and dictionary data structures under the repaired integer-floor guards
   (`q = ⌊n * log₂(u/n) / (4w)⌋ ≥ 4`, `s * w ≥ 7 * n * log₂(u/n)`).
4. `PNP.LPPPYZ24NonAdaptiveDictHashAtlas` (this module): packages `LPPPYZ24NonAdaptiveDictHashPackage`,
   states the tight `Θ(log(u/n) / log(s/n))` non-adaptive dictionary and hashing dichotomy, provides
   computable `Type 0` witnesses (`witnessGraph642` concrete dictionary & clocked `CorePolyTimeFn` /
   `BMPolyTimeFn` evaluator), connects Peano-freely to all four complexity barriers, and isolates
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` in the single final capstone.
-/

set_option autoImplicit false

namespace PNP.LPPPYZ24NonAdaptiveDictHashAtlas

open PNP.BMRS02BipartiteExpanderStorageCore
open PNP.LPPPYZ24NonContractiveExpanderCore
open PNP.LPPPYZ24NonAdaptiveDictAndHashCore
open PNP.LPPPYZ24NonAdaptiveCellProbeLB

/-! ## Section 1: Concrete `Type 0` `(u = 6, n = 2, s = 4, t = 2)` Dictionary & Clocked Witness -/

/-- Explicit computable slot-matching helper for any two keys `(x₁, x₂)` in `witnessGraph642`:
returns `(slot₁, slot₂)` in `Fin 4` with `slot₁` a neighbor of `x₁`, `slot₂` a neighbor of `x₂`,
and `slot₁ ≠ slot₂` whenever `x₁ ≠ x₂`. -/
def witnessSlot642 (x₁ x₂ : Fin 6) : Fin 4 × Fin 4 :=
  let a := witnessGraph642 x₁ ⟨0, by decide⟩
  let b := witnessGraph642 x₂ ⟨0, by decide⟩
  if a ≠ b then (a, b) else (a, witnessGraph642 x₂ ⟨1, by decide⟩)

/-- Every key pair `x₁ ≠ x₂` in `witnessGraph642` receives distinct neighbor slots in `Fin 4`. -/
theorem witnessSlot642_correct (x₁ x₂ : Fin 6) (hne : x₁ ≠ x₂) :
    let p := witnessSlot642 x₁ x₂
    p.1 ≠ p.2 ∧
    (p.1 = witnessGraph642 x₁ ⟨0, by decide⟩ ∨ p.1 = witnessGraph642 x₁ ⟨1, by decide⟩) ∧
    (p.2 = witnessGraph642 x₂ ⟨0, by decide⟩ ∨ p.2 = witnessGraph642 x₂ ⟨1, by decide⟩) := by
  revert x₁ x₂ hne
  decide

/-- Constructive `Type 0` non-adaptive `2`-probe dictionary storing any pair `((x₁, y₁), (x₂, y₂))`
with `x₁ ≠ x₂` in `4` cells (`Fin 4`) using `witnessGraph642`. -/
def witnessDict642Mem (x₁ x₂ y₁ y₂ : Fin 6) : Fin 4 → Option (Fin 6 × Fin 6) :=
  let p := witnessSlot642 x₁ x₂
  fun c => if c = p.1 then some (x₁, y₁) else if c = p.2 then some (x₂, y₂) else none

/-- Constructive `2`-probe non-adaptive lookup on `witnessDict642Mem` via `witnessGraph642`. -/
def witnessDict642Lookup (mem : Fin 4 → Option (Fin 6 × Fin 6)) (q : Fin 6) : Option (Fin 6) :=
  match mem (witnessGraph642 q ⟨0, by decide⟩) with
  | some (k, y) =>
      if k = q then some y
      else
        match mem (witnessGraph642 q ⟨1, by decide⟩) with
        | some (k', y') => if k' = q then some y' else none
        | none => none
  | none =>
      match mem (witnessGraph642 q ⟨1, by decide⟩) with
      | some (k', y') => if k' = q then some y' else none
      | none => none

/-- Kernel-decidable verification that `witnessDict642Lookup` recovers `y₁`, `y₂`, and `none`
exactly across all `6^4` key-value pairs and `6` queries, alongside `isNonContractive_witnessGraph642`. -/
theorem concrete_lpppyz24_witness642 :
    IsNonContractive witnessGraph642 2 ∧
    (∀ x₁ x₂ y₁ y₂ q : Fin 6, x₁ ≠ x₂ →
      witnessDict642Lookup (witnessDict642Mem x₁ x₂ y₁ y₂) q =
        if q = x₁ then some y₁ else if q = x₂ then some y₂ else none) := by
  refine ⟨isNonContractive_witnessGraph642, ?_⟩
  decide

-- Extract the `k`-th bit window (`[]`, `[false]`, or `[true]`) using `core_headBit`/`core_tailW`.
private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

-- Decode a 6-bit index `acc ∈ [0, 63]` into `(x : Fin 6, j : Fin 2, v : Fin 4)` and test
-- incidence `witnessGraph642 x j == v`.
private def graph642Code (acc : Nat) : Bool :=
  let xVal := acc / 8
  let jVal := (acc / 4) % 2
  let vVal := acc % 4
  if hx : xVal < 6 then
    witnessGraph642 ⟨xVal, hx⟩ ⟨jVal, Nat.mod_lt _ (by decide)⟩ ==
      ⟨vVal, Nat.mod_lt _ (by decide)⟩
  else false

private def graph642Tree (idx rem acc : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => graph642Code acc
  | r + 1 =>
      if wordBitBool idx w then graph642Tree (idx + 1) r (2 * acc + 1) w
      else graph642Tree (idx + 1) r (2 * acc) w

private theorem core_graph642Tree (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [graph642Tree idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [graph642Code acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [graph642Tree]
          cases wordBitBool idx w <;> rfl

/-- Constructive `Type 0` Boolean decider evaluating the bipartite incidence predicate
`witnessGraph642 x j == v` on 6-bit words `[b₀, b₁, b₂, b₃, b₄, b₅]`. -/
def witnessGraph642EdgeWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  graph642Tree 0 6 0 w

/-- Exact semantic agreement between `witnessGraph642EdgeWord` and `witnessGraph642 x j == v`. -/
theorem witnessGraph642EdgeWord_eq (x : Fin 6) (j : Fin 2) (v : Fin 4) :
    witnessGraph642EdgeWord
      [decide (x.val ≥ 4), decide ((x.val / 2) % 2 = 1), decide (x.val % 2 = 1),
       decide (j.val = 1), decide (v.val ≥ 2), decide (v.val % 2 = 1)] =
      (witnessGraph642 x j == v) := by
  revert x j v
  decide

/-- `witnessGraph642EdgeWord` lies in `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn`. -/
theorem witnessGraph642EdgeWord_clocked_polytime :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [witnessGraph642EdgeWord w]) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [witnessGraph642EdgeWord w]) ∧
    PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [witnessGraph642EdgeWord w]) := by
  have hcore : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [witnessGraph642EdgeWord w]) :=
    core_graph642Tree 0 6 0
  have hbm : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [witnessGraph642EdgeWord w]) :=
    (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore
  exact ⟨hcore, hbm, hcore.toPolyTimeFn⟩

/-! ## Section 2: Master `LPPPYZ24` Package & `Θ(log(u/n) / log(s/n))` Dichotomy -/

/-- Master theorem bundle covering all definitions, model bridges, repaired lemmas, refutations,
and upper/lower theorems across the three `LPPPYZ24` core modules
(`https://doi.org/10.4230/LIPIcs.ICALP.2024.104`). -/
structure LPPPYZ24NonAdaptiveDictHashPackage : Prop where
  -- Lemma 9: existence of `(≤ n)`-non-contractive expanders (`s ≥ 2n`, `t ≥ ⌈lg(u/n)/lg(s/n)⌉ + 5`).
  lemma9_nonContractive : type_of% @lpppyz24_lemma9_nonContractive_exists
  -- Refutation of `s = 2n` in published `Lemma 12`.
  lemma12_s_eq_2n_refuted : type_of% @lemma12_s_eq_2n_refutation
  -- Refutation of `+ 4`, `+ 6`, `+ 7` (vs `+ 8` repair) in `Lemma 12`.
  lemma12_plus4_to_plus7_refuted : type_of% @lemma12_plus4_to_plus7_refutation
  -- Repaired Lemma 12: `(≤ n, 2)`-expanders for `s ≥ 4n`, `t ≥ ⌈2 lg(u/n)/lg(s/n)⌉ + 8`.
  lemma12_two_expander_repaired : type_of% @lpppyz24_lemma12_two_expander_exists
  -- Theorem 7: Hall's Marriage Theorem equivalence.
  theorem7_hall_iff : type_of% @hall_marriage_iff
  -- Hall matching key assignment on non-contractive expanders.
  hall_matching_keys : type_of% @hall_nonContractive_matching
  -- Concrete `(u = 6, n = 2, s = 4, t = 2)` non-contractive witness.
  witness_642 : type_of% @concrete_lpppyz24_witness642
  -- Theorem 1: optimal non-adaptive static dictionary (`O(lg(u/n)/lg(s/n))` probes).
  theorem1_dictionary : type_of% @lpppyz24_theorem1_nonAdaptive_dict
  -- Lemma 10: existence of `n`-useful edge weights `Π` over `ZMod p` for prime `p ≥ 6u > 2eu`.
  lemma10_useful_weights : type_of% @lpppyz24_lemma10_useful_weights_exists
  -- Lemma 11: `n`-wise independent hashing from any `(≤ n, 2)`-expander.
  lemma11_nwise_hash : type_of% @lpppyz24_lemma11_nwise_hash_from_expander
  -- Theorem 3: optimal non-adaptive `n`-wise independent hashing (`s ≥ 4n`, `+ 8` probes).
  theorem3_nwise_hash : type_of% @lpppyz24_theorem3_nwise_hash
  -- Bridge from `1`-bit non-adaptive membership to `BMRS02` support lower bound.
  bmrs_support_lb : type_of% @nonAdaptMem_bmrs_support_lb
  -- Bridge from `w`-bit non-adaptive cell-probe DS to `MNSW98` asymmetric communication.
  asym_comm_bridge : type_of% @NonAdaptCellProbeDS.to_asymComm_det
  -- Theorem 2: deterministic non-adaptive membership lower bound (`q ≥ 4`, `sw ≥ 7 n lg(u/n)`).
  theorem2_membership_lb : type_of% @lpppyz24_theorem2_membership_lb
  -- Theorem 2: deterministic non-adaptive dictionary lower bound corollary.
  theorem2_dictionary_lb : type_of% @lpppyz24_theorem2_dictionary_lb

/-- **Grand Atlas (`lpppyz24_nonAdaptive_dict_hash_grand_atlas`):**
Every theorem in `LPPPYZ24NonAdaptiveDictHashPackage` holds unconditionally from
`{propext, Classical.choice, Quot.sound}`. -/
theorem lpppyz24_nonAdaptive_dict_hash_grand_atlas : LPPPYZ24NonAdaptiveDictHashPackage where
  lemma9_nonContractive := @lpppyz24_lemma9_nonContractive_exists
  lemma12_s_eq_2n_refuted := @lemma12_s_eq_2n_refutation
  lemma12_plus4_to_plus7_refuted := @lemma12_plus4_to_plus7_refutation
  lemma12_two_expander_repaired := @lpppyz24_lemma12_two_expander_exists
  theorem7_hall_iff := @hall_marriage_iff
  hall_matching_keys := @hall_nonContractive_matching
  witness_642 := @concrete_lpppyz24_witness642
  theorem1_dictionary := @lpppyz24_theorem1_nonAdaptive_dict
  lemma10_useful_weights := @lpppyz24_lemma10_useful_weights_exists
  lemma11_nwise_hash := @lpppyz24_lemma11_nwise_hash_from_expander
  theorem3_nwise_hash := @lpppyz24_theorem3_nwise_hash
  bmrs_support_lb := @nonAdaptMem_bmrs_support_lb
  asym_comm_bridge := @NonAdaptCellProbeDS.to_asymComm_det
  theorem2_membership_lb := @lpppyz24_theorem2_membership_lb
  theorem2_dictionary_lb := @lpppyz24_theorem2_dictionary_lb

/-- **Tight `Θ(log(u/n) / log(s/n))` Non-Adaptive Dictionary & `n`-Wise Hashing Dichotomy:**
Packages the matching upper and lower bounds in one statement:
1. **Dictionary & Hashing Upper Bounds:** For `1 ≤ n ≤ u` and `2n ≤ s` (`4n ≤ s` and prime
   `p ≥ 6u` for hashing), there exist a `⌈log₂(u/n) / log₂(s/n)⌉ + 5`-probe non-adaptive
   dictionary (`Nat.clog 2 (u * u + 1)`-bit cells) and a `⌈2 log₂(u/n) / log₂(s/n)⌉ + 8`-probe
   `n`-wise independent hash data structure (`ZMod p` cells).
2. **Matching Lower Bound:** Any deterministic `w`-bit non-adaptive dictionary (`w ≥ 1`) with
   `s * w ≥ 7 * n * log₂(u/n)` and `q = ⌊n * log₂(u/n) / (4w)⌋ ≥ 4` requires
   `t > (1/4) min(q, log₂(u/n) / log₂(sw / (n * log₂(u/n))))`. -/
theorem lpppyz24_optimal_nonAdaptive_dichotomy :
    (∀ {u s n : Nat}, 1 ≤ n → n ≤ u → 2 * n ≤ s →
      let t := Nat.ceil (Real.logb 2 ((u : ℝ) / (n : ℝ)) / Real.logb 2 ((s : ℝ) / (n : ℝ))) + 5
      Nonempty (NonAdaptCellProbeDS (DictInput u n) (Fin u) (Option (Fin u)) s
        (Fin (2 ^ Nat.clog 2 (u * u + 1))) t dictTarget)) ∧
    (∀ {u s n p : Nat} [Fact p.Prime], 1 ≤ n → n ≤ u → 4 * n ≤ s → 6 * u ≤ p →
      let t := Nat.ceil (2 * Real.logb 2 ((u : ℝ) / (n : ℝ)) / Real.logb 2 ((s : ℝ) / (n : ℝ))) + 8
      ∃ (K : Nat) (rds : NonAdaptRandCellProbeDS Unit (Fin u) (ZMod p) s (ZMod p) t K),
        IsNWiseIndependent n (fun k x => rds.evalAt k () x)) ∧
    (∀ {u n s w t : Nat}, 1 ≤ n → n ≤ u → 1 ≤ w →
      NonAdaptCellProbeDS (DictInput u n) (Fin u) (Option (Fin u)) s (Fin (2 ^ w)) t
        dictTarget →
      7 * (n : ℝ) * Real.logb 2 ((u : ℝ) / (n : ℝ)) ≤ (s : ℝ) * (w : ℝ) →
      4 ≤ Nat.floor ((n : ℝ) * Real.logb 2 ((u : ℝ) / (n : ℝ)) / (4 * (w : ℝ))) →
      let l := Real.logb 2 ((u : ℝ) / (n : ℝ))
      let q := Nat.floor ((n : ℝ) * l / (4 * (w : ℝ)))
      (1 / 4 : ℝ) * min (q : ℝ) (l / Real.logb 2 (((s : ℝ) * (w : ℝ)) / ((n : ℝ) * l))) < (t : ℝ)) :=
  ⟨fun hn hnu hsn => (lpppyz24_theorem1_nonAdaptive_dict hn hnu hsn).2,
   fun hn hnu hsn hp => lpppyz24_theorem3_nwise_hash hn hnu hsn hp,
   fun hn hnu hw ds hsw hq4 => lpppyz24_theorem2_dictionary_lb hn hnu hw ds hsw hq4⟩

/-! ## Section 3: Peano-Free Four-Barrier Bridges -/

/-- **Unconditional `LPPPYZ24` + `Type 0` + Peano-Free Four-Barrier Synthesis:**
Combines `LPPPYZ24NonAdaptiveDictHashPackage`, the `Θ(log(u/n) / log(s/n))` dichotomy, the
computable `Type 0` clocked `CorePolyTimeFn` / `BMPolyTimeFn` witness `witnessGraph642EdgeWord`,
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`, the Peano-free four-barrier bridge
(`hhl20_peano_free_four_barriers_and_bounded_arith_bridge`), and choice-free constructive
separations (`unconditional_constructive_separations_choice_free`) without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem lpppyz24_type0_and_peano_free_barriers_bridge :
    LPPPYZ24NonAdaptiveDictHashPackage ∧
    type_of% @lpppyz24_optimal_nonAdaptive_dichotomy ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [witnessGraph642EdgeWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [witnessGraph642EdgeWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [witnessGraph642EdgeWord w]) ∧
      (∀ (x : Fin 6) (j : Fin 2) (v : Fin 4),
        witnessGraph642EdgeWord
          [decide (x.val ≥ 4), decide ((x.val / 2) % 2 = 1), decide (x.val % 2 = 1),
           decide (j.val = 1), decide (v.val ≥ 2), decide (v.val % 2 = 1)] =
          (witnessGraph642 x j == v))) ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨lpppyz24_nonAdaptive_dict_hash_grand_atlas,
   @lpppyz24_optimal_nonAdaptive_dichotomy,
   ⟨witnessGraph642EdgeWord_clocked_polytime.1, witnessGraph642EdgeWord_clocked_polytime.2.1,
    witnessGraph642EdgeWord_clocked_polytime.2.2, witnessGraph642EdgeWord_eq⟩,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`lpppyz24_grand_barrier_and_escape_capstone`):**
The sole declaration in the `LPPPYZ24` suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing
`LPPPYZ24NonAdaptiveDictHashPackage` and `lpppyz24_optimal_nonAdaptive_dichotomy` with the
repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem lpppyz24_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    LPPPYZ24NonAdaptiveDictHashPackage ∧
    type_of% @lpppyz24_optimal_nonAdaptive_dichotomy ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨lpppyz24_nonAdaptive_dict_hash_grand_atlas,
   @lpppyz24_optimal_nonAdaptive_dichotomy,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.LPPPYZ24NonAdaptiveDictHashAtlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.EGMR20BeckFialaCriticalDiscrepancyCore
import PNP.KP17DepthThreeWalkTheorem

/-!
# EGMR '20 `n^{4/5}` Lower Bound for Unbiased Constant-Free Depth-2 Majority (`Theorem 1`)

This module formalizes the main `n^{4/5}` lower bound (`Theorem 1`) of Christian Engels, Mohit
Garg, Kazuhisa Makino, and Anup Rao, *On Expressing Majority as a Majority of Majorities*
(*SIAM J. Discrete Math.* 34(2):1303–1314, 2020, `https://doi.org/10.1137/18m1223599`; ECCC
`TR17-174`, `https://eccc.weizmann.ac.il/report/2017/174/`), with zero external black-boxes and
zero `Spec` wrappers.

## Main Components (`[TR17-174-E0]`)

1. **Unbiased Constant-Free Distinct-Input Model (`Section 1`):**
   - `UnbiasedMajDepth2 n k` enforces constant-free (`1 ≤ ws.length`), distinct-variable
     (`ws.Nodup`) bottom majority gates (`≥ |ws|/2`, via `PosThrGate.majOfList`) feeding an
     unweighted (potentially multi-set) top majority gate (`1 ≤ topWires.length ≤ k`).
   - `UnbiasedMajDepth2.toMajDepth2` projects into `KP17MajorityFormulaPrelimsCore.MajDepth2 n k`
     preserving `eval` and satisfying `maxBottomWeight ≤ 1`.
   - `kp17_biased_majDepth2_witness` (`[TR17-174-E0]`) exhibits an explicit `MajDepth2 3 3` circuit
     for `MAJ_3` with `maxBottomWeight ≤ 1` whose `AND` bottom gates (`thr = 2`) and `OR` top
     gate (`thr = 1`) cannot be realized by any unbiased constant-free `majOfList` gate.
2. **Double-Flip Resampling Contradiction & `Theorem 1` (`Section 2`):**
   - `egmr20_theorem1_majDepth2_lb` proves `egmrConstPoly * n^4 ≤ k^5` (`egmrConstPoly = 10^{-50}`)
     for all `2 ≤ n` using `egmr20_lemma6_critical_witness` plus a single `+1` flip at `u` (`x ↦ x'`)
     and double `-1` flip at `v, w` (`x' ↦ x''`) achieving `MAJ_n(x'') = false` with `C.eval x'' = true`.
   - `egmr20_theorem1_majDepth2_rpow_lb` yields `k ≥ egmrConstRpow * n^{4/5}` (`egmrConstRpow = 10^{-10}`).
-/

set_option autoImplicit false

namespace PNP.EGMR20MajOfMajEightFifthsLBTheorem

open scoped BigOperators
open Finset
open PNP.KP17MajorityFormulaPrelimsCore
open PNP.EGMR20BeckFialaCriticalDiscrepancyCore

/-! ## Section 1: Unbiased Constant-Free `MajDepth2` & `[TR17-174-E0]` Separation -/

section Model

/-- Unbiased, constant-free, distinct-input depth-2 majority circuit (`MAJ_k ∘ MAJ_k`):
- Every bottom gate reads a nonempty `Nodup` subset of at most `k` input variables (`1 ≤ |g| ≤ k`)
  via standard unweighted majority (`≥ |g|/2`, i.e. `PosThrGate.majOfList`).
- The top gate is a standard unweighted majority (`1 ≤ t ≤ k`) over a wire list of bottom gate
  indices (repetitions permitted, matching multiplicity-preserving `Fin t` families). -/
structure UnbiasedMajDepth2 (n k : Nat) where
  -- Bottom-gate input wire lists (`Nodup`, nonempty, length `≤ k`).
  bottomWires : List (List (Fin n))
  -- Top-gate list of bottom-gate indices (nonempty, length `≤ k`).
  topWires : List (Fin bottomWires.length)
  -- At most `k` distinct bottom gates.
  bottom_len : bottomWires.length ≤ k
  -- Every bottom gate reads at least `1` variable (constant-free).
  bottom_nonempty : ∀ ws ∈ bottomWires, 1 ≤ ws.length
  -- Every bottom gate reads distinct input variables (`weight ≤ 1`).
  bottom_nodup : ∀ ws ∈ bottomWires, ws.Nodup
  -- Every bottom gate has fan-in at most `k`.
  bottom_fanIn : ∀ ws ∈ bottomWires, ws.length ≤ k
  -- The top gate reads at least `1` bottom wire (constant-free).
  top_nonempty : 1 ≤ topWires.length
  -- The top gate has fan-in at most `k`.
  top_fanIn : topWires.length ≤ k
  deriving DecidableEq

/-- Kernel-computable Boolean evaluation of `C : UnbiasedMajDepth2 n k` on `A : Assign n`. -/
def UnbiasedMajDepth2.eval {n k : Nat} (C : UnbiasedMajDepth2 n k) (A : Assign n) : Bool :=
  let countTrue : Nat :=
    C.topWires.countP fun j => (PosThrGate.majOfList C.bottomWires[j.1]).eval A
  decide (C.topWires.length ≤ 2 * countTrue)

/-- Project an unbiased `UnbiasedMajDepth2 n k` circuit into `KP17`'s `MajDepth2 n k`. -/
def UnbiasedMajDepth2.toMajDepth2 {n k : Nat} (C : UnbiasedMajDepth2 n k) : MajDepth2 n k where
  bottom := C.bottomWires.map PosThrGate.majOfList
  top := PosThrGate.majOfList (C.topWires.map fun j => ⟨j.1, by simp [j.isLt]⟩)
  bottom_len := by simp [C.bottom_len]
  bottom_fanIn := by
    intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨ws, hws, rfl⟩
    rw [PosThrGate.majOfList, PosThrGate.totalWeight_ofVars]
    exact C.bottom_fanIn ws hws
  top_fanIn := by
    rw [PosThrGate.majOfList, PosThrGate.totalWeight_ofVars, List.length_map]
    exact C.top_fanIn

/-- `C.toMajDepth2` preserves Boolean evaluation on every assignment `A`. -/
theorem UnbiasedMajDepth2.toMajDepth2_eval {n k : Nat} (C : UnbiasedMajDepth2 n k)
    (A : Assign n) : C.toMajDepth2.eval A = C.eval A := by
  simp only [MajDepth2.eval, UnbiasedMajDepth2.toMajDepth2, UnbiasedMajDepth2.eval,
    PosThrGate.eval_majOfList, List.length_map, List.countP_map]
  have hcp : List.countP ((fun j : Fin (List.map PosThrGate.majOfList C.bottomWires).length =>
      (List.map PosThrGate.majOfList C.bottomWires)[j].eval A) ∘
        fun j : Fin C.bottomWires.length => ⟨j.1, by simp [j.isLt]⟩) C.topWires =
      List.countP (fun j => decide (C.bottomWires[j.1].length ≤
        2 * List.countP (fun i => A i) C.bottomWires[j.1])) C.topWires := by
    refine List.countP_congr fun j _ => ?_
    dsimp only [Function.comp_def]
    rw [Fin.getElem_fin, List.getElem_map, PosThrGate.eval_majOfList]
  rw [hcp]

/-- Every bottom gate in `C.toMajDepth2` assigns variable weight at most `1`. -/
theorem UnbiasedMajDepth2.toMajDepth2_maxBottomWeight_le_one {n k : Nat}
    (C : UnbiasedMajDepth2 n k) : C.toMajDepth2.maxBottomWeight ≤ 1 := by
  rw [MajDepth2.maxBottomWeight_le_iff]
  intro g hg i
  dsimp only [UnbiasedMajDepth2.toMajDepth2] at hg
  rw [List.mem_map] at hg
  rcases hg with ⟨ws, hws, rfl⟩
  exact PosThrGate.varWeight_ofVars_le_one (C.bottom_nodup ws hws) _ i

/-- `Fin C.topWires.length`-indexed family of input-variable sets read by each top wire. -/
def UnbiasedMajDepth2.gateSet {n k : Nat} (C : UnbiasedMajDepth2 n k) :
    Fin C.topWires.length → Finset (Fin n) :=
  fun g => (C.bottomWires[(C.topWires[g]).1]).toFinset

/-- Each gate `C.gateSet g` is nonempty (`1 ≤ |(C.gateSet g)|`). -/
theorem UnbiasedMajDepth2.gateSet_card_pos {n k : Nat} (C : UnbiasedMajDepth2 n k)
    (g : Fin C.topWires.length) : 0 < (C.gateSet g).card := by
  dsimp only [UnbiasedMajDepth2.gateSet]
  have hmem : C.bottomWires[(C.topWires[g]).1] ∈ C.bottomWires := List.getElem_mem _
  rw [List.toFinset_card_of_nodup (C.bottom_nodup _ hmem)]
  exact C.bottom_nonempty _ hmem

/-- Each gate `C.gateSet g` has size at most `k`. -/
theorem UnbiasedMajDepth2.gateSet_card_le {n k : Nat} (C : UnbiasedMajDepth2 n k)
    (g : Fin C.topWires.length) : (C.gateSet g).card ≤ k := by
  dsimp only [UnbiasedMajDepth2.gateSet]
  have hmem : C.bottomWires[(C.topWires[g]).1] ∈ C.bottomWires := List.getElem_mem _
  rw [List.toFinset_card_of_nodup (C.bottom_nodup _ hmem)]
  exact C.bottom_fanIn _ hmem

private theorem nodup_countP_eq_weightOn {n : Nat} (ws : List (Fin n)) (hnd : ws.Nodup)
    (A : Assign n) : ws.countP (fun i => A i) = weightOn ws.toFinset A := by
  induction ws with
  | nil => simp [weightOn]
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      rw [List.countP_cons, ih hnd.2]
      unfold weightOn
      have ha_not : a ∉ rest.toFinset.filter (fun i => A i = true) := by
        simp [hnd.1]
      by_cases ha : A a = true
      · have hflt : (a :: rest).toFinset.filter (fun i => A i = true) =
            insert a (rest.toFinset.filter (fun i => A i = true)) := by
          ext i
          simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
          by_cases hia : i = a
          · subst hia; simp [ha]
          · simp [hia]
        rw [hflt, Finset.card_insert_of_notMem ha_not, ha]
        simp
      · have haf : A a = false := Bool.eq_false_iff.mpr ha
        have hflt : (a :: rest).toFinset.filter (fun i => A i = true) =
            rest.toFinset.filter (fun i => A i = true) := by
          ext i
          simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
          by_cases hia : i = a
          · subst hia; simp [haf]
          · simp [hia]
        rw [hflt, haf]
        simp

private theorem eval_majOfList_eq_true_iff_signedGateSum {n : Nat} {ws : List (Fin n)}
    (hnd : ws.Nodup) (A : Assign n) :
    (PosThrGate.majOfList ws).eval A = true ↔ 0 ≤ signedGateSum A ws.toFinset := by
  rw [PosThrGate.eval_majOfList, decide_eq_true_eq, nodup_countP_eq_weightOn ws hnd A,
    ← List.toFinset_card_of_nodup hnd, signedGateSum_eq_two_mul_weightOn_sub]
  omega

private theorem list_countP_eq_sum_ite_nat {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = ∑ i : Fin l.length, if p l[i] then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      dsimp only [List.length_cons]
      rw [List.countP_cons, Fin.sum_univ_succ]
      simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      rw [show (∑ i : Fin rest.length, if p rest[i.1] = true then 1 else 0) = rest.countP p from
        by rw [ih]; rfl]
      by_cases hpa : p a = true <;> simp [hpa, Nat.add_comm]

private theorem list_countP_eq_sum_ite {α : Type*} (l : List α) (p : α → Bool) :
    (l.countP p : Int) = ∑ i : Fin l.length, if p l[i] then (1 : Int) else 0 := by
  rw [list_countP_eq_sum_ite_nat]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases p l[i] <;> simp

/-- Signed `{+1, -1}` output of an unweighted subset majority gate `T` on assignment `A`. -/
def gateVal {n : Nat} (A : Assign n) (T : Finset (Fin n)) : Int :=
  if 0 ≤ signedGateSum A T then 1 else -1

/-- `C.eval A = true` iff the top-level `±1` sum of `gateVal A (C.gateSet g)` is nonnegative. -/
theorem UnbiasedMajDepth2.eval_eq_true_iff_sum_gateVal_nonneg {n k : Nat}
    (C : UnbiasedMajDepth2 n k) (A : Assign n) :
    C.eval A = true ↔ 0 ≤ ∑ g : Fin C.topWires.length, gateVal A (C.gateSet g) := by
  unfold UnbiasedMajDepth2.eval
  rw [decide_eq_true_eq]
  have hcnt :
      ((C.topWires.countP fun j => (PosThrGate.majOfList C.bottomWires[j.1]).eval A : Nat) : Int) =
        ∑ g : Fin C.topWires.length, if 0 ≤ signedGateSum A (C.gateSet g) then (1 : Int) else 0 := by
    rw [list_countP_eq_sum_ite]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hnd : C.bottomWires[(C.topWires[g]).1].Nodup :=
      C.bottom_nodup _ (List.getElem_mem _)
    have hiff := eval_majOfList_eq_true_iff_signedGateSum hnd A
    dsimp only [Fin.getElem_fin] at hiff ⊢
    change (if (PosThrGate.majOfList C.bottomWires[(C.topWires[g.1]).1]).eval A then (1 : Int)
        else 0) =
      if 0 ≤ signedGateSum A (C.gateSet g) then (1 : Int) else 0
    by_cases hsum : 0 ≤ signedGateSum A (C.gateSet g)
    · have hev : (PosThrGate.majOfList C.bottomWires[(C.topWires[g.1]).1]).eval A = true :=
        hiff.mpr hsum
      rw [hev, ite_eq_left_of_eq_true _ _ (eq_true hsum)]
      rfl
    · have hev : (PosThrGate.majOfList C.bottomWires[(C.topWires[g.1]).1]).eval A = false :=
        Bool.eq_false_iff.mpr fun ht => hsum (hiff.mp ht)
      rw [hev, ite_eq_right_of_eq_false _ _ (eq_false hsum)]
      rfl
  have hgate : ∑ g : Fin C.topWires.length, gateVal A (C.gateSet g) =
      2 * (∑ g : Fin C.topWires.length,
        if 0 ≤ signedGateSum A (C.gateSet g) then (1 : Int) else 0) -
        (C.topWires.length : Int) := by
    have hpt : ∀ g : Fin C.topWires.length,
        gateVal A (C.gateSet g) =
          2 * (if 0 ≤ signedGateSum A (C.gateSet g) then (1 : Int) else 0) - 1 := by
      intro g
      unfold gateVal
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun g _ => hpt g, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  omega

/-- `[TR17-174-E0]` Biased `MajDepth2 3 3` witness computing `MAJ_3` via shifted `AND` bottom gates
(`thr = 2`) and a shifted `OR` top gate (`thr = 1`), showing that `KP17`'s `maxBottomWeight ≤ 1`
model allows asymmetric biased thresholds excluded from `UnbiasedMajDepth2`. -/
def kp17_biased_majDepth2_witness : MajDepth2 3 3 where
  bottom :=
    [PosThrGate.ofVars [0, 1] 2, PosThrGate.ofVars [0, 2] 2, PosThrGate.ofVars [1, 2] 2]
  top := PosThrGate.ofVars [0, 1, 2] 1
  bottom_len := by decide
  bottom_fanIn := by decide
  top_fanIn := by decide

private theorem kp17_biased_eval_bits :
    ∀ b0 b1 b2 : Bool,
      let A : Assign 3 := fun i => [b0, b1, b2].getD i.1 false
      kp17_biased_majDepth2_witness.eval A = majN 3 A := by
  decide

/-- `[TR17-174-E0]` separation theorem: `kp17_biased_majDepth2_witness : MajDepth2 3 3` computes
`MAJ_3` everywhere with `maxBottomWeight ≤ 1`, yet its top threshold (`1 ≠ 2`) is biased and its
`AND(x₀, x₁)` bottom gate cannot be computed by any unbiased distinct-input `PosThrGate.majOfList`
gate over `3` variables. -/
theorem kp17_biased_majDepth2_spec :
    (∀ A : Assign 3, kp17_biased_majDepth2_witness.eval A = majN 3 A) ∧
    kp17_biased_majDepth2_witness.maxBottomWeight ≤ 1 ∧
    kp17_biased_majDepth2_witness.top.threshold ≠
      (kp17_biased_majDepth2_witness.bottom.length + 1) / 2 ∧
    (∀ ws : List (Fin 3), ws.Nodup →
      ∃ A : Assign 3, (PosThrGate.majOfList ws).eval A ≠
        (PosThrGate.ofVars [0, 1] 2).eval A) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro A
    have hA : A = fun i : Fin 3 => [A 0, A 1, A 2].getD i.1 false := by
      ext i
      fin_cases i <;> rfl
    rw [hA]
    exact kp17_biased_eval_bits (A 0) (A 1) (A 2)
  · intro ws hnd
    let T := ws.toFinset
    have hev : ∀ A : Assign 3, (PosThrGate.majOfList ws).eval A = true ↔
        0 ≤ signedGateSum A T :=
      fun A => eval_majOfList_eq_true_iff_signedGateSum hnd A
    have hand_ff : ∀ A : Assign 3, (A 0 = false ∨ A 1 = false) →
        (PosThrGate.ofVars [0, 1] 2).eval A = false := by
      intro A h01
      rw [PosThrGate.eval_ofVars, decide_eq_false_iff_not, not_le,
        List.countP_cons, List.countP_cons, List.countP_nil]
      rcases h01 with h0 | h1
      · simp only [h0]
        cases A 1 <;> decide
      · simp only [h1]
        cases A 0 <;> decide
    by_cases h0 : (0 : Fin 3) ∈ T <;> by_cases h1 : (1 : Fin 3) ∈ T <;>
      by_cases h2 : (2 : Fin 3) ∈ T
    · refine ⟨fun i => decide (i ≠ 1), ?_⟩
      have hT : T = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1, h2]
      have hl : (PosThrGate.majOfList ws).eval (fun i => decide (i ≠ 1)) = true := by
        rw [hev, hT, signedGateSum_eq_two_mul_weightOn_sub]
        have hw : weightOn (Finset.univ : Finset (Fin 3)) (fun i => decide (i ≠ 1)) = 2 := by
          unfold weightOn
          decide
        rw [hw, Finset.card_univ, Fintype.card_fin]
        norm_num
      have hr := hand_ff (fun i => decide (i ≠ 1)) (Or.inr (by decide))
      intro heq
      rw [hl, hr] at heq
      cases heq
    · refine ⟨fun i => decide (i = 0), ?_⟩
      have hT : T = ({0, 1} : Finset (Fin 3)) := by ext i; fin_cases i <;> simp [h0, h1, h2]
      have hl : (PosThrGate.majOfList ws).eval (fun i => decide (i = 0)) = true := by
        rw [hev, hT, signedGateSum_eq_two_mul_weightOn_sub]
        have hw : weightOn ({0, 1} : Finset (Fin 3)) (fun i => decide (i = 0)) = 1 := by
          unfold weightOn; decide
        have hc : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
        rw [hw, hc]
        norm_num
      have hr := hand_ff (fun i => decide (i = 0)) (Or.inr (by decide))
      intro heq
      rw [hl, hr] at heq
      cases heq
    · refine ⟨fun i => decide (i = 0), ?_⟩
      have hT : T = ({0, 2} : Finset (Fin 3)) := by ext i; fin_cases i <;> simp [h0, h1, h2]
      have hl : (PosThrGate.majOfList ws).eval (fun i => decide (i = 0)) = true := by
        rw [hev, hT, signedGateSum_eq_two_mul_weightOn_sub]
        have hw : weightOn ({0, 2} : Finset (Fin 3)) (fun i => decide (i = 0)) = 1 := by
          unfold weightOn; decide
        have hc : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
        rw [hw, hc]
        norm_num
      have hr := hand_ff (fun i => decide (i = 0)) (Or.inr (by decide))
      intro heq
      rw [hl, hr] at heq
      cases heq
    · refine ⟨fun i => decide (i = 0), ?_⟩
      have hT : T = ({0} : Finset (Fin 3)) := by ext i; fin_cases i <;> simp [h0, h1, h2]
      have hl : (PosThrGate.majOfList ws).eval (fun i => decide (i = 0)) = true := by
        rw [hev, hT, signedGateSum_eq_two_mul_weightOn_sub]
        have hw : weightOn ({0} : Finset (Fin 3)) (fun i => decide (i = 0)) = 1 := by
          unfold weightOn; decide
        have hc : ({0} : Finset (Fin 3)).card = 1 := by decide
        rw [hw, hc]
        norm_num
      have hr := hand_ff (fun i => decide (i = 0)) (Or.inr (by decide))
      intro heq
      rw [hl, hr] at heq
      cases heq
    · refine ⟨fun i => decide (i = 1), ?_⟩
      have hT : T = ({1, 2} : Finset (Fin 3)) := by ext i; fin_cases i <;> simp [h0, h1, h2]
      have hl : (PosThrGate.majOfList ws).eval (fun i => decide (i = 1)) = true := by
        rw [hev, hT, signedGateSum_eq_two_mul_weightOn_sub]
        have hw : weightOn ({1, 2} : Finset (Fin 3)) (fun i => decide (i = 1)) = 1 := by
          unfold weightOn; decide
        have hc : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
        rw [hw, hc]
        norm_num
      have hr := hand_ff (fun i => decide (i = 1)) (Or.inl (by decide))
      intro heq
      rw [hl, hr] at heq
      cases heq
    · refine ⟨fun i => decide (i = 1), ?_⟩
      have hT : T = ({1} : Finset (Fin 3)) := by ext i; fin_cases i <;> simp [h0, h1, h2]
      have hl : (PosThrGate.majOfList ws).eval (fun i => decide (i = 1)) = true := by
        rw [hev, hT, signedGateSum_eq_two_mul_weightOn_sub]
        have hw : weightOn ({1} : Finset (Fin 3)) (fun i => decide (i = 1)) = 1 := by
          unfold weightOn; decide
        have hc : ({1} : Finset (Fin 3)).card = 1 := by decide
        rw [hw, hc]
        norm_num
      have hr := hand_ff (fun i => decide (i = 1)) (Or.inl (by decide))
      intro heq
      rw [hl, hr] at heq
      cases heq
    · refine ⟨fun i => decide (i = 2), ?_⟩
      have hT : T = ({2} : Finset (Fin 3)) := by ext i; fin_cases i <;> simp [h0, h1, h2]
      have hl : (PosThrGate.majOfList ws).eval (fun i => decide (i = 2)) = true := by
        rw [hev, hT, signedGateSum_eq_two_mul_weightOn_sub]
        have hw : weightOn ({2} : Finset (Fin 3)) (fun i => decide (i = 2)) = 1 := by
          unfold weightOn; decide
        have hc : ({2} : Finset (Fin 3)).card = 1 := by decide
        rw [hw, hc]
        norm_num
      have hr := hand_ff (fun i => decide (i = 2)) (Or.inl (by decide))
      intro heq
      rw [hl, hr] at heq
      cases heq
    · refine ⟨fun _ => false, ?_⟩
      have hT : T = ∅ := by ext i; fin_cases i <;> simp [h0, h1, h2]
      have hl : (PosThrGate.majOfList ws).eval (fun _ => false) = true := by
        rw [hev, hT, signedGateSum_eq_two_mul_weightOn_sub]
        simp [weightOn]
      have hr := hand_ff (fun _ => false) (Or.inl rfl)
      intro heq
      rw [hl, hr] at heq
      cases heq

end Model

/-! ## Section 2: Resampling Contradiction & `Theorem 1` (`k = Ω(n^{4/5})`) -/

section Theorem1

/-- Explicit `rpow` lower-bound constant `10^{-10}` matching `(egmrConstRpow)^5 = egmrConstPoly`. -/
noncomputable def egmrConstRpow : ℝ := 1 / 10 ^ 10

/-- `egmrConstRpow > 0` and `egmrConstRpow ^ 5 = egmrConstPoly`. -/
theorem egmrConstRpow_spec :
    0 < egmrConstRpow ∧ egmrConstRpow ^ (5 : Nat) = egmrConstPoly := by
  dsimp only [egmrConstRpow, egmrConstPoly]
  constructor <;> norm_num

private theorem signedGateSum_flipCoord_eq {n : Nat} (x : Assign n) (u : Fin n)
    (T : Finset (Fin n)) :
    signedGateSum (flipCoord x u) T =
      signedGateSum x T +
        if u ∈ T then (if x u = true then (-2 : Int) else 2) else 0 := by
  by_cases huT : u ∈ T
  · rw [ite_eq_left_of_eq_true _ _ (eq_true huT),
      signedGateSum_insert_erase (flipCoord x u) huT,
      signedGateSum_insert_erase x huT, flipCoord_self]
    have hcongr : signedGateSum (flipCoord x u) (T.erase u) = signedGateSum x (T.erase u) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [flipCoord_ne x (Finset.ne_of_mem_erase hj)]
    rw [hcongr]
    cases x u <;> simp <;> ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false huT), add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ u := fun heq => huT (heq ▸ hj)
    rw [flipCoord_ne x hne]

private theorem gateVal_flip_u_step {n t : Nat} (S : Fin t → Finset (Fin n)) {x : Assign n}
    {u : Fin n} (hu : x u = false) (g : Fin t) :
    gateVal x (S g) + (if g ∈ criticalGates S x u (-1) then (2 : Int) else 0) ≤
      gateVal (flipCoord x u) (S g) := by
  have hsum : signedGateSum (flipCoord x u) (S g) =
      signedGateSum x (S g) + (if u ∈ S g then (2 : Int) else 0) := by
    rw [signedGateSum_flipCoord_eq, hu]
    have hff : (if (false : Bool) = true then (-2 : Int) else 2) = 2 := rfl
    rw [hff]
  unfold gateVal
  by_cases hcrit : g ∈ criticalGates S x u (-1)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcrit)]
    simp only [criticalGates, Finset.mem_filter, gateReads, Finset.mem_univ, true_and] at hcrit
    rcases hcrit with ⟨huS, hrange⟩
    rw [hsum, ite_eq_left_of_eq_true _ _ (eq_true huS)]
    have hx_neg : ¬ (0 ≤ signedGateSum x (S g)) := by omega
    have hx1_pos : 0 ≤ signedGateSum x (S g) + 2 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx_neg),
      ite_eq_left_of_eq_true _ _ (eq_true hx1_pos)]
    norm_num
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcrit), add_zero]
    have hle : signedGateSum x (S g) ≤ signedGateSum (flipCoord x u) (S g) := by
      rw [hsum]
      split_ifs <;> omega
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl

private theorem gateVal_flip_vw_step {n t : Nat} (S : Fin t → Finset (Fin n)) {x : Assign n}
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hxu : x u = false) (hxv : x v = true) (hxw : x w = true) (g : Fin t) :
    let CritVW : Finset (Fin t) := ({(-1 : Int), 0, 1} : Finset Int).biUnion fun r =>
      criticalGates S x v r ∪ criticalGates S x w r
    let x1 := flipCoord x u
    let x2 := flipCoord (flipCoord x1 v) w
    gateVal x1 (S g) - (if g ∈ CritVW then (2 : Int) else 0) ≤ gateVal x2 (S g) := by
  intro CritVW x1 x2
  by_cases hcrit : g ∈ CritVW
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcrit)]
    unfold gateVal
    split_ifs <;> norm_num
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcrit), sub_zero]
    have hx1u : x1 u = true := by dsimp only [x1]; rw [flipCoord_self, hxu]; rfl
    have hx1v : x1 v = true := by dsimp only [x1]; rw [flipCoord_ne x huv.symm, hxv]
    have hx1w : x1 w = true := by dsimp only [x1]; rw [flipCoord_ne x huw.symm, hxw]
    have hxv' : (flipCoord x1 v) w = true := by
      rw [flipCoord_ne x1 hvw.symm, hx1w]
    have hsum1 : signedGateSum x1 (S g) =
        signedGateSum x (S g) + (if u ∈ S g then (2 : Int) else 0) := by
      dsimp only [x1]
      rw [signedGateSum_flipCoord_eq, hxu]
      have hff : (if (false : Bool) = true then (-2 : Int) else 2) = 2 := rfl
      rw [hff]
    have hsum2 : signedGateSum x2 (S g) =
        signedGateSum x1 (S g) -
          (if v ∈ S g then (2 : Int) else 0) -
          (if w ∈ S g then (2 : Int) else 0) := by
      dsimp only [x2]
      rw [signedGateSum_flipCoord_eq, hxv', signedGateSum_flipCoord_eq, hx1v]
      have htt : (if (true : Bool) = true then (-2 : Int) else 2) = -2 := rfl
      rw [htt]
      by_cases hv : v ∈ S g <;> by_cases hw : w ∈ S g <;> simp [hv, hw] <;> ring
    have hx2_nlt : ¬ (0 ≤ signedGateSum x1 (S g) ∧ signedGateSum x2 (S g) < 0) := by
      rintro ⟨h1_nn, h2_neg⟩
      have hvw_mem : v ∈ S g ∨ w ∈ S g := by
        by_contra hnone
        push Not at hnone
        rw [hsum2, ite_eq_right_of_eq_false _ _ (eq_false hnone.1),
          ite_eq_right_of_eq_false _ _ (eq_false hnone.2)] at h2_neg
        omega
      have h1_le3 : signedGateSum x1 (S g) ≤ 3 := by
        rw [hsum2] at h2_neg
        split_ifs at h2_neg <;> omega
      have hx_band : -2 ≤ signedGateSum x (S g) ∧ signedGateSum x (S g) ≤ 3 := by
        rw [hsum1] at h1_nn h1_le3
        split_ifs at h1_nn h1_le3 <;> omega
      have hr_ex : ∃ r ∈ ({(-1 : Int), 0, 1} : Finset Int),
          signedGateSum x (S g) - 2 * r = 0 ∨ signedGateSum x (S g) - 2 * r = 1 := by
        by_cases hm1 : signedGateSum x (S g) ≤ -1
        · exact ⟨-1, by simp, by omega⟩
        · by_cases h01 : signedGateSum x (S g) ≤ 1
          · exact ⟨0, by simp, by omega⟩
          · exact ⟨1, by simp, by omega⟩
      rcases hr_ex with ⟨r, hr, hcrit_r⟩
      apply hcrit
      rw [Finset.mem_biUnion]
      refine ⟨r, hr, Finset.mem_union.mpr ?_⟩
      rcases hvw_mem with hv | hw
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ g, hv⟩, hcrit_r⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ g, hw⟩, hcrit_r⟩
    unfold gateVal
    split_ifs with ha hb
    · exact le_rfl
    · exact absurd ⟨ha, Int.not_le.mp hb⟩ hx2_nlt
    · norm_num
    · exact le_rfl

/-- **EGMR '20 Theorem 1 (Polynomial Form):**
Every unbiased constant-free distinct-input depth-2 majority circuit `C : UnbiasedMajDepth2 n k`
computing `MAJ_n` on all inputs (`2 ≤ n`) satisfies `egmrConstPoly * n^4 ≤ k^5`
(`egmrConstPoly = 10^{-50}`). -/
theorem egmr20_theorem1_majDepth2_lb {n k : Nat} (hn : 2 ≤ n) (C : UnbiasedMajDepth2 n k)
    (hC : ∀ A : Assign n, C.eval A = majN n A) :
    egmrConstPoly * (n : ℝ) ^ 4 ≤ (k : ℝ) ^ 5 := by
  have hk : 1 ≤ k := le_trans C.top_nonempty C.top_fanIn
  have ht : 1 ≤ C.topWires.length := C.top_nonempty
  have htk : C.topWires.length ≤ k := C.top_fanIn
  rcases lt_or_ge n 103 with hn_small | hn103
  · have hn_le : (n : ℝ) ≤ 102 := by exact_mod_cast (by omega : n ≤ 102)
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk5_ge : (1 : ℝ) ≤ (k : ℝ) ^ 5 := one_le_pow₀ hk_ge
    dsimp only [egmrConstPoly]
    calc (1 / 10 ^ 50 : ℝ) * (n : ℝ) ^ 4
        ≤ (1 / 10 ^ 50 : ℝ) * (102 : ℝ) ^ 4 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn_le 4) (by norm_num)
      _ ≤ 1 := by norm_num
      _ ≤ (k : ℝ) ^ 5 := hk5_ge
  · by_contra hnot
    have hk5 : (k : ℝ) ^ 5 ≤ egmrConstPoly * (n : ℝ) ^ 4 := le_of_not_ge hnot
    obtain ⟨x, u, v, w, hbal, huv, huw, hvw, hxu, hxv, hxw, hcrit⟩ :=
      egmr20_lemma6_critical_witness hn103 ht hk htk C.gateSet
        C.gateSet_card_pos C.gateSet_card_le hk5
    let S := C.gateSet
    let x1 := flipCoord x u
    let x2 := flipCoord (flipCoord x1 v) w
    have hhw1 : hammingWeight x1 = hammingWeight x + 1 := by
      dsimp only [x1]
      rw [hammingWeight_flipCoord]
      simp [hxu]
    have hx1v : x1 v = true := by dsimp only [x1]; rw [flipCoord_ne x huv.symm, hxv]
    have hx1w : x1 w = true := by dsimp only [x1]; rw [flipCoord_ne x huw.symm, hxw]
    have hxv' : (flipCoord x1 v) w = true := by rw [flipCoord_ne x1 hvw.symm, hx1w]
    have hhw' : hammingWeight (flipCoord x1 v) = hammingWeight x := by
      rw [hammingWeight_flipCoord, ite_eq_left_of_eq_true _ _ (eq_true hx1v), hhw1]
      omega
    have hhw2 : hammingWeight x2 = (n + 1) / 2 - 1 := by
      dsimp only [x2]
      rw [hammingWeight_flipCoord, ite_eq_left_of_eq_true _ _ (eq_true hxv'), hhw',
        (isBalanced_iff_hammingWeight x).mp hbal]
    have hmaj2_ff : majN n x2 = false := by
      rw [majN, decide_eq_false_iff_not, not_le, hhw2]
      omega
    have hx_eval : C.eval x = true := by
      rw [hC x]
      exact isBalanced_majN_true hbal
    have hsum_x : 0 ≤ ∑ g : Fin C.topWires.length, gateVal x (S g) :=
      (C.eval_eq_true_iff_sum_gateVal_nonneg x).mp hx_eval
    have hsum_x1 : ∑ g : Fin C.topWires.length, gateVal x (S g) +
        2 * (criticalCount S x u (-1) : Int) ≤
        ∑ g : Fin C.topWires.length, gateVal x1 (S g) := by
      have hsum_le : ∑ g : Fin C.topWires.length,
          (gateVal x (S g) + if g ∈ criticalGates S x u (-1) then (2 : Int) else 0) ≤
          ∑ g : Fin C.topWires.length, gateVal x1 (S g) :=
        Finset.sum_le_sum fun g _ => gateVal_flip_u_step S hxu g
      rw [Finset.sum_add_distrib] at hsum_le
      have hcrit_sum : (∑ g : Fin C.topWires.length,
          if g ∈ criticalGates S x u (-1) then (2 : Int) else 0) =
          2 * (criticalCount S x u (-1) : Int) := by
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          criticalCount]
        ring
      rwa [hcrit_sum] at hsum_le
    let CritVW : Finset (Fin C.topWires.length) :=
      ({(-1 : Int), 0, 1} : Finset Int).biUnion fun r =>
        criticalGates S x v r ∪ criticalGates S x w r
    have hCritVW_card : CritVW.card ≤ criticalCount S x u (-1) := by
      calc CritVW.card
          ≤ ∑ r ∈ ({(-1 : Int), 0, 1} : Finset Int),
              (criticalGates S x v r ∪ criticalGates S x w r).card := Finset.card_biUnion_le
        _ ≤ ∑ r ∈ ({(-1 : Int), 0, 1} : Finset Int),
              (criticalCount S x v r + criticalCount S x w r) :=
            Finset.sum_le_sum fun r _ => Finset.card_union_le _ _
        _ ≤ criticalCount S x u (-1) := hcrit
    have hsum_x2 : ∑ g : Fin C.topWires.length, gateVal x1 (S g) - 2 * (CritVW.card : Int) ≤
        ∑ g : Fin C.topWires.length, gateVal x2 (S g) := by
      have hsum_le : ∑ g : Fin C.topWires.length,
          (gateVal x1 (S g) - if g ∈ CritVW then (2 : Int) else 0) ≤
          ∑ g : Fin C.topWires.length, gateVal x2 (S g) :=
        Finset.sum_le_sum fun g _ => gateVal_flip_vw_step S huv huw hvw hxu hxv hxw g
      rw [Finset.sum_sub_distrib] at hsum_le
      have hcrit_sum : (∑ g : Fin C.topWires.length, if g ∈ CritVW then (2 : Int) else 0) =
          2 * (CritVW.card : Int) := by
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        ring
      rwa [hcrit_sum] at hsum_le
    have hsum_x2_nn : 0 ≤ ∑ g : Fin C.topWires.length, gateVal x2 (S g) := by
      have hcard_i : (CritVW.card : Int) ≤ (criticalCount S x u (-1) : Int) := by
        exact_mod_cast hCritVW_card
      omega
    have hc2_tt : C.eval x2 = true :=
      (C.eval_eq_true_iff_sum_gateVal_nonneg x2).mpr hsum_x2_nn
    rw [hC x2, hmaj2_ff] at hc2_tt
    cases hc2_tt

/-- **EGMR '20 Theorem 1 (`rpow` Form):**
Every unbiased constant-free distinct-input depth-2 majority circuit `C : UnbiasedMajDepth2 n k`
computing `MAJ_n` on all inputs (`2 ≤ n`) satisfies `k ≥ egmrConstRpow * n^{4/5}`
(`egmrConstRpow = 10^{-10}`). -/
theorem egmr20_theorem1_majDepth2_rpow_lb {n k : Nat} (hn : 2 ≤ n) (C : UnbiasedMajDepth2 n k)
    (hC : ∀ A : Assign n, C.eval A = majN n A) :
    egmrConstRpow * (n : ℝ) ^ ((4 : ℝ) / 5) ≤ (k : ℝ) := by
  have h5 := egmr20_theorem1_majDepth2_lb hn C hC
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr := Real.rpow_le_rpow (by dsimp only [egmrConstPoly]; positivity) h5
    (show (0 : ℝ) ≤ (1 : ℝ) / 5 by norm_num)
  have hc_pow : (egmrConstPoly : ℝ) ^ ((1 : ℝ) / 5) = egmrConstRpow := by
    rw [← egmrConstRpow_spec.2, ← Real.rpow_natCast, ← Real.rpow_mul egmrConstRpow_spec.1.le]
    norm_num
  have h_lhs : (egmrConstPoly * (n : ℝ) ^ 4) ^ ((1 : ℝ) / 5) =
      egmrConstRpow * (n : ℝ) ^ ((4 : ℝ) / 5) := by
    rw [Real.mul_rpow (by dsimp only [egmrConstPoly]; positivity) (by positivity),
      hc_pow, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul hn_pos.le]
    ring_nf
  have h_rhs : ((k : ℝ) ^ 5) ^ ((1 : ℝ) / 5) = (k : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  linarith only [hr, h_lhs, h_rhs]

end Theorem1

end PNP.EGMR20MajOfMajEightFifthsLBTheorem

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.COS15AdditionDepthTheoremCore
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Shallow Addition Upper Bounds (`COS15` §3)

This module formalizes the monotone majority upper bound (§3, `Theorem 2`) of Chen, Oliveira,
and Servedio, *"Addition is Harder than Counting for Shallow Monotone Circuits"* (*STOC 2017*,
`https://doi.org/10.1145/3055399.3055425`; `https://arxiv.org/abs/1508.03061`):

1. **Layered `MonMajCircuit` Combinator:**
   - Weighted threshold gate replication (`repeatWires`, `weightedThrGate`) and batched layer
     appending (`eval_batch_layer`, `layer_valid_append`, `layer_depths_append`).
2. **Conditional Carry Tree & Depth-`d` Monotone Majority Upper Bound (`COS15` §3):**
   - Defines block partial sums (`blockSum`) and conditional carries (`condCarry`), proving block
     carry monotonicity (`claim3_1_condCarry_mono`) and Euclidean base-`k` carry-tree equivalence
     (`lemma3_2_base_k_tree`).
   - Builds the explicit recursive `MonMajCircuit` `buildCarryTreeCircuit` for `U_{k, N}` and
     proves both the constructive `Nat` upper bound (`cos15_theorem2_depth_ub_nat`) and the
     real-exponent bound `size ≤ 2^{6(N^{1/d} log₂ k + log₂ N)}` (`cos15_theorem2_depth_ub`),
     using LSB zero-padding (`restrictCircuitLSB`, `[COS15-E2]`). Appendix A (`[BW05]`) is
     deliberately excluded; §4.1 (`Theorem 3` / `Lemma 4.1`) lives in
     `PNP.COS15ShallowAC0SeparationCore`.
-/

set_option autoImplicit false

namespace PNP.COS15AdditionCarryUpperBoundCore

open scoped BigOperators
open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton hiding Word
open PNP.COS15MonotoneMajorityCore
open PNP.COS15AdditionDepthLowerBoundCore
open PNP.COS15AdditionDepthTheoremCore

/-! ## Section 1: Layered `MonMajCircuit` Weighted Threshold Combinator -/

/-- Replicates each wire index `p.2` with multiplicity `p.1` for unweighted `THR` gates. -/
def repeatWires (ws : List (Nat × Nat)) : List Nat :=
  (ws.map fun p => List.replicate p.1 p.2).flatten

/-- Total length of `repeatWires ws` equals the sum of weights. -/
theorem repeatWires_length (ws : List (Nat × Nat)) :
    (repeatWires ws).length = (ws.map Prod.fst).sum := by
  induction ws with
  | nil => rfl
  | cons p ps ih =>
      simp only [repeatWires, List.map_cons, List.flatten_cons, List.length_append,
        List.length_replicate, List.sum_cons]
      exact congrArg (p.1 + ·) ih

/-- Active wire count in `repeatWires ws` equals the weighted sum of active wire lookups. -/
theorem repeatWires_filter_length (vals : List Bool) (ws : List (Nat × Nat)) :
    ((repeatWires ws).filter (OracleCircuit.lookup vals)).length =
      (ws.map fun p => if OracleCircuit.lookup vals p.2 then p.1 else 0).sum := by
  induction ws with
  | nil => rfl
  | cons p ps ih =>
      simp only [repeatWires, List.map_cons, List.flatten_cons, List.filter_append,
        List.length_append, List.sum_cons]
      have hp : ((List.replicate p.1 p.2).filter (OracleCircuit.lookup vals)).length =
          if OracleCircuit.lookup vals p.2 then p.1 else 0 := by
        cases h : OracleCircuit.lookup vals p.2 with
        | true => simp [h]
        | false => simp [h]
      exact congrArg₂ (· + ·) hp ih

/-- Weighted `THR` gate backed by duplicated input wires. -/
def weightedThrGate (thr : Nat) (ws : List (Nat × Nat)) : MonMajGateOp :=
  .thr thr (repeatWires ws)

private theorem monMajDepths_length (gs : List MonMajGateOp) :
    (monMajDepths gs).length = gs.length := by
  unfold monMajDepths
  suffices h : ∀ (l : List MonMajGateOp) (ds : List Nat),
      (l.foldl (fun acc g => acc ++ [monMajGateDepth acc g]) ds).length =
        ds.length + l.length by
    simpa using h gs []
  intro l
  induction l with
  | nil => intro ds; simp
  | cons g gs ih =>
      intro ds
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem monMajDepths_prefix (gs₁ gs₂ : List MonMajGateOp) {i : Nat}
    (hi : i < gs₁.length) :
    (monMajDepths (gs₁ ++ gs₂)).getD i 0 = (monMajDepths gs₁).getD i 0 := by
  unfold monMajDepths
  rw [List.foldl_append]
  have hlen : i < (gs₁.foldl (fun acc g => acc ++ [monMajGateDepth acc g]) []).length := by
    have : (gs₁.foldl (fun acc g => acc ++ [monMajGateDepth acc g]) []).length = gs₁.length :=
      monMajDepths_length gs₁
    omega
  suffices h : ∀ (l : List MonMajGateOp) (ds : List Nat), i < ds.length →
      (l.foldl (fun acc g => acc ++ [monMajGateDepth acc g]) ds).getD i 0 = ds.getD i 0 by
    exact h gs₂ _ hlen
  intro l
  induction l with
  | nil => intro ds _; rfl
  | cons g gs ih =>
      intro ds hlt
      rw [List.foldl_cons, ih _ (by rw [List.length_append, List.length_singleton]; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private theorem monMajDepths_append_eq (gs₁ gs₂ : List MonMajGateOp) :
    ∃ ds₂ : List Nat,
      ds₂.length = gs₂.length ∧ monMajDepths (gs₁ ++ gs₂) = monMajDepths gs₁ ++ ds₂ := by
  unfold monMajDepths
  rw [List.foldl_append]
  suffices h : ∀ (l : List MonMajGateOp) (ds : List Nat),
      ∃ ds₂ : List Nat, ds₂.length = l.length ∧
        l.foldl (fun acc g => acc ++ [monMajGateDepth acc g]) ds = ds ++ ds₂ from
    h gs₂ _
  intro l
  induction l with
  | nil => intro ds; exact ⟨[], rfl, (List.append_nil _).symm⟩
  | cons g gs ih =>
      intro ds
      rcases ih (ds ++ [monMajGateDepth ds g]) with ⟨ds₂, hlen, heq⟩
      refine ⟨monMajGateDepth ds g :: ds₂, by simp [hlen], ?_⟩
      rw [List.foldl_cons, heq, List.append_assoc, List.singleton_append]

private theorem monMajEvalGates_len (x : Word) (gs : List MonMajGateOp) (prev : List Bool) :
    (monMajEvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [monMajEvalGates]
  | cons g gs ih =>
      simp only [monMajEvalGates, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem monMajEvalGates_pref (x : Word) (gs : List MonMajGateOp) (prev : List Bool)
    {k : Nat} (hk : k < prev.length) :
    OracleCircuit.lookup (monMajEvalGates x gs prev) k = OracleCircuit.lookup prev k := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [monMajEvalGates, List.foldl_cons] at ih ⊢
      rw [ih _ (by rw [List.length_append, List.length_singleton]; omega)]
      simp only [OracleCircuit.lookup, List.getElem?_append_left hk]

private theorem monMajEvalGates_snoc (x : Word) (g : MonMajGateOp) (prev : List Bool) :
    OracleCircuit.lookup (monMajEvalGates x [g] prev) prev.length = g.eval x prev := by
  simp only [monMajEvalGates, List.foldl_cons, List.foldl_nil, OracleCircuit.lookup,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some]

private theorem monMajSize_append (gs₁ gs₂ : List MonMajGateOp) :
    (gs₁ ++ gs₂).foldl (fun acc g => acc + g.size) 0 =
      gs₁.foldl (fun acc g => acc + g.size) 0 + gs₂.foldl (fun acc g => acc + g.size) 0 := by
  rw [List.foldl_append]
  suffices h : ∀ (l : List MonMajGateOp) (init : Nat),
      l.foldl (fun acc g => acc + g.size) init =
        init + l.foldl (fun acc g => acc + g.size) 0 from
    h gs₂ _
  intro l
  induction l with
  | nil => intro init; simp
  | cons g gs ih =>
      intro init
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + g.size), ih g.size, Nat.add_assoc]

private theorem monMajGateDepth_thr_le (ds : List Nat) (thr : Nat) (srcs : List Nat) (D : Nat)
    (hsrcs : ∀ s ∈ srcs, ds.getD s 0 ≤ D) :
    monMajGateDepth ds (.thr thr srcs) ≤ D + 1 := by
  dsimp only [monMajGateDepth]
  suffices h : ∀ (l : List Nat) (acc : Nat), acc ≤ D → (∀ s ∈ l, ds.getD s 0 ≤ D) →
      l.foldl (fun a s => max a (ds.getD s 0)) acc ≤ D by
    have := h srcs 0 (Nat.zero_le D) hsrcs
    omega
  intro l
  induction l with
  | nil => intro acc h _; exact h
  | cons s l ih =>
      intro acc h ha
      rw [List.foldl_cons]
      exact ih _ (max_le h (ha s (by simp))) fun s' hs' => ha s' (by simp [hs'])

private theorem monMajGate_eval_congr_lt (x : Word) (vals₁ vals₂ : List Bool)
    (k : Nat) (hagree : ∀ s < k, OracleCircuit.lookup vals₁ s = OracleCircuit.lookup vals₂ s)
    (g : MonMajGateOp) (vc : Nat) (hval : g.valid vc k = true) :
    g.eval x vals₁ = g.eval x vals₂ := by
  cases g with
  | const _ | input _ => rfl
  | thr thr srcs =>
      simp only [MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hval
      simp only [MonMajGateOp.eval]
      have hfil : srcs.filter (OracleCircuit.lookup vals₁) =
          srcs.filter (OracleCircuit.lookup vals₂) :=
        List.filter_congr fun s hs => by rw [hagree s (hval s hs)]
      rw [hfil]

private theorem eval_batch_layer (x : Word) (vc : Nat) (prevGs batch : List MonMajGateOp)
    (hbatch : ∀ g ∈ batch, g.valid vc prevGs.length = true)
    (j : Nat) (hj : j < batch.length) :
    OracleCircuit.lookup (monMajEvalGates x (prevGs ++ batch) []) (prevGs.length + j) =
      (batch[j]'hj).eval x (monMajEvalGates x prevGs []) := by
  have hsplit : batch = batch.take j ++ ([batch[j]'hj] ++ batch.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j batch]
    congr 1
    exact List.drop_eq_getElem_cons hj
  conv_lhs =>
    unfold monMajEvalGates
    rw [hsplit, ← List.append_assoc, ← List.append_assoc, List.foldl_append, List.foldl_append]
  have hlen1 : (monMajEvalGates x (prevGs ++ batch.take j) []).length = prevGs.length + j := by
    rw [monMajEvalGates_len, List.length_nil, Nat.zero_add, List.length_append, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  have hlen2 : prevGs.length + j <
      (monMajEvalGates x [batch[j]'hj] (monMajEvalGates x (prevGs ++ batch.take j) [])).length := by
    rw [monMajEvalGates_len, hlen1, List.length_singleton]
    omega
  change OracleCircuit.lookup (monMajEvalGates x (batch.drop (j + 1))
    (monMajEvalGates x [batch[j]'hj] (monMajEvalGates x (prevGs ++ batch.take j) [])))
    (prevGs.length + j) = _
  rw [monMajEvalGates_pref x (batch.drop (j + 1)) _ hlen2, ← hlen1, monMajEvalGates_snoc]
  refine monMajGate_eval_congr_lt x _ _ prevGs.length (fun s hs => ?_) (batch[j]'hj) vc
    (hbatch _ (List.getElem_mem hj))
  have hlu2 : OracleCircuit.lookup (monMajEvalGates x (prevGs ++ batch.take j) []) s =
      OracleCircuit.lookup (monMajEvalGates x prevGs []) s := by
    unfold monMajEvalGates
    rw [List.foldl_append]
    change OracleCircuit.lookup (monMajEvalGates x (batch.take j) (monMajEvalGates x prevGs [])) s =
      OracleCircuit.lookup (monMajEvalGates x prevGs []) s
    have hsl : s < (monMajEvalGates x prevGs []).length := by
      rw [monMajEvalGates_len, List.length_nil, Nat.zero_add]
      exact hs
    exact monMajEvalGates_pref x (batch.take j) _ hsl
  exact hlu2

private theorem layer_valid_append {vc : Nat} (prevGs batch : List MonMajGateOp)
    (hprev : ∀ i : Fin prevGs.length, (prevGs[i.val]).valid vc i.val = true)
    (hbatch : ∀ g ∈ batch, g.valid vc prevGs.length = true) :
    ∀ i : Fin (prevGs ++ batch).length,
      (let gs := prevGs ++ batch; gs[i.val]).valid vc i.val = true := by
  intro ⟨i, hi⟩
  dsimp only
  by_cases hp : i < prevGs.length
  · rw [List.getElem_append_left hp]
    exact hprev ⟨i, hp⟩
  · have hle : prevGs.length ≤ i := Nat.le_of_not_lt hp
    rw [List.getElem_append_right hle]
    have hmem : batch[i - prevGs.length]'(by rw [List.length_append] at hi; omega) ∈ batch :=
      List.getElem_mem _
    have hvb := hbatch _ hmem
    cases hg : batch[i - prevGs.length]'(by rw [List.length_append] at hi; omega) with
    | const _ => rfl
    | input idx => rw [hg] at hvb; exact hvb
    | thr thr srcs =>
        rw [hg] at hvb
        simp only [MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hvb ⊢
        intro s hs
        exact lt_of_lt_of_le (hvb s hs) hle

private theorem layer_depths_append (prevGs batch : List MonMajGateOp) (D : Nat)
    (hprev : ∀ i < prevGs.length, (monMajDepths prevGs).getD i 0 ≤ D)
    (hbatch : ∀ thr srcs, MonMajGateOp.thr thr srcs ∈ batch →
      ∀ s ∈ srcs, s < prevGs.length) :
    ∀ i < (prevGs ++ batch).length, (monMajDepths (prevGs ++ batch)).getD i 0 ≤ D + 1 := by
  suffices h : ∀ (l : List MonMajGateOp),
      (∀ g ∈ l, match g with
        | .const _ | .input _ => True
        | .thr _ srcs => ∀ s ∈ srcs, s < prevGs.length) →
      ∀ i < (prevGs ++ l).length, (monMajDepths (prevGs ++ l)).getD i 0 ≤ D + 1 by
    refine h batch (fun g hg => ?_)
    cases g with
    | const _ | input _ => trivial
    | thr thr srcs => exact hbatch thr srcs hg
  intro l hl
  induction l using List.reverseRecOn with
  | nil =>
      intro i hi
      rw [List.append_nil] at hi ⊢
      exact Nat.le_trans (hprev i hi) (Nat.le_succ D)
  | append_singleton l g ih =>
      have hl' : ∀ g' ∈ l, match g' with
          | .const _ | .input _ => True
          | .thr _ srcs => ∀ s ∈ srcs, s < prevGs.length :=
        fun g' hg' => hl g' (by simp [hg'])
      have ih' := ih hl'
      intro i hi
      rw [← List.append_assoc] at hi ⊢
      have hlen : (prevGs ++ l).length < (prevGs ++ l ++ [g]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      by_cases hilt : i < (prevGs ++ l).length
      · rw [monMajDepths_prefix (prevGs ++ l) [g] hilt]
        exact ih' i hilt
      · have hieq : i = (prevGs ++ l).length := by
          rw [List.length_append, List.length_singleton] at hi
          omega
        subst hieq
        have hdp_eq : (monMajDepths ((prevGs ++ l) ++ [g])).getD (prevGs ++ l).length 0 =
            monMajGateDepth (monMajDepths (prevGs ++ l)) g := by
          unfold monMajDepths
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hlen_d : (List.foldl (fun ds g => ds ++ [monMajGateDepth ds g]) [] (prevGs ++ l)).length =
              (prevGs ++ l).length := monMajDepths_length (prevGs ++ l)
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen_d),
            hlen_d, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hdp_eq]
        have hg_mem : g ∈ l ++ [g] := by simp
        cases g with
        | const _ | input _ => simp [monMajGateDepth]
        | thr thr srcs =>
            have hsrcs := hl (.thr thr srcs) hg_mem
            refine monMajGateDepth_thr_le _ thr srcs D fun s hs => ?_
            have hs_lt := hsrcs s hs
            rw [monMajDepths_prefix prevGs l hs_lt]
            exact hprev s hs_lt

private theorem max_le_of_all_depths_le (gs : List MonMajGateOp) (D : Nat)
    (h : ∀ i < gs.length, (monMajDepths gs).getD i 0 ≤ D) :
    (monMajDepths gs).foldl max 0 ≤ D := by
  suffices hs : ∀ (i : Nat) (l : List Nat) (acc : Nat), acc ≤ D →
      (∀ j < l.length, l.getD j 0 ≤ D) → l.foldl max acc ≤ D by
    exact hs 0 (monMajDepths gs) 0 (Nat.zero_le D) fun j hj =>
      h j (monMajDepths_length gs ▸ hj)
  intro _ l
  induction l with
  | nil => intro acc ha _; exact ha
  | cons a l ih =>
      intro acc ha hl
      rw [List.foldl_cons]
      refine ih (max acc a) (max_le ha ?_) fun j hj => ?_
      · have h0 := hl 0 (by simp)
        simpa using h0
      · have hj' := hl (j + 1) (by simpa using Nat.succ_lt_succ hj)
        simpa using hj'

/-! ## Section 2: Conditional Carry Bits, `Claim 3.1`, `Lemma 3.2`, & `Theorem 2` (`COS15` §3) -/

/-- Weighted column-block sum over columns `a .. a + m - 1` (MSB at column `a`, weight `2^{m-1}`). -/
def blockSum {k N : Nat} (a m : Nat) (x : Mat k N) : Nat :=
  ∑ j : Fin m, 2 ^ (m - 1 - j.val) * ∑ i : Fin k,
    if h : a + j.val < N then (if x i ⟨a + j.val, h⟩ then 1 else 0) else 0

/-- Conditional carry bit `c_{α, β}^{(a, m)}(x)`: `true` iff `blockSum a m x + β ≥ α * 2^m`. -/
def condCarry {k N : Nat} (a m α β : Nat) (x : Mat k N) : Bool :=
  decide (α * 2 ^ m ≤ blockSum a m x + β)

private theorem sum_pow_two_sub_one (m : Nat) :
    (∑ j : Fin m, 2 ^ (m - 1 - j.val)) = 2 ^ m - 1 := by
  rw [Fin.sum_univ_eq_sum_range (n := m) (fun j => 2 ^ (m - 1 - j))]
  have hgen : ∀ a, a ≤ m → (∑ j ∈ Finset.range a, 2 ^ (m - 1 - j)) = 2 ^ m - 2 ^ (m - a) := by
    intro a
    induction a with
    | zero => intro _; simp
    | succ a ih =>
        intro ha
        rw [Finset.sum_range_succ, ih (by omega)]
        have hlt : 2 ^ (m - (a + 1)) < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
        have hstep : 2 ^ (m - a) = 2 ^ (m - (a + 1)) + 2 ^ (m - 1 - a) := by
          have hexp1 : m - a = (m - 1 - a) + 1 := by omega
          have hexp2 : m - (a + 1) = m - 1 - a := by omega
          rw [hexp1, hexp2, Nat.pow_succ, Nat.mul_two]
        have hle1 : 2 ^ (m - a) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        have hle2 : 2 ^ (m - (a + 1)) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        omega
  simpa [Nat.sub_self] using hgen m (le_refl m)

/-- Upper bound `blockSum a m x ≤ k * (2^m - 1)`. -/
theorem blockSum_le {k N : Nat} (a m : Nat) (x : Mat k N) :
    blockSum a m x ≤ k * (2 ^ m - 1) := by
  calc blockSum a m x
      ≤ ∑ j : Fin m, 2 ^ (m - 1 - j.val) * k := by
        refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
        calc (∑ i : Fin k, if h : a + j.val < N then
                (if x i ⟨a + j.val, h⟩ then 1 else 0) else 0)
            ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = k := by simp
    _ = (∑ j : Fin m, 2 ^ (m - 1 - j.val)) * k := (Finset.sum_mul _ _ _).symm
    _ = (2 ^ m - 1) * k := by rw [sum_pow_two_sub_one]
    _ = k * (2 ^ m - 1) := Nat.mul_comm _ _

/-- `blockSum 0 N x = additionSum x`. -/
theorem blockSum_full_eq {k N : Nat} (x : Mat k N) :
    blockSum 0 N x = additionSum x := by
  unfold blockSum additionSum
  refine Finset.sum_congr rfl fun j _ => congrArg (2 ^ (N - 1 - j.val) * ·) ?_
  refine Finset.sum_congr rfl fun i _ => by simp [j.isLt]

/-- Splitting `blockSum a (m₁ + m₂) x = 2^{m₂} * blockSum a m₁ x + blockSum (a + m₁) m₂ x`. -/
theorem blockSum_add {k N : Nat} (a m₁ m₂ : Nat) (x : Mat k N) :
    blockSum a (m₁ + m₂) x = 2 ^ m₂ * blockSum a m₁ x + blockSum (a + m₁) m₂ x := by
  unfold blockSum
  rw [Fin.sum_univ_add]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : m₁ + m₂ - 1 - j.val = (m₁ - 1 - j.val) + m₂ := by omega
    simp only [Fin.val_castAdd, hexp, Nat.pow_add]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : m₁ + m₂ - 1 - (m₁ + j.val) = m₂ - 1 - j.val := by omega
    have hidx : a + (m₁ + j.val) = (a + m₁) + j.val := by omega
    simp only [Fin.val_natAdd, hexp, hidx]

/-- **COS15 Claim 3.1:** Whenever `k - 1 ≤ 2^m`, the conditional carry `condCarry a m α β x` is
antitone in `(α, β)` under the ordering `(α, β) ≺ (α', β')` (`α < α' ∨ (α = α' ∧ β ≥ β')`). -/
theorem claim3_1_condCarry_mono {k N m : Nat} (hk : k - 1 ≤ 2 ^ m)
    {a α β α' β' : Nat} (hβ' : β' ≤ k - 1)
    (hord : α < α' ∨ (α = α' ∧ β' ≤ β)) (x : Mat k N) :
    condCarry a m α' β' x = true → condCarry a m α β x = true := by
  simp only [condCarry, decide_eq_true_eq]
  intro h
  rcases hord with hlt | ⟨rfl, hle⟩
  · have h1 : α + 1 ≤ α' := hlt
    have h2 : (α + 1) * 2 ^ m ≤ α' * 2 ^ m := Nat.mul_le_mul_right _ h1
    rw [Nat.succ_mul] at h2
    omega
  · omega

private theorem condCarry_one_block_iff {k N m : Nat} (hk1 : 1 ≤ k) (hkm : k ≤ 2 ^ m)
    (a : Nat) (x : Mat k N) {u q : Nat} (hq : q < k) (hu : u ≤ k - 1) :
    decide (u * k ≤ (∑ α ∈ Finset.Ico 1 k, ∑ β ∈ Finset.range k,
        if condCarry a m α β x = true then 1 else 0) + q) =
      condCarry a m u q x := by
  let C := ∑ α ∈ Finset.Ico 1 k, ∑ β ∈ Finset.range k,
    if condCarry a m α β x = true then 1 else 0
  change decide (u * k ≤ C + q) = condCarry a m u q x
  have h1 : k - 1 ≤ 2 ^ m := by omega
  let S : Finset (Nat × Nat) :=
    ((Finset.Ico 1 k) ×ˢ (Finset.range k)).filter fun p => condCarry a m p.1 p.2 x = true
  have hC_card : C = S.card := by
    dsimp only [C, S]
    rw [Finset.card_filter, Finset.sum_product]
  by_cases hC0 : C = 0
  · rw [hC0, Nat.zero_add]
    have hnone : ∀ α ∈ Finset.Ico 1 k, ∀ β ∈ Finset.range k, condCarry a m α β x = false := by
      intro α hα β hβ
      have hcard0 : S.card = 0 := hC_card.symm.trans hC0
      have hnot : (α, β) ∉ S := by rw [Finset.card_eq_zero.mp hcard0]; simp
      simp only [S, Finset.mem_filter, Finset.mem_product, not_and] at hnot
      exact Bool.eq_false_iff.mpr (hnot ⟨hα, hβ⟩)
    cases u with
    | zero =>
        simp [condCarry]
    | succ u' =>
        have hfalse : condCarry a m (u' + 1) q x = false := by
          by_cases h1lt : 1 < k
          · have h10 : condCarry a m 1 (k - 1) x = false :=
              hnone 1 (Finset.mem_Ico.mpr ⟨le_refl 1, h1lt⟩)
                (k - 1) (Finset.mem_range.mpr (by omega))
            by_contra hc
            have ht : condCarry a m (u' + 1) q x = true := Bool.eq_true_of_not_eq_false hc
            have hord : 1 < u' + 1 ∨ (1 = u' + 1 ∧ q ≤ k - 1) := by
              by_cases hu0 : u' = 0
              · subst hu0; exact Or.inr ⟨rfl, by omega⟩
              · exact Or.inl (by omega)
            have h' := claim3_1_condCarry_mono h1 (by omega : q ≤ k - 1) hord x ht
            rw [h10] at h'; cases h'
          · have hk1' : k = 1 := by omega
            subst hk1'; simp at hu
        rw [hfalse]
        have hk_le : k ≤ (u' + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos u')
        exact decide_eq_false (by omega)
  · have hk_gt1 : 1 < k := by
      by_contra hle
      have hk1' : k = 1 := by omega
      subst hk1'
      simp [C] at hC0
    have hne : S.Nonempty := Finset.card_pos.mp (hC_card ▸ Nat.pos_of_ne_zero hC0)
    let key : Nat × Nat → Nat := fun p => p.1 * k + (k - 1 - p.2)
    have hkey_inj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, key p₁ = key p₂ → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
      have hp₂' := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
      have hb₁ : k - 1 - p₁.2 < k := by rw [Finset.mem_range] at hp₁'; omega
      have hb₂ : k - 1 - p₂.2 < k := by rw [Finset.mem_range] at hp₂'; omega
      have ha_eq : p₁.1 = p₂.1 := by
        have := congrArg (· / k) heq
        dsimp only [key] at this
        rw [Nat.mul_comm p₁.1 k, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt hb₁,
          Nat.mul_comm p₂.1 k, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt hb₂] at this
        omega
      have hb_eq : p₁.2 = p₂.2 := by
        rw [Finset.mem_range] at hp₁' hp₂'
        dsimp only [key] at heq
        rw [ha_eq] at heq
        omega
      exact Prod.ext ha_eq hb_eq
    have himg : (S.image key).Nonempty := hne.image key
    let mkey := (S.image key).max' himg
    have hmkey_mem : mkey ∈ S.image key := Finset.max'_mem _ himg
    rcases Finset.mem_image.mp hmkey_mem with ⟨⟨αs, βs⟩, hmem_s, hkey_eq⟩
    have hmem_p := Finset.mem_product.mp (Finset.mem_filter.mp hmem_s).1
    have hαs_ge : 1 ≤ αs := (Finset.mem_Ico.mp hmem_p.1).1
    have hαs_lt : αs < k := (Finset.mem_Ico.mp hmem_p.1).2
    have hβs_lt : βs < k := Finset.mem_range.mp hmem_p.2
    have hcond_s : condCarry a m αs βs x = true := (Finset.mem_filter.mp hmem_s).2
    have hS_iff : ∀ p ∈ (Finset.Ico 1 k) ×ˢ (Finset.range k),
        p ∈ S ↔ key p ≤ key (αs, βs) := by
      intro p hp
      have hp' := Finset.mem_product.mp hp
      have hpα := Finset.mem_Ico.mp hp'.1
      have hpβ := Finset.mem_range.mp hp'.2
      constructor
      · intro hps
        have hle := Finset.le_max' (S.image key) (key p) (Finset.mem_image_of_mem key hps)
        simpa [mkey, hkey_eq] using hle
      · intro hle
        rw [Finset.mem_filter]
        refine ⟨hp, ?_⟩
        have hord : p.1 < αs ∨ (p.1 = αs ∧ βs ≤ p.2) := by
          dsimp only [key] at hle
          by_cases hpa : p.1 < αs
          · exact Or.inl hpa
          · have hpa_le : p.1 ≤ αs := by
              by_contra hgt
              have h1 : αs + 1 ≤ p.1 := by omega
              have h2 : (αs + 1) * k ≤ p.1 * k := Nat.mul_le_mul_right k h1
              rw [Nat.succ_mul] at h2
              omega
            have hpeq : p.1 = αs := by omega
            subst hpeq
            exact Or.inr ⟨rfl, by omega⟩
        exact claim3_1_condCarry_mono h1 (by omega : βs ≤ k - 1) hord x hcond_s
    have hC_exact : C = (αs - 1) * k + (k - βs) := by
      rw [hC_card]
      have hcard_img : S.card = (S.image key).card :=
        (Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => hkey_inj p₁ hp₁ p₂ hp₂ heq).symm
      have himg_eq : S.image key = Finset.Ico k (key (αs, βs) + 1) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro ⟨p, hp, rfl⟩
          have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have hle : key p ≤ key (αs, βs) := (hS_iff p (Finset.mem_filter.mp hp).1).mp hp
          have h1 : 1 ≤ p.1 := (Finset.mem_Ico.mp hp'.1).1
          have h2 : k ≤ p.1 * k := by simpa using Nat.mul_le_mul_right k h1
          exact ⟨by dsimp only [key]; omega, by omega⟩
        · intro ⟨hv1, hv2⟩
          let q0 := v / k
          let r0 := v % k
          have hq0_ge : 1 ≤ q0 := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by simpa using hv1)
          have hq0_le : q0 ≤ αs := by
            have hlt : v < (αs + 1) * k := by dsimp only [key] at hv2; rw [Nat.succ_mul]; omega
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr hlt
            omega
          let p : Nat × Nat := (q0, k - 1 - r0)
          have hr0_lt : r0 < k := Nat.mod_lt v (by omega)
          have hp_mem : p ∈ (Finset.Ico 1 k) ×ˢ (Finset.range k) :=
            Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hq0_ge, lt_of_le_of_lt hq0_le hαs_lt⟩,
              Finset.mem_range.mpr (by dsimp only [p]; omega)⟩
          have hkey_p : key p = v := by
            dsimp only [key, p]
            have hr0_eq : k - 1 - (k - 1 - r0) = r0 := by omega
            rw [hr0_eq, Nat.mul_comm q0 k]
            exact Nat.div_add_mod v k
          refine ⟨p, (hS_iff p hp_mem).mpr (by omega), hkey_p⟩
      rw [hcard_img, himg_eq, Nat.card_Ico]
      dsimp only [key]
      have hα_sub : αs * k = (αs - 1) * k + k := by
        conv_lhs => rw [show αs = (αs - 1) + 1 by omega, Nat.succ_mul]
      omega
    have hub_block : blockSum a m x + q < (αs + 1) * 2 ^ m := by
      by_cases hα_top : αs + 1 < k
      · by_contra hge
        have hlt_false : (αs + 1, q) ∈ S := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hα_top⟩,
            Finset.mem_range.mpr hq⟩, decide_eq_true (Nat.le_of_not_lt hge)⟩
        have hle := (hS_iff (αs + 1, q) (Finset.mem_filter.mp hlt_false).1).mp hlt_false
        dsimp only [key] at hle
        rw [Nat.succ_mul] at hle
        omega
      · have hα_eq : αs + 1 = k := by omega
        have hbs := blockSum_le (k := k) (N := N) a m x
        have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hk_le : k ≤ k * 2 ^ m := Nat.le_mul_of_pos_right k h2m_pos
        have hkm' : k * (2 ^ m - 1) + k = k * 2 ^ m := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
        rw [hα_eq]; omega
    by_cases hq_ge : βs ≤ q
    · have hc_ge : αs * k ≤ C + q := by
        rw [hC_exact]
        have : (αs - 1) * k + k = αs * k := by
          conv_rhs => rw [show αs = (αs - 1) + 1 by omega, Nat.succ_mul]
        omega
      have hc_lt : C + q < (αs + 1) * k := by
        rw [hC_exact, Nat.succ_mul]
        have : (αs - 1) * k + k = αs * k := by
          conv_rhs => rw [show αs = (αs - 1) + 1 by omega, Nat.succ_mul]
        omega
      have hbs_ge : αs * 2 ^ m ≤ blockSum a m x + q := by
        simp only [condCarry, decide_eq_true_eq] at hcond_s; omega
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, condCarry]
      constructor
      · intro huk
        have hu_le : u ≤ αs := by
          by_contra hgt
          have : (αs + 1) * k ≤ u * k := Nat.mul_le_mul_right k (by omega)
          omega
        exact le_trans (Nat.mul_le_mul_right _ hu_le) hbs_ge
      · intro hub
        have hu_le : u ≤ αs := by
          by_contra hgt
          have : (αs + 1) * 2 ^ m ≤ u * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
          omega
        exact le_trans (Nat.mul_le_mul_right k hu_le) hc_ge
    · have hc_ge : (αs - 1) * k ≤ C + q := by rw [hC_exact]; omega
      have hc_lt : C + q < αs * k := by
        rw [hC_exact]
        have : (αs - 1) * k + k = αs * k := by
          conv_rhs => rw [show αs = (αs - 1) + 1 by omega, Nat.succ_mul]
        omega
      have hbs_lt : blockSum a m x + q < αs * 2 ^ m := by
        by_contra hge
        have hq_mem : (αs, q) ∈ S := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hαs_ge, hαs_lt⟩,
            Finset.mem_range.mpr hq⟩, decide_eq_true (Nat.le_of_not_lt hge)⟩
        have hle := (hS_iff (αs, q) (Finset.mem_filter.mp hq_mem).1).mp hq_mem
        dsimp only [key] at hle
        omega
      have hbs_ge : (αs - 1) * 2 ^ m ≤ blockSum a m x + q := by
        by_cases hα1 : αs = 1
        · simp [hα1]
        · have hprev := claim3_1_condCarry_mono h1 (by omega : βs ≤ k - 1)
            (Or.inl (by omega : αs - 1 < αs)) x hcond_s (β := 0)
          simp only [condCarry, decide_eq_true_eq, Nat.add_zero] at hprev
          omega
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, condCarry]
      constructor
      · intro huk
        have hu_le : u ≤ αs - 1 := by
          by_contra hgt
          have : αs * k ≤ u * k := Nat.mul_le_mul_right k (by omega)
          omega
        exact le_trans (Nat.mul_le_mul_right _ hu_le) hbs_ge
      · intro hub
        have hu_le : u ≤ αs - 1 := by
          by_contra hgt
          have : αs * 2 ^ m ≤ u * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
          omega
        exact le_trans (Nat.mul_le_mul_right k hu_le) hc_ge

/-- Carry count of block `γ` (`0 .. n-1`) summed over `1 ≤ α < k` and `0 ≤ β < k`. -/
def blockCarryCount {k N : Nat} (a m : Nat) (x : Mat k N) : Nat :=
  ∑ α ∈ Finset.Ico 1 k, ∑ β ∈ Finset.range k,
    if condCarry a m α β x = true then 1 else 0

private theorem blockCarryCount_le {k N : Nat} (_hk1 : 1 ≤ k) (a m : Nat) (x : Mat k N) :
    blockCarryCount a m x ≤ (k - 1) * k := by
  calc blockCarryCount a m x
      ≤ ∑ _α ∈ Finset.Ico 1 k, ∑ _β ∈ Finset.range k, 1 := by
        refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
    _ = (k - 1) * k := by simp [Nat.card_Ico]

/-- **COS15 Lemma 3.2:** If `k ≤ 2^m` (`m ≥ log₂ k`), splitting `[a, a + n * m)` into `n` blocks of
width `m` computes `condCarry a (n * m) u v x` as a base-`k` threshold over `blockCarryCount`. -/
theorem lemma3_2_base_k_tree {k N m : Nat} (hk1 : 1 ≤ k) (hkm : k ≤ 2 ^ m)
    (n : Nat) : ∀ (a u v : Nat) (x : Mat k N), v < k → u ≤ k - 1 →
    decide (u * k ^ n ≤ v + ∑ γ : Fin n,
        blockCarryCount (a + γ.val * m) m x * k ^ (n - 1 - γ.val)) =
      condCarry a (n * m) u v x := by
  induction n with
  | zero =>
      intro a u v x hv hu
      simp only [Nat.pow_zero, Nat.mul_one, Fin.sum_univ_zero, Nat.add_zero, condCarry,
        Nat.zero_mul]
      have hbs : blockSum a 0 x = 0 := by simp [blockSum]
      rw [hbs, Nat.zero_add]
  | succ n ih =>
      intro a u v x hv hu
      have hk_pos : 0 < k := hk1
      have hkn_pos : 0 < k ^ n := Nat.pow_pos hk_pos
      have h2nm_pos : 0 < 2 ^ (n * m) := Nat.one_le_two_pow
      rw [Fin.sum_univ_succ]
      let tailB : Nat := ∑ γ : Fin n,
        blockCarryCount (a + m + γ.val * m) m x * k ^ (n - 1 - γ.val)
      have htail_eq :
          (∑ γ : Fin n,
            blockCarryCount (a + (γ.succ.val) * m) m x * k ^ ((n + 1) - 1 - γ.succ.val)) =
          tailB := by
        dsimp only [tailB]
        refine Finset.sum_congr rfl fun γ _ => ?_
        have ha_eq : a + γ.succ.val * m = a + m + γ.val * m := by
          simp only [Fin.val_succ, Nat.succ_mul]; omega
        have he_eq : n + 1 - 1 - γ.succ.val = n - 1 - γ.val := by
          simp only [Fin.val_succ]; omega
        rw [ha_eq, he_eq]
      have h0_eq : blockCarryCount (a + (0 : Fin (n + 1)).val * m) m x *
            k ^ ((n + 1) - 1 - (0 : Fin (n + 1)).val) =
          blockCarryCount a m x * k ^ n := by
        simp
      rw [h0_eq, htail_eq]
      let q : Nat := (blockSum (a + m) (n * m) x + v) / 2 ^ (n * m)
      let p : Nat := (v + tailB) / k ^ n
      have hq_lt : q < k := by
        rw [Nat.div_lt_iff_lt_mul h2nm_pos]
        have hbs := blockSum_le (k := k) (N := N) (a + m) (n * m) x
        have hk_le : k ≤ k * 2 ^ (n * m) := Nat.le_mul_of_pos_right k h2nm_pos
        have hk_sub : k * (2 ^ (n * m) - 1) + k = k * 2 ^ (n * m) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
        omega
      have hp_lt : p < k := by
        rw [Nat.div_lt_iff_lt_mul hkn_pos]
        have htail_ub2 : tailB ≤ k * (k ^ n - 1) := by
          have hsum_eq : (∑ γ : Fin n, k ^ (n - 1 - γ.val)) * (k - 1) = k ^ n - 1 := by
            clear * - hk1
            induction n with
            | zero => simp
            | succ n ih' =>
                rw [Fin.sum_univ_succ]
                simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero]
                have hsub : (∑ i : Fin n, k ^ (n - (i.val + 1))) =
                    ∑ i : Fin n, k ^ (n - 1 - i.val) :=
                  Finset.sum_congr rfl fun i _ => congrArg (k ^ ·) (by omega)
                rw [hsub, Nat.add_mul, ih']
                have hk_n : k ^ n * (k - 1) = k ^ (n + 1) - k ^ n := by
                  rw [Nat.pow_succ, Nat.mul_sub_left_distrib, Nat.mul_one]
                have hpos : 1 ≤ k ^ n := Nat.pow_pos hk1
                have hle : k ^ n ≤ k ^ (n + 1) := by
                  rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hk1
                omega
          calc tailB ≤ ∑ γ : Fin n, ((k - 1) * k) * k ^ (n - 1 - γ.val) :=
                Finset.sum_le_sum fun γ _ =>
                  Nat.mul_le_mul_right _ (blockCarryCount_le hk1 _ _ x)
            _ = k * ((∑ γ : Fin n, k ^ (n - 1 - γ.val)) * (k - 1)) := by
                rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = k * (k ^ n - 1) := by rw [hsum_eq]
        have hk_le : k ≤ k * k ^ n := Nat.le_mul_of_pos_right k hkn_pos
        have hk_sub : k * (k ^ n - 1) + k = k * k ^ n := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
        omega
      have hpq_iff : ∀ u' : Nat, u' ≤ k - 1 → (u' ≤ p ↔ u' ≤ q) := by
        intro u' hu'
        have h1 : u' ≤ p ↔ u' * k ^ n ≤ v + tailB := by
          rw [Nat.le_div_iff_mul_le hkn_pos]
        have h2 : u' ≤ q ↔ u' * 2 ^ (n * m) ≤ blockSum (a + m) (n * m) x + v := by
          rw [Nat.le_div_iff_mul_le h2nm_pos]
        have hih := ih (a + m) u' v x hv hu'
        dsimp only [condCarry] at hih
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq] at hih
        exact h1.trans (hih.trans h2.symm)
      have hpq : p = q := by
        have hp_le_q : p ≤ q := (hpq_iff p (by omega)).mp (le_refl p)
        have hq_le_p : q ≤ p := (hpq_iff q (by omega)).mpr (le_refl q)
        omega
      have hrem_k : v + tailB = p * k ^ n + (v + tailB) % k ^ n := by
        rw [Nat.mul_comm p (k ^ n)]; exact (Nat.div_add_mod (v + tailB) (k ^ n)).symm
      have hrem_2 : blockSum (a + m) (n * m) x + v =
          q * 2 ^ (n * m) + (blockSum (a + m) (n * m) x + v) % 2 ^ (n * m) := by
        rw [Nat.mul_comm q (2 ^ (n * m))]; exact (Nat.div_add_mod _ (2 ^ (n * m))).symm
      have hmod_k : (v + tailB) % k ^ n < k ^ n := Nat.mod_lt _ hkn_pos
      have hmod_2 : (blockSum (a + m) (n * m) x + v) % 2 ^ (n * m) < 2 ^ (n * m) :=
        Nat.mod_lt _ h2nm_pos
      have hlhs_iff :
          (u * k ^ (n + 1) ≤ v + (blockCarryCount a m x * k ^ n + tailB)) ↔
          (u * k ≤ blockCarryCount a m x + q) := by
        rw [Nat.pow_succ', ← Nat.mul_assoc u k (k ^ n)]
        have hre : v + (blockCarryCount a m x * k ^ n + tailB) =
            (blockCarryCount a m x + p) * k ^ n + (v + tailB) % k ^ n := by
          conv_lhs =>
            rw [Nat.add_left_comm v (blockCarryCount a m x * k ^ n) tailB, hrem_k,
              ← Nat.add_assoc, ← Nat.add_mul]
        rw [hre, ← hpq]
        constructor
        · intro h
          by_contra hlt
          have h1 : blockCarryCount a m x + p + 1 ≤ u * k := by omega
          have h2 : (blockCarryCount a m x + p + 1) * k ^ n ≤ (u * k) * k ^ n :=
            Nat.mul_le_mul_right _ h1
          rw [Nat.succ_mul] at h2
          omega
        · intro h
          have h2 : (u * k) * k ^ n ≤ (blockCarryCount a m x + p) * k ^ n :=
            Nat.mul_le_mul_right _ h
          exact le_trans h2 (Nat.le_add_right _ _)
      have hrhs_iff :
          (u * 2 ^ ((n + 1) * m) ≤ blockSum a ((n + 1) * m) x + v) ↔
          (u * 2 ^ m ≤ blockSum a m x + q) := by
        have hmul_sum : (n + 1) * m = m + n * m := by rw [Nat.succ_mul, Nat.add_comm]
        rw [hmul_sum, blockSum_add, Nat.pow_add, ← Nat.mul_assoc u (2 ^ m) (2 ^ (n * m))]
        have hre : 2 ^ (n * m) * blockSum a m x + blockSum (a + m) (n * m) x + v =
            (blockSum a m x + q) * 2 ^ (n * m) + (blockSum (a + m) (n * m) x + v) % 2 ^ (n * m) := by
          conv_lhs =>
            rw [Nat.add_assoc (2 ^ (n * m) * blockSum a m x), hrem_2, ← Nat.add_assoc,
              Nat.mul_comm (2 ^ (n * m)) (blockSum a m x), ← Nat.add_mul]
        rw [hre]
        constructor
        · intro h
          by_contra hlt
          have h1 : blockSum a m x + q + 1 ≤ u * 2 ^ m := by omega
          have h2 : (blockSum a m x + q + 1) * 2 ^ (n * m) ≤ (u * 2 ^ m) * 2 ^ (n * m) :=
            Nat.mul_le_mul_right _ h1
          rw [Nat.succ_mul] at h2
          omega
        · intro h
          have h2 : (u * 2 ^ m) * 2 ^ (n * m) ≤ (blockSum a m x + q) * 2 ^ (n * m) :=
            Nat.mul_le_mul_right _ h
          omega
      have h1blk := condCarry_one_block_iff hk1 hkm a x hq_lt hu
      change decide (u * k ≤ blockCarryCount a m x + q) = condCarry a m u q x at h1blk
      dsimp only [condCarry] at h1blk ⊢
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq] at h1blk ⊢
      exact hlhs_iff.trans (h1blk.trans hrhs_iff.symm)

/-! ### Explicit Depth-`d` `MonMajCircuit` Construction for `U_{k, N}` -/

private def inputPrefixGates (vc : Nat) : List MonMajGateOp :=
  (List.range vc).map .input

private theorem inputPrefixGates_length (vc : Nat) : (inputPrefixGates vc).length = vc := by
  simp [inputPrefixGates]

private theorem inputPrefixGates_valid (vc : Nat) :
    ∀ i : Fin (inputPrefixGates vc).length,
      (let gs := inputPrefixGates vc; gs[i.val]).valid vc i.val = true := by
  intro ⟨i, hi⟩
  have hi' : i < vc := by simpa [inputPrefixGates] using hi
  dsimp only
  simp [inputPrefixGates, hi', MonMajGateOp.valid]

private theorem inputPrefixGates_depths (vc : Nat) :
    ∀ i < (inputPrefixGates vc).length, (monMajDepths (inputPrefixGates vc)).getD i 0 ≤ 0 := by
  intro i hi
  have hi' : i < vc := by simpa [inputPrefixGates] using hi
  suffices h : ∀ (l : List MonMajGateOp) (ds : List Nat),
      (∀ g ∈ l, ∃ idx, g = .input idx) →
      (∀ j < ds.length, ds.getD j 0 = 0) →
      ∀ j < (l.foldl (fun acc g => acc ++ [monMajGateDepth acc g]) ds).length,
        (l.foldl (fun acc g => acc ++ [monMajGateDepth acc g]) ds).getD j 0 = 0 by
    have hdl : (List.foldl (fun acc g => acc ++ [monMajGateDepth acc g]) []
        (inputPrefixGates vc)).length = (inputPrefixGates vc).length :=
      monMajDepths_length (inputPrefixGates vc)
    have := h (inputPrefixGates vc) [] (fun g hg => by
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hg; exact ⟨idx, rfl⟩)
      (fun j hj => by simp at hj) i (hdl ▸ hi)
    exact le_of_eq this
  intro l
  induction l with
  | nil => intro ds _ hds j hj; exact hds j hj
  | cons g gs ih =>
      intro ds hgs hds j hj
      rw [List.foldl_cons] at hj ⊢
      refine ih _ (fun g' hg' => hgs g' (by simp [hg'])) (fun j' hj' => ?_) j hj
      obtain ⟨idx, rfl⟩ := hgs g (by simp)
      rw [List.length_append, List.length_singleton] at hj'
      by_cases hlt : j' < ds.length
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hds j' hlt
      · have heq : j' = ds.length := by omega
        subst heq
        simp [monMajGateDepth, List.getD_eq_getElem?_getD]

private theorem inputPrefixGates_eval (x : Word) (vc : Nat) {idx : Nat} (hidx : idx < vc) :
    OracleCircuit.lookup (monMajEvalGates x (inputPrefixGates vc) []) idx =
      OracleCircuit.lookup x idx := by
  have hlen : (inputPrefixGates vc).length = vc := inputPrefixGates_length vc
  have hi_len : idx < (inputPrefixGates vc).length := by rw [hlen]; exact hidx
  let gIdx := (let gs := inputPrefixGates vc; gs[idx]'hi_len)
  have hsplit : inputPrefixGates vc =
      (inputPrefixGates vc).take idx ++ ([gIdx] ++ (inputPrefixGates vc).drop (idx + 1)) := by
    conv_lhs => rw [← List.take_append_drop idx (inputPrefixGates vc)]
    congr 1
    exact List.drop_eq_getElem_cons hi_len
  conv_lhs =>
    unfold monMajEvalGates
    rw [hsplit, ← List.append_assoc, List.foldl_append, List.foldl_append]
  have hlen1 : (monMajEvalGates x ((inputPrefixGates vc).take idx) []).length = idx := by
    rw [monMajEvalGates_len, List.length_nil, Nat.zero_add, List.length_take, hlen,
      Nat.min_eq_left (Nat.le_of_lt hidx)]
  have hlen2 : idx < (monMajEvalGates x [gIdx]
      (monMajEvalGates x ((inputPrefixGates vc).take idx) [])).length := by
    rw [monMajEvalGates_len, hlen1, List.length_singleton]; omega
  change OracleCircuit.lookup (monMajEvalGates x ((inputPrefixGates vc).drop (idx + 1))
    (monMajEvalGates x [gIdx]
      (monMajEvalGates x ((inputPrefixGates vc).take idx) []))) idx = _
  rw [monMajEvalGates_pref x _ _ hlen2]
  have hsnoc := monMajEvalGates_snoc x gIdx (monMajEvalGates x ((inputPrefixGates vc).take idx) [])
  rw [hlen1] at hsnoc
  rw [hsnoc]
  simp [gIdx, inputPrefixGates, MonMajGateOp.eval]

private theorem inputPrefixGates_size (vc : Nat) :
    (inputPrefixGates vc).foldl (fun acc g => acc + g.size) 0 = 0 := by
  suffices h : ∀ (l : List MonMajGateOp) (init : Nat),
      (∀ g ∈ l, g.size = 0) → l.foldl (fun acc g => acc + g.size) init = init by
    exact h (inputPrefixGates vc) 0 fun g hg => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
  intro l
  induction l with
  | nil => intro init _; rfl
  | cons g gs ih =>
      intro init h
      rw [List.foldl_cons, h g (by simp), Nat.add_zero]
      exact ih init fun g' hg' => h g' (by simp [hg'])

/-- Column-weight pairs `((2^{m-1-j}, r * N + (a + j)))` for a single base block `[a, a + m)`. -/
def baseBlockWeights (k N a m : Nat) : List (Nat × Nat) :=
  ((List.range m).map fun j =>
    (List.range k).map fun r => (2 ^ (m - 1 - j), r * N + (a + j))).flatten

private theorem baseBlockWeights_size (k N a m : Nat) :
    ((baseBlockWeights k N a m).map Prod.fst).sum = k * (2 ^ m - 1) := by
  dsimp only [baseBlockWeights]
  have hflat : ∀ (ls : List (List (Nat × Nat))),
      (ls.flatten.map Prod.fst).sum = (ls.map fun l => (l.map Prod.fst).sum).sum := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih => simp only [List.flatten_cons, List.map_append, List.sum_append, ih,
        List.map_cons, List.sum_cons]
  rw [hflat, List.map_map]
  have hinner : ∀ j, (((List.range k).map fun r => (2 ^ (m - 1 - j), r * N + (a + j))).map
      Prod.fst).sum = 2 ^ (m - 1 - j) * k := by
    intro j
    rw [List.map_map]
    simp only [Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_range, Nat.mul_comm]
  have hsum : ((List.range m).map fun j =>
      (((List.range k).map fun r => (2 ^ (m - 1 - j), r * N + (a + j))).map Prod.fst).sum).sum =
      (∑ j : Fin m, 2 ^ (m - 1 - j.val) * k) := by
    have heq : (List.range m).map (fun j => (((List.range k).map fun r =>
        (2 ^ (m - 1 - j), r * N + (a + j))).map Prod.fst).sum) =
        (List.range m).map (fun j => 2 ^ (m - 1 - j) * k) :=
      List.map_congr_left fun j _ => hinner j
    have hsum_range : ∀ (t : Nat) (f : Nat → Nat),
        ((List.range t).map f).sum = ∑ i : Fin t, f i.val := by
      intro t f
      induction t with
      | zero => rfl
      | succ t ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
          simp
    rw [heq, hsum_range]
  rw [Function.comp_def] at *
  change ((List.range m).map fun j =>
    (((List.range k).map fun r => (2 ^ (m - 1 - j), r * N + (a + j))).map Prod.fst).sum).sum = _
  rw [hsum, ← Finset.sum_mul, sum_pow_two_sub_one, Nat.mul_comm _ k]

private theorem baseBlockWeights_valid (k N a m : Nat) (ham : a + m ≤ N) :
    ∀ p ∈ baseBlockWeights k N a m, p.2 < k * N := by
  intro p hp
  dsimp only [baseBlockWeights] at hp
  rw [List.mem_flatten] at hp
  rcases hp with ⟨l, hl, hpl⟩
  rw [List.mem_map] at hl
  rcases hl with ⟨j, hj, rfl⟩
  rw [List.mem_map] at hpl
  rcases hpl with ⟨r, hr, rfl⟩
  rw [List.mem_range] at hj hr
  calc r * N + (a + j)
      < r * N + N := Nat.add_lt_add_left (by omega) _
    _ = (r + 1) * N := by rw [Nat.succ_mul]
    _ ≤ k * N := Nat.mul_le_mul_right N hr

private theorem baseBlockWeights_eval (k N a m : Nat) (ham : a + m ≤ N) (x : Mat k N) :
    ((baseBlockWeights k N a m).map fun p =>
      if OracleCircuit.lookup (monMajEvalGates (encodeMat x) (inputPrefixGates (k * N)) []) p.2
      then p.1 else 0).sum = blockSum a m x := by
  have hlu : ∀ (r : Nat) (hr : r < k) (j : Nat) (hj : j < m),
      OracleCircuit.lookup (monMajEvalGates (encodeMat x) (inputPrefixGates (k * N)) [])
        (r * N + (a + j)) = x ⟨r, hr⟩ ⟨a + j, by omega⟩ := by
    intro r hr j hj
    rw [inputPrefixGates_eval (encodeMat x) (k * N) (by
      calc r * N + (a + j) < r * N + N := Nat.add_lt_add_left (by omega) _
        _ = (r + 1) * N := by rw [Nat.succ_mul]
        _ ≤ k * N := Nat.mul_le_mul_right N hr)]
    exact lookup_encodeMat x ⟨r, hr⟩ ⟨a + j, by omega⟩
  dsimp only [baseBlockWeights]
  have hflat : ∀ (ls : List (List (Nat × Nat))) (f : Nat × Nat → Nat),
      (ls.flatten.map f).sum = (ls.map fun l => (l.map f).sum).sum := by
    intro ls f
    induction ls with
    | nil => rfl
    | cons l ls ih => simp only [List.flatten_cons, List.map_append, List.sum_append, ih,
        List.map_cons, List.sum_cons]
  rw [hflat, List.map_map]
  have hlist_sum : ∀ {n : Nat} (f : Nat → Nat),
      ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
    intro n f
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
        simp
  change ((List.range m).map fun j => (((List.range k).map fun r =>
      (2 ^ (m - 1 - j), r * N + (a + j))).map fun p =>
      if OracleCircuit.lookup (monMajEvalGates (encodeMat x) (inputPrefixGates (k * N)) []) p.2
      then p.1 else 0).sum).sum = blockSum a m x
  rw [hlist_sum]
  dsimp only [blockSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.map_map]
  have hinner_eq : ((List.range k).map ((fun p =>
      if OracleCircuit.lookup (monMajEvalGates (encodeMat x) (inputPrefixGates (k * N)) []) p.2
      then p.1 else 0) ∘ fun r => (2 ^ (m - 1 - j.val), r * N + (a + j.val)))).sum =
      ∑ r : Fin k, if x r ⟨a + j.val, by omega⟩ then 2 ^ (m - 1 - j.val) else 0 := by
    rw [hlist_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Function.comp_def]
    rw [hlu r.val r.isLt j.val j.isLt]
  rw [hinner_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hjN : a + j.val < N := by omega
  simp only [hjN, ↓reduceDIte]
  split_ifs <;> ring

private def pairIdx (k α β : Nat) : Nat :=
  (α - 1) * k + β

private def blockPairGateIdx (base k numPairs γ α β : Nat) : Nat :=
  base + γ * numPairs + pairIdx k α β

private theorem pairIdx_lt {k α β : Nat} (hα1 : 1 ≤ α) (hαk : α < k) (hβ : β < k) :
    pairIdx k α β < (k - 1) * k := by
  dsimp only [pairIdx]
  calc (α - 1) * k + β
      < (α - 1) * k + k := Nat.add_lt_add_left hβ _
    _ = α * k := by
        calc (α - 1) * k + k = (α - 1 + 1) * k := by ring
          _ = α * k := by rw [Nat.sub_add_cancel hα1]
    _ ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)

private def flatFinIco (a b : Nat) : List Nat :=
  (List.range (b - a)).map (a + ·)

private theorem flatFinIco_length (a b : Nat) : (flatFinIco a b).length = b - a := by
  simp [flatFinIco]

private theorem flatFinIco_getElem {a b i : Nat} (hi : i < b - a) :
    (let xs := flatFinIco a b; xs[i]'(by rw [flatFinIco_length]; exact hi)) = a + i := by
  dsimp only; simp [flatFinIco]

private def baseCarryLayerClean (k N M numBlocks : Nat) : List MonMajGateOp :=
  ((List.range numBlocks).map fun γ =>
    ((flatFinIco 1 k).map fun α =>
      (List.range k).map fun β =>
        weightedThrGate (α * 2 ^ M - β) (baseBlockWeights k N (γ * M) M)).flatten).flatten

private theorem map_flatten_length {α β : Type*} (l : List α) (f : α → List β) (m : Nat)
    (hf : ∀ a ∈ l, (f a).length = m) :
    (l.map f).flatten.length = l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, hf a (by simp),
        ih (fun b hb => hf b (by simp [hb])), List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem flatten_getElem_of_uniform {α β : Type*} (l : List α) (f : α → List β) (m : Nat)
    (hm : 0 < m) (hf : ∀ a ∈ l, (f a).length = m) {i : Nat}
    (hi : i < (l.map f).flatten.length) :
    ∃ (hi1 : i / m < l.length) (hi2 : i % m < (f l[i / m]).length),
      (l.map f).flatten[i] = (let xs := f l[i / m]; xs[i % m]'hi2) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
      have ha_len : (f a).length = m := hf a (by simp)
      by_cases hlt : i < m
      · have hdiv : i / m = 0 := Nat.div_eq_of_lt hlt
        have hmod : i % m = i := Nat.mod_eq_of_lt hlt
        refine ⟨by simp [hdiv], by simp [hdiv, hmod, ha_len, hlt], ?_⟩
        dsimp only
        simp only [List.map_cons, List.flatten_cons,
          List.getElem_append_left (ha_len.symm ▸ hlt), hdiv, hmod, List.getElem_cons_zero]
      · have hge : m ≤ i := Nat.le_of_not_lt hlt
        have hi' : i - m < (as.map f).flatten.length := by
          simp only [List.map_cons, List.flatten_cons, List.length_append, ha_len] at hi
          omega
        rcases ih (fun b hb => hf b (by simp [hb])) hi' with ⟨h1, h2, heq⟩
        have hdiv : i / m = (i - m) / m + 1 := by
          have hsum : i = (i - m) + m := by omega
          conv_lhs => rw [hsum, Nat.add_div_right _ hm]
        have hmod : i % m = (i - m) % m := by
          have hsum : i = (i - m) + m := by omega
          conv_lhs => rw [hsum, Nat.add_mod_right]
        refine ⟨by simp [hdiv, h1], ?_, ?_⟩
        · simp only [hdiv, hmod, List.getElem_cons_succ]; exact h2
        · dsimp only
          simp only [List.map_cons, List.flatten_cons,
            List.getElem_append_right (ha_len.symm ▸ hge), ha_len, hdiv, hmod,
            List.getElem_cons_succ]
          exact heq

private theorem baseCarryLayerClean_length (k N M numBlocks : Nat) :
    (baseCarryLayerClean k N M numBlocks).length = numBlocks * ((k - 1) * k) := by
  dsimp only [baseCarryLayerClean]
  rw [map_flatten_length _ _ ((k - 1) * k) (fun _ _ => ?_), List.length_range]
  rw [map_flatten_length _ _ k (fun _ _ => by simp), flatFinIco_length]

private theorem baseCarryLayerClean_getElem {k N M numBlocks : Nat} (hk2 : 2 ≤ k)
    {γ α β : Nat} (hγ : γ < numBlocks) (hα1 : 1 ≤ α) (hαk : α < k) (hβ : β < k) :
    let idx := γ * ((k - 1) * k) + pairIdx k α β
    ∃ hidx : idx < (baseCarryLayerClean k N M numBlocks).length,
      (let bs := baseCarryLayerClean k N M numBlocks; bs[idx]'hidx) =
        weightedThrGate (α * 2 ^ M - β) (baseBlockWeights k N (γ * M) M) := by
  have hk0 : 0 < k := by omega
  have hkm0 : 0 < (k - 1) * k := Nat.mul_pos (by omega) hk0
  have hidx_lt : γ * ((k - 1) * k) + pairIdx k α β < (baseCarryLayerClean k N M numBlocks).length := by
    rw [baseCarryLayerClean_length]
    have hlt := pairIdx_lt hα1 hαk hβ
    calc γ * ((k - 1) * k) + pairIdx k α β
        < γ * ((k - 1) * k) + (k - 1) * k := Nat.add_lt_add_left hlt _
      _ = (γ + 1) * ((k - 1) * k) := by rw [Nat.succ_mul]
      _ ≤ numBlocks * ((k - 1) * k) := Nat.mul_le_mul_right _ hγ
  refine ⟨hidx_lt, ?_⟩
  dsimp only [baseCarryLayerClean]
  have hp_lt := pairIdx_lt hα1 hαk hβ
  have h1 := flatten_getElem_of_uniform (List.range numBlocks) (fun γ =>
    ((flatFinIco 1 k).map fun α =>
      (List.range k).map fun β =>
        weightedThrGate (α * 2 ^ M - β) (baseBlockWeights k N (γ * M) M)).flatten)
    ((k - 1) * k) hkm0 (fun _ _ => by
      rw [map_flatten_length _ _ k (fun _ _ => by simp), flatFinIco_length]) hidx_lt
  rcases h1 with ⟨_, _, heq1⟩
  have hdiv1 : (γ * ((k - 1) * k) + pairIdx k α β) / ((k - 1) * k) = γ := by
    rw [Nat.mul_comm γ _, Nat.mul_add_div hkm0, Nat.div_eq_of_lt hp_lt, Nat.add_zero]
  have hmod1 : (γ * ((k - 1) * k) + pairIdx k α β) % ((k - 1) * k) = pairIdx k α β := by
    rw [Nat.mul_comm γ _, Nat.mul_add_mod, Nat.mod_eq_of_lt hp_lt]
  simp only [hdiv1, hmod1, List.getElem_range] at heq1
  rw [heq1]
  have hp_lt2 : pairIdx k α β < ((flatFinIco 1 k).map fun α =>
      (List.range k).map fun β =>
        weightedThrGate (α * 2 ^ M - β) (baseBlockWeights k N (γ * M) M)).flatten.length := by
    rw [map_flatten_length _ _ k (fun _ _ => by simp), flatFinIco_length]; exact hp_lt
  have h2 := flatten_getElem_of_uniform (flatFinIco 1 k) (fun α =>
      (List.range k).map fun β =>
        weightedThrGate (α * 2 ^ M - β) (baseBlockWeights k N (γ * M) M))
    k hk0 (fun _ _ => by simp) hp_lt2
  rcases h2 with ⟨_, _, heq2⟩
  have hdiv2 : pairIdx k α β / k = α - 1 := by
    dsimp only [pairIdx]
    rw [Nat.mul_comm (α - 1) k, Nat.mul_add_div hk0, Nat.div_eq_of_lt hβ, Nat.add_zero]
  have hmod2 : pairIdx k α β % k = β := by
    dsimp only [pairIdx]
    rw [Nat.mul_comm (α - 1) k, Nat.mul_add_mod, Nat.mod_eq_of_lt hβ]
  simp only [hdiv2, hmod2, flatFinIco_getElem (by omega : α - 1 < k - 1), List.getElem_map,
    List.getElem_range] at heq2
  rw [heq2, show 1 + (α - 1) = α by omega]

private theorem sum_flatten_size (ls : List (List MonMajGateOp)) :
    ls.flatten.foldl (fun acc g => acc + g.size) 0 =
      (ls.map fun l => l.foldl (fun acc g => acc + g.size) 0).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.flatten_cons, monMajSize_append, ih, List.map_cons, List.sum_cons]

private theorem foldl_size_map {α : Type*} (l : List α) (f : α → MonMajGateOp) :
    (l.map f).foldl (fun acc g => acc + g.size) 0 = (l.map fun a => (f a).size).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      have hshift : ∀ (gs : List MonMajGateOp) (init : Nat),
          gs.foldl (fun acc g => acc + g.size) init =
            init + gs.foldl (fun acc g => acc + g.size) 0 := by
        intro gs
        induction gs with
        | nil => intro init; simp
        | cons g gs' ih' =>
            intro init
            simp only [List.foldl_cons, Nat.zero_add]
            rw [ih' (init + g.size), ih' g.size, Nat.add_assoc]
      rw [List.map_cons, List.foldl_cons, Nat.zero_add, hshift, ih]
      simp only [List.map_cons, List.sum_cons]

private theorem baseCarryLayerClean_size (k N M numBlocks : Nat) :
    (baseCarryLayerClean k N M numBlocks).foldl (fun acc g => acc + g.size) 0 =
      numBlocks * ((k - 1) * k * (k * (2 ^ M - 1))) := by
  dsimp only [baseCarryLayerClean]
  rw [sum_flatten_size, List.map_map]
  have h1 : ∀ γ, (((flatFinIco 1 k).map fun α => (List.range k).map fun β =>
      weightedThrGate (α * 2 ^ M - β) (baseBlockWeights k N (γ * M) M)).flatten.foldl
      (fun acc g => acc + g.size) 0) = (k - 1) * k * (k * (2 ^ M - 1)) := by
    intro γ
    rw [sum_flatten_size, List.map_map]
    have h2 : ∀ α, (((List.range k).map fun β =>
        weightedThrGate (α * 2 ^ M - β) (baseBlockWeights k N (γ * M) M)).foldl
        (fun acc g => acc + g.size) 0) = k * (k * (2 ^ M - 1)) := by
      intro α
      rw [foldl_size_map]
      have h3 : ∀ β, (weightedThrGate (α * 2 ^ M - β)
          (baseBlockWeights k N (γ * M) M)).size = k * (2 ^ M - 1) := by
        intro β
        dsimp only [weightedThrGate, MonMajGateOp.size]
        rw [repeatWires_length, baseBlockWeights_size]
      have hmap : ((List.range k).map fun β => (weightedThrGate (α * 2 ^ M - β)
          (baseBlockWeights k N (γ * M) M)).size) = List.replicate k (k * (2 ^ M - 1)) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
          exact h3 i
      simp only [hmap, List.sum_replicate, smul_eq_mul]
    have hmap2 : ((flatFinIco 1 k).map fun α =>
        (((List.range k).map fun β =>
          weightedThrGate (α * 2 ^ M - β) (baseBlockWeights k N (γ * M) M)).foldl
          (fun acc g => acc + g.size) 0)) = List.replicate (k - 1) (k * (k * (2 ^ M - 1))) := by
      apply List.ext_getElem
      · simp [flatFinIco_length]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate]
        exact h2 _
    simp only [Function.comp_def] at *
    change ((flatFinIco 1 k).map fun α =>
        (((List.range k).map fun β =>
          weightedThrGate (α * 2 ^ M - β) (baseBlockWeights k N (γ * M) M)).foldl
          (fun acc g => acc + g.size) 0)).sum = _
    rw [hmap2, List.sum_replicate, smul_eq_mul, Nat.mul_assoc]
  have hmap1 : ((List.range numBlocks).map fun γ =>
      (((flatFinIco 1 k).map fun α => (List.range k).map fun β =>
        weightedThrGate (α * 2 ^ M - β) (baseBlockWeights k N (γ * M) M)).flatten.foldl
        (fun acc g => acc + g.size) 0)) =
      List.replicate numBlocks ((k - 1) * k * (k * (2 ^ M - 1))) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_replicate, List.getElem_range]
      exact h1 i
  change ((List.range numBlocks).map fun γ =>
      (((flatFinIco 1 k).map fun α => (List.range k).map fun β =>
        weightedThrGate (α * 2 ^ M - β) (baseBlockWeights k N (γ * M) M)).flatten.foldl
        (fun acc g => acc + g.size) 0)).sum = _
  rw [hmap1, List.sum_replicate, smul_eq_mul]

/-- Child-wire weight list `(k^{n - 1 - σ}, blockPairGateIdx prevStart k ((k-1)*k) (γ*n + σ) α β)`
combining `n` sub-blocks from the previous carry-tree layer. -/
def treeNodeWeights (prevStart k n γ : Nat) : List (Nat × Nat) :=
  ((List.range n).map fun σ =>
    ((flatFinIco 1 k).map fun α =>
      (List.range k).map fun β =>
        (k ^ (n - 1 - σ),
          blockPairGateIdx prevStart k ((k - 1) * k) (γ * n + σ) α β)).flatten).flatten

private theorem treeNodeWeights_size (prevStart k n γ : Nat) (hk2 : 2 ≤ k) :
    ((treeNodeWeights prevStart k n γ).map Prod.fst).sum ≤ k ^ (n + 1) := by
  dsimp only [treeNodeWeights]
  have hflat : ∀ (ls : List (List (Nat × Nat))),
      (ls.flatten.map Prod.fst).sum = (ls.map fun l => (l.map Prod.fst).sum).sum := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih => simp only [List.flatten_cons, List.map_append, List.sum_append, ih,
        List.map_cons, List.sum_cons]
  rw [hflat, List.map_map]
  have hinner : ∀ σ, ((((flatFinIco 1 k).map fun α => (List.range k).map fun β =>
      (k ^ (n - 1 - σ),
        blockPairGateIdx prevStart k ((k - 1) * k) (γ * n + σ) α β)).flatten).map Prod.fst).sum =
      ((k - 1) * k) * k ^ (n - 1 - σ) := by
    intro σ
    rw [hflat, List.map_map]
    have h1 : ∀ α, ((((List.range k).map fun β => (k ^ (n - 1 - σ),
        blockPairGateIdx prevStart k ((k - 1) * k) (γ * n + σ) α β)).map Prod.fst).sum) =
        k * k ^ (n - 1 - σ) := by
      intro α
      rw [List.map_map]
      simp [Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul]
    have hmap : ((flatFinIco 1 k).map fun α =>
        (((List.range k).map fun β => (k ^ (n - 1 - σ),
          blockPairGateIdx prevStart k ((k - 1) * k) (γ * n + σ) α β)).map Prod.fst).sum) =
        List.replicate (k - 1) (k * k ^ (n - 1 - σ)) := by
      apply List.ext_getElem
      · simp [flatFinIco_length]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate]
        exact h1 _
    change ((flatFinIco 1 k).map fun α =>
        (((List.range k).map fun β => (k ^ (n - 1 - σ),
          blockPairGateIdx prevStart k ((k - 1) * k) (γ * n + σ) α β)).map Prod.fst).sum).sum = _
    rw [hmap, List.sum_replicate, smul_eq_mul]; ring
  have hsum : ((List.range n).map fun σ =>
      ((((flatFinIco 1 k).map fun α => (List.range k).map fun β =>
        (k ^ (n - 1 - σ),
          blockPairGateIdx prevStart k ((k - 1) * k) (γ * n + σ) α β)).flatten).map Prod.fst).sum).sum =
      ((k - 1) * k) * ∑ σ : Fin n, k ^ (n - 1 - σ.val) := by
    have hlist : ∀ m (f : Nat → Nat), ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
      intro m f
      induction m with
      | zero => rfl
      | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp
    change ((List.range n).map fun σ =>
        ((((flatFinIco 1 k).map fun α => (List.range k).map fun β =>
          (k ^ (n - 1 - σ),
            blockPairGateIdx prevStart k ((k - 1) * k) (γ * n + σ) α β)).flatten).map
          Prod.fst).sum).sum = _
    rw [hlist, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => hinner σ.val
  rw [Function.comp_def] at *
  change ((List.range n).map fun σ =>
      ((((flatFinIco 1 k).map fun α => (List.range k).map fun β =>
        (k ^ (n - 1 - σ),
          blockPairGateIdx prevStart k ((k - 1) * k) (γ * n + σ) α β)).flatten).map
        Prod.fst).sum).sum ≤ k ^ (n + 1)
  rw [hsum]
  have hgeo : (∑ σ : Fin n, k ^ (n - 1 - σ.val)) * (k - 1) = k ^ n - 1 := by
    clear * - hk2
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero]
        have hsub : (∑ i : Fin n, k ^ (n - (i.val + 1))) =
            ∑ i : Fin n, k ^ (n - 1 - i.val) :=
          Finset.sum_congr rfl fun i _ => congrArg (k ^ ·) (by omega)
        rw [hsub, Nat.add_mul, ih]
        have hk_n : k ^ n * (k - 1) = k ^ (n + 1) - k ^ n := by
          rw [Nat.pow_succ, Nat.mul_sub_left_distrib, Nat.mul_one]
        have hpos : 1 ≤ k ^ n := Nat.pow_pos (by omega)
        have hle : k ^ n ≤ k ^ (n + 1) := by
          rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
  calc ((k - 1) * k) * ∑ σ : Fin n, k ^ (n - 1 - σ.val)
      = k * ((∑ σ : Fin n, k ^ (n - 1 - σ.val)) * (k - 1)) := by ring
    _ = k * (k ^ n - 1) := by rw [hgeo]
    _ ≤ k * k ^ n := Nat.mul_le_mul_left k (Nat.sub_le _ _)
    _ = k ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem treeNodeWeights_valid (prevStart k n numNext γ : Nat)
    (hk2 : 2 ≤ k) (hγ : γ < numNext) :
    ∀ p ∈ treeNodeWeights prevStart k n γ,
      p.2 < prevStart + (numNext * n) * ((k - 1) * k) := by
  intro p hp
  dsimp only [treeNodeWeights] at hp
  rw [List.mem_flatten] at hp
  rcases hp with ⟨l1, hl1, hp1⟩
  rw [List.mem_map] at hl1
  rcases hl1 with ⟨σ, hσ, rfl⟩
  rw [List.mem_flatten] at hp1
  rcases hp1 with ⟨l2, hl2, hp2⟩
  rw [List.mem_map] at hl2
  rcases hl2 with ⟨α, hα, rfl⟩
  rw [List.mem_map] at hp2
  rcases hp2 with ⟨β, hβ, rfl⟩
  rw [List.mem_range] at hσ hβ
  have hα_lt : α - 1 < k - 1 := by
    rw [flatFinIco, List.mem_map] at hα
    rcases hα with ⟨t, ht, rfl⟩
    rw [List.mem_range] at ht
    omega
  have hα_ge : 1 ≤ α := by
    rw [flatFinIco, List.mem_map] at hα
    rcases hα with ⟨t, _, rfl⟩
    omega
  dsimp only [blockPairGateIdx]
  have hlt := pairIdx_lt hα_ge (by omega : α < k) hβ
  have hidx_lt : (γ * n + σ) < numNext * n := by
    calc γ * n + σ < γ * n + n := Nat.add_lt_add_left hσ _
      _ = (γ + 1) * n := by rw [Nat.succ_mul]
      _ ≤ numNext * n := Nat.mul_le_mul_right n hγ
  have hm_lt : (γ * n + σ) * ((k - 1) * k) + pairIdx k α β < (numNext * n) * ((k - 1) * k) := by
    calc (γ * n + σ) * ((k - 1) * k) + pairIdx k α β
        < (γ * n + σ) * ((k - 1) * k) + (k - 1) * k := Nat.add_lt_add_left hlt _
      _ = ((γ * n + σ) + 1) * ((k - 1) * k) := by rw [Nat.succ_mul]
      _ ≤ (numNext * n) * ((k - 1) * k) := Nat.mul_le_mul_right _ hidx_lt
  omega

private def treeCarryLayer (prevStart k n numNext : Nat) : List MonMajGateOp :=
  ((List.range numNext).map fun γ =>
    ((flatFinIco 1 k).map fun u =>
      (List.range k).map fun v =>
        weightedThrGate (u * k ^ n - v) (treeNodeWeights prevStart k n γ)).flatten).flatten

private theorem treeCarryLayer_length (prevStart k n numNext : Nat) :
    (treeCarryLayer prevStart k n numNext).length = numNext * ((k - 1) * k) := by
  dsimp only [treeCarryLayer]
  rw [map_flatten_length _ _ ((k - 1) * k) (fun _ _ => ?_), List.length_range]
  rw [map_flatten_length _ _ k (fun _ _ => by simp), flatFinIco_length]

private theorem treeCarryLayer_getElem {prevStart k n numNext : Nat} (hk2 : 2 ≤ k)
    {γ u v : Nat} (hγ : γ < numNext) (hu1 : 1 ≤ u) (huk : u < k) (hv : v < k) :
    let idx := γ * ((k - 1) * k) + pairIdx k u v
    ∃ hidx : idx < (treeCarryLayer prevStart k n numNext).length,
      (let ts := treeCarryLayer prevStart k n numNext; ts[idx]'hidx) =
        weightedThrGate (u * k ^ n - v) (treeNodeWeights prevStart k n γ) := by
  have hk0 : 0 < k := by omega
  have hkm0 : 0 < (k - 1) * k := Nat.mul_pos (by omega) hk0
  have hidx_lt : γ * ((k - 1) * k) + pairIdx k u v < (treeCarryLayer prevStart k n numNext).length := by
    rw [treeCarryLayer_length]
    have hlt := pairIdx_lt hu1 huk hv
    calc γ * ((k - 1) * k) + pairIdx k u v
        < γ * ((k - 1) * k) + (k - 1) * k := Nat.add_lt_add_left hlt _
      _ = (γ + 1) * ((k - 1) * k) := by rw [Nat.succ_mul]
      _ ≤ numNext * ((k - 1) * k) := Nat.mul_le_mul_right _ hγ
  refine ⟨hidx_lt, ?_⟩
  dsimp only [treeCarryLayer]
  have hp_lt := pairIdx_lt hu1 huk hv
  have h1 := flatten_getElem_of_uniform (List.range numNext) (fun γ =>
    ((flatFinIco 1 k).map fun u =>
      (List.range k).map fun v =>
        weightedThrGate (u * k ^ n - v) (treeNodeWeights prevStart k n γ)).flatten)
    ((k - 1) * k) hkm0 (fun _ _ => by
      rw [map_flatten_length _ _ k (fun _ _ => by simp), flatFinIco_length]) hidx_lt
  rcases h1 with ⟨_, _, heq1⟩
  have hdiv1 : (γ * ((k - 1) * k) + pairIdx k u v) / ((k - 1) * k) = γ := by
    rw [Nat.mul_comm γ _, Nat.mul_add_div hkm0, Nat.div_eq_of_lt hp_lt, Nat.add_zero]
  have hmod1 : (γ * ((k - 1) * k) + pairIdx k u v) % ((k - 1) * k) = pairIdx k u v := by
    rw [Nat.mul_comm γ _, Nat.mul_add_mod, Nat.mod_eq_of_lt hp_lt]
  simp only [hdiv1, hmod1, List.getElem_range] at heq1
  rw [heq1]
  have hp_lt2 : pairIdx k u v < ((flatFinIco 1 k).map fun u =>
      (List.range k).map fun v =>
        weightedThrGate (u * k ^ n - v) (treeNodeWeights prevStart k n γ)).flatten.length := by
    rw [map_flatten_length _ _ k (fun _ _ => by simp), flatFinIco_length]; exact hp_lt
  have h2 := flatten_getElem_of_uniform (flatFinIco 1 k) (fun u =>
      (List.range k).map fun v =>
        weightedThrGate (u * k ^ n - v) (treeNodeWeights prevStart k n γ))
    k hk0 (fun _ _ => by simp) hp_lt2
  rcases h2 with ⟨_, _, heq2⟩
  have hdiv2 : pairIdx k u v / k = u - 1 := by
    dsimp only [pairIdx]
    rw [Nat.mul_comm (u - 1) k, Nat.mul_add_div hk0, Nat.div_eq_of_lt hv, Nat.add_zero]
  have hmod2 : pairIdx k u v % k = v := by
    dsimp only [pairIdx]
    rw [Nat.mul_comm (u - 1) k, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  simp only [hdiv2, hmod2, flatFinIco_getElem (by omega : u - 1 < k - 1), List.getElem_map,
    List.getElem_range] at heq2
  rw [heq2, show 1 + (u - 1) = u by omega]

private theorem treeCarryLayer_size (prevStart k n numNext : Nat) (hk2 : 2 ≤ k) :
    (treeCarryLayer prevStart k n numNext).foldl (fun acc g => acc + g.size) 0 ≤
      numNext * ((k - 1) * k * k ^ (n + 1)) := by
  dsimp only [treeCarryLayer]
  rw [sum_flatten_size, List.map_map]
  have h1 : ∀ γ, ((((flatFinIco 1 k).map fun u => (List.range k).map fun v =>
      weightedThrGate (u * k ^ n - v) (treeNodeWeights prevStart k n γ)).flatten).foldl
      (fun acc g => acc + g.size) 0) ≤ (k - 1) * k * k ^ (n + 1) := by
    intro γ
    rw [sum_flatten_size, List.map_map]
    have h2 : ∀ u, (((List.range k).map fun v =>
        weightedThrGate (u * k ^ n - v) (treeNodeWeights prevStart k n γ)).foldl
        (fun acc g => acc + g.size) 0) ≤ k * k ^ (n + 1) := by
      intro u
      rw [foldl_size_map]
      have h3 : ∀ v, (weightedThrGate (u * k ^ n - v)
          (treeNodeWeights prevStart k n γ)).size ≤ k ^ (n + 1) := by
        intro v
        dsimp only [weightedThrGate, MonMajGateOp.size]
        rw [repeatWires_length]
        exact treeNodeWeights_size prevStart k n γ hk2
      calc (((List.range k).map fun v => (weightedThrGate (u * k ^ n - v)
              (treeNodeWeights prevStart k n γ)).size).sum)
          ≤ ((List.range k).map fun _ => k ^ (n + 1)).sum := by
            clear * - h3
            suffices hs : ∀ l : List Nat, (l.map fun v =>
                (weightedThrGate (u * k ^ n - v) (treeNodeWeights prevStart k n γ)).size).sum ≤
                (l.map fun _ => k ^ (n + 1)).sum from hs _
            intro l; induction l with
            | nil => simp
            | cons v l ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h3 v) ih
        _ = k * k ^ (n + 1) := by
            simp [List.map_const', List.sum_replicate, smul_eq_mul]
    calc (((flatFinIco 1 k).map fun u =>
            (((List.range k).map fun v =>
              weightedThrGate (u * k ^ n - v) (treeNodeWeights prevStart k n γ)).foldl
              (fun acc g => acc + g.size) 0)).sum)
        ≤ ((flatFinIco 1 k).map fun _ => k * k ^ (n + 1)).sum := by
          clear * - h2
          suffices hs : ∀ l : List Nat, (l.map fun u =>
              (((List.range k).map fun v =>
                weightedThrGate (u * k ^ n - v) (treeNodeWeights prevStart k n γ)).foldl
                (fun acc g => acc + g.size) 0)).sum ≤
              (l.map fun _ => k * k ^ (n + 1)).sum from hs _
          intro l; induction l with
          | nil => simp
          | cons u l ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h2 u) ih
      _ = (k - 1) * k * k ^ (n + 1) := by
          simp [flatFinIco_length, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_assoc]
  have hsum_le : ∀ (l : List Nat),
      (l.map fun γ => ((((flatFinIco 1 k).map fun u => (List.range k).map fun v =>
        weightedThrGate (u * k ^ n - v) (treeNodeWeights prevStart k n γ)).flatten).foldl
        (fun acc g => acc + g.size) 0)).sum ≤ l.length * ((k - 1) * k * k ^ (n + 1)) := by
    intro l
    induction l with
    | nil => simp
    | cons γ l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
        exact Nat.add_le_add (h1 γ) ih
  have heq := hsum_le (List.range numNext)
  simpa [Function.comp_def, List.length_range] using heq

private def buildCarryTreeAux (k n M : Nat) :
    Nat → Nat → List MonMajGateOp → Nat × List MonMajGateOp
  | 0, prevStart, gs => (prevStart, gs)
  | r + 1, prevStart, gs =>
      let numNext := n ^ r
      let layer := treeCarryLayer prevStart k n numNext
      buildCarryTreeAux k n M r gs.length (gs ++ layer)

/-- Complete recursive `MonMajCircuit` computing `U_{k, M * n^b}` in depth `1 + b`. -/
def buildCarryTreeCircuit (k n M b : Nat) : MonMajCircuit :=
  let N' := M * n ^ b
  let vc := k * N'
  let gs0 := inputPrefixGates vc
  let gs1 := gs0 ++ baseCarryLayerClean k N' M (n ^ b)
  let (topStart, gsFin) := buildCarryTreeAux k n M b gs0.length gs1
  { varCount := vc
    gates := gsFin
    output := blockPairGateIdx topStart k ((k - 1) * k) 0 1 0 }

private theorem nat_pow_geom_sum_lt (n b : Nat) (hn : 2 ≤ n) :
    (∑ j ∈ Finset.range b, n ^ j) < n ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ]
      have hpos : 1 ≤ n ^ b := Nat.pow_pos (by omega)
      calc (∑ j ∈ Finset.range b, n ^ j) + n ^ b
          < n ^ b + n ^ b := Nat.add_lt_add_right ih _
        _ = 2 * n ^ b := (Nat.two_mul _).symm
        _ ≤ n * n ^ b := Nat.mul_le_mul_right _ hn
        _ = n ^ b * n := Nat.mul_comm _ _

private theorem buildCarryTreeAux_spec (k n M b : Nat) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n)
    (hMk : k ≤ 2 ^ M) :
    let N' := M * n ^ b
    let vc := k * N'
    ∀ (r : Nat) (_hr : r ≤ b) (prevStart : Nat) (gs : List MonMajGateOp),
      prevStart + n ^ r * ((k - 1) * k) = gs.length →
      (∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true) →
      (∀ i < gs.length, (monMajDepths gs).getD i 0 ≤ 1 + (b - r)) →
      (∀ (x : Mat k N') (γ α β : Nat), γ < n ^ r → 1 ≤ α → α < k → β < k →
        OracleCircuit.lookup (monMajEvalGates (encodeMat x) gs [])
          (blockPairGateIdx prevStart k ((k - 1) * k) γ α β) =
          condCarry (γ * (M * n ^ (b - r))) (M * n ^ (b - r)) α β x) →
      let (topStart, gsFin) := buildCarryTreeAux k n M r prevStart gs
      topStart + 1 * ((k - 1) * k) = gsFin.length ∧
      (∀ i : Fin gsFin.length, (gsFin[i.val]).valid vc i.val = true) ∧
      (∀ i < gsFin.length, (monMajDepths gsFin).getD i 0 ≤ 1 + b) ∧
      gsFin.foldl (fun acc g => acc + g.size) 0 ≤
        gs.foldl (fun acc g => acc + g.size) 0 +
          (∑ j ∈ Finset.range r, n ^ j) * ((k - 1) * k * k ^ (n + 1)) ∧
      (∀ x : Mat k N',
        OracleCircuit.lookup (monMajEvalGates (encodeMat x) gsFin [])
          (blockPairGateIdx topStart k ((k - 1) * k) 0 1 0) =
          condCarry 0 N' 1 0 x) := by
  intro N' vc r
  induction r with
  | zero =>
      intro hr prevStart gs hlen hwf hdep heval
      simp only [buildCarryTreeAux, Nat.pow_zero, Finset.range_zero, Finset.sum_empty,
        Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at *
      refine ⟨hlen, hwf, hdep, le_refl _, fun x => ?_⟩
      simpa [N'] using heval x 0 1 0 Nat.zero_lt_one (by omega) hk2 (by omega)
  | succ r ih =>
      intro hr prevStart gs hlen hwf hdep heval
      dsimp only [buildCarryTreeAux]
      let numNext := n ^ r
      let layer := treeCarryLayer prevStart k n numNext
      have hlayer_len : layer.length = numNext * ((k - 1) * k) :=
        treeCarryLayer_length prevStart k n numNext
      have hlayer_val : ∀ g ∈ layer, g.valid vc gs.length = true := by
        intro g hg
        dsimp only [layer, treeCarryLayer] at hg
        rw [List.mem_flatten] at hg
        rcases hg with ⟨l1, hl1, hg1⟩
        rw [List.mem_map] at hl1
        rcases hl1 with ⟨γ, hγ, rfl⟩
        rw [List.mem_flatten] at hg1
        rcases hg1 with ⟨l2, hl2, hg2⟩
        rw [List.mem_map] at hl2
        rcases hl2 with ⟨u, _, rfl⟩
        rw [List.mem_map] at hg2
        rcases hg2 with ⟨v, _, rfl⟩
        rw [List.mem_range] at hγ
        simp only [weightedThrGate, MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq]
        intro s hs
        rw [repeatWires, List.mem_flatten] at hs
        rcases hs with ⟨l3, hl3, hs3⟩
        rw [List.mem_map] at hl3
        rcases hl3 with ⟨p, hp, rfl⟩
        have hs_eq := List.eq_of_mem_replicate hs3
        rw [hs_eq]
        have hpv := treeNodeWeights_valid prevStart k n numNext γ hk2 hγ p hp
        have hpow_eq : numNext * n = n ^ (r + 1) := by
          dsimp only [numNext]; rw [Nat.pow_succ]
        rw [hpow_eq] at hpv
        omega
      have hwf' : ∀ i : Fin (gs ++ layer).length,
          (let g := gs ++ layer; g[i.val]).valid vc i.val = true :=
        layer_valid_append gs layer hwf hlayer_val
      have hdep' : ∀ i < (gs ++ layer).length,
          (monMajDepths (gs ++ layer)).getD i 0 ≤ 1 + (b - r) := by
        have hstep : 1 + (b - (r + 1)) + 1 = 1 + (b - r) := by omega
        rw [← hstep]
        refine layer_depths_append gs layer (1 + (b - (r + 1))) hdep fun thr srcs hg s hs => ?_
        have hval := hlayer_val (.thr thr srcs) hg
        simp only [MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hval
        exact hval s hs
      have hlen' : gs.length + n ^ r * ((k - 1) * k) = (gs ++ layer).length := by
        rw [List.length_append, hlayer_len]
      have hW_ge : M ≤ M * n ^ (b - (r + 1)) :=
        Nat.le_mul_of_pos_right M (Nat.pow_pos (by omega))
      have hkW : k ≤ 2 ^ (M * n ^ (b - (r + 1))) :=
        le_trans hMk (Nat.pow_le_pow_right (by decide) hW_ge)
      have heval' : ∀ (x : Mat k N') (γ u v : Nat), γ < n ^ r → 1 ≤ u → u < k → v < k →
          OracleCircuit.lookup (monMajEvalGates (encodeMat x) (gs ++ layer) [])
            (blockPairGateIdx gs.length k ((k - 1) * k) γ u v) =
            condCarry (γ * (M * n ^ (b - r))) (M * n ^ (b - r)) u v x := by
        intro x γ u v hγ hu1 huk hv
        rcases treeCarryLayer_getElem (prevStart := prevStart) (k := k) (n := n) (numNext := numNext)
          hk2 hγ hu1 huk hv with ⟨hidx, hget⟩
        have hbatch := eval_batch_layer (encodeMat x) vc gs layer hlayer_val
          (γ * ((k - 1) * k) + pairIdx k u v) hidx
        dsimp only [blockPairGateIdx]
        rw [Nat.add_assoc, hbatch, hget]
        simp only [weightedThrGate, MonMajGateOp.eval]
        rw [repeatWires_filter_length]
        let W := M * n ^ (b - (r + 1))
        have hW_succ : M * n ^ (b - r) = n * W := by
          have hexp : b - r = (b - (r + 1)) + 1 := by omega
          rw [hexp, Nat.pow_succ]; dsimp only [W]; ring
        have hsum_eq : ((treeNodeWeights prevStart k n γ).map fun p =>
            if OracleCircuit.lookup (monMajEvalGates (encodeMat x) gs []) p.2 then p.1 else 0).sum =
            ∑ σ : Fin n, blockCarryCount (γ * (n * W) + σ.val * W) W x * k ^ (n - 1 - σ.val) := by
          dsimp only [treeNodeWeights]
          have hflat : ∀ (ls : List (List (Nat × Nat))) (f : Nat × Nat → Nat),
              (ls.flatten.map f).sum = (ls.map fun l => (l.map f).sum).sum := by
            intro ls f; induction ls with
            | nil => rfl
            | cons l ls ih => simp only [List.flatten_cons, List.map_append, List.sum_append, ih,
                List.map_cons, List.sum_cons]
          have hlist : ∀ {m : Nat} (f : Nat → Nat), ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
            intro m f; induction m with
            | zero => rfl
            | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp
          rw [hflat, List.map_map]
          change ((List.range n).map fun σ => (((flatFinIco 1 k).map fun α =>
              (List.range k).map fun β => (k ^ (n - 1 - σ),
                blockPairGateIdx prevStart k ((k - 1) * k) (γ * n + σ) α β)).flatten.map fun p =>
              if OracleCircuit.lookup (monMajEvalGates (encodeMat x) gs []) p.2 then p.1 else 0).sum).sum = _
          rw [hlist]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [hflat, List.map_map]
          have hσ_lt : γ * n + σ.val < n ^ (r + 1) := by
            rw [Nat.pow_succ']
            calc γ * n + σ.val < γ * n + n := Nat.add_lt_add_left σ.isLt _
              _ = (γ + 1) * n := by rw [Nat.succ_mul]
              _ ≤ n ^ r * n := Nat.mul_le_mul_right n hγ
              _ = n * n ^ r := Nat.mul_comm _ _
          have hinner_sum : ((flatFinIco 1 k).map fun α => ((List.range k).map fun β =>
              if OracleCircuit.lookup (monMajEvalGates (encodeMat x) gs [])
                (blockPairGateIdx prevStart k ((k - 1) * k) (γ * n + σ.val) α β) = true
              then k ^ (n - 1 - σ.val) else 0).sum).sum =
              blockCarryCount (γ * (n * W) + σ.val * W) W x * k ^ (n - 1 - σ.val) := by
            have hico : ∀ (a len : Nat) (f : Nat → Nat),
                ((flatFinIco a (a + len)).map f).sum = ∑ t ∈ Finset.Ico a (a + len), f t := by
              intro a len f; induction len with
              | zero => simp [flatFinIco]
              | succ len ih' =>
                  dsimp only [flatFinIco] at ih' ⊢
                  rw [show a + (len + 1) - a = len + 1 by omega, List.range_succ, List.map_append,
                    List.map_append, List.sum_append, ← Nat.add_assoc,
                    Finset.sum_Ico_succ_top (by omega)]
                  rw [show a + len - a = len by omega] at ih'
                  exact congrArg (· + f (a + len)) ih'
            have hico' : ((flatFinIco 1 k).map fun α => ((List.range k).map fun β =>
                if OracleCircuit.lookup (monMajEvalGates (encodeMat x) gs [])
                  (blockPairGateIdx prevStart k ((k - 1) * k) (γ * n + σ.val) α β) = true
                then k ^ (n - 1 - σ.val) else 0).sum).sum =
                ∑ α ∈ Finset.Ico 1 k, ∑ β ∈ Finset.range k,
                  if OracleCircuit.lookup (monMajEvalGates (encodeMat x) gs [])
                    (blockPairGateIdx prevStart k ((k - 1) * k) (γ * n + σ.val) α β) = true
                  then k ^ (n - 1 - σ.val) else 0 := by
              have hk_eq : 1 + (k - 1) = k := by omega
              rw [show flatFinIco 1 k = flatFinIco 1 (1 + (k - 1)) by rw [hk_eq], hico 1 (k - 1),
                show (1 + (k - 1) : Nat) = k from hk_eq]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [hlist]
              exact Fin.sum_univ_eq_sum_range (fun β =>
                if OracleCircuit.lookup (monMajEvalGates (encodeMat x) gs [])
                  (blockPairGateIdx prevStart k ((k - 1) * k) (γ * n + σ.val) α β) = true
                then k ^ (n - 1 - σ.val) else 0) k
            rw [hico', blockCarryCount, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α hα => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun β hβ => ?_
            have hα1 : 1 ≤ α := (Finset.mem_Ico.mp hα).1
            have hαk : α < k := (Finset.mem_Ico.mp hα).2
            have hβk : β < k := Finset.mem_range.mp hβ
            have hev := heval x (γ * n + σ.val) α β hσ_lt hα1 hαk hβk
            have hidx_eq : (γ * n + σ.val) * W = γ * (n * W) + σ.val * W := by ring
            rw [hidx_eq] at hev
            rw [hev]
            split_ifs <;> simp
          change ((flatFinIco 1 k).map fun α => (((List.range k).map fun β =>
              (k ^ (n - 1 - σ.val),
                blockPairGateIdx prevStart k ((k - 1) * k) (γ * n + σ.val) α β)).map fun p =>
              if OracleCircuit.lookup (monMajEvalGates (encodeMat x) gs []) p.2 then p.1 else 0).sum).sum = _
          simp only [List.map_map, Function.comp_def]
          exact hinner_sum
        rw [hsum_eq, hW_succ]
        have hl32 := lemma3_2_base_k_tree (k := k) (N := N') (m := W) (by omega) hkW n
          (γ * (n * W)) u v x hv (by omega)
        have hv_lt : v < u * k ^ n := by
          have h1 : k ≤ u * k ^ n := by
            have hkn : k ^ 1 ≤ k ^ n := Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ n)
            calc k = 1 * k ^ 1 := by simp
              _ ≤ u * k ^ n := Nat.mul_le_mul hu1 hkn
          omega
        have hsub_iff : (u * k ^ n - v ≤ ∑ σ : Fin n,
              blockCarryCount (γ * (n * W) + σ.val * W) W x * k ^ (n - 1 - σ.val)) ↔
            (u * k ^ n ≤ v + ∑ σ : Fin n,
              blockCarryCount (γ * (n * W) + σ.val * W) W x * k ^ (n - 1 - σ.val)) := by omega
        rw [← hl32]
        exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hsub_iff)
      rcases ih (by omega) gs.length (gs ++ layer) hlen' hwf' hdep' heval' with
        ⟨htop, hwfF, hdepF, hszF, hevalF⟩
      refine ⟨htop, hwfF, hdepF, ?_, hevalF⟩
      have hlayer_sz := treeCarryLayer_size prevStart k n numNext hk2
      rw [monMajSize_append] at hszF
      have hrange : ∑ j ∈ Finset.range (r + 1), n ^ j = (∑ j ∈ Finset.range r, n ^ j) + n ^ r :=
        Finset.sum_range_succ _ _
      rw [hrange]
      calc (buildCarryTreeAux k n M r gs.length (gs ++ layer)).2.foldl (fun acc g => acc + g.size) 0
          ≤ gs.foldl (fun acc g => acc + g.size) 0 +
              layer.foldl (fun acc g => acc + g.size) 0 +
              (∑ j ∈ Finset.range r, n ^ j) * ((k - 1) * k * k ^ (n + 1)) := hszF
        _ ≤ gs.foldl (fun acc g => acc + g.size) 0 +
              n ^ r * ((k - 1) * k * k ^ (n + 1)) +
              (∑ j ∈ Finset.range r, n ^ j) * ((k - 1) * k * k ^ (n + 1)) := by
            dsimp only [layer, numNext]
            exact Nat.add_le_add_right (Nat.add_le_add_left hlayer_sz _) _
        _ = gs.foldl (fun acc g => acc + g.size) 0 +
              ((∑ j ∈ Finset.range r, n ^ j) + n ^ r) * ((k - 1) * k * k ^ (n + 1)) := by ring

/-- Specification of `buildCarryTreeCircuit`: computes `U_{k, M * n^b}` in depth `≤ 1 + b` and
explicit carry-tree size bound. -/
theorem buildCarryTreeCircuit_spec (k n M b : Nat) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n) (hMk : k ≤ 2 ^ M) :
    let C := buildCarryTreeCircuit k n M b
    ComputesAddition C k (M * n ^ b) ∧
    C.depth ≤ 1 + b ∧
    C.size ≤ n ^ b * ((k - 1) * k * (k * (2 ^ M - 1))) +
      (∑ j ∈ Finset.range b, n ^ j) * ((k - 1) * k * k ^ (n + 1)) := by
  dsimp only [buildCarryTreeCircuit]
  let N' := M * n ^ b
  let vc := k * N'
  let gs0 := inputPrefixGates vc
  let gs1 := gs0 ++ baseCarryLayerClean k N' M (n ^ b)
  have hgs0_len : gs0.length = vc := inputPrefixGates_length vc
  have hbase_len : (baseCarryLayerClean k N' M (n ^ b)).length = n ^ b * ((k - 1) * k) :=
    baseCarryLayerClean_length k N' M (n ^ b)
  have hlen1 : gs0.length + n ^ b * ((k - 1) * k) = gs1.length := by
    dsimp only [gs1]; rw [List.length_append, hbase_len]
  have hbase_val : ∀ g ∈ baseCarryLayerClean k N' M (n ^ b), g.valid vc gs0.length = true := by
    intro g hg
    dsimp only [baseCarryLayerClean] at hg
    rw [List.mem_flatten] at hg
    rcases hg with ⟨l1, hl1, hg1⟩
    rw [List.mem_map] at hl1
    rcases hl1 with ⟨γ, hγ, rfl⟩
    rw [List.mem_flatten] at hg1
    rcases hg1 with ⟨l2, hl2, hg2⟩
    rw [List.mem_map] at hl2
    rcases hl2 with ⟨α, _, rfl⟩
    rw [List.mem_map] at hg2
    rcases hg2 with ⟨β, _, rfl⟩
    rw [List.mem_range] at hγ
    simp only [weightedThrGate, MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq]
    intro s hs
    rw [repeatWires, List.mem_flatten] at hs
    rcases hs with ⟨l3, hl3, hs3⟩
    rw [List.mem_map] at hl3
    rcases hl3 with ⟨p, hp, rfl⟩
    rw [List.eq_of_mem_replicate hs3, hgs0_len]
    refine baseBlockWeights_valid k N' (γ * M) M ?_ p hp
    calc γ * M + M = (γ + 1) * M := by rw [Nat.succ_mul]
      _ ≤ n ^ b * M := Nat.mul_le_mul_right M hγ
      _ = N' := Nat.mul_comm _ _
  have hwf1 : ∀ i : Fin gs1.length, (gs1[i.val]).valid vc i.val = true :=
    layer_valid_append gs0 (baseCarryLayerClean k N' M (n ^ b))
      (inputPrefixGates_valid vc) hbase_val
  have hdep1 : ∀ i < gs1.length, (monMajDepths gs1).getD i 0 ≤ 1 + (b - b) := by
    rw [Nat.sub_self, Nat.add_zero]
    refine layer_depths_append gs0 (baseCarryLayerClean k N' M (n ^ b)) 0
      (inputPrefixGates_depths vc) fun thr srcs hg s hs => ?_
    have hv := hbase_val (.thr thr srcs) hg
    simp only [MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
    exact hv s hs
  have heval1 : ∀ (x : Mat k N') (γ α β : Nat), γ < n ^ b → 1 ≤ α → α < k → β < k →
      OracleCircuit.lookup (monMajEvalGates (encodeMat x) gs1 [])
        (blockPairGateIdx gs0.length k ((k - 1) * k) γ α β) =
        condCarry (γ * (M * n ^ (b - b))) (M * n ^ (b - b)) α β x := by
    intro x γ α β hγ hα1 hαk hβ
    rcases baseCarryLayerClean_getElem (k := k) (N := N') (M := M) (numBlocks := n ^ b)
      hk2 hγ hα1 hαk hβ with ⟨hidx, hget⟩
    have hbatch := eval_batch_layer (encodeMat x) vc gs0 (baseCarryLayerClean k N' M (n ^ b))
      hbase_val (γ * ((k - 1) * k) + pairIdx k α β) hidx
    dsimp only [blockPairGateIdx, gs1]
    rw [Nat.add_assoc, hbatch, hget]
    have hgm : γ * M + M ≤ N' := by
      calc γ * M + M = (γ + 1) * M := by rw [Nat.succ_mul]
        _ ≤ n ^ b * M := Nat.mul_le_mul_right M hγ
        _ = N' := Nat.mul_comm _ _
    simp only [weightedThrGate, MonMajGateOp.eval, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
    rw [repeatWires_filter_length, baseBlockWeights_eval k N' (γ * M) M hgm x]
    dsimp only [condCarry]
    have hlt : β < α * 2 ^ M := by
      have h2m : k ≤ α * 2 ^ M := by
        calc k ≤ 1 * 2 ^ M := by simpa using hMk
          _ ≤ α * 2 ^ M := Nat.mul_le_mul_right _ hα1
      omega
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
  have hspec := buildCarryTreeAux_spec k n M b hk2 hn2 hMk b (le_refl b) gs0.length gs1
    hlen1 hwf1 hdep1 heval1
  dsimp only at hspec
  rcases hspec with ⟨htop, hwfF, hdepF, hszF, hevalF⟩
  have h1 : 1 * ((k - 1) * k) = (k - 1) * k := Nat.one_mul _
  have hout : blockPairGateIdx (buildCarryTreeAux k n M b gs0.length gs1).1 k ((k - 1) * k) 0 1 0 <
      (buildCarryTreeAux k n M b gs0.length gs1).2.length := by
    rw [← htop]
    dsimp only [blockPairGateIdx]
    have hplt := pairIdx_lt (k := k) (α := 1) (β := 0) (le_refl 1) hk2 (by omega)
    omega
  refine ⟨⟨⟨hout, hwfF⟩, rfl, fun x => ?_⟩, ?_, ?_⟩
  · have he := hevalF x
    dsimp only [MonMajCircuit.eval, condCarry, additionThresh] at he ⊢
    rw [he, blockSum_full_eq x, Nat.one_mul, Nat.add_zero]
  · exact max_le_of_all_depths_le _ (1 + b) hdepF
  · dsimp only [MonMajCircuit.size]
    have hgs1_sz : gs1.foldl (fun acc g => acc + g.size) 0 =
        n ^ b * ((k - 1) * k * (k * (2 ^ M - 1))) := by
      dsimp only [gs1]
      rw [monMajSize_append, inputPrefixGates_size, Nat.zero_add, baseCarryLayerClean_size]
    rw [← hgs1_sz]
    exact hszF

/-- Single depth-1 `THR` gate computing `U_{k, N}` directly with size `k * (2^N - 1)`. -/
def singleThrAddCircuit (k N : Nat) : MonMajCircuit :=
  { varCount := k * N
    gates := inputPrefixGates (k * N) ++ [weightedThrGate (2 ^ N) (baseBlockWeights k N 0 N)]
    output := k * N }

/-- Specification of `singleThrAddCircuit`: `ComputesAddition C k N`, `depth ≤ 1`, `size = k * (2^N - 1)`. -/
theorem singleThrAddCircuit_spec (k N : Nat) :
    let C := singleThrAddCircuit k N
    ComputesAddition C k N ∧ C.depth ≤ 1 ∧ C.size = k * (2 ^ N - 1) := by
  dsimp only [singleThrAddCircuit]
  let gs0 := inputPrefixGates (k * N)
  let gTop := weightedThrGate (2 ^ N) (baseBlockWeights k N 0 N)
  have hgs0_len : gs0.length = k * N := inputPrefixGates_length (k * N)
  have hval : ∀ g ∈ [gTop], g.valid (k * N) gs0.length = true := by
    intro g hg
    rw [List.mem_singleton] at hg; subst hg
    simp only [gTop, weightedThrGate, MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq]
    intro s hs
    rw [repeatWires, List.mem_flatten] at hs
    rcases hs with ⟨l, hl, hsl⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨p, hp, rfl⟩
    rw [List.eq_of_mem_replicate hsl, hgs0_len]
    exact baseBlockWeights_valid k N 0 N (Nat.zero_add N).le p hp
  have hwf : ∀ i : Fin (gs0 ++ [gTop]).length,
      (let g := gs0 ++ [gTop]; g[i.val]).valid (k * N) i.val = true :=
    layer_valid_append gs0 [gTop] (inputPrefixGates_valid (k * N)) hval
  have hout : k * N < (gs0 ++ [gTop]).length := by
    rw [List.length_append, hgs0_len, List.length_singleton]; exact Nat.lt_succ_self _
  have hdep : ∀ i < (gs0 ++ [gTop]).length, (monMajDepths (gs0 ++ [gTop])).getD i 0 ≤ 1 := by
    refine layer_depths_append gs0 [gTop] 0 (inputPrefixGates_depths (k * N))
      fun thr srcs hg s hs => ?_
    have hv := hval (.thr thr srcs) hg
    simp only [MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
    exact hv s hs
  refine ⟨⟨⟨hout, hwf⟩, rfl, fun x => ?_⟩, max_le_of_all_depths_le _ 1 hdep, ?_⟩
  · have hbatch := eval_batch_layer (encodeMat x) (k * N) gs0 [gTop] hval 0 (by simp)
    have hbatch' := hbatch
    rw [hgs0_len, Nat.add_zero] at hbatch'
    dsimp only [singleThrAddCircuit, MonMajCircuit.eval, additionThresh]
    rw [hbatch']
    simp only [List.getElem_cons_zero, gTop, weightedThrGate, MonMajGateOp.eval]
    rw [repeatWires_filter_length, baseBlockWeights_eval k N 0 N (Nat.zero_add N).le x,
      blockSum_full_eq x]
  · dsimp only [MonMajCircuit.size]
    rw [monMajSize_append, inputPrefixGates_size, Nat.zero_add]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, weightedThrGate,
      MonMajGateOp.size, repeatWires_length, baseBlockWeights_size]

private def minCeilRoot (d N : Nat) (hd : 2 ≤ d) (hN : 2 ≤ N) : Nat :=
  have hne : ((Finset.range (N + 1)).filter fun n => 2 ≤ n ∧ N ≤ n ^ d).Nonempty := by
    refine ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hN, ?_⟩⟩
    exact Nat.le_self_pow (by omega : d ≠ 0) N
  ((Finset.range (N + 1)).filter fun n => 2 ≤ n ∧ N ≤ n ^ d).min' hne

private theorem minCeilRoot_spec (d N : Nat) (hd : 2 ≤ d) (hN : 2 ≤ N) :
    let n := minCeilRoot d N hd hN
    2 ≤ n ∧ N ≤ n ^ d ∧ (n = 2 ∨ (n - 1) ^ d < N) := by
  dsimp only [minCeilRoot]
  set S := (Finset.range (N + 1)).filter fun n => 2 ≤ n ∧ N ≤ n ^ d
  have hne : S.Nonempty := ⟨N, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hN, Nat.le_self_pow (by omega) N⟩⟩
  have hmem := Finset.mem_filter.mp (Finset.min'_mem S hne)
  refine ⟨hmem.2.1, hmem.2.2, ?_⟩
  by_cases hn2 : S.min' hne = 2
  · exact Or.inl hn2
  · right
    by_contra hge
    have hlt : S.min' hne - 1 < S.min' hne := by omega
    have hmem' : S.min' hne - 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := (Finset.mem_range.mp hmem.1); omega),
       by omega, Nat.le_of_not_lt hge⟩
    have hmin := Finset.min'_le S _ hmem'
    omega

private def minStageExp (n d N : Nat) (_hn : 2 ≤ n) (hd : 2 ≤ d) (hNd : N ≤ n ^ d) : Nat :=
  have hne : ((Finset.range (d + 1)).filter fun s => 1 ≤ s ∧ N ≤ n ^ s).Nonempty :=
    ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by omega, hNd⟩⟩
  ((Finset.range (d + 1)).filter fun s => 1 ≤ s ∧ N ≤ n ^ s).min' hne

private theorem minStageExp_spec (n d N : Nat) (hn : 2 ≤ n) (hd : 2 ≤ d) (hNd : N ≤ n ^ d) :
    let s := minStageExp n d N hn hd hNd
    1 ≤ s ∧ s ≤ d ∧ N ≤ n ^ s ∧ (s = 1 ∨ n ^ (s - 1) < N) := by
  dsimp only [minStageExp]
  set S := (Finset.range (d + 1)).filter fun s => 1 ≤ s ∧ N ≤ n ^ s
  have hne : S.Nonempty := ⟨d, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by omega, hNd⟩⟩
  have hmem := Finset.mem_filter.mp (Finset.min'_mem S hne)
  have hs_le : S.min' hne ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
  refine ⟨hmem.2.1, hs_le, hmem.2.2, ?_⟩
  by_cases hs1 : S.min' hne = 1
  · exact Or.inl hs1
  · right
    by_contra hge
    have hmem' : S.min' hne - 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, Nat.le_of_not_lt hge⟩
    have hmin := Finset.min'_le S _ hmem'
    omega

private def minBlockExp (n s Lk : Nat) (hs : 1 ≤ s) (hL : Lk ≤ n ^ s) : Nat :=
  have hne : ((Finset.range (s + 1)).filter fun t => 1 ≤ t ∧ Lk ≤ n ^ t).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hs, hL⟩⟩
  ((Finset.range (s + 1)).filter fun t => 1 ≤ t ∧ Lk ≤ n ^ t).min' hne

private theorem minBlockExp_spec (n s Lk : Nat) (hs : 1 ≤ s) (hL : Lk ≤ n ^ s) :
    let t := minBlockExp n s Lk hs hL
    1 ≤ t ∧ t ≤ s ∧ Lk ≤ n ^ t ∧ (t = 1 ∨ n ^ (t - 1) < Lk) := by
  dsimp only [minBlockExp]
  set S := (Finset.range (s + 1)).filter fun t => 1 ≤ t ∧ Lk ≤ n ^ t
  have hne : S.Nonempty := ⟨s, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hs, hL⟩⟩
  have hmem := Finset.mem_filter.mp (Finset.min'_mem S hne)
  have ht_le : S.min' hne ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
  refine ⟨hmem.2.1, ht_le, hmem.2.2, ?_⟩
  by_cases ht1 : S.min' hne = 1
  · exact Or.inl ht1
  · right
    by_contra hge
    have hmem' : S.min' hne - 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, Nat.le_of_not_lt hge⟩
    have hmin := Finset.min'_le S _ hmem'
    omega

/-- **COS15 Theorem 2 (Constructive Pure-`Nat` Version):**
For `k, d, N ≥ 2`, there exists a well-formed depth-`≤ d` `MonMajCircuit` computing `U_{k, N}`
whose size is explicitly bounded in terms of `n = minCeilRoot d N` and `Nat.clog 2 k`. -/
theorem cos15_theorem2_depth_ub_nat (k d N : Nat) (hk : 2 ≤ k) (hd : 2 ≤ d) (hN : 2 ≤ N) :
    let n := minCeilRoot d N hd hN
    let s := minStageExp n d N (minCeilRoot_spec d N hd hN).1 hd (minCeilRoot_spec d N hd hN).2.1
    let Lk := Nat.clog 2 k
    ∃ C : MonMajCircuit,
      ComputesAddition C k N ∧ C.depth ≤ d ∧
      (∀ hcase : Lk ≤ n ^ (s - 1) ∧ 2 ≤ s,
        let hs1 : 1 ≤ s - 1 := by clear * - hcase; omega
        let t := minBlockExp n (s - 1) Lk hs1 hcase.1
        C.size ≤ n ^ (s - t) * k ^ 3 * 2 ^ (n ^ t) + n ^ (s - t) * k ^ (n + 3)) ∧
      ((¬(Lk ≤ n ^ (s - 1)) ∨ s = 1) → C.size ≤ k * 2 ^ N) := by
  intro n s Lk
  have hn_sp := minCeilRoot_spec d N hd hN
  have hs_sp := minStageExp_spec n d N hn_sp.1 hd hn_sp.2.1
  by_cases hcase : Lk ≤ n ^ (s - 1) ∧ 2 ≤ s
  · have hs1 : 1 ≤ s - 1 := by omega
    let t := minBlockExp n (s - 1) Lk hs1 hcase.1
    have ht_sp := minBlockExp_spec n (s - 1) Lk hs1 hcase.1
    let b := s - t
    let M := n ^ t
    have hk_pow : k ≤ 2 ^ M :=
      le_trans (Nat.le_pow_clog (by decide) k) (Nat.pow_le_pow_right (by decide) ht_sp.2.2.1)
    have htree := buildCarryTreeCircuit_spec k n M b hk hn_sp.1 hk_pow
    have hNM : N ≤ M * n ^ b := by
      have hexp : t + b = s := by dsimp only [b]; omega
      dsimp only [M]
      rw [← Nat.pow_add, hexp]
      exact hs_sp.2.2.1
    obtain ⟨C, hC_comp, hC_sz, hC_dep⟩ := restrictCircuitLSB hNM htree.1
    refine ⟨C, hC_comp, le_trans hC_dep (le_trans htree.2.1 (by dsimp only [b]; omega)),
      fun _ => ?_, fun hbad => by exfalso; rcases hbad with hbad | hbad <;> omega⟩
    have hgeom : ∑ j ∈ Finset.range b, n ^ j ≤ n ^ b :=
      Nat.le_of_lt (nat_pow_geom_sum_lt n b hn_sp.1)
    have hterm1 : n ^ b * ((k - 1) * k * (k * (2 ^ M - 1))) ≤ n ^ b * k ^ 3 * 2 ^ M := by
      have hk1 : (k - 1) * k * (k * (2 ^ M - 1)) ≤ k ^ 3 * 2 ^ M := by
        have hkm : (k - 1) * k * k ≤ k ^ 3 := by
          calc (k - 1) * k * k ≤ k * k * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
            _ = k ^ 3 := by ring
        calc (k - 1) * k * (k * (2 ^ M - 1))
            = ((k - 1) * k * k) * (2 ^ M - 1) := by ring
          _ ≤ k ^ 3 * 2 ^ M := Nat.mul_le_mul hkm (Nat.sub_le _ _)
      calc n ^ b * ((k - 1) * k * (k * (2 ^ M - 1)))
          ≤ n ^ b * (k ^ 3 * 2 ^ M) := Nat.mul_le_mul_left _ hk1
        _ = n ^ b * k ^ 3 * 2 ^ M := by ring
    have hterm2 : (∑ j ∈ Finset.range b, n ^ j) * ((k - 1) * k * k ^ (n + 1)) ≤ n ^ b * k ^ (n + 3) := by
      have hk2 : (k - 1) * k * k ^ (n + 1) ≤ k ^ (n + 3) := by
        calc (k - 1) * k * k ^ (n + 1)
            ≤ k * k * k ^ (n + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
          _ = k ^ (n + 3) := by rw [Nat.pow_add, Nat.pow_add]; ring
      exact Nat.mul_le_mul hgeom hk2
    calc C.size ≤ (buildCarryTreeCircuit k n M b).size := hC_sz
      _ ≤ n ^ b * ((k - 1) * k * (k * (2 ^ M - 1))) +
            (∑ j ∈ Finset.range b, n ^ j) * ((k - 1) * k * k ^ (n + 1)) := htree.2.2
      _ ≤ n ^ b * k ^ 3 * 2 ^ M + n ^ b * k ^ (n + 3) := Nat.add_le_add hterm1 hterm2
  · have hsng := singleThrAddCircuit_spec k N
    refine ⟨singleThrAddCircuit k N, hsng.1, le_trans hsng.2.1 (by omega),
      fun hcase' => by exfalso; exact hcase hcase', fun _ => ?_⟩
    rw [hsng.2.2]
    exact Nat.mul_le_mul_left k (Nat.sub_le _ _)

private theorem lt_real_logb_two_of_lt_clog {m k : Nat} (hk : 2 ≤ k) (h : m < Nat.clog 2 k) :
    (m : ℝ) < Real.logb 2 (k : ℝ) := by
  by_contra hge
  have hle : Real.logb 2 (k : ℝ) ≤ (m : ℝ) := le_of_not_gt hge
  have h2_gt1 : (1 : ℝ) < (2 : ℝ) := by norm_num
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
  rw [Real.rpow_logb (by positivity) (by norm_num) hk_pos, Real.rpow_natCast] at hrpow
  have hk_le : k ≤ 2 ^ m := by exact_mod_cast hrpow
  have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hk_le
  omega

/-- **COS15 Theorem 2 (Depth-`d` Monotone Majority Upper Bound):**
For all integers `k, d, N ≥ 2`, there exists a well-formed `MonMajCircuit` computing `U_{k, N}`
of depth `≤ d` and size at most `2 ^ (6 * (N^{1/d} * log₂ k + log₂ N))`.
Uses LSB zero-padding (`restrictCircuitLSB`, `[COS15-E2]`); Appendix A (`[BW05]`) is excluded. -/
theorem cos15_theorem2_depth_ub (k d N : Nat) (hk : 2 ≤ k) (hd : 2 ≤ d) (hN : 2 ≤ N) :
    ∃ C : MonMajCircuit,
      ComputesAddition C k N ∧ C.depth ≤ d ∧
      (C.size : ℝ) ≤ (2 : ℝ) ^ (6 * ((N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) +
        Real.logb 2 (N : ℝ))) := by
  obtain ⟨C, hC_comp, hC_dep, hrec, hsing⟩ := cos15_theorem2_depth_ub_nat k d N hk hd hN
  refine ⟨C, hC_comp, hC_dep, ?_⟩
  let n := minCeilRoot d N hd hN
  have hn_sp := minCeilRoot_spec d N hd hN
  let s := minStageExp n d N hn_sp.1 hd hn_sp.2.1
  have hs_sp := minStageExp_spec n d N hn_sp.1 hd hn_sp.2.1
  let Lk := Nat.clog 2 k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlogk_ge1 : 1 ≤ Real.logb 2 (k : ℝ) := by
    have h2_gt1 : (1 : ℝ) < 2 := by norm_num
    rw [Real.le_logb_iff_rpow_le h2_gt1 hk_pos, Real.rpow_one]
    exact_mod_cast hk
  have hlogN_ge1 : 1 ≤ Real.logb 2 (N : ℝ) := by
    have h2_gt1 : (1 : ℝ) < 2 := by norm_num
    rw [Real.le_logb_iff_rpow_le h2_gt1 hN_pos, Real.rpow_one]
    exact_mod_cast hN
  have hNroot_gt1 : 1 < (N : ℝ) ^ (1 / (d : ℝ)) :=
    Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < N)) (by positivity)
  have hNroot_pos : 0 < (N : ℝ) ^ (1 / (d : ℝ)) := by linarith
  have hk_eq_rpow : (k : ℝ) = (2 : ℝ) ^ Real.logb 2 (k : ℝ) :=
    (Real.rpow_logb (by positivity) (by norm_num) hk_pos).symm
  have hN_eq_rpow : (N : ℝ) = (2 : ℝ) ^ Real.logb 2 (N : ℝ) :=
    (Real.rpow_logb (by positivity) (by norm_num) hN_pos).symm
  have hn1_lt_root : (n - 1 : ℝ) < (N : ℝ) ^ (1 / (d : ℝ)) := by
    rcases hn_sp.2.2 with hn2 | hnd
    · have hn2' : n = 2 := hn2
      rw [hn2']; norm_num; simpa only [one_div] using hNroot_gt1
    · by_contra hle
      have hle' : (N : ℝ) ^ (1 / (d : ℝ)) ≤ (n - 1 : ℝ) := le_of_not_gt hle
      have hpow : ((N : ℝ) ^ (1 / (d : ℝ))) ^ d ≤ (n - 1 : ℝ) ^ d :=
        pow_le_pow_left₀ hNroot_pos.le hle' d
      have hpow_N : ((N : ℝ) ^ (1 / (d : ℝ))) ^ d = (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        have hmul : 1 / (d : ℝ) * (d : ℝ) = 1 := one_div_mul_cancel hd_pos.ne'
        rw [hmul, Real.rpow_one]
      rw [hpow_N] at hpow
      have hnd_r : ((n - 1 : ℝ) ^ d) < (N : ℝ) := by
        have hcast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [← hcast]
        exact_mod_cast hnd
      linarith
  have hn_le_2root : (n : ℝ) ≤ 2 * (N : ℝ) ^ (1 / (d : ℝ)) := by
    by_cases hn2 : n = 2
    · rw [hn2]; linarith
    · have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := hn_sp.1; omega : 3 ≤ n)
      linarith
  have hn3_le_5root : (n : ℝ) + 3 ≤ 5 * (N : ℝ) ^ (1 / (d : ℝ)) := by
    by_cases hn2 : n = 2
    · rw [hn2]; linarith
    · by_cases hn3 : n = 3
      · rw [hn3] at hn1_lt_root
        have : (2 : ℝ) < (N : ℝ) ^ (1 / (d : ℝ)) := by
          norm_num at hn1_lt_root; simpa only [one_div] using hn1_lt_root
        linarith
      · have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := hn_sp.1; omega : 4 ≤ n)
        linarith
  have hLk_lt : (Lk : ℝ) < Real.logb 2 (k : ℝ) + 1 := by
    by_cases h1 : Lk = 1
    · have h1' : (Lk : ℝ) = 1 := by exact_mod_cast h1
      rw [h1']; linarith
    · have h2 : 1 < Lk := by have : 1 ≤ Lk := Nat.clog_pos (by decide) hk; omega
      have hprev : Lk - 1 < Lk := by omega
      have hlg := lt_real_logb_two_of_lt_clog hk hprev
      have hcast : ((Lk - 1 : Nat) : ℝ) = (Lk : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      linarith
  by_cases hcase : Lk ≤ n ^ (s - 1) ∧ 2 ≤ s
  · have hsz := hrec hcase
    have hs1 : 1 ≤ s - 1 := by omega
    let t := minBlockExp n (s - 1) Lk hs1 hcase.1
    have ht_sp := minBlockExp_spec n (s - 1) Lk hs1 hcase.1
    have hM_le : ((n ^ t : Nat) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) := by
      rcases ht_sp.2.2.2 with ht1 | hprev
      · have ht1' : t = 1 := ht1
        rw [ht1', Nat.pow_one]
        calc (n : ℝ) ≤ 2 * (N : ℝ) ^ (1 / (d : ℝ)) := hn_le_2root
          _ = 2 * (N : ℝ) ^ (1 / (d : ℝ)) * 1 := (mul_one _).symm
          _ ≤ 2 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) :=
              mul_le_mul_of_nonneg_left hlogk_ge1 (by positivity)
      · have hlg := lt_real_logb_two_of_lt_clog hk hprev
        have hmul_eq : n ^ t = n * n ^ (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.pow_succ']
        have hnt_r : ((n ^ t : Nat) : ℝ) = (n : ℝ) * ((n ^ (t - 1) : Nat) : ℝ) := by
          rw [hmul_eq]; push_cast; rfl
        rw [hnt_r]
        exact mul_le_mul hn_le_2root hlg.le (by positivity) (by positivity)
    have hns_le : n ^ (s - t) < N := by
      have h1 : n ^ (s - t) ≤ n ^ (s - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rcases hs_sp.2.2.2 with hs_eq | hs_lt
      · omega
      · exact lt_of_le_of_lt h1 hs_lt
    have hterm1 : ((n ^ (s - t) * k ^ 3 * 2 ^ (n ^ t) : Nat) : ℝ) ≤
        (2 : ℝ) ^ (5 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) + Real.logb 2 (N : ℝ)) := by
      push_cast
      have hns_r : (n : ℝ) ^ (s - t) ≤ (N : ℝ) := by exact_mod_cast hns_le.le
      have hk3 : (k : ℝ) ^ 3 = (2 : ℝ) ^ (3 * Real.logb 2 (k : ℝ)) := by
        conv_lhs => rw [hk_eq_rpow]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have h2M : (2 : ℝ) ^ (n ^ t) = (2 : ℝ) ^ ((n ^ t : Nat) : ℝ) :=
        (Real.rpow_natCast 2 (n ^ t)).symm
      calc (n : ℝ) ^ (s - t) * (k : ℝ) ^ 3 * (2 : ℝ) ^ (n ^ t)
          ≤ (N : ℝ) * (k : ℝ) ^ 3 * (2 : ℝ) ^ (n ^ t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hns_r (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ Real.logb 2 (N : ℝ) * (2 : ℝ) ^ (3 * Real.logb 2 (k : ℝ)) *
              (2 : ℝ) ^ ((n ^ t : Nat) : ℝ) := by rw [← hN_eq_rpow, hk3, h2M]
        _ = (2 : ℝ) ^ (Real.logb 2 (N : ℝ) + 3 * Real.logb 2 (k : ℝ) + ((n ^ t : Nat) : ℝ)) := by
            rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
        _ ≤ (2 : ℝ) ^ (5 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) + Real.logb 2 (N : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have h3_le : (3 : ℝ) ≤ 3 * (N : ℝ) ^ (1 / (d : ℝ)) := by linarith
            have h3k : 3 * Real.logb 2 (k : ℝ) ≤ 3 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) :=
              mul_le_mul_of_nonneg_right h3_le (by linarith)
            linarith
    have hterm2 : ((n ^ (s - t) * k ^ (n + 3) : Nat) : ℝ) ≤
        (2 : ℝ) ^ (5 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) + Real.logb 2 (N : ℝ)) := by
      push_cast
      have hns_r : (n : ℝ) ^ (s - t) ≤ (N : ℝ) := by exact_mod_cast hns_le.le
      have hkn : (k : ℝ) ^ (n + 3) = (2 : ℝ) ^ (((n + 3 : Nat) : ℝ) * Real.logb 2 (k : ℝ)) := by
        conv_lhs => rw [hk_eq_rpow]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      calc (n : ℝ) ^ (s - t) * (k : ℝ) ^ (n + 3)
          ≤ (N : ℝ) * (k : ℝ) ^ (n + 3) := mul_le_mul_of_nonneg_right hns_r (by positivity)
        _ = (2 : ℝ) ^ Real.logb 2 (N : ℝ) * (2 : ℝ) ^ (((n + 3 : Nat) : ℝ) * Real.logb 2 (k : ℝ)) := by
            rw [← hN_eq_rpow, hkn]
        _ = (2 : ℝ) ^ (Real.logb 2 (N : ℝ) + ((n + 3 : Nat) : ℝ) * Real.logb 2 (k : ℝ)) := by
            rw [← Real.rpow_add (by positivity)]
        _ ≤ (2 : ℝ) ^ (5 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) + Real.logb 2 (N : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hn3_r : ((n + 3 : Nat) : ℝ) ≤ 5 * (N : ℝ) ^ (1 / (d : ℝ)) := by
              push_cast; exact hn3_le_5root
            have hmul : ((n + 3 : Nat) : ℝ) * Real.logb 2 (k : ℝ) ≤
                5 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) :=
              mul_le_mul_of_nonneg_right hn3_r (by linarith)
            linarith
    push_cast at hterm1 hterm2
    have hC_r : (C.size : ℝ) ≤ ((n ^ (s - t) * k ^ 3 * 2 ^ (n ^ t) +
        n ^ (s - t) * k ^ (n + 3) : Nat) : ℝ) := by exact_mod_cast hsz
    push_cast at hC_r
    have hsum_le : (n : ℝ) ^ (s - t) * (k : ℝ) ^ 3 * (2 : ℝ) ^ (n ^ t) +
        (n : ℝ) ^ (s - t) * (k : ℝ) ^ (n + 3) ≤
        2 * (2 : ℝ) ^ (5 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) + Real.logb 2 (N : ℝ)) := by
      linarith
    have h2mul : 2 * (2 : ℝ) ^ (5 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) + Real.logb 2 (N : ℝ)) =
        (2 : ℝ) ^ (5 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) + Real.logb 2 (N : ℝ) + 1) := by
      conv_rhs => rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
    have hexp : 5 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) + Real.logb 2 (N : ℝ) + 1 ≤
        6 * ((N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) + Real.logb 2 (N : ℝ)) := by
      have h1n : (0 : ℝ) ≤ (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) := by positivity
      linarith
    have h2le : (2 : ℝ) ^ (5 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) +
          Real.logb 2 (N : ℝ) + 1) ≤
        (2 : ℝ) ^ (6 * ((N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) + Real.logb 2 (N : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    rw [← h2mul] at h2le
    exact le_trans hC_r (le_trans hsum_le h2le)
  · have hnot : ¬(Lk ≤ n ^ (s - 1)) ∨ s = 1 := by
      have := hs_sp.1
      by_cases hs1 : s = 1
      · exact Or.inr hs1
      · exact Or.inl fun h => hcase ⟨h, by omega⟩
    have hsz := hsing hnot
    have hC_r : (C.size : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ N := by exact_mod_cast hsz
    have hN_le : (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) + Real.logb 2 (N : ℝ) := by
      by_cases hs1 : s = 1
      · have hNn : (N : ℝ) ≤ (n : ℝ) := by
          have h1 : N ≤ n ^ s := hs_sp.2.2.1
          rw [hs1, Nat.pow_one] at h1
          exact_mod_cast h1
        calc (N : ℝ) ≤ (n : ℝ) := hNn
          _ ≤ 2 * (N : ℝ) ^ (1 / (d : ℝ)) := hn_le_2root
          _ = 2 * (N : ℝ) ^ (1 / (d : ℝ)) * 1 := (mul_one _).symm
          _ ≤ 2 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) :=
              mul_le_mul_of_nonneg_left hlogk_ge1 (by positivity)
          _ ≤ 4 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) + Real.logb 2 (N : ℝ) := by
              have : 0 ≤ (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) := by positivity
              linarith
      · have hs2 : 2 ≤ s := by have := hs_sp.1; omega
        have hlt_Lk : n ^ (s - 1) < Lk := by
          by_contra hge; exact hcase ⟨Nat.le_of_not_lt hge, hs2⟩
        have hprev_lg := lt_real_logb_two_of_lt_clog hk hlt_Lk
        have hNs : N ≤ n * n ^ (s - 1) := by
          have h1 : N ≤ n ^ s := hs_sp.2.2.1
          conv_rhs at h1 => rw [show s = (s - 1) + 1 by omega, Nat.pow_succ']
          exact h1
        have hNs_r : (N : ℝ) ≤ (n : ℝ) * ((n ^ (s - 1) : Nat) : ℝ) := by
          exact_mod_cast hNs
        calc (N : ℝ) ≤ (n : ℝ) * Real.logb 2 (k : ℝ) :=
              le_trans hNs_r (mul_le_mul_of_nonneg_left hprev_lg.le (by positivity))
          _ ≤ 2 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) :=
              mul_le_mul_of_nonneg_right hn_le_2root (by linarith)
          _ ≤ 4 * (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) + Real.logb 2 (N : ℝ) := by
              have : 0 ≤ (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) := by positivity
              linarith
    have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ (N : ℝ) := (Real.rpow_natCast 2 N).symm
    refine le_trans hC_r ?_
    conv_lhs => rw [hk_eq_rpow, h2N]
    rw [← Real.rpow_add (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hk_n : Real.logb 2 (k : ℝ) ≤ (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / (d : ℝ)) := hNroot_gt1.le
      calc Real.logb 2 (k : ℝ) = 1 * Real.logb 2 (k : ℝ) := (one_mul _).symm
        _ ≤ (N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith

end PNP.COS15AdditionCarryUpperBoundCore

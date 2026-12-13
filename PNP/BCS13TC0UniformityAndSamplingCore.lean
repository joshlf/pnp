/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BCS13BiLipschitzCubeBallTheorem
import PNP.AC0AverageSensitivityBoppana97Atlas
import PNP.AAR98AC0AndNC0ReductionModelCore
import PNP.ClockedKST92GapPBasisBase

/-!
# `TC⁰` Circuits, Clocked Uniformity, `NC⁰` Hardness, & Coordinate Sampling (BCS13)

Formalizes the complexity and sampling properties of `ψ` (`bcsPsiList`) from Benjamini, Cohen,
& Shinkar, *Bi-Lipschitz Bijection between the Boolean Cube and the Hamming Ball*
(`https://arxiv.org/abs/1310.2017`, `10.1109/focs.2014.17`, `10.1007/s11856-016-1302-0`):

1. **Section 1 (`Prop 1.5`, `TC⁰` & Uniformity):** Depth-`≤ 7`, size-`≤ 5 * (n + 2)³`, weight-`≤ 2`
   circuits `bcsPsiCoordTC0Circuit` / `bcsPsiInvCoordTC0Circuit`, `InTC0 bcsPsiFirstBitLang` /
   `bcsPsiLastBitLang`, and `BMPolyTimeFn` compilers for `isDtkMarkedDyck`, `ψ`, `ψ⁻¹`, `φ`, and
   `TC0Circuit` encodings.
2. **Section 2 (`Prop 3.1` & `Remark 3.2`, `NC⁰` Hardness):** `rPaper`, `rFixedAt`, `n = 3` polarity
   flip on `ψ₀`, `IsProjRed majWord` (and `substProjAC0`), and Boppana pure-`AC⁰` lower bounds.
3. **Section 3 (Repaired `Prop 1.4`, Coordinate Bias):** `bcsPsi_coord_ne_iff`, exact `badCount / 2ⁿ`
   census, `n = 2` refutation `1/4 ≠ 1/8` against `1 / 2^{n+1}`, and `Pr[ψ_i(x) ≠ x_i] ≤ 2 / √n`.
-/

set_option autoImplicit false

namespace PNP.BCS13TC0UniformityAndSamplingCore

open PNP.ThresholdAndNaturalProofsFrontier (TC0GateOp TC0Circuit InTC0 tc0EvalGates tc0GateDepth tc0Depths ltfWireSum
  intSum natSum natSum_nil natSum_cons natSum_append natSum_congr natSum_const natSum_mul_left natSum_add
  natSum_le_natSum natSum_map intSum_natCast)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordsOfLen_length)
open PNP.BCS13SymmetricChainCore PNP.BCS13BiLipschitzCubeBallTheorem PNP.ClockedKST92GapPBasisBase
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn bmPolyTimeFn_id bmPolyTimeFn_const
  bmPolyTimeFn_comp CorePolyTimeFn core_id core_const core_consBit core_headBit core_tailW core_isNil core_fst
  core_snd core_comp core_consBit_of core_tailW_of core_isNil_of core_fst_of core_snd_of core_pair core_append
  core_eq core_ite core_iteBool core_loopBits_bounded core_unaryLenMul)
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord pairWord_length
  fstWord_length_le sndWord_length_le)

/-! ## Section 1: Explicit Depth-`≤ 7` `TC⁰` Circuits & Clocked `Type 0` Uniformity (`Prop 1.5`) -/

/-- Exact coordinate index equivalence for `markedBits (replaceUnmarked t (0^p ++ 1^q))`:
every marked position keeps its original bit, while an unmarked position `j` with unmarked rank
`r` takes `decide (p ≤ r)`, provided `unmarkedCount t ≤ p + q`. -/
theorem getElem_markedBits_replaceUnmarked_threshold (t : List MarkedBit) (p q : Nat)
    (hpq : unmarkedCount t ≤ p + q) (j : Nat) (hj : j < t.length) :
    (GetElem.getElem (markedBits (replaceUnmarked t (List.replicate p false ++ List.replicate q true))) j
      (by simp [markedBits, hj])) =
      if (t[j]).marked then (t[j]).bit else decide (p ≤ ((t.take j).filter (fun m => !m.marked)).length) := by
  induction t generalizing p q j with
  | nil => simp at hj
  | cons m ms ih => cases j with
    | zero => cases hm : m.marked with
      | true => simp [replaceUnmarked, hm, markedBits]
      | false =>
        have huc : 1 ≤ unmarkedCount (m :: ms) := by simp [unmarkedCount, hm]
        cases p with
        | zero => cases q with | zero => omega | succ q' => simp [replaceUnmarked, hm, markedBits, List.replicate_succ]
        | succ p' => simp [replaceUnmarked, hm, markedBits, List.replicate_succ]
    | succ j' =>
      have hj' : j' < ms.length := by simpa using hj
      cases hm : m.marked with
      | true => simpa [replaceUnmarked, hm, markedBits] using ih p q (by simpa [unmarkedCount, hm] using hpq) j' hj'
      | false =>
        have hpq' : unmarkedCount ms ≤ (p + q) - 1 := by
          unfold unmarkedCount at hpq ⊢
          simp only [List.filter_cons, hm, Bool.not_false, ↓reduceIte, List.length_cons] at hpq; omega
        cases p with
        | zero =>
          cases q with
          | zero => simp [unmarkedCount, hm] at hpq
          | succ q' =>
            simpa [replaceUnmarked, hm, markedBits, List.replicate_succ] using ih 0 q' (by simpa using hpq') j' hj'
        | succ p' =>
          have hih := ih p' q (by simpa using hpq') j' hj'
          simp only [replaceUnmarked, hm, Bool.false_eq_true, ↓reduceIte, List.replicate_succ, List.cons_append,
            markedBits, List.map_cons, List.getElem_cons_succ, List.take_succ_cons, List.filter_cons,
            Bool.not_false, List.length_cons] at hih ⊢
          rw [hih]; cases ms[j'].marked <;> simp

/-- Unmarked rank before index `j` in `t` equals `j - ((t.take j).filter MarkedBit.marked).length`
for any `j ≤ t.length`. -/
theorem unmarked_rank_eq_sub_marked (t : List MarkedBit) {j : Nat} (hj : j ≤ t.length) :
    ((t.take j).filter (fun m => !m.marked)).length = j - ((t.take j).filter MarkedBit.marked).length := by
  have hpart : ∀ l : List MarkedBit,
      (l.filter (fun m => !m.marked)).length + (l.filter MarkedBit.marked).length = l.length := fun l => by
    induction l with | nil => rfl | cons a _ ih => cases ha : a.marked <;> simp [ha] <;> omega
  have htl := hpart (t.take j); rw [List.length_take_of_le hj] at htl; omega

/-- Indexing via `List.getD` equals `l[k]` whenever `k < l.length`. -/
theorem list_getD_of_lt {α : Type} (l : List α) {k : Nat} (hk : k < l.length) (d : α) : l.getD k d = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- Mapping preserves filtered list length under predicate pullback. -/
theorem bcs_length_filter_map {α β : Type} (l : List α) (g : α → β) (q : β → Bool) :
    ((l.map g).filter q).length = (l.filter (fun x => q (g x))).length := by
  induction l with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.filter_cons]; cases q (g x) <;> simp [ih]

/-- Specialized `bcs_length_filter_map` for `id`. -/
theorem bcs_length_filter_map_id {α : Type} (l : List α) (g : α → Bool) :
    ((l.map g).filter id).length = (l.filter g).length := bcs_length_filter_map l g id

/-- Bit field of `(dtkMark x)[j]` equals `x[j]`. -/
theorem dtkMark_getElem_bit (x : List Bool) {j : Nat} (hj : j < x.length)
    (hjt : j < (dtkMark x).length := by simp [dtkMark_length]; assumption) :
    (GetElem.getElem (dtkMark x) j hjt).bit = x[j] := by
  simpa [markedBits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjt,
    List.getElem?_eq_getElem hj] using congrArg (fun l : List Bool => l.getD j false) (markedBits_dtkMark x)

/-- Closed-form coordinate specification of `bcsPsiList x` at every `j < x.length`. -/
theorem bcsPsiList_getElem_eq (x : List Bool) {j : Nat} (hj : j < x.length) :
    GetElem.getElem (bcsPsiList x) j (by simp [bcsPsiList_length]; omega) =
      if (GetElem.getElem (dtkMark x) j (by simp [hj])).marked then x[j]
      else decide (countUnmarked (dtkMark x) false / 2 ≤
        j - (((dtkMark x).take j).filter MarkedBit.marked).length) := by
  let t := dtkMark x; let a := countUnmarked t false; let b := countUnmarked t true
  have hab : a + b = unmarkedCount t := countUnmarked_add t
  have hj_t : j < t.length := by simp [t, dtkMark_length, hj]
  have hj_pre : j < (markedBits (replaceUnmarked t (List.replicate (a / 2) false ++
      List.replicate (a - a / 2 + b) true))).length := by simp [markedBits, hj_t]
  have heq : GetElem.getElem (bcsPsiList x) j (by simp [bcsPsiList_length]; omega) =
      GetElem.getElem (markedBits (replaceUnmarked t (List.replicate (a / 2) false ++
        List.replicate (a - a / 2 + b) true))) j hj_pre := by
    change GetElem.getElem (markedBits _ ++ [decide _]) j _ = _; exact List.getElem_append_left hj_pre
  rw [heq, getElem_markedBits_replaceUnmarked_threshold t (a / 2) (a - a / 2 + b) (by omega) j hj_t,
    unmarked_rank_eq_sub_marked t (le_of_lt hj_t), dtkMark_getElem_bit x hj hj_t]

/-- Closed-form coordinate specification of `bcsPsiInvList (y ++ [zLast])` at every `j < y.length`. -/
theorem bcsPsiInvBody_getElem_eq (y : List Bool) (zLast : Bool) {j : Nat} (hj : j < y.length) :
    GetElem.getElem (bcsPsiInvBody y zLast) j (by simp [hj]) =
      if (GetElem.getElem (dtkMark y) j (by simp [hj])).marked then y[j]
      else decide (2 * countUnmarked (dtkMark y) false + (if zLast then 0 else 1) ≤
        j - (((dtkMark y).take j).filter MarkedBit.marked).length) := by
  let t := dtkMark y; let a' := countUnmarked t false; let b' := countUnmarked t true
  let d := if zLast then 0 else 1; have hab : a' + b' = unmarkedCount t := countUnmarked_add t
  have hj_t : j < t.length := by simp [t, dtkMark_length, hj]
  have heq : GetElem.getElem (bcsPsiInvBody y zLast) j (by simp [hj]) =
      GetElem.getElem (markedBits (replaceUnmarked t (List.replicate (2 * a' + d) false ++
        List.replicate (b' - (a' + d)) true))) j (by simp [markedBits, hj_t]) := rfl
  rw [heq, getElem_markedBits_replaceUnmarked_threshold t (2 * a' + d) (b' - (a' + d)) (by omega) j hj_t,
    unmarked_rank_eq_sub_marked t (le_of_lt hj_t), dtkMark_getElem_bit y hj hj_t]

/-- Wire offset of the marked flags layer `m_0 .. m_{n-1}` inside `bcsPsiBaseGates n`. -/
def bcsOff3 (n : Nat) : Nat := n + 2 * (n * n) + n * (n * n)

/-- Wire offset of the unmarked-zero indicators `u0_0 .. u0_{n-1}` inside `bcsPsiBaseGates n`. -/
def bcsOff4 (n : Nat) : Nat := bcsOff3 n + n

/-- Total gate count of `bcsPsiBaseGates n`. -/
def bcsOff5 (n : Nat) : Nat := bcsOff4 n + n

/-- Flattened layer-2 DTK Dyck `AND` gates for all positions `k < n` (`n * (n * n)` gates). -/
def allDyckAndLayer (n : Nat) : List TC0GateOp :=
  (List.range (n * (n * n))).map fun q => dyckAndGate n (q / (n * n)) ((q % (n * n)) / n) ((q % (n * n)) % n)

/-- Layer-3 `OR` gates extracting `m_k = isDtkMarkedDyck x k` for every `k < n`. -/
def allDyckOrLayer (n : Nat) : List TC0GateOp :=
  (List.range n).map fun k => TC0GateOp.ltf ((List.range (n * n)).map (fun p => n + 2 * (n * n) + k * (n * n) + p))
    (List.replicate (n * n) (1 : Int)) 1

/-- Layer-4 threshold gates computing unmarked-zero indicator `!m_k && !x_k` for each `k < n`. -/
def unmarkedZeroLayer (n : Nat) : List TC0GateOp :=
  (List.range n).map fun k => TC0GateOp.ltf [bcsOff3 n + k, k] [-1, -1] 0

/-- Shared depth-`≤ 4` polynomial-size `TC⁰` prefix computing `x_k`, `m_k`, and `u0_k`. -/
def bcsPsiBaseGates (n : Nat) : List TC0GateOp :=
  (List.range n).map TC0GateOp.input ++ dyckGeLayer n ++ dyckLeLayer n ++
    allDyckAndLayer n ++ allDyckOrLayer n ++ unmarkedZeroLayer n

/-- Layer lengths of `bcsPsiBaseGates n`. -/
@[simp] theorem bcsPsiBaseGates_lengths (n : Nat) : (allDyckAndLayer n).length = n * (n * n) ∧
    (allDyckOrLayer n).length = n ∧ (unmarkedZeroLayer n).length = n ∧ (bcsPsiBaseGates n).length = bcsOff5 n := by
  refine ⟨by simp [allDyckAndLayer], by simp [allDyckOrLayer], by simp [unmarkedZeroLayer], ?_⟩
  simp only [bcsPsiBaseGates, bcsOff5, bcsOff4, bcsOff3, dyckGeLayer, dyckLeLayer,
    allDyckAndLayer, allDyckOrLayer, unmarkedZeroLayer, List.length_append, List.length_map, List.length_range]
  omega

/-- Shifted depth-1 parity slice gate at wire offset `off` over `m` wires. -/
def shiftedParitySlice (off m k : Nat) : TC0GateOp :=
  if (k + 1) % 2 = 1 then
    TC0GateOp.ltf ((List.range m).map (fun j => off + j)) (List.replicate m (1 : Int)) ((k + 1 : Nat) : Int)
  else TC0GateOp.ltf ((List.range m).map (fun j => off + j)) (List.replicate m (-1 : Int)) (-((k : Nat) : Int))

/-- Shifted bottom parity slice layer at offset `off` over `m` wires (odd fan-in `2*(m/2)+1`). -/
def shiftedParityLayer (off m : Nat) : List TC0GateOp :=
  (List.range m).map (shiftedParitySlice off m) ++ (if m % 2 = 0 then [TC0GateOp.ltf [] [] 1] else [])

/-- Length of `shiftedParityLayer off m` is `2 * (m / 2) + 1`. -/
@[simp] theorem shiftedParityLayer_length (off m : Nat) :
    (shiftedParityLayer off m).length = 2 * (m / 2) + 1 := by
  unfold shiftedParityLayer; rw [List.length_append, List.length_map, List.length_range]; split_ifs <;> simp <;> omega

/-- Shared 4-gate DTK-mux tail `[neg mW, mW ∧ xW, ¬mW ∧ cW, (mW ∧ xW) ∨ (¬mW ∧ cW)]`. -/
def bcsMuxTail (mW xW cW : Nat) : List TC0GateOp :=
  [TC0GateOp.neg mW, TC0GateOp.ltf [mW, xW] [1, 1] 2,
   TC0GateOp.ltf [cW + 1, cW] [1, 1] 2, TC0GateOp.ltf [cW + 2, cW + 3] [1, 1] 1]

/-- Explicit depth-`≤ 7`, poly-size, weight-`≤ 2` `TC0Circuit` computing `(bcsPsiList x).getD j false`. -/
def bcsPsiCoordTC0Circuit (n j : Nat) : TC0Circuit :=
  if j < n then
    let o5 := bcsOff5 n
    let rankCond := TC0GateOp.ltf
      ((List.range j).map (fun k => bcsOff3 n + k) ++ (List.range n).map (fun k => bcsOff4 n + k))
      (List.replicate j (-2 : Int) ++ List.replicate n (-1 : Int)) (-(2 * (j : Int) + 1))
    { varCount := n, gates := (bcsPsiBaseGates n ++ [rankCond]) ++ bcsMuxTail (bcsOff3 n + j) j o5, output := o5 + 4 }
  else if j = n then
    let o5 := bcsOff5 n; let bot := shiftedParityLayer (bcsOff4 n) n
    let majGate := TC0GateOp.maj ((List.range bot.length).map (fun t => o5 + t))
    let negGate := TC0GateOp.neg (o5 + bot.length)
    { varCount := n, gates := bcsPsiBaseGates n ++ bot ++ [majGate, negGate], output := o5 + bot.length + 1 }
  else { varCount := n, gates := [TC0GateOp.const false], output := 0 }

/-- Explicit depth-`≤ 7`, poly-size, weight-`≤ 2` `TC0Circuit` computing `(bcsPsiInvList z).getD j false`. -/
def bcsPsiInvCoordTC0Circuit (n j : Nat) : TC0Circuit :=
  if j < n then
    let o5 := bcsOff5 n; let zLastGate := TC0GateOp.input n
    let invRankCond := TC0GateOp.ltf
      ((List.range j).map (fun k => bcsOff3 n + k) ++ (List.range n).map (fun k => bcsOff4 n + k) ++ [o5])
      (List.replicate j (-1 : Int) ++ List.replicate n (-2 : Int) ++ [1]) (1 - (j : Int))
    { varCount := n + 1, gates := (bcsPsiBaseGates n ++ [zLastGate, invRankCond]) ++
        bcsMuxTail (bcsOff3 n + j) j (o5 + 1), output := o5 + 1 + 4 }
  else { varCount := n + 1, gates := [TC0GateOp.const false], output := 0 }

/-- Quotient and remainder of flattened index `k * B + p` (`p < B`). -/
theorem cube_div_mod (k p B : Nat) (hp : p < B) : (k * B + p) / B = k ∧ (k * B + p) % B = p := sq_div_mod k p B hp

/-- Monotonicity of `TC0GateOp.valid` in variable-count bound `vc`. -/
theorem tc0GateOp_valid_mono_vc {vc₁ vc₂ p : Nat} (hvc : vc₁ ≤ vc₂) (g : TC0GateOp)
    (hg : g.valid vc₁ p = true) : g.valid vc₂ p = true := by
  cases g with
  | const _ | neg _ | maj _ | ltf _ _ _ => exact hg
  | input idx => exact decide_eq_true (Nat.lt_of_lt_of_le (decide_eq_true_eq.mp hg) hvc)

/-- Prefix wire validity, `depth ≤ 4`, and `maxAbsWeight ≤ 1` invariants for `bcsPsiBaseGates n`. -/
theorem bcsPsiBaseGates_props (n : Nat) :
    tc0LayerValid n 0 (bcsPsiBaseGates n) ∧ (∀ d ∈ tc0Depths (bcsPsiBaseGates n), d ≤ 4) ∧
    (∀ g ∈ bcsPsiBaseGates n, ∀ srcs ws th, g = TC0GateOp.ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 1) := by
  let l0 := (List.range n).map TC0GateOp.input; let l1a := dyckGeLayer n; let l1b := dyckLeLayer n
  let l2 := allDyckAndLayer n; let l3 := allDyckOrLayer n; let l4 := unmarkedZeroLayer n
  have hl0 : l0.length = n := (by simp [l0]); have hl1a : l1a.length = n * n := (by simp [l1a, dyckGeLayer])
  have hl1b : l1b.length = n * n := (by simp [l1b, dyckLeLayer])
  have hl2 : l2.length = n * (n * n) := (bcsPsiBaseGates_lengths n).1
  have hl3 : l3.length = n := (bcsPsiBaseGates_lengths n).2.1
  have hv0 : tc0LayerValid n 0 l0 := fun j hj => by simp [l0, TC0GateOp.valid, (by simpa [l0] using hj : j < n)]
  have hv1a : tc0LayerValid n l0.length l1a := fun j _ => by
    simp only [l1a, dyckGeLayer, List.getElem_map, List.getElem_range, hl0]
    exact tc0GateOp_valid_le (Nat.le_add_right _ _) _ (dyckGeLe_gate_props n (j / n) (j % n)).1
  have hv1b : tc0LayerValid n (l0 ++ l1a).length l1b := fun j _ => by
    simp only [l1b, dyckLeLayer, List.getElem_map, List.getElem_range, List.length_append, hl0, hl1a]
    exact tc0GateOp_valid_le (by omega) _ (dyckGeLe_gate_props n (j / n) (j % n)).2.2.1
  have hv2 : tc0LayerValid n (l0 ++ l1a ++ l1b).length l2 := fun j _ => by
    simp only [l2, allDyckAndLayer, List.getElem_map, List.getElem_range, List.length_append, hl0, hl1a, hl1b]
    rw [show n + n * n + n * n = n + 2 * (n * n) by omega]
    exact tc0GateOp_valid_le (Nat.le_add_right _ _) _ (dyckAndGate_props n
      (j / (n * n)) ((j % (n * n)) / n) ((j % (n * n)) % n)).1
  have hv3 : tc0LayerValid n (l0 ++ l1a ++ l1b ++ l2).length l3 := fun j hj => by
    have hjn : j < n := (by simpa [l3, allDyckOrLayer] using hj)
    have hlen : (l0 ++ l1a ++ l1b ++ l2).length = n + 2 * (n * n) + n * (n * n) :=
      (by simp only [List.length_append, hl0, hl1a, hl1b, hl2]; omega)
    simp only [l3, allDyckOrLayer, List.getElem_map, List.getElem_range, hlen, TC0GateOp.valid, List.length_map,
      List.length_range, List.length_replicate, decide_true, Bool.true_and, List.all_eq_true, List.mem_map,
      List.mem_range, decide_eq_true_eq]
    rintro _ ⟨p, _, rfl⟩
    have : (j + 1) * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ hjn; rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hv4 : tc0LayerValid n (l0 ++ l1a ++ l1b ++ l2 ++ l3).length l4 := fun j hj => by
    have hjn : j < n := (by simpa [l4, unmarkedZeroLayer] using hj)
    have hlen : (l0 ++ l1a ++ l1b ++ l2 ++ l3).length = bcsOff3 n + n :=
      (by simp only [List.length_append, bcsOff3, hl0, hl1a, hl1b, hl2, hl3]; omega)
    change TC0GateOp.valid n ((l0 ++ l1a ++ l1b ++ l2 ++ l3).length + j) (l4[j]) = true; rw [hlen]
    simp only [l4, unmarkedZeroLayer, List.getElem_map, List.getElem_range, TC0GateOp.valid, List.length_cons,
      List.length_nil, decide_true, Bool.true_and, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact decide_eq_true (by dsimp only [bcsOff3]; omega)
  have hvalid : tc0LayerValid n 0 (bcsPsiBaseGates n) := tc0LayerValid_append0 (tc0LayerValid_append0
    (tc0LayerValid_append0 (tc0LayerValid_append0 (tc0LayerValid_append0 hv0 hv1a) hv1b) hv2) hv3) hv4
  have hd0 : ∀ d ∈ tc0Depths l0, d ≤ 0 := fun d hd => by rw [tc0Depths_inputs_zero n d hd]
  have hd1b : ∀ d ∈ tc0Depths (l0 ++ l1a ++ l1b), d ≤ 1 := by
    simpa [List.append_assoc] using tc0Depths_layer_le l0 (l1a ++ l1b) 0 hd0 fun g hg => by
      rw [hl0]; rcases List.mem_append.mp hg with hm | hm <;> obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm <;>
        [exact (dyckGeLe_gate_props n (p / n) (p % n)).2.1; exact (dyckGeLe_gate_props n (p / n) (p % n)).2.2.2.1]
  have hd2 : ∀ d ∈ tc0Depths (l0 ++ l1a ++ l1b ++ l2), d ≤ 2 := tc0Depths_layer_le _ l2 1 hd1b fun g hg => by
    rw [show (l0 ++ l1a ++ l1b).length = n + 2 * (n * n) by simp only [List.length_append, hl0, hl1a, hl1b]; omega]
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
    exact (dyckAndGate_props n (q / (n * n)) ((q % (n * n)) / n) ((q % (n * n)) % n)).2.1
  have hd3 : ∀ d ∈ tc0Depths (l0 ++ l1a ++ l1b ++ l2 ++ l3), d ≤ 3 := tc0Depths_layer_le _ l3 2 hd2 fun g hg => by
    rw [show (l0 ++ l1a ++ l1b ++ l2).length = n + 2 * (n * n) + n * (n * n) by
      simp only [List.length_append, hl0, hl1a, hl1b, hl2]; omega]
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; have hkn := List.mem_range.mp hk
    intro s hs; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; have hpn := List.mem_range.mp hp
    have : (k + 1) * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ hkn; rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hd4 : ∀ d ∈ tc0Depths (bcsPsiBaseGates n), d ≤ 4 := by
    simpa [bcsPsiBaseGates, l0, l1a, l1b, l2, l3, l4] using tc0Depths_layer_le _ l4 3 hd3 fun g hg => by
      rw [show (l0 ++ l1a ++ l1b ++ l2 ++ l3).length = bcsOff3 n + n by
        simp only [List.length_append, bcsOff3, hl0, hl1a, hl1b, hl2, hl3]; omega]
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; have hkn := List.mem_range.mp hk
      intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> [omega; (dsimp only [bcsOff3]; omega)]
  refine ⟨hvalid, hd4, fun g hg srcs ws th hltf w hw => ?_⟩
  unfold bcsPsiBaseGates at hg; simp only [List.mem_append] at hg
  rcases hg with ((((hm | hm) | hm) | hm) | hm) | hm <;> obtain ⟨p, _, h⟩ := List.mem_map.mp hm
  · rw [← h] at hltf; cases hltf
  · subst h; exact (dyckGeLe_gate_props n (p / n) (p % n)).2.2.2.2.1 srcs ws th hltf w hw
  · subst h; exact (dyckGeLe_gate_props n (p / n) (p % n)).2.2.2.2.2 srcs ws th hltf w hw
  · subst h; exact (dyckAndGate_props n (p / (n * n)) ((p % (n * n)) / n) ((p % (n * n)) % n)).2.2 srcs ws th hltf w hw
  · subst h; cases hltf; rw [(List.mem_replicate.mp hw).2]; decide
  · subst h; cases hltf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> decide

/-- Helper bounding `TC0Circuit.maxAbsWeight` by `2` when every `.ltf` weight has `natAbs ≤ 2`. -/
theorem tc0MaxAbsWeight_le_two_of (C : TC0Circuit) (hgs : ∀ g ∈ C.gates, ∀ srcs ws th,
    g = TC0GateOp.ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 2) : C.maxAbsWeight ≤ 2 := by
  suffices h : ∀ (gs : List TC0GateOp) (init : Nat), init ≤ 2 →
      (∀ g ∈ gs, ∀ srcs ws th, g = .ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 2) → gs.foldl (fun acc g =>
        match g with | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0) | _ => acc) init ≤ 2 from
    h C.gates 0 (Nat.zero_le 2) hgs
  intro gs; induction gs with | nil => intro init hi _; exact hi | cons g _ ih =>
    intro init hi hg; simp only [List.foldl_cons]; apply ih _ _ (fun g' hg' => hg g' (List.mem_cons_of_mem g hg'))
    cases g with | const _ | input _ | neg _ | maj _ => exact hi | ltf srcs ws th =>
      exact Nat.max_le.mpr ⟨hi, foldl_max_le ws Int.natAbs 0 2 (Nat.zero_le 2)
        (hg _ List.mem_cons_self srcs ws th rfl)⟩

/-- Exact evaluation of `bcsPsiBaseGates n` on `x` inside `x ++ rest`. -/
theorem bcsPsiBaseGates_eval_ext (n : Nat) (x rest : List Bool) (hx : x.length = n) :
    let out := tc0EvalGates (x ++ rest) (bcsPsiBaseGates n) []
    out.length = bcsOff5 n ∧ (∀ k (hk : k < n), OracleCircuit.lookup out k = x[k]'(by omega)) ∧
    (∀ k (hk : k < n), OracleCircuit.lookup out (bcsOff3 n + k) =
      (GetElem.getElem (dtkMark x) k (by simp [dtkMark_length, hx, hk])).marked) ∧
    (∀ k (hk : k < n), OracleCircuit.lookup out (bcsOff4 n + k) =
      (!(GetElem.getElem (dtkMark x) k (by simp [dtkMark_length, hx, hk])).marked && !(x[k]'(by omega)))) := by
  let l0 := (List.range n).map TC0GateOp.input; let l1a := dyckGeLayer n; let l1b := dyckLeLayer n
  let l2 := allDyckAndLayer n; let l3 := allDyckOrLayer n; let l4 := unmarkedZeroLayer n; let z := x ++ rest
  have hz_inputs : ∀ k, k ≤ n → tc0EvalGates z ((List.range k).map TC0GateOp.input) [] = x.take k := fun k hk => by
    induction k with | zero => rfl | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, tc0EvalGates_append, ih (Nat.le_of_lt hk),
        List.take_succ_eq_append_getElem (by omega)]; simp only [tc0EvalGates, List.foldl_cons, List.foldl_nil,
        TC0GateOp.eval]; rw [lookup_append_left x rest (by omega), lookup_eq_getElem x (by omega)]
  have h0 : tc0EvalGates z l0 [] = x := by
    have h1 := hz_inputs n (le_refl n); nth_rw 2 [← hx] at h1; rwa [List.take_length] at h1
  let vals1a := l1a.map (fun g => g.eval z x)
  have h1a_len : vals1a.length = n * n := (by simp [vals1a, l1a, dyckGeLayer])
  have h1a : tc0EvalGates z (l0 ++ l1a) [] = x ++ vals1a := by
    rw [tc0EvalGates_layer z l0 l1a (fun g hg => by
      rw [h0, hx]; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg; exact (dyckGeLe_gate_props n (p / n) (p % n)).2.1), h0]
  let vals1b := l1b.map (fun g => g.eval z (x ++ vals1a))
  have h1b_len : vals1b.length = n * n := (by simp [vals1b, l1b, dyckLeLayer])
  have hv12_len : (x ++ vals1a ++ vals1b).length = n + 2 * (n * n) := (by simp [hx, h1a_len, h1b_len]; omega)
  have hpre12 : tc0EvalGates z (l0 ++ l1a ++ l1b) [] = x ++ vals1a ++ vals1b := by
    rw [tc0EvalGates_layer z (l0 ++ l1a) l1b (fun g hg => by
      rw [h1a, List.length_append, hx, h1a_len]; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
      exact tc0GateUsesBelow_mono (Nat.le_add_right n (n * n)) (dyckGeLe_gate_props n (p / n) (p % n)).2.2.2.1),
      h1a, List.append_assoc]
  let vals2 := l2.map (fun g => g.eval z (x ++ vals1a ++ vals1b))
  have h2_len : vals2.length = n * (n * n) := (by simp [vals2, l2, allDyckAndLayer])
  have hv123_len : (x ++ vals1a ++ vals1b ++ vals2).length = bcsOff3 n := by
    rw [List.length_append, hv12_len, h2_len]; rfl
  have h2 : tc0EvalGates z (l0 ++ l1a ++ l1b ++ l2) [] = (x ++ vals1a ++ vals1b) ++ vals2 := by
    rw [tc0EvalGates_layer z (l0 ++ l1a ++ l1b) l2 (fun g hg => by
      rw [hpre12, hv12_len]; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
      exact (dyckAndGate_props n (q / (n * n)) ((q % (n * n)) / n) ((q % (n * n)) % n)).2.1), hpre12]
  let vals3 := l3.map (fun g => g.eval z (x ++ vals1a ++ vals1b ++ vals2))
  have h3_len : vals3.length = n := (by simp [vals3, l3, allDyckOrLayer])
  have hv1234_len : (x ++ vals1a ++ vals1b ++ vals2 ++ vals3).length = bcsOff4 n := by
    rw [List.length_append, hv123_len, h3_len]; rfl
  have h3 : tc0EvalGates z (l0 ++ l1a ++ l1b ++ l2 ++ l3) [] = (x ++ vals1a ++ vals1b ++ vals2) ++ vals3 := by
    rw [tc0EvalGates_layer z (l0 ++ l1a ++ l1b ++ l2) l3 (fun g hg => by
      rw [h2, hv123_len]; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; have hkn := List.mem_range.mp hk
      intro s hs; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; have hpn := List.mem_range.mp hp
      have : (k + 1) * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ hkn
      rw [Nat.add_mul, Nat.one_mul] at this; dsimp only [bcsOff3]; omega), h2]
  let vals4 := l4.map (fun g => g.eval z (x ++ vals1a ++ vals1b ++ vals2 ++ vals3))
  have h4_len : vals4.length = n := (by simp [vals4, l4, unmarkedZeroLayer])
  have h4 : tc0EvalGates z (bcsPsiBaseGates n) [] = (x ++ vals1a ++ vals1b ++ vals2 ++ vals3) ++ vals4 := by
    change tc0EvalGates z (l0 ++ l1a ++ l1b ++ l2 ++ l3 ++ l4) [] = _
    rw [tc0EvalGates_layer z (l0 ++ l1a ++ l1b ++ l2 ++ l3) l4 (fun g hg => by
      rw [h3, hv1234_len]; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; have hkn := List.mem_range.mp hk
      intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> dsimp only [bcsOff4, bcsOff3] <;> omega), h3]
  have hge_lookup : ∀ s k, s ≤ k → k < n → OracleCircuit.lookup (x ++ vals1a ++ vals1b) (n + (s * n + k)) =
      decide (countBitRange x false s k ≤ countBitRange x true s k) := fun s k hsk hkn => by
    have hp := mul_add_lt_sq (s := s) (by omega) hkn; obtain ⟨hp_div, hp_mod⟩ := sq_div_mod s k n hkn
    rw [lookup_append_left (x ++ vals1a) vals1b (by rw [List.length_append, hx, h1a_len]; omega),
      lookup_append_right_getElem hx (by rw [h1a_len]; exact hp) rfl]
    simp only [vals1a, l1a, dyckGeLayer, List.getElem_map, List.getElem_range, hp_div, hp_mod]
    have hl_in : (dyckGeGate n s k).eval z x = (dyckGeGate n s k).eval x x := (by unfold dyckGeGate; split_ifs <;> rfl)
    have hev := dyckGeGate_eval n s k x [] hx; rw [List.append_nil] at hev; rw [hl_in, hev]
    apply Bool.eq_iff_iff.mpr; simp [hsk, hkn]
  have hle_lookup : ∀ s e, s ≤ e → e < n → OracleCircuit.lookup (x ++ vals1a ++ vals1b) (n + n * n + (s * n + e)) =
      decide (countBitRange x true s e ≤ (e + 1 - s) / 2) := fun s e hse hen => by
    have hp := mul_add_lt_sq (s := s) (by omega) hen; obtain ⟨hp_div, hp_mod⟩ := sq_div_mod s e n hen
    rw [lookup_append_right_getElem (by rw [List.length_append, hx, h1a_len]) (by rw [h1b_len]; exact hp) rfl]
    simp only [vals1b, l1b, dyckLeLayer, List.getElem_map, List.getElem_range, hp_div, hp_mod]
    have hl_in : (dyckLeGate n s e).eval z (x ++ vals1a) = (dyckLeGate n s e).eval x (x ++ vals1a) := by
      unfold dyckLeGate; split_ifs <;> rfl
    rw [hl_in, dyckLeGate_eval n s e x vals1a hx]; apply Bool.eq_iff_iff.mpr; simp [hse, hen]
  have hand_eval : ∀ k p, k < n → p < n * n →
      (OracleCircuit.lookup (x ++ vals1a ++ vals1b ++ vals2) (n + 2 * (n * n) + (k * (n * n) + p)) = true ↔
        (p / n ≤ k ∧ k ≤ p % n ∧ IsDyckInterval x (p / n) (p % n))) := fun k p hkn hp => by
    have hq_lt : k * (n * n) + p < n * (n * n) := by
      have : (k + 1) * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ hkn; rw [Nat.add_mul, Nat.one_mul] at this; omega
    rw [lookup_append_right_getElem hv12_len (by rw [h2_len]; exact hq_lt) rfl]
    simp only [vals2, l2, allDyckAndLayer, List.getElem_map, List.getElem_range]
    obtain ⟨hq_div, hq_mod⟩ := cube_div_mod k p (n * n) hp; rw [hq_div, hq_mod]; let s := p / n; let e := p % n
    change (dyckAndGate n k s e).eval z (x ++ vals1a ++ vals1b) = true ↔ s ≤ k ∧ k ≤ e ∧ IsDyckInterval x s e
    unfold dyckAndGate; split_ifs with h
    · rcases h with ⟨hsk, hke, hse, hen, _⟩; let len := e + 1 - s
      let srcs := (n + n * n + (s * n + e)) :: (List.range len).map (fun t => n + (s * n + (s + t)))
      have hsrcs_len : srcs.length = len + 1 := (by simp [srcs])
      have hsum_and : ltfWireSum (x ++ vals1a ++ vals1b) srcs (List.replicate (len + 1) (1 : Int)) =
          ((srcs.filter (OracleCircuit.lookup (x ++ vals1a ++ vals1b))).length : Int) := by
        conv_lhs => rw [← hsrcs_len]; exact ltfWireSum_replicate_one (x ++ vals1a ++ vals1b) srcs
      change decide (((len + 1 : Nat) : Int) ≤ ltfWireSum (x ++ vals1a ++ vals1b) srcs
        (List.replicate (len + 1) (1 : Int))) = true ↔ _
      rw [hsum_and, decide_eq_true_eq]
      have hfilt_all : (srcs.filter (OracleCircuit.lookup (x ++ vals1a ++ vals1b))).length = srcs.length ↔
          ∀ w ∈ srcs, OracleCircuit.lookup (x ++ vals1a ++ vals1b) w = true :=
        ⟨fun heq w hw => by by_contra hnf; have := List.length_filter_lt_length_iff_exists.mpr ⟨w, hw, hnf⟩; omega,
         fun hall => by rw [List.filter_eq_self.mpr hall]⟩
      have hge_le := List.length_filter_le (OracleCircuit.lookup (x ++ vals1a ++ vals1b)) srcs; constructor
      · intro hge; have hall := hfilt_all.mp (by omega)
        have hle_b := hall (n + n * n + (s * n + e)) List.mem_cons_self
        rw [hle_lookup s e (le_of_lt hse) hen, decide_eq_true_eq] at hle_b
        have hpref_b : ∀ r, s ≤ r → r ≤ e → countBitRange x false s r ≤ countBitRange x true s r := fun r hsr hre => by
          have hgr := hall (n + (s * n + r)) (List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨r - s, List.mem_range.mpr (by omega), by simp [show s + (r - s) = r by omega]⟩))
          rw [hge_lookup s r hsr (by omega), decide_eq_true_eq] at hgr; exact hgr
        have htot := countBitRange_true_add_false x s e (le_of_lt hse) (by omega)
        have hge_e := hpref_b e (le_of_lt hse) (le_refl e); exact ⟨hsk, hke, hse, by omega, by omega, hpref_b⟩
      · rintro ⟨_, _, hdy⟩
        have hall : ∀ w ∈ srcs, OracleCircuit.lookup (x ++ vals1a ++ vals1b) w = true := fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hm
          · rw [hle_lookup s e (le_of_lt hse) hen, decide_eq_true_eq]
            have htot := countBitRange_true_add_false x s e (le_of_lt hse) (by omega); have := hdy.2.2.1; omega
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm; have ht' := List.mem_range.mp ht
            rw [hge_lookup s (s + t) (Nat.le_add_right s t) (by omega), decide_eq_true_eq]
            exact hdy.2.2.2 (s + t) (Nat.le_add_right s t) (by omega)
        rw [hfilt_all.mpr hall, hsrcs_len]
    · simp only [TC0GateOp.eval, ltfWireSum, List.zip_nil_left, ThresholdAndNaturalProofsFrontier.intSum_nil]
      refine ⟨fun hf => by simp at hf, fun ⟨hsk, hke, hdy⟩ => ?_⟩
      have htot := countBitRange_true_add_false x s e (le_of_lt hdy.1) hdy.2.1
      exact False.elim (h ⟨hsk, hke, hdy.1, by rw [← hx]; exact hdy.2.1, by have := hdy.2.2.1; omega⟩)
  have hm_eval : ∀ k (hk : k < n), OracleCircuit.lookup (x ++ vals1a ++ vals1b ++ vals2 ++ vals3) (bcsOff3 n + k) =
      (GetElem.getElem (dtkMark x) k (by simp [dtkMark_length, hx, hk])).marked := fun k hk => by
    rw [lookup_append_right_getElem hv123_len (by rw [h3_len]; exact hk) rfl]
    simp only [vals3, l3, allDyckOrLayer, List.getElem_map, List.getElem_range]
    let orSrcs := (List.range (n * n)).map (fun p => n + 2 * (n * n) + k * (n * n) + p)
    have hor_len : orSrcs.length = n * n := (by simp [orSrcs])
    have hsum_or : ltfWireSum (x ++ vals1a ++ vals1b ++ vals2) orSrcs (List.replicate (n * n) (1 : Int)) =
        ((orSrcs.filter (OracleCircuit.lookup (x ++ vals1a ++ vals1b ++ vals2))).length : Int) := by
      conv_lhs => rw [← hor_len]; exact ltfWireSum_replicate_one _ orSrcs
    change decide (1 ≤ ltfWireSum (x ++ vals1a ++ vals1b ++ vals2) orSrcs (List.replicate (n * n) (1 : Int))) = _
    rw [hsum_or, dtkMark_isMarked_eq_isDtkMarkedDyck x (by omega), Bool.eq_iff_iff, decide_eq_true_eq,
      isDtkMarkedDyck_eq_true_iff]; constructor
    · intro hpos; obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega) :
        orSrcs.filter (OracleCircuit.lookup (x ++ vals1a ++ vals1b ++ vals2)) ≠ [])
      rcases List.mem_filter.mp hw with ⟨hm, hlook⟩; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hsk, hke, hdy⟩ := (hand_eval k p hk (List.mem_range.mp hp)).mp (by simpa [Nat.add_assoc] using hlook)
      exact ⟨p / n, p % n, hsk, hke, hdy⟩
    · rintro ⟨s, e, hsk, hke, hdy⟩; have hen : e < n := by rw [← hx]; exact hdy.2.1
      let p := s * n + e; have hp_lt : p < n * n := mul_add_lt_sq (by omega) hen
      obtain ⟨hp_div, hp_mod⟩ := sq_div_mod s e n hen; have hmem : n + 2 * (n * n) + k * (n * n) + p ∈
          orSrcs.filter (OracleCircuit.lookup (x ++ vals1a ++ vals1b ++ vals2)) :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, List.mem_range.mpr hp_lt, rfl⟩, (show OracleCircuit.lookup
            (x ++ vals1a ++ vals1b ++ vals2) (n + 2 * (n * n) + k * (n * n) + p) = true by
          rw [Nat.add_assoc]; exact (hand_eval k p hk hp_lt).mpr ⟨hp_div ▸ hsk, hp_mod ▸ hke, hp_div ▸ hp_mod ▸ hdy⟩)⟩
      have := List.length_pos_of_mem hmem; omega
  have hlx : ∀ k (hk : k < n),
      OracleCircuit.lookup (x ++ vals1a ++ vals1b ++ vals2 ++ vals3) k = x[k]'(by omega) := fun k hk => by
    rw [lookup_append_left _ vals3 (by rw [hv123_len]; dsimp only [bcsOff3]; omega),
      lookup_append_left _ vals2 (by rw [hv12_len]; omega),
      lookup_append_left _ vals1b (by rw [List.length_append, hx, h1a_len]; omega),
      lookup_append_left x vals1a (by omega), lookup_eq_getElem x (by omega)]
  refine ⟨by rw [h4, List.length_append, hv1234_len, h4_len]; rfl,
    fun k hk => by
      rw [h4, lookup_append_left _ vals4 (by rw [hv1234_len]; dsimp only [bcsOff4, bcsOff3]; omega), hlx k hk],
    fun k hk => by
      rw [h4, lookup_append_left _ vals4 (by rw [hv1234_len]; dsimp only [bcsOff4, bcsOff3]; omega), hm_eval k hk],
    fun k hk => by
      rw [h4, lookup_append_right_getElem hv1234_len (by rw [h4_len]; exact hk) rfl]
      simp only [vals4, l4, unmarkedZeroLayer, List.getElem_map, List.getElem_range]; unfold TC0GateOp.eval ltfWireSum
      simp only [List.zip_cons_cons, List.zip_nil_right, ThresholdAndNaturalProofsFrontier.intSum_cons,
        ThresholdAndNaturalProofsFrontier.intSum_nil, Int.add_zero]; rw [hm_eval k hk, hlx k hk]
      exact (by decide : ∀ a b : Bool,
        decide ((0 : Int) ≤ (if a then (-1 : Int) else 0) + (if b then (-1 : Int) else 0)) = (!a && !b)) _ _⟩

/-- Helper counting marked prefix wires and unmarked-zero wires from `bcsPsiBaseGates_eval_ext`. -/
theorem bcsPsiBaseGates_counts (n : Nat) (x rest : List Bool) (hx : x.length = n) :
    let out := tc0EvalGates (x ++ rest) (bcsPsiBaseGates n) []
    (∀ j, j ≤ n → ((out.take (bcsOff3 n + j)).drop (bcsOff3 n)).count true =
      (((dtkMark x).take j).filter MarkedBit.marked).length) ∧
    ((out.take (bcsOff4 n + n)).drop (bcsOff4 n)).count true = countUnmarked (dtkMark x) false := by
  have hev := bcsPsiBaseGates_eval_ext n x rest hx; set out := tc0EvalGates (x ++ rest) (bcsPsiBaseGates n) []
  have hlen : out.length = bcsOff5 n := hev.1; refine ⟨fun j hj => ?_, ?_⟩
  · have hdrop : (out.take (bcsOff3 n + j)).drop (bcsOff3 n) = ((dtkMark x).take j).map MarkedBit.marked := by
      apply List.ext_getElem
        (by simp [List.length_drop, List.length_take, hlen, bcsOff5, bcsOff4, dtkMark_length, hx, hj]; omega)
      intro t _ ht2; have htj : t < j := by simp [List.length_take, dtkMark_length, hx] at ht2; omega
      rw [List.getElem_drop, List.getElem_take, List.getElem_map, List.getElem_take]
      have := hev.2.2.1 t (by omega); rwa [lookup_eq_getElem out (by rw [hlen]; simp [bcsOff5, bcsOff4]; omega)] at this
    rw [hdrop]; clear * -
    induction (dtkMark x).take j with | nil => rfl | cons a _ ih => cases ha : a.marked <;> simp [ha, ih]
  · have hmap : (out.take (bcsOff4 n + n)).drop (bcsOff4 n) = (List.finRange n).map (fun k : Fin n =>
        !(GetElem.getElem (dtkMark x) k.val (by simp [dtkMark_length, hx, k.isLt])).marked &&
          !(x[k.val]'(by omega))) := by
      apply List.ext_getElem (by simp [List.length_drop, List.length_take, hlen, bcsOff5])
      intro t _ ht2; have htn : t < n := by simp at ht2; omega
      rw [List.getElem_drop, List.getElem_take, List.getElem_map, List.getElem_finRange]
      have := hev.2.2.2 t htn; rwa [lookup_eq_getElem out (by rw [hlen]; simp [bcsOff5]; omega)] at this
    rw [hmap]; have hcz : ∀ (m : Nat) (t : List MarkedBit) (y : List Bool) (ht : t.length = m) (hy : y.length = m),
        t.map MarkedBit.bit = y → ((List.finRange m).map (fun k : Fin m =>
          !(t.getD k.val { bit := false, marked := false }).marked && !(y.getD k.val false))).count true =
          countUnmarked t false := by
      intro m t; induction t generalizing m with
      | nil => intro y ht hy _; cases y with | nil => simp at ht; subst ht; rfl | cons _ _ => simp at ht hy; omega
      | cons hd tl ih =>
        intro y ht hy hm; cases y with | nil => simp at ht hy; omega | cons b bs =>
          have hbm : hd.bit = b := (by simp at hm; exact hm.1)
          have hm_pos : m = tl.length + 1 := (by simp at ht; omega); subst hm_pos
          have ih' := ih tl.length bs rfl (by simp at hy; omega) (by simp at hm; exact hm.2)
          have hcongr : List.map ((fun k : Fin (tl.length + 1) => !((hd :: tl).getD k.val
              { bit := false, marked := false }).marked && !((b :: bs).getD k.val false)) ∘ Fin.succ)
              (List.finRange tl.length) = List.map (fun k : Fin tl.length => !(tl.getD k.val
                { bit := false, marked := false }).marked && !(bs.getD k.val false)) (List.finRange tl.length) :=
            List.map_congr_left fun _ _ => rfl
          rw [List.finRange_succ, List.map_cons, List.map_map, List.count_cons, hcongr, ih']
          simp only [Fin.val_zero, List.getD_cons_zero, countUnmarked, unmarkedBits]
          cases hm_m : hd.marked <;> cases hb_v : b <;> simp [hm_m, hb_v, hbm]
    rw [← hcz n (dtkMark x) x (by simp [dtkMark_length, hx]) hx (markedBits_dtkMark x)]
    congr 1; apply List.map_congr_left; intro k _
    have hkt : k.val < (dtkMark x).length := by simp [dtkMark_length, hx, k.isLt]
    rw [list_getD_of_lt _ hkt, list_getD_of_lt x (by omega : k.val < x.length)]

/-- Weighted sum over a contiguous range `[off .. off + k - 1]` with constant weight `w`. -/
theorem ltfWireSum_shifted_const (vals : List Bool) (off k : Nat) (w : Int) (hok : off + k ≤ vals.length) :
    ltfWireSum vals ((List.range k).map (fun t => off + t)) (List.replicate k w) =
      w * (((vals.take (off + k)).drop off).count true : Int) := by
  induction k with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.replicate_zero, ltfWireSum, List.zip_nil_left,
      ThresholdAndNaturalProofsFrontier.intSum_nil, Nat.add_zero]
    rw [List.drop_eq_nil_of_le (by simp [List.length_take])]; simp [List.count_nil]
  | succ k ih =>
    unfold ltfWireSum; rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.replicate_succ',
      List.zip_append (by simp), ThresholdAndNaturalProofsFrontier.intSum_append, ← ltfWireSum, ih (by omega)]
    have hlt : off + k < vals.length := by omega
    have htail : intSum (List.zip [off + k] [w]) (fun pr => if OracleCircuit.lookup vals pr.1 then pr.2 else 0) =
        if vals[off + k] then w else 0 := by simp [lookup_eq_getElem vals hlt]
    have hslice : (vals.take (off + (k + 1))).drop off = (vals.take (off + k)).drop off ++ [vals[off + k]] := by
      rw [show off + (k + 1) = (off + k) + 1 by omega, List.take_succ_eq_append_getElem hlt,
        List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    rw [htail, hslice, List.count_append]; cases vals[off + k] <;> [simp; (simp; ring)]

/-- Exact parity count filter over `shiftedParityLayer off m` matching `m / 2 + count % 2`. -/
theorem shiftedParityLayer_filter_count (x prev : List Bool) (off m : Nat) (hprev : off + m ≤ prev.length) :
    let slice := (prev.take (off + m)).drop off
    ((shiftedParityLayer off m).filter (fun g => g.eval x prev)).length = m / 2 + slice.count true % 2 := by
  have hodd : ∀ t : Nat, ((List.range t).filter (fun k => decide ((k + 1) % 2 = 1))).length = (t + 1) / 2 := fun t => by
    induction t with | zero => rfl | succ t ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]; simp only [List.filter_cons, List.filter_nil]
      by_cases ho : (t + 1) % 2 = 1 <;> [simp [ho]; simp [ho]] <;> omega
  have hslice_filter : ∀ r c : Nat, c ≤ r → ((List.range r).filter
      (fun k => if (k + 1) % 2 = 1 then decide (k + 1 ≤ c) else decide (c ≤ k))).length = r / 2 + c % 2 := fun r => by
    induction r with | zero => intro c _; rw [(by omega : c = 0)]; rfl | succ r ih =>
      intro c hcr; rcases Nat.lt_or_ge c (r + 1) with hlt | hge
      · rw [List.range_succ, List.filter_append, List.length_append, ih c (by omega)]
        simp only [List.filter_cons, List.filter_nil]; by_cases ho : (r + 1) % 2 = 1 <;>
          [(simp [ho, show ¬(r + 1 ≤ c) by omega]; omega); (simp [ho, show c ≤ r by omega]; omega)]
      · obtain rfl : c = r + 1 := by omega
        have hcongr : (List.range r).filter (fun k => if (k + 1) % 2 = 1 then decide (k + 1 ≤ r + 1) else
            decide (r + 1 ≤ k)) = (List.range r).filter (fun k => decide ((k + 1) % 2 = 1)) :=
          List.filter_congr fun k hk => by
            have hkr := List.mem_range.mp hk; by_cases ho : (k + 1) % 2 = 1 <;>
              [simp [ho, show k + 1 ≤ r + 1 by omega]; simp [ho, show ¬(r + 1 ≤ k) by omega]]
        rw [List.range_succ, List.filter_append, List.length_append, hcongr, hodd r]
        simp only [List.filter_cons, List.filter_nil]; by_cases ho : (r + 1) % 2 = 1 <;> (simp [ho]; try omega)
  unfold shiftedParityLayer; rw [List.filter_append, List.length_append]
  have hdum : ((if m % 2 = 0 then [TC0GateOp.ltf [] [] 1] else []).filter
      (fun g => g.eval x prev)).length = 0 := by split_ifs <;> rfl
  rw [hdum, Nat.add_zero, List.filter_map, List.length_map]
  have hcongr : (List.range m).filter ((fun g => g.eval x prev) ∘ shiftedParitySlice off m) =
      (List.range m).filter (fun k => if (k + 1) % 2 = 1 then decide (k + 1 ≤ ((prev.take (off + m)).drop off).count
        true) else decide (((prev.take (off + m)).drop off).count true ≤ k)) := by
    apply List.filter_congr; intro k _; dsimp only [Function.comp_def]; unfold shiftedParitySlice
    split_ifs <;> simp only [TC0GateOp.eval]
    · rw [ltfWireSum_shifted_const prev off m 1 hprev, Int.one_mul]; exact decide_eq_decide.mpr Int.ofNat_le
    · rw [ltfWireSum_shifted_const prev off m (-1) hprev]; exact decide_eq_decide.mpr ⟨by omega, by omega⟩
  rw [hcongr]; exact hslice_filter m (((prev.take (off + m)).drop off).count true)
    ((List.count_le_length (a := true) (l := (prev.take (off + m)).drop off)).trans
      (by rw [List.length_drop, List.length_take]; omega))

/-- Valid-gate helper for `TC0GateOp.ltf [a, b] [w, w] th`. -/
theorem tc0_ltf_two_valid (vc p a b : Nat) (w th : Int) (ha : a < p) (hb : b < p) :
    (TC0GateOp.ltf [a, b] [w, w] th).valid vc p = true := by simp [TC0GateOp.valid, ha, hb]

/-- Truth-table helper for `AND` as `decide (2 ≤ ite a 1 0 + ite b 1 0)`. -/
theorem bcs_bool_and :
    ∀ a b : Bool, decide ((2 : Int) ≤ (if a then 1 else 0) + (if b then 1 else 0)) = (a && b) := by decide

/-- Truth-table helper for `(!a) && b` as unit-weight threshold gate `≥ 2`. -/
theorem bcs_bool_not_and :
    ∀ a b : Bool, decide ((2 : Int) ≤ (if !a then 1 else 0) + (if b then 1 else 0)) = (!a && b) := by decide

/-- Truth-table helper for 2-to-1 mux `if a then b else c` from `(a && b)` and `(!a && c)`. -/
theorem bcs_bool_mux : ∀ a b c : Bool,
    decide ((1 : Int) ≤ (if a && b then 1 else 0) + (if !a && c then 1 else 0)) = (if a then b else c) := by decide

/-- Length equality for `tc0Depths`. -/
theorem tc0Depths_length_eq (gs : List TC0GateOp) : (tc0Depths gs).length = gs.length := by
  suffices h : ∀ (l : List TC0GateOp) (ds : List Nat),
      (l.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds).length = ds.length + l.length by
    simpa [tc0Depths] using h gs []
  intro l; induction l with | nil => intro _; rfl | cons _ _ ih =>
    intro ds; rw [List.foldl_cons, ih, List.length_append]; simp; omega

/-- Any index `k < l.length` yields membership `l.getD k d ∈ l`. -/
theorem list_getD_mem {α : Type} (l : List α) {k : Nat} (hk : k < l.length) (d : α) : l.getD k d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact List.getElem_mem hk

/-- Prefix invariance for `tc0Depths`. -/
theorem tc0Depths_getD_app (gs₁ gs₂ : List TC0GateOp) {k : Nat} (hk : k < gs₁.length) :
    (tc0Depths (gs₁ ++ gs₂)).getD k 0 = (tc0Depths gs₁).getD k 0 := by
  unfold tc0Depths; rw [List.foldl_append]; induction gs₂ using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs' g ih =>
    have hlen := tc0Depths_length_eq (gs₁ ++ gs'); unfold tc0Depths at hlen
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [← List.foldl_append, hlen, List.length_append]; omega)]; exact ih

/-- Single-gate append law for `tc0EvalGates`. -/
theorem tc0EvalGates_snoc (x : Word) (gs : List TC0GateOp) (g : TC0GateOp) (prev : List Bool) :
    tc0EvalGates x (gs ++ [g]) prev = tc0EvalGates x gs prev ++ [g.eval x (tc0EvalGates x gs prev)] := by
  unfold tc0EvalGates; rw [List.foldl_append]; rfl

/-- Well-formedness, depth `≤ 7`, and weight `≤ 2` invariant for appending `bcsMuxTail`. -/
theorem bcsMuxTail_props (vc mW xW cW : Nat) (pre : List TC0GateOp)
    (hlen : pre.length = cW + 1) (hm : mW < cW) (hx : xW < cW)
    (hv : tc0LayerValid vc 0 pre) (hdep : ∀ d ∈ tc0Depths pre, d ≤ 5)
    (hmd : (tc0Depths pre).getD mW 0 ≤ 4) (hxd : (tc0Depths pre).getD xW 0 ≤ 4)
    (hwt : ∀ g ∈ pre, ∀ srcs ws th, g = TC0GateOp.ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 2) :
    (TC0Circuit.mk vc (pre ++ bcsMuxTail mW xW cW) (cW + 4)).WellFormed ∧
    (TC0Circuit.mk vc (pre ++ bcsMuxTail mW xW cW) (cW + 4)).depth ≤ 7 ∧
    (TC0Circuit.mk vc (pre ++ bcsMuxTail mW xW cW) (cW + 4)).maxAbsWeight ≤ 2 := by
  let t0 := TC0GateOp.neg mW; let t1 := TC0GateOp.ltf [mW, xW] [1, 1] 2
  let t2 := TC0GateOp.ltf [cW + 1, cW] [1, 1] 2; let t3 := TC0GateOp.ltf [cW + 2, cW + 3] [1, 1] 1
  have hv_tail : tc0LayerValid vc (cW + 1) (bcsMuxTail mW xW cW) := fun idx hi => by
    match idx with
    | 0 => exact decide_eq_true (by omega)
    | 1 | 2 => exact tc0_ltf_two_valid _ _ _ _ 1 2 (by omega) (by omega)
    | 3 => exact tc0_ltf_two_valid _ _ _ _ 1 1 (by omega) (by omega)
    | _ + 4 => simp [bcsMuxTail] at hi
  have hwf : (TC0Circuit.mk vc (pre ++ bcsMuxTail mW xW cW) (cW + 4)).WellFormed :=
    ⟨by simp [bcsMuxTail, hlen], fun ⟨k, hk⟩ => by simpa using tc0LayerValid_append0 hv (hlen.symm ▸ hv_tail) k hk⟩
  have hd_t0 : ∀ d ∈ tc0Depths (pre ++ [t0]), d ≤ 5 := by
    unfold tc0Depths; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [List.mem_append, List.mem_singleton]
    rintro d (hd | rfl) <;> first | exact hdep d hd | exact Nat.le_trans hmd (by decide)
  have hd_t1 : ∀ d ∈ tc0Depths ((pre ++ [t0]) ++ [t1]), d ≤ 5 := by
    unfold tc0Depths; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [List.mem_append, List.mem_singleton]; rintro d (hd | rfl)
    · exact hd_t0 d hd
    · have hm' := tc0Depths_getD_app pre [t0] (by omega : mW < pre.length)
      have hx' := tc0Depths_getD_app pre [t0] (by omega : xW < pre.length)
      simp only [t1, tc0GateDepth, List.foldl_cons, List.foldl_nil]
      change 1 + max 0 (max ((tc0Depths (pre ++ [t0])).getD mW 0) ((tc0Depths (pre ++ [t0])).getD xW 0)) ≤ 5
      rw [hm', hx']; omega
  have hd_t2 : ∀ d ∈ tc0Depths (((pre ++ [t0]) ++ [t1]) ++ [t2]), d ≤ 6 :=
    tc0Depths_layer_le _ [t2] 5 hd_t1 fun g hg => by
      obtain rfl := List.mem_singleton.mp hg
      rw [List.length_append, List.length_append, hlen, List.length_singleton, List.length_singleton]
      intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl <;> omega
  have hd_t3 : ∀ d ∈ tc0Depths ((((pre ++ [t0]) ++ [t1]) ++ [t2]) ++ [t3]), d ≤ 7 :=
    tc0Depths_layer_le _ [t3] 6 hd_t2 fun g hg => by
      obtain rfl := List.mem_singleton.mp hg
      rw [List.length_append, List.length_append, List.length_append, hlen,
        List.length_singleton, List.length_singleton, List.length_singleton]
      intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl <;> omega
  have hdepth : (TC0Circuit.mk vc (pre ++ bcsMuxTail mW xW cW) (cW + 4)).depth ≤ 7 :=
    foldl_max_le _ id 0 7 (Nat.zero_le 7) (by simpa [bcsMuxTail, List.append_assoc] using hd_t3)
  have hwts : (TC0Circuit.mk vc (pre ++ bcsMuxTail mW xW cW) (cW + 4)).maxAbsWeight ≤ 2 := by
    apply tc0MaxAbsWeight_le_two_of; intro g hg srcs ws th hltf w hw; rcases List.mem_append.mp hg with hp | ht
    · exact hwt g hp srcs ws th hltf w hw
    · simp only [bcsMuxTail, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · cases hltf
      all_goals
        cases hltf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> decide
  exact ⟨hwf, hdepth, hwts⟩

/-- Exact evaluation of `bcsMuxTail` appended after `pre` with output `if m then b else cond`. -/
theorem bcsMuxTail_eval (x : Word) (pre : List TC0GateOp) (mW xW cW : Nat)
    (hlen : (tc0EvalGates x pre []).length = cW + 1) (hm : mW < cW) (hx : xW < cW)
    (m b cond : Bool) (hlm : OracleCircuit.lookup (tc0EvalGates x pre []) mW = m)
    (hlx : OracleCircuit.lookup (tc0EvalGates x pre []) xW = b)
    (hlc : OracleCircuit.lookup (tc0EvalGates x pre []) cW = cond) :
    OracleCircuit.lookup (tc0EvalGates x (pre ++ bcsMuxTail mW xW cW) []) (cW + 4) = if m then b else cond := by
  let pv := tc0EvalGates x pre []; have hpv : pv.length = cW + 1 := hlen
  let t0 := TC0GateOp.neg mW; let t1 := TC0GateOp.ltf [mW, xW] [1, 1] 2
  let t2 := TC0GateOp.ltf [cW + 1, cW] [1, 1] 2; let t3 := TC0GateOp.ltf [cW + 2, cW + 3] [1, 1] 1
  let pv1 := pv ++ [t0.eval x pv]; let pv2 := pv1 ++ [t1.eval x pv1]
  let pv3 := pv2 ++ [t2.eval x pv2]; let pv4 := pv3 ++ [t3.eval x pv3]
  have hpv1 : pv1.length = cW + 2 := (by simp [pv1, hpv]); have hpv2 : pv2.length = cW + 3 := (by simp [pv2, hpv1])
  have hpv3 : pv3.length = cW + 4 := by simp [pv3, hpv2]
  have ht0 : t0.eval x pv = !m := by dsimp only [t0, TC0GateOp.eval]; rw [hlm]
  have ht1 : t1.eval x pv1 = (m && b) := by
    have lm : OracleCircuit.lookup pv1 mW = m := by
      rw [show pv1 = pv ++ _ from rfl, lookup_append_left _ _ (by rw [hpv]; omega)]; exact hlm
    have lx : OracleCircuit.lookup pv1 xW = b := by
      rw [show pv1 = pv ++ _ from rfl, lookup_append_left _ _ (by rw [hpv]; omega)]; exact hlx
    change decide ((2 : Int) ≤ ltfWireSum pv1 [mW, xW] [1, 1]) = _; unfold ltfWireSum
    simp only [List.zip_cons_cons, List.zip_nil_right, ThresholdAndNaturalProofsFrontier.intSum_cons,
      ThresholdAndNaturalProofsFrontier.intSum_nil, Int.add_zero]; rw [lm, lx]; exact bcs_bool_and _ _
  have ht2 : t2.eval x pv2 = (!m && cond) := by
    have l1 : OracleCircuit.lookup pv2 (cW + 1) = !m := by
      rw [show pv2 = pv1 ++ _ from rfl, lookup_append_left _ _ (by rw [hpv1]; omega), show pv1 = pv ++ _ from rfl,
        ← Nat.add_zero (cW + 1), lookup_append_right_getElem hlen (by simp) rfl]; simpa using ht0
    have l0 : OracleCircuit.lookup pv2 cW = cond := by
      rw [show pv2 = pv1 ++ _ from rfl, lookup_append_left _ _ (by rw [hpv1]; omega),
        show pv1 = pv ++ _ from rfl, lookup_append_left _ _ (by rw [hpv]; omega)]; exact hlc
    change decide ((2 : Int) ≤ ltfWireSum pv2 [cW + 1, cW] [1, 1]) = _; unfold ltfWireSum
    simp only [List.zip_cons_cons, List.zip_nil_right, ThresholdAndNaturalProofsFrontier.intSum_cons,
      ThresholdAndNaturalProofsFrontier.intSum_nil, Int.add_zero]; rw [l1, l0]; exact bcs_bool_not_and _ _
  have ht3 : t3.eval x pv3 = if m then b else cond := by
    have l2 : OracleCircuit.lookup pv3 (cW + 2) = (m && b) := by
      rw [show pv3 = pv2 ++ _ from rfl, lookup_append_left _ _ (by rw [hpv2]; omega), show pv2 = pv1 ++ _ from rfl,
        ← Nat.add_zero (cW + 2), lookup_append_right_getElem hpv1 (by simp) rfl]; simpa using ht1
    have l3 : OracleCircuit.lookup pv3 (cW + 3) = (!m && cond) := by
      rw [show pv3 = pv2 ++ _ from rfl, ← Nat.add_zero (cW + 3), lookup_append_right_getElem hpv2 (by simp) rfl]
      simpa using ht2
    change decide ((1 : Int) ≤ ltfWireSum pv3 [cW + 2, cW + 3] [1, 1]) = _; unfold ltfWireSum
    simp only [List.zip_cons_cons, List.zip_nil_right, ThresholdAndNaturalProofsFrontier.intSum_cons,
      ThresholdAndNaturalProofsFrontier.intSum_nil, Int.add_zero]; rw [l2, l3]; exact bcs_bool_mux _ _ _
  have hev : tc0EvalGates x (pre ++ bcsMuxTail mW xW cW) [] = pv4 := by
    rw [tc0EvalGates_append]; simp [bcsMuxTail, tc0EvalGates, pv, pv1, pv2, pv3, pv4, t0, t1, t2, t3]
  rw [hev, show pv4 = pv3 ++ [t3.eval x pv3] from rfl, ← Nat.add_zero (cW + 4),
    lookup_append_right_getElem hpv3 (by simp) rfl]; simpa using ht3

/-- Depth invariant `≤ 4` on base prefix wires `< bcsOff5 n` after appending suffix gates. -/
theorem bcsPsiBase_getD_depth_le_four (n : Nat) (suf : List TC0GateOp) {k : Nat} (hk : k < bcsOff5 n) :
    (tc0Depths (bcsPsiBaseGates n ++ suf)).getD k 0 ≤ 4 := by
  have hbl := (bcsPsiBaseGates_lengths n).2.2.2
  rw [tc0Depths_getD_app _ suf (by rw [hbl]; exact hk)]
  exact (bcsPsiBaseGates_props n).2.1 _ (list_getD_mem _ (by rw [tc0Depths_length_eq, hbl]; exact hk) 0)

/-- Well-formedness, depth `≤ 7`, size `≤ 5 * (n + 2)³`, and weight `≤ 2` for `bcsPsiCoordTC0Circuit`. -/
theorem bcsPsiCoordTC0Circuit_props (n j : Nat) :
    (bcsPsiCoordTC0Circuit n j).WellFormed ∧ (bcsPsiCoordTC0Circuit n j).varCount = n ∧
    (bcsPsiCoordTC0Circuit n j).depth ≤ 7 ∧ (bcsPsiCoordTC0Circuit n j).gates.length ≤ 5 * (n + 2) ^ 3 ∧
    (bcsPsiCoordTC0Circuit n j).maxAbsWeight ≤ 2 := by
  have hbase := bcsPsiBaseGates_props n; have hbl := (bcsPsiBaseGates_lengths n).2.2.2
  have hcube : bcsOff5 n + 6 ≤ 5 * (n + 2) ^ 3 := (by simp only [bcsOff5, bcsOff4, bcsOff3]; nlinarith)
  unfold bcsPsiCoordTC0Circuit; split_ifs with hj1 hj2
  · let g0 := TC0GateOp.ltf
      ((List.range j).map (fun k => bcsOff3 n + k) ++ (List.range n).map (fun k => bcsOff4 n + k))
      (List.replicate j (-2 : Int) ++ List.replicate n (-1 : Int)) (-(2 * (j : Int) + 1))
    let pre := bcsPsiBaseGates n ++ [g0]; have hg0_v : g0.valid n (bcsOff5 n) = true := by
      simp only [g0, TC0GateOp.valid, List.length_append, List.length_map, List.length_range, List.length_replicate,
        decide_true, Bool.true_and, List.all_eq_true, List.mem_append, List.mem_map, List.mem_range]
      rintro s (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> exact decide_eq_true (by dsimp only [bcsOff5, bcsOff4]; omega)
    have hv_pre : tc0LayerValid n 0 pre := tc0LayerValid_append0 hbase.1 (hbl.symm ▸ fun idx hi => by
      have : idx = 0 := (by simp at hi; omega); subst this; exact hg0_v)
    have hdp_pre : ∀ d ∈ tc0Depths pre, d ≤ 5 := tc0Depths_layer_le _ [g0] 4 hbase.2.1 fun g hg => by
      obtain rfl := List.mem_singleton.mp hg; rw [hbl]; dsimp only [g0, tc0GateUsesBelow]
      intro s hs; rcases List.mem_append.mp hs with hs | hs <;> obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs <;>
        (have := List.mem_range.mp hk; dsimp only [bcsOff5, bcsOff4]; omega)
    have hwt_pre : ∀ g ∈ pre, ∀ srcs ws th, g = TC0GateOp.ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 2 := by
      intro g hg srcs ws th hltf w hw; rcases List.mem_append.mp hg with hb | hg0
      · exact Nat.le_trans (hbase.2.2 g hb srcs ws th hltf w hw) (by decide)
      · obtain rfl := List.mem_singleton.mp hg0; dsimp only [g0] at hltf; cases hltf
        rcases List.mem_append.mp hw with h | h <;> (rw [(List.mem_replicate.mp h).2]; decide)
    have htail := bcsMuxTail_props n (bcsOff3 n + j) j (bcsOff5 n) pre (by simp [pre, hbl])
      (by simp [bcsOff5, bcsOff4]; omega) (by simp [bcsOff5, bcsOff4, bcsOff3]; omega) hv_pre hdp_pre
      (bcsPsiBase_getD_depth_le_four n [g0] (by simp [bcsOff5, bcsOff4]; omega))
      (bcsPsiBase_getD_depth_le_four n [g0] (by simp [bcsOff5, bcsOff4, bcsOff3]; omega)) hwt_pre
    exact ⟨htail.1, rfl, htail.2.1, by simp [bcsMuxTail, hbl]; omega, htail.2.2⟩
  · subst j; let bot := shiftedParityLayer (bcsOff4 n) n; have hbot_len := shiftedParityLayer_length (bcsOff4 n) n
    have hv_bot : tc0LayerValid n (bcsOff5 n) bot := fun idx hidx => by
      dsimp only [bot, shiftedParityLayer] at hidx ⊢; rcases Nat.lt_or_ge idx n with hij | hij
      · rw [List.getElem_append_left (by simp [hij]), List.getElem_map, List.getElem_range]
        unfold shiftedParitySlice; split_ifs <;> simp only [TC0GateOp.valid, List.length_map, List.length_range,
          List.length_replicate, decide_true, Bool.true_and, List.all_eq_true, List.mem_map, List.mem_range,
          decide_eq_true_eq] <;> (rintro _ ⟨t, ht, rfl⟩; dsimp only [bcsOff5]; omega)
      · split_ifs at hidx with hmod
        · have hidxn : idx = n := (by simp at hidx; omega); subst idx
          rw [List.getElem_append_right (by simp)]; simp [hmod, TC0GateOp.valid]
        · simp at hidx; omega
    let majG := TC0GateOp.maj ((List.range bot.length).map (fun t => bcsOff5 n + t))
    let negG := TC0GateOp.neg (bcsOff5 n + bot.length); let top : List TC0GateOp := [majG, negG]
    have hv_top : tc0LayerValid n (bcsOff5 n + bot.length) top := fun idx hi => by
      rcases (by simp [top] at hi; omega : idx = 0 ∨ idx = 1) with rfl | rfl
      · simp only [top, majG, List.getElem_cons_zero, TC0GateOp.valid, List.all_eq_true, List.mem_map, List.mem_range,
          decide_eq_true_eq]; rintro _ ⟨t, ht, rfl⟩; omega
      · simp only [top, negG, List.getElem_cons_succ, List.getElem_cons_zero, TC0GateOp.valid, decide_eq_true_eq]; omega
    have hwf : (TC0Circuit.mk n (bcsPsiBaseGates n ++ bot ++ top) (bcsOff5 n + bot.length + 1)).WellFormed :=
      ⟨by rw [List.length_append, List.length_append, hbl]; simp [top], fun ⟨k, hk⟩ => by
        simpa using tc0LayerValid_append0 (tc0LayerValid_append0 hbase.1 (hbl.symm ▸ hv_bot))
          (by rw [List.length_append, hbl]; exact hv_top) k hk⟩
    have hd5 : ∀ d ∈ tc0Depths (bcsPsiBaseGates n ++ bot), d ≤ 5 :=
      tc0Depths_layer_le (bcsPsiBaseGates n) bot 4 hbase.2.1 fun g hg => by
        rw [hbl]; dsimp only [bot, shiftedParityLayer] at hg; rcases List.mem_append.mp hg with hm | hd
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm; unfold shiftedParitySlice; split_ifs <;>
            (intro s hs; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs; have := List.mem_range.mp ht
             dsimp only [bcsOff5]; omega)
        · split_ifs at hd <;> [(obtain rfl := List.mem_singleton.mp hd; intro _ h; cases h); cases hd]
    have hd6a : ∀ d ∈ tc0Depths ((bcsPsiBaseGates n ++ bot) ++ [majG]), d ≤ 6 :=
      tc0Depths_layer_le _ [majG] 5 hd5 fun g hg => by
        obtain rfl := List.mem_singleton.mp hg; rw [List.length_append, hbl]
        intro s hs; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs; have := List.mem_range.mp ht; omega
    have hd7 : ∀ d ∈ tc0Depths (((bcsPsiBaseGates n ++ bot) ++ [majG]) ++ [negG]), d ≤ 7 :=
      tc0Depths_layer_le _ [negG] 6 hd6a fun g hg => by
        obtain rfl := List.mem_singleton.mp hg; rw [List.length_append, List.length_append, hbl, List.length_singleton]
        dsimp only [negG, tc0GateUsesBelow]; omega
    have hdepth : (TC0Circuit.mk n (bcsPsiBaseGates n ++ bot ++ top) (bcsOff5 n + bot.length + 1)).depth ≤ 7 :=
      foldl_max_le _ id 0 7 (Nat.zero_le 7) (by simpa [TC0Circuit.depth, top, List.append_assoc] using hd7)
    have hwt : (TC0Circuit.mk n (bcsPsiBaseGates n ++ bot ++ top) (bcsOff5 n + bot.length + 1)).maxAbsWeight ≤ 1 := by
      apply tc0MaxAbsWeight_le_one_of; intro g hg srcs ws th hltf w hw
      simp only [top, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hb | hbt) | (rfl | rfl)
      · exact hbase.2.2 g hb srcs ws th hltf w hw
      · dsimp only [bot, shiftedParityLayer] at hbt; rcases List.mem_append.mp hbt with hm | hd
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm; unfold shiftedParitySlice at hltf
          split_ifs at hltf <;> [cases hltf; cases hltf] <;> (rw [(List.mem_replicate.mp hw).2]; decide)
        · split_ifs at hd <;> [(obtain rfl := List.mem_singleton.mp hd; cases hltf; cases hw); cases hd]
      all_goals (dsimp only [majG, negG] at hltf; cases hltf)
    have hdiv2 := Nat.mul_div_le n 2; have hcube_bot : bcsOff5 n + (2 * (n / 2) + 3) ≤ 5 * (n + 2) ^ 3 :=
      (by simp only [bcsOff5, bcsOff4, bcsOff3]; nlinarith)
    have hlen_tot : (bcsPsiBaseGates n ++ bot ++ top).length ≤ 5 * (n + 2) ^ 3 := by
      rw [List.length_append, List.length_append, hbl, hbot_len]; have htop_len : top.length = 2 := rfl; omega
    exact ⟨hwf, rfl, hdepth, hlen_tot, Nat.le_trans hwt (by decide : 1 ≤ 2)⟩
  · have h1n : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega)
    refine ⟨⟨by simp, fun ⟨i, hi⟩ => by cases i with | zero => rfl | succ _ => simp at hi⟩, rfl,
      by simp [TC0Circuit.depth, tc0Depths, tc0GateDepth], by simp only [List.length_singleton]; nlinarith,
      by simp [TC0Circuit.maxAbsWeight]⟩

/-- Exact evaluation: `(bcsPsiCoordTC0Circuit n j).eval x = (bcsPsiList x).getD j false` on `wordsOfLen n`. -/
theorem bcsPsiCoordTC0Circuit_eval (n j : Nat) (x : List Bool) (hx : x.length = n) :
    (bcsPsiCoordTC0Circuit n j).eval x = (bcsPsiList x).getD j false := by
  have hev_base := bcsPsiBaseGates_eval_ext n x [] hx; have hcnt := bcsPsiBaseGates_counts n x [] hx
  simp only [List.append_nil] at hev_base hcnt; let base := bcsPsiBaseGates n; let pv := tc0EvalGates x base []
  have hpv_len : pv.length = bcsOff5 n := hev_base.1; unfold bcsPsiCoordTC0Circuit; split_ifs with hj1 hj2
  · have hm_lt : bcsOff3 n + j < pv.length := (by rw [hpv_len]; simp [bcsOff5, bcsOff4]; omega)
    have hj_lt : j < pv.length := (by rw [hpv_len]; simp [bcsOff5, bcsOff4, bcsOff3]; omega)
    let g0 := TC0GateOp.ltf ((List.range j).map (fun k => bcsOff3 n + k) ++ (List.range n).map (fun k => bcsOff4 n + k))
      (List.replicate j (-2 : Int) ++ List.replicate n (-1 : Int)) (-(2 * (j : Int) + 1))
    have hsum_g0 : ltfWireSum pv ((List.range j).map (fun k => bcsOff3 n + k) ++ (List.range n).map
        (fun k => bcsOff4 n + k)) (List.replicate j (-2 : Int) ++ List.replicate n (-1 : Int)) =
        (-2 : Int) * ((((dtkMark x).take j).filter MarkedBit.marked).length : Int) +
          (-1 : Int) * ((countUnmarked (dtkMark x) false : Nat) : Int) := by
      unfold ltfWireSum; rw [List.zip_append (by simp), ThresholdAndNaturalProofsFrontier.intSum_append]
      have hL := ltfWireSum_shifted_const pv (bcsOff3 n) j (-2) (by rw [hpv_len]; simp [bcsOff5, bcsOff4]; omega)
      have hR := ltfWireSum_shifted_const pv (bcsOff4 n) n (-1) (by rw [hpv_len]; simp [bcsOff5])
      dsimp only [ltfWireSum] at hL hR; rw [hL, hR, hcnt.1 j (le_of_lt hj1), hcnt.2]
    have hg0 : g0.eval x pv =
        decide (countUnmarked (dtkMark x) false / 2 ≤ j - (((dtkMark x).take j).filter MarkedBit.marked).length) := by
      dsimp only [g0, TC0GateOp.eval]; rw [hsum_g0]
      have hfm : (((dtkMark x).take j).filter MarkedBit.marked).length ≤ j :=
        Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    have hpre_len : (tc0EvalGates x (base ++ [g0]) []).length = bcsOff5 n + 1 := by
      rw [tc0EvalGates_snoc, List.length_append, List.length_singleton]; exact congrArg (· + 1) hpv_len
    have hlm : OracleCircuit.lookup (tc0EvalGates x (base ++ [g0]) []) (bcsOff3 n + j) =
        (GetElem.getElem (dtkMark x) j (by simp [dtkMark_length, hx, hj1])).marked := by
      rw [tc0EvalGates_snoc, lookup_append_left _ _ hm_lt]; exact hev_base.2.2.1 j hj1
    have hlx : OracleCircuit.lookup (tc0EvalGates x (base ++ [g0]) []) j = x[j]'(by omega) := by
      rw [tc0EvalGates_snoc, lookup_append_left _ _ hj_lt]; exact hev_base.2.1 j hj1
    have hlc : OracleCircuit.lookup (tc0EvalGates x (base ++ [g0]) []) (bcsOff5 n) = g0.eval x pv := by
      rw [tc0EvalGates_snoc, ← Nat.add_zero (bcsOff5 n), lookup_append_right_getElem hpv_len (by simp) rfl]; rfl
    have hmux := bcsMuxTail_eval x (base ++ [g0]) (bcsOff3 n + j) j (bcsOff5 n) hpre_len
      (by simp [bcsOff5, bcsOff4]; omega) (by simp [bcsOff5, bcsOff4, bcsOff3]; omega) _ _ _ hlm hlx hlc
    rw [hg0] at hmux
    change OracleCircuit.lookup (tc0EvalGates x ((base ++ [g0]) ++ bcsMuxTail (bcsOff3 n + j) j (bcsOff5 n)) [])
      (bcsOff5 n + 4) = _
    rw [hmux, list_getD_of_lt _ (by simp [bcsPsiList_length, hx]; omega)]
    exact (bcsPsiList_getElem_eq x (by omega : j < x.length)).symm
  · subst j; let bot := shiftedParityLayer (bcsOff4 n) n; let majG := TC0GateOp.maj ((List.range bot.length).map
      (fun t => bcsOff5 n + t)); let negG := TC0GateOp.neg (bcsOff5 n + bot.length)
    have hpre_bot : tc0EvalGates x (base ++ bot) [] = pv ++ bot.map (fun g => g.eval x pv) := by
      suffices h : ∀ bs : List TC0GateOp,
          (∀ g ∈ bs, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧ ∀ s ∈ srcs, s < pv.length) →
          tc0EvalGates x (base ++ bs) [] = pv ++ bs.map (fun g => g.eval x pv) from
        h bot fun g hg => by
          dsimp only [bot, shiftedParityLayer] at hg; rcases List.mem_append.mp hg with hm | hd
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm; unfold shiftedParitySlice; split_ifs <;>
              exact ⟨_, _, _, rfl, fun s hs => by
                obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs; have := List.mem_range.mp ht
                rw [hpv_len]; dsimp only [bcsOff5]; omega⟩
          · split_ifs at hd with h
            · obtain rfl := List.mem_singleton.mp hd; exact ⟨[], [], 1, rfl, fun _ hmem => by cases hmem⟩
            · cases hd
      intro bs hbs; induction bs using List.reverseRecOn with | nil => simp [pv] | append_singleton bs' g ih =>
        obtain ⟨srcs, ws, th, rfl, hsrcs⟩ := hbs g (List.mem_append_right _ List.mem_cons_self)
        rw [← List.append_assoc, tc0EvalGates_append, ih fun g' hg' => hbs g' (List.mem_append_left _ hg'),
          List.map_append, List.map_cons, List.map_nil, tc0EvalGates, List.foldl_cons, List.foldl_nil]
        have hsum := ltfWireSum_append_left pv (bs'.map fun g' => g'.eval x pv) srcs ws hsrcs
        rw [show (TC0GateOp.ltf srcs ws th).eval x _ = (TC0GateOp.ltf srcs ws th).eval x pv from
          congrArg (fun z => decide (th ≤ z)) hsum, List.append_assoc]
    let pvb := pv ++ bot.map (fun g => g.eval x pv)
    have hpvb_len : pvb.length = bcsOff5 n + bot.length := by simp [pvb, hpv_len]
    have hmaj_eval : majG.eval x pvb = decide (countUnmarked (dtkMark x) false % 2 = 1) := by
      have hf' : (bot.filter (fun g => g.eval x pv)).length =
          n / 2 + ((pv.take (bcsOff4 n + n)).drop (bcsOff4 n)).count true % 2 :=
        shiftedParityLayer_filter_count x pv (bcsOff4 n) n (by rw [hpv_len]; simp [bcsOff5])
      rw [hcnt.2] at hf'; have hfilt_srcs : (((List.range bot.length).map (fun t => bcsOff5 n + t)).filter
          (OracleCircuit.lookup pvb)).length = (bot.filter (fun g => g.eval x pv)).length := by
        have hcongr_b : ((List.range bot.length).map (fun t => bcsOff5 n + t)).map (OracleCircuit.lookup pvb) =
            bot.map (fun g => g.eval x pv) := by
          apply List.ext_getElem (by simp); intro t ht _; simp only [List.getElem_map, List.getElem_range]
          have htb : t < bot.length := (by simpa using ht)
          rw [lookup_append_right_getElem hpv_len (by simp [htb]) rfl, List.getElem_map]
        rw [← bcs_length_filter_map_id _ (OracleCircuit.lookup pvb), hcongr_b, bcs_length_filter_map_id]
      dsimp only [majG, TC0GateOp.eval]
      rw [List.length_map, List.length_range, hfilt_srcs, hf', shiftedParityLayer_length]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    change OracleCircuit.lookup (tc0EvalGates x (base ++ bot ++ [majG, negG]) []) (bcsOff5 n + bot.length + 1) = _
    rw [show base ++ bot ++ [majG, negG] = ((base ++ bot) ++ [majG]) ++ [negG] by simp [List.append_assoc],
      tc0EvalGates_snoc, tc0EvalGates_snoc, hpre_bot]
    have hpvb1_len : (pvb ++ [majG.eval x pvb]).length = bcsOff5 n + bot.length + 1 := by simp [hpvb_len]
    rw [← Nat.add_zero (bcsOff5 n + bot.length + 1), lookup_append_right_getElem hpvb1_len (by simp) rfl,
      List.getElem_cons_zero]
    have hneg_eval : negG.eval x (pvb ++ [majG.eval x pvb]) = decide (countUnmarked (dtkMark x) false % 2 = 0) := by
      dsimp only [negG, TC0GateOp.eval]; rw [← Nat.add_zero (bcsOff5 n + bot.length),
        lookup_append_right_getElem hpvb_len (by simp) rfl, List.getElem_cons_zero]
      change (!majG.eval x pvb) = _; rw [hmaj_eval]
      rcases Nat.mod_two_eq_zero_or_one (countUnmarked (dtkMark x) false) with hm | hm <;> simp [hm]
    rw [hneg_eval]; have hlen_pre : (markedBits (replaceUnmarked (dtkMark x) (List.replicate
        (countUnmarked (dtkMark x) false / 2) false ++ List.replicate (countUnmarked (dtkMark x) false -
          countUnmarked (dtkMark x) false / 2 + countUnmarked (dtkMark x) true) true))).length = n := by
      simp [markedBits, replaceUnmarked_length, dtkMark_length, hx]
    rw [list_getD_of_lt _ (by rw [bcsPsiList_length, hx]; omega : n < (bcsPsiList x).length)]
    simp only [bcsPsiList, List.getElem_append_right (le_of_eq hlen_pre), hlen_pre, Nat.sub_self,
      List.getElem_cons_zero]
  · have hj_ge : (bcsPsiList x).length ≤ j := (by simp [bcsPsiList_length, hx]; omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj_ge, Option.getD_none]; rfl

/-- Well-formedness, depth `≤ 7`, size `≤ 5 * (n + 2)³`, and weight `≤ 2` for `bcsPsiInvCoordTC0Circuit`. -/
theorem bcsPsiInvCoordTC0Circuit_props (n j : Nat) :
    (bcsPsiInvCoordTC0Circuit n j).WellFormed ∧ (bcsPsiInvCoordTC0Circuit n j).varCount = n + 1 ∧
    (bcsPsiInvCoordTC0Circuit n j).depth ≤ 7 ∧ (bcsPsiInvCoordTC0Circuit n j).gates.length ≤ 5 * (n + 2) ^ 3 ∧
    (bcsPsiInvCoordTC0Circuit n j).maxAbsWeight ≤ 2 := by
  have hbase := bcsPsiBaseGates_props n; have hbl := (bcsPsiBaseGates_lengths n).2.2.2
  have hv_base : tc0LayerValid (n + 1) 0 (bcsPsiBaseGates n) :=
      fun idx hidx => tc0GateOp_valid_mono_vc (Nat.le_succ n) _ (hbase.1 idx hidx)
  have hcube : bcsOff5 n + 6 ≤ 5 * (n + 2) ^ 3 := (by simp only [bcsOff5, bcsOff4, bcsOff3]; nlinarith)
  unfold bcsPsiInvCoordTC0Circuit; split_ifs with hj1
  · let g0 := TC0GateOp.input n
    let g1 := TC0GateOp.ltf ((List.range j).map (fun k => bcsOff3 n + k) ++
        (List.range n).map (fun k => bcsOff4 n + k) ++ [bcsOff5 n])
      (List.replicate j (-1 : Int) ++ List.replicate n (-2 : Int) ++ [1]) (1 - (j : Int))
    let pre := bcsPsiBaseGates n ++ [g0, g1]
    have hg01_v : tc0LayerValid (n + 1) (bcsOff5 n) [g0, g1] := fun idx hi => by
      rcases (by simp at hi; omega : idx = 0 ∨ idx = 1) with rfl | rfl
      · exact decide_eq_true (Nat.lt_succ_self n)
      · simp only [g1, List.getElem_cons_succ, List.getElem_cons_zero, TC0GateOp.valid, List.length_append,
          List.length_map, List.length_range, List.length_replicate, List.length_singleton, decide_true, Bool.true_and,
          List.all_eq_true, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
        rintro s ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl) <;>
          exact decide_eq_true (by dsimp only [bcsOff5, bcsOff4]; omega)
    have hv_pre : tc0LayerValid (n + 1) 0 pre := by
      simpa [pre, List.append_assoc] using tc0LayerValid_append0 hv_base (hbl.symm ▸ hg01_v)
    have hd_z : ∀ d ∈ tc0Depths (bcsPsiBaseGates n ++ [g0]), d ≤ 4 := by
      unfold tc0Depths; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [List.mem_append, List.mem_singleton]
      rintro d (hd | rfl) <;> first | exact hbase.2.1 d hd | simp [g0, tc0GateDepth]
    have hdp_pre : ∀ d ∈ tc0Depths pre, d ≤ 5 := by
      simpa [pre, List.append_assoc] using tc0Depths_layer_le _ [g1] 4 hd_z fun g hg => by
        obtain rfl := List.mem_singleton.mp hg; rw [List.length_append, hbl, List.length_singleton]
        dsimp only [g1, tc0GateUsesBelow]; intro s hs; rcases List.mem_append.mp hs with hs1 | hs3
        · rcases List.mem_append.mp hs1 with hs1a | hs1b <;> obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ‹_› <;>
            (have := List.mem_range.mp hk; dsimp only [bcsOff5, bcsOff4]; omega)
        · obtain rfl := List.mem_singleton.mp hs3; omega
    have hwt_pre : ∀ g ∈ pre, ∀ srcs ws th, g = TC0GateOp.ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 2 := by
      intro g hg srcs ws th hltf w hw; simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with hb | (rfl | rfl)
      · exact Nat.le_trans (hbase.2.2 g hb srcs ws th hltf w hw) (by decide)
      · dsimp only [g0] at hltf; cases hltf
      · dsimp only [g1] at hltf; cases hltf; rcases List.mem_append.mp hw with hw1 | hw2
        · rcases List.mem_append.mp hw1 with h | h <;> (rw [(List.mem_replicate.mp h).2]; decide)
        · obtain rfl := List.mem_singleton.mp hw2; decide
    have htail := bcsMuxTail_props (n + 1) (bcsOff3 n + j) j (bcsOff5 n + 1) pre (by simp [pre, hbl])
      (by simp [bcsOff5, bcsOff4]; omega) (by simp [bcsOff5, bcsOff4, bcsOff3]; omega) hv_pre hdp_pre
      (by simpa [pre, List.append_assoc] using
        bcsPsiBase_getD_depth_le_four n [g0, g1] (by simp [bcsOff5, bcsOff4]; omega))
      (by simpa [pre, List.append_assoc] using
        bcsPsiBase_getD_depth_le_four n [g0, g1] (by simp [bcsOff5, bcsOff4, bcsOff3]; omega)) hwt_pre
    exact ⟨htail.1, rfl, htail.2.1, by simp [bcsMuxTail, hbl]; omega, htail.2.2⟩
  · have h1n : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega)
    refine ⟨⟨by simp, fun ⟨i, hi⟩ => by cases i with | zero => rfl | succ _ => simp at hi⟩, rfl,
      by simp [TC0Circuit.depth, tc0Depths, tc0GateDepth], by simp only [List.length_singleton]; nlinarith,
      by simp [TC0Circuit.maxAbsWeight]⟩

/-- Exact evaluation: `(bcsPsiInvCoordTC0Circuit n j).eval z = (bcsPsiInvList z).getD j false` on `wordsOfLen (n+1)`. -/
theorem bcsPsiInvCoordTC0Circuit_eval (n j : Nat) (z : List Bool) (hz : z.length = n + 1) :
    (bcsPsiInvCoordTC0Circuit n j).eval z = (bcsPsiInvList z).getD j false := by
  have hzne : z ≠ [] := (by intro h; simp [h] at hz); let y := z.dropLast; let zLast := z.getLast hzne
  have hy_len : y.length = n := (by simp [y, hz])
  have hz_eq : z = y ++ [zLast] := (List.dropLast_append_getLast hzne).symm
  have hev_base := bcsPsiBaseGates_eval_ext n y [zLast] hy_len
  have hcnt := bcsPsiBaseGates_counts n y [zLast] hy_len; rw [← hz_eq] at hev_base hcnt
  let base := bcsPsiBaseGates n; let pv := tc0EvalGates z base []; have hpv_len : pv.length = bcsOff5 n := hev_base.1
  unfold bcsPsiInvCoordTC0Circuit; split_ifs with hj1
  · have hm_lt : bcsOff3 n + j < pv.length := (by rw [hpv_len]; simp [bcsOff5, bcsOff4]; omega)
    have hj_lt : j < pv.length := (by rw [hpv_len]; simp [bcsOff5, bcsOff4, bcsOff3]; omega)
    let g0 := TC0GateOp.input n
    let g1 := TC0GateOp.ltf ((List.range j).map (fun k => bcsOff3 n + k) ++
        (List.range n).map (fun k => bcsOff4 n + k) ++ [bcsOff5 n])
      (List.replicate j (-1 : Int) ++ List.replicate n (-2 : Int) ++ [1]) (1 - (j : Int))
    let pv1 := pv ++ [g0.eval z pv]; have hpv1_len : pv1.length = bcsOff5 n + 1 := (by simp [pv1, hpv_len])
    have hg0 : g0.eval z pv = zLast := by
      dsimp only [g0, TC0GateOp.eval]
      rw [hz_eq, ← Nat.add_zero n, lookup_append_right_getElem hy_len (by simp) rfl]; rfl
    have hsum_g1 : ltfWireSum pv1 ((List.range j).map (fun k => bcsOff3 n + k) ++ (List.range n).map
        (fun k => bcsOff4 n + k) ++ [bcsOff5 n]) (List.replicate j (-1 : Int) ++ List.replicate n (-2 : Int) ++
        [1]) = (-1 : Int) * ((((dtkMark y).take j).filter MarkedBit.marked).length : Int) +
          (-2 : Int) * ((countUnmarked (dtkMark y) false : Nat) : Int) + (if zLast then (1 : Int) else 0) := by
      unfold ltfWireSum; rw [List.zip_append (by simp), List.zip_append (by simp),
        ThresholdAndNaturalProofsFrontier.intSum_append, ThresholdAndNaturalProofsFrontier.intSum_append]
      have hL := ltfWireSum_shifted_const pv1 (bcsOff3 n) j (-1) (by simp [hpv1_len, bcsOff5, bcsOff4]; omega)
      have hR := ltfWireSum_shifted_const pv1 (bcsOff4 n) n (-2) (by simp [hpv1_len, bcsOff5])
      have hL_pv : ((pv1.take (bcsOff3 n + j)).drop (bcsOff3 n)) = ((pv.take (bcsOff3 n + j)).drop (bcsOff3 n)) := by
        dsimp only [pv1]; rw [List.take_append_of_le_length (by rw [hpv_len]; simp [bcsOff5, bcsOff4]; omega)]
      have hR_pv : ((pv1.take (bcsOff4 n + n)).drop (bcsOff4 n)) = ((pv.take (bcsOff4 n + n)).drop (bcsOff4 n)) := by
        dsimp only [pv1]; rw [List.take_append_of_le_length (by rw [hpv_len]; simp [bcsOff5])]
      dsimp only [ltfWireSum] at hL hR; rw [hL, hR, hL_pv, hR_pv, hcnt.1 j (le_of_lt hj1), hcnt.2]
      have hl_last : OracleCircuit.lookup pv1 (bcsOff5 n) = zLast := by
        rw [show pv1 = pv ++ [g0.eval z pv] from rfl, ← Nat.add_zero (bcsOff5 n),
          lookup_append_right_getElem hpv_len (by simp) rfl, List.getElem_cons_zero, hg0]
      simp [hl_last]
    have hg1 : g1.eval z pv1 = decide (2 * countUnmarked (dtkMark y) false + (if zLast then 0 else 1) ≤
        j - (((dtkMark y).take j).filter MarkedBit.marked).length) := by
      dsimp only [g1, TC0GateOp.eval]; rw [hsum_g1]
      have hfm : (((dtkMark y).take j).filter MarkedBit.marked).length ≤ j :=
        Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; cases zLast <;> simp <;> omega
    have hpre1 : tc0EvalGates z (base ++ [g0]) [] = pv1 := tc0EvalGates_snoc z base g0 []
    have hpre2 : tc0EvalGates z (base ++ [g0, g1]) [] = pv1 ++ [g1.eval z pv1] := by
      rw [show base ++ [g0, g1] = (base ++ [g0]) ++ [g1] by simp [List.append_assoc], tc0EvalGates_snoc, hpre1]
    have hpre_len : (tc0EvalGates z (base ++ [g0, g1]) []).length = bcsOff5 n + 2 := by
      rw [hpre2, List.length_append, List.length_singleton, hpv1_len]
    have hlm : OracleCircuit.lookup (tc0EvalGates z (base ++ [g0, g1]) []) (bcsOff3 n + j) =
        (GetElem.getElem (dtkMark y) j (by simp [dtkMark_length, hy_len, hj1])).marked := by
      rw [hpre2, lookup_append_left _ _ (by simp [pv1, hpv1_len, bcsOff5, bcsOff4]; omega),
        show pv1 = pv ++ [g0.eval z pv] from rfl, lookup_append_left _ _ hm_lt]; exact hev_base.2.2.1 j hj1
    have hlx : OracleCircuit.lookup (tc0EvalGates z (base ++ [g0, g1]) []) j = y[j]'(by omega) := by
      rw [hpre2, lookup_append_left _ _ (by simp [pv1, hpv1_len, bcsOff5, bcsOff4, bcsOff3]; omega),
        show pv1 = pv ++ [g0.eval z pv] from rfl, lookup_append_left _ _ hj_lt]; exact hev_base.2.1 j hj1
    have hlc : OracleCircuit.lookup (tc0EvalGates z (base ++ [g0, g1]) []) (bcsOff5 n + 1) = g1.eval z pv1 := by
      rw [hpre2, ← Nat.add_zero (bcsOff5 n + 1), lookup_append_right_getElem hpv1_len (by simp) rfl]; rfl
    have hmux := bcsMuxTail_eval z (base ++ [g0, g1]) (bcsOff3 n + j) j (bcsOff5 n + 1) hpre_len
      (by simp [bcsOff5, bcsOff4]; omega) (by simp [bcsOff5, bcsOff4, bcsOff3]; omega) _ _ _ hlm hlx hlc
    rw [hg1] at hmux; have hinv_j := bcsPsiInvBody_getElem_eq y zLast (by omega : j < y.length)
    have hpsi_inv : bcsPsiInvList z = bcsPsiInvBody y zLast := by rw [hz_eq, bcsPsiInvList_append_singleton]
    have hlen_j : j < (bcsPsiInvList z).length := (by simp [bcsPsiInvList_length, hz, hj1])
    change OracleCircuit.lookup (tc0EvalGates z ((base ++ [g0, g1]) ++
        bcsMuxTail (bcsOff3 n + j) j (bcsOff5 n + 1)) []) (bcsOff5 n + 1 + 4) = _
    rw [hmux, list_getD_of_lt _ hlen_j]; simpa [hpsi_inv] using hinv_j.symm
  · have hj_ge : (bcsPsiInvList z).length ≤ j := (by simp [bcsPsiInvList_length, hz]; omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj_ge, Option.getD_none]; rfl

/-- Language of the first output bit `ψ₀(x)` of `bcsPsiList x`. -/
def bcsPsiFirstBitLang (x : Word) : Bool := (bcsPsiList x).headD false

/-- Language of the `(n + 1)`-st (last) output bit `ψ_n(x)` of `bcsPsiList x`. -/
def bcsPsiLastBitLang (x : Word) : Bool := (bcsPsiList x).getLastD false

/-- Language of coordinate `i` (`0`-indexed) of `bcsPsiList x`. -/
def bcsPsiCoordLang (i : Nat) (x : Word) : Bool := (bcsPsiList x).getD i false

/-- `bcsPsiFirstBitLang x = bcsPsiCoordLang 0 x` for every `x : Word`. -/
theorem bcsPsiFirstBitLang_eq_coord0 (x : Word) : bcsPsiFirstBitLang x = bcsPsiCoordLang 0 x := by
  unfold bcsPsiFirstBitLang bcsPsiCoordLang; cases bcsPsiList x <;> rfl

/-- `(xs ++ [b]).getLastD d = b`. -/
theorem getLastD_append_singleton (xs : List Bool) (b d : Bool) : (xs ++ [b]).getLastD d = b := by
  induction xs with | nil => rfl | cons _ as ih => cases as <;> simp [List.getLastD] at ih ⊢; try exact ih

/-- `bcsPsiLastBitLang x` equals `even(countUnmarked (dtkMark x) false)`. -/
theorem bcsPsiLastBitLang_eq (x : Word) :
    bcsPsiLastBitLang x = decide (countUnmarked (dtkMark x) false % 2 = 0) := by
  unfold bcsPsiLastBitLang bcsPsiList; exact getLastD_append_singleton _ _ _

/-- **`Prop 1.5` (First Bit in `TC⁰`):** `bcsPsiFirstBitLang ∈ TC⁰` via `bcsPsiCoordTC0Circuit n 0`. -/
theorem bcsPsiFirstBitLang_in_TC0 : InTC0 bcsPsiFirstBitLang :=
  ⟨7, 5, 3, fun n => bcsPsiCoordTC0Circuit n 0, fun n => (bcsPsiCoordTC0Circuit_props n 0).1,
    fun n => (bcsPsiCoordTC0Circuit_props n 0).2.1, fun n => (bcsPsiCoordTC0Circuit_props n 0).2.2.1,
    fun n => (bcsPsiCoordTC0Circuit_props n 0).2.2.2.1, fun n => Nat.le_trans (bcsPsiCoordTC0Circuit_props n 0).2.2.2.2
      (by have : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega); omega),
    fun n x hx => by
      rw [bcsPsiCoordTC0Circuit_eval n 0 x ((mem_wordsOfLen_iff n x).mp hx)]
      exact (bcsPsiFirstBitLang_eq_coord0 x).symm⟩

/-- **`Prop 1.5` (Last Bit in `TC⁰`):** `bcsPsiLastBitLang ∈ TC⁰` via `bcsPsiCoordTC0Circuit n n`. -/
theorem bcsPsiLastBitLang_in_TC0 : InTC0 bcsPsiLastBitLang :=
  ⟨7, 5, 3, fun n => bcsPsiCoordTC0Circuit n n, fun n => (bcsPsiCoordTC0Circuit_props n n).1,
    fun n => (bcsPsiCoordTC0Circuit_props n n).2.1, fun n => (bcsPsiCoordTC0Circuit_props n n).2.2.1,
    fun n => (bcsPsiCoordTC0Circuit_props n n).2.2.2.1, fun n => Nat.le_trans (bcsPsiCoordTC0Circuit_props n n).2.2.2.2
      (by have : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega); omega),
    fun n x hx => by
      have hxn := (mem_wordsOfLen_iff n x).mp hx; rw [bcsPsiCoordTC0Circuit_eval n n x hxn]
      have hlen : (bcsPsiList x).length = n + 1 := by simp [bcsPsiList_length, hxn]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hlast : (bcsPsiList x).getLastD false = GetElem.getElem (bcsPsiList x) n (by omega) := by
        simp only [bcsPsiList]; rw [getLastD_append_singleton, List.getElem_append_right
          (by simp [markedBits, dtkMark_length, hxn])]; simp [markedBits, dtkMark_length, hxn]
      exact hlast.symm⟩

/-- Word-reversal helper built directly from `forRange` in `CorePolyTimeFn`. -/
def reverseW (w : Word) : Word := forRange w.length [] fun idx acc => bitB w idx :: acc

/-- `reverseW w = w.reverse`. -/
theorem reverseW_eq (w : Word) : reverseW w = w.reverse := by
  have haux : ∀ (r k : Nat) (acc : Word), k + r = w.length →
      forRangeAux r k acc (fun idx s => bitB w idx :: s) = (w.drop k).reverse ++ acc := fun r => by
    induction r with
    | zero => intro k acc hkr; have hdk : w.drop k = [] := List.drop_eq_nil_iff.mpr (by omega); simp [forRangeAux, hdk]
    | succ r ih =>
      intro k acc hkr; have hk_lt : k < w.length := by omega
      have hbit : bitB w (List.replicate k true) = w[k] := by rw [bitB_replicate, list_getD_of_lt w hk_lt]
      simp only [forRangeAux, hbit]; rw [ih (k + 1) (w[k] :: acc) (by omega),
        List.drop_eq_getElem_cons hk_lt, List.reverse_cons, List.append_assoc]; rfl
  simp [reverseW, forRange, haux w.length 0 [] (Nat.zero_add _)]

/-- `reverseW` lies in `CorePolyTimeFn`. -/
theorem core_reverseW : CorePolyTimeFn reverseW :=
  core_forRange core_id (core_const [])
    ((core_iteBool (core_comp2_bool core_bitB core_fst (core_fst_of core_snd))
      (core_consBit_of (core_snd_of core_snd) true) (core_consBit_of (core_snd_of core_snd) false)).of_eq
      fun p => by cases bitB (fstWord p) (fstWord (sndWord p)) <;> rfl)
    (fun _ k acc => acc.length ≤ k) 1 1 (fun _ => Nat.le_refl _) (fun _ _ _ _ _ => by simp; omega)
    (fun _ _ _ _ hk => by rw [Nat.one_mul, Nat.pow_one]; omega)

/-- `dropLastW w = w.dropLast` via two `reverseW` passes. -/
def dropLastW (w : Word) : Word := reverseW (reverseW w).tail

/-- `dropLastW w = w.dropLast`. -/
theorem dropLastW_eq (w : Word) : dropLastW w = w.dropLast := by
  unfold dropLastW; rw [reverseW_eq, reverseW_eq]
  cases w using List.reverseRecOn with | nil => rfl | append_singleton xs b => simp

/-- `dropLastW` lies in `CorePolyTimeFn`. -/
theorem core_dropLastW : CorePolyTimeFn dropLastW :=
  (core_comp core_reverseW (core_tailW_of core_reverseW)).of_eq fun _ => rfl

/-- Unary evenness test via `unaryDivModU u [true, true]`. -/
def isEvenU (u : Word) : Bool := (sndWord (unaryDivModU u [true, true])).isEmpty

/-- `isEvenU u = decide (u.length % 2 = 0)`. -/
theorem isEvenU_eq (u : Word) : isEvenU u = decide (u.length % 2 = 0) := by
  unfold isEvenU; rw [unaryDivModU_eq u [true, true] (by decide), sndWord_pairWord]; cases h : u.length % 2 with
  | zero => simp
  | succ m =>
    have := Nat.mod_lt u.length (by decide : 0 < 2); rw [h] at this; obtain rfl : m = 0 := by omega
    simp [List.replicate_succ]

/-- `isEvenU` lies in `CorePolyTimeFn`. -/
theorem core_isEvenU : CorePolyTimeFn (fun u => [isEvenU u]) :=
  core_isNil_of (core_snd_of (core_comp2 core_unaryDivModU core_id (core_const [true, true])))

/-- Unary length count of bits equal to `b` in `[sU.length .. kU.length]` inside `x`. -/
def bitCountBetweenU (x : Word) (b : Bool) (sU kU : Word) : Word :=
  countRangeU x.length fun jU => leU sU jU && leU jU kU && (bitB x jU == b)

/-- `bitCountBetweenU` has length `countBitRange x b s k` when `s ≤ k < x.length`. -/
theorem bitCountBetweenU_length (x : Word) (b : Bool) {s k : Nat} (hsk : s ≤ k) (hk : k < x.length) :
    (bitCountBetweenU x b (List.replicate s true) (List.replicate k true)).length = countBitRange x b s k := by
  unfold bitCountBetweenU; rw [countRangeU_eq_replicate, List.length_replicate]
  have hfin : ∀ (l : List Bool) (a c : Nat), a ≤ c → c < l.length → (Finset.univ.filter fun j : Fin l.length =>
    (leU (List.replicate a true) (List.replicate j.val true) &&
      leU (List.replicate j.val true) (List.replicate c true) &&
      (bitB l (List.replicate j.val true) == b)) = true).card = countBitRange l b a c := fun l => by
    induction l with | nil => intro a c _ hc; simp at hc | cons h t ih =>
      intro a c hac hc
      have hstep : (Finset.univ.filter fun j : Fin (h :: t).length =>
          (leU (List.replicate a true) (List.replicate j.val true) &&
            leU (List.replicate j.val true) (List.replicate c true) &&
            (bitB (h :: t) (List.replicate j.val true) == b)) = true).card = (if a = 0 ∧ h = b then 1 else 0) +
            if c = 0 then 0 else (Finset.univ.filter fun j : Fin t.length =>
              (leU (List.replicate (a - 1) true) (List.replicate j.val true) &&
                leU (List.replicate j.val true) (List.replicate (c - 1) true) &&
                (bitB t (List.replicate j.val true) == b)) = true).card := by
        rw [Finset.card_filter]; simp only [List.length_cons]; rw [Fin.sum_univ_succ, Finset.card_filter]
        simp only [Fin.val_zero, Fin.val_succ, leU_eq_decide, List.length_replicate, bitB_replicate,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; congr 1
        · cases a <;> cases h <;> cases b <;> simp
        · cases c with | zero => simp only [↓reduceIte]; exact Finset.sum_eq_zero fun j _ => by simp | succ c' =>
            apply Finset.sum_congr rfl; intro j _
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; cases a <;> simp
      rw [hstep]; cases a with
      | zero => cases c with | zero => cases h <;> cases b <;> simp [countBitRange] | succ c' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.zero_sub, Nat.add_sub_cancel]
          rw [ih 0 c' (Nat.zero_le c') (by simp at hc; omega)]
          simp only [countBitRange, List.take_succ_cons, List.drop_zero, List.count_cons, beq_iff_eq]
          cases h <;> cases b <;> simp <;> omega
      | succ a' => cases c with | zero => omega | succ c' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rw [ih a' c' (by omega) (by simp at hc; omega)]
          simp only [countBitRange, List.take_succ_cons, List.drop_succ_cons, false_and, ↓reduceIte, Nat.zero_add]
  exact hfin x s k hsk hk

/-- `bitCountBetweenU` lies in `CorePolyTimeFn` for fixed bit `b`. -/
theorem core_bitCountBetweenU (b : Bool) :
    CorePolyTimeFn (fun z => bitCountBetweenU (fstWord z) b (fstWord (sndWord z)) (sndWord (sndWord z))) := by
  let xF := core_fst_of core_fst; let sF := core_fst_of (core_snd_of core_fst)
  let kF := core_snd_of (core_snd_of core_fst); let jF := core_snd
  have hbp : CorePolyTimeFn (fun p => [leU (fstWord (sndWord (fstWord p))) (sndWord p) &&
      leU (sndWord p) (sndWord (sndWord (fstWord p))) && (bitB (fstWord (fstWord p)) (sndWord p) == b)]) :=
    (core_iteBool (core_comp2_bool core_leU sF jF) (core_iteBool (core_comp2_bool core_leU jF kF)
      (core_iteBool (core_comp2_bool core_bitB xF jF) (core_const [b]) (core_const [!b])) (core_const [false]))
      (core_const [false])).of_eq fun p => by
      cases leU (fstWord (sndWord (fstWord p))) (sndWord p) <;>
        cases leU (sndWord p) (sndWord (sndWord (fstWord p))) <;> cases bitB (fstWord (fstWord p)) (sndWord p) <;>
        cases b <;> rfl
  exact core_countRangeU core_fst hbp

/-- Unary predicate checking whether `(sU.length, eU.length)` is a Dyck witness covering `iU.length`. -/
def isDyckPairU (x iU sU eU : Word) : Bool :=
  let lenU := true :: dropU sU eU; let ones := bitCountBetweenU x true sU eU; let half := halveW lenU
  leU sU iU && leU iU eU && ltU sU eU && ltU eU x && isEvenU lenU && leU ones half && leU half ones &&
    forAllRange x.length fun kU =>
      !(leU sU kU && leU kU eU) || leU (bitCountBetweenU x false sU kU) (bitCountBetweenU x true sU kU)

/-- Exact specification of `isDyckPairU` on unary indices. -/
theorem isDyckPairU_eq_true_iff (x : Word) (i s e : Nat) : isDyckPairU x (List.replicate i true)
    (List.replicate s true) (List.replicate e true) = true ↔ s ≤ i ∧ i ≤ e ∧ IsDyckInterval x s e := by
  unfold isDyckPairU
  simp only [Bool.and_eq_true, leU_eq_decide, ltU_eq_decide, List.length_replicate, List.length_cons, dropU_eq_drop,
    List.length_drop, isEvenU_eq, halveW_eq_replicate, forAllRange_eq_true_iff, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_false_imp]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hsi, hie⟩, hse⟩, hex⟩, heven⟩, hol⟩, hlo⟩, hpref⟩
    have hones := bitCountBetweenU_length x true (le_of_lt hse) hex
    have htot := countBitRange_true_add_false x s e (le_of_lt hse) hex
    have hon : countBitRange x true s e = (e + 1 - s) / 2 := (by rw [hones] at hol hlo; omega)
    refine ⟨hsi, hie, hse, hex, by omega, fun k hsk hke => ?_⟩; have hpk := hpref k (by omega)
    rw [bitCountBetweenU_length x false hsk (by omega), bitCountBetweenU_length x true hsk (by omega)] at hpk
    exact hpk.resolve_left (fun h => h hsk hke)
  · rintro ⟨hsi, hie, hse, hex, hdy⟩
    have hones := bitCountBetweenU_length x true (le_of_lt hse) hex
    have htot := countBitRange_true_add_false x s e (le_of_lt hse) hex
    have hev : (e - s + 1) % 2 = 0 := (by have := hdy.1; omega)
    refine ⟨⟨⟨⟨⟨⟨⟨hsi, hie⟩, hse⟩, hex⟩, hev⟩, by rw [hones]; have := hdy.1; omega⟩,
      by rw [hones]; have := hdy.1; omega⟩, fun k hkx => ?_⟩
    by_cases hsk : s ≤ k
    · by_cases hke : k ≤ e
      · refine Or.inr ?_; rw [bitCountBetweenU_length x false hsk hkx, bitCountBetweenU_length x true hsk hkx]
        exact hdy.2 k hsk hke
      · exact Or.inl (fun _ => hke)
    · exact Or.inl (fun h => absurd h hsk)

/-- `isDyckPairU` lies in `CorePolyTimeFn`. -/
theorem core_isDyckPairU : CorePolyTimeFn (fun z =>
    [isDyckPairU (fstWord (fstWord z)) (sndWord (fstWord z)) (fstWord (sndWord z)) (sndWord (sndWord z))]) := by
  let xF := core_fst_of core_fst; let iF := core_snd_of core_fst
  let sF := core_fst_of core_snd; let eF := core_snd_of core_snd
  have hlenU := core_consBit_of (core_comp2 core_dropU sF eF) true
  have hones := core_comp (core_bitCountBetweenU true) (core_pair xF (core_pair sF eF))
  have hhalf := core_comp core_halveW hlenU; have heven := core_comp core_isEvenU hlenU
  let Ppref : Word → Word → Bool := fun z kU => !(leU (fstWord (sndWord z)) kU && leU kU (sndWord (sndWord z))) ||
    leU (bitCountBetweenU (fstWord (fstWord z)) false (fstWord (sndWord z)) kU)
      (bitCountBetweenU (fstWord (fstWord z)) true (fstWord (sndWord z)) kU)
  have hprefCond : CorePolyTimeFn (fun q => [Ppref (fstWord q) (sndWord q)]) := by
    let zq := core_fst; let kq := core_snd; let xq := core_fst_of (core_fst_of zq)
    let sq := core_fst_of (core_snd_of zq); let eq := core_snd_of (core_snd_of zq)
    have hle01 := core_comp2_bool core_leU (core_comp (core_bitCountBetweenU false) (core_pair xq (core_pair sq kq)))
      (core_comp (core_bitCountBetweenU true) (core_pair xq (core_pair sq kq)))
    exact (core_iteBool (core_comp2_bool core_leU sq kq) (core_iteBool (core_comp2_bool core_leU kq eq) hle01
      (core_const [true])) (core_const [true])).of_eq fun q => by
      dsimp only [Ppref]; simp only [fstWord_pairWord, sndWord_pairWord]
      cases leU (fstWord (sndWord (fstWord q))) (sndWord q) <;>
        cases leU (sndWord q) (sndWord (sndWord (fstWord q))) <;>
        cases leU (bitCountBetweenU (fstWord (fstWord (fstWord q))) false (fstWord (sndWord (fstWord q))) (sndWord q))
          (bitCountBetweenU (fstWord (fstWord (fstWord q))) true (fstWord (sndWord (fstWord q))) (sndWord q)) <;> rfl
  have hpref := core_forAllRange (P := Ppref) xF hprefCond
  exact (core_iteBool (core_comp2_bool core_leU sF iF) (core_iteBool (core_comp2_bool core_leU iF eF)
    (core_iteBool (core_comp2_bool core_ltU sF eF) (core_iteBool (core_comp2_bool core_ltU eF xF) (core_iteBool heven
      (core_iteBool (core_comp2_bool core_leU hones hhalf) (core_iteBool (core_comp2_bool core_leU hhalf hones) hpref
        (core_const [false])) (core_const [false])) (core_const [false])) (core_const [false])) (core_const [false]))
    (core_const [false])) (core_const [false])).of_eq fun z => by
      dsimp only [isDyckPairU, Ppref]; simp only [fstWord_pairWord, sndWord_pairWord]
      cases leU (fstWord (sndWord z)) (sndWord (fstWord z)) <;>
        cases leU (sndWord (fstWord z)) (sndWord (sndWord z)) <;>
        cases ltU (fstWord (sndWord z)) (sndWord (sndWord z)) <;>
        cases ltU (sndWord (sndWord z)) (fstWord (fstWord z)) <;> cases isEvenU (true :: dropU (fstWord (sndWord z))
          (sndWord (sndWord z))) <;> cases leU (bitCountBetweenU (fstWord (fstWord z)) true (fstWord (sndWord z))
          (sndWord (sndWord z))) (halveW (true :: dropU (fstWord (sndWord z)) (sndWord (sndWord z)))) <;>
        cases leU (halveW (true :: dropU (fstWord (sndWord z)) (sndWord (sndWord z))))
          (bitCountBetweenU (fstWord (fstWord z)) true (fstWord (sndWord z)) (sndWord (sndWord z))) <;> rfl

/-- Unary-indexed Boolean decision procedure for `isDtkMarkedDyck x iU.length`. -/
def isDtkMarkedDyckU (x iU : Word) : Bool :=
  !(forAllRange x.length fun sU => forAllRange x.length fun eU => !(isDyckPairU x iU sU eU))

/-- Exact equivalence `isDtkMarkedDyckU x (List.replicate i true) = isDtkMarkedDyck x i`. -/
theorem isDtkMarkedDyckU_eq (x : Word) (i : Nat) :
    isDtkMarkedDyckU x (List.replicate i true) = isDtkMarkedDyck x i := by
  unfold isDtkMarkedDyckU; rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff, isDtkMarkedDyck_eq_true_iff]
  simp only [ne_eq, forAllRange_eq_true_iff, Bool.not_eq_true', Bool.eq_false_iff,
    not_forall, Classical.not_not, isDyckPairU_eq_true_iff]
  exact ⟨fun ⟨s, _, e, _, h⟩ => ⟨s, e, h⟩,
    fun ⟨s, e, h⟩ => ⟨s, by have := h.2.2.1; have := h.2.2.2.1; omega, e, h.2.2.2.1, h⟩⟩

/-- `isDtkMarkedDyckU` lies in `CorePolyTimeBool2` (and hence `BMPolyTimeFn`). -/
theorem core_isDtkMarkedDyckU : CorePolyTimeBool2 isDtkMarkedDyckU := by
  let Pe : Word → Word → Bool := fun q eU => !(isDyckPairU (fstWord (fstWord q)) (sndWord (fstWord q)) (sndWord q) eU)
  let Ps : Word → Word → Bool := fun z sU =>
    forAllRange (fstWord z).length fun eU => !(isDyckPairU (fstWord z) (sndWord z) sU eU)
  have hdp : CorePolyTimeFn (fun p => [isDyckPairU (fstWord (fstWord (fstWord p)))
      (sndWord (fstWord (fstWord p))) (sndWord (fstWord p)) (sndWord p)]) :=
    (core_comp core_isDyckPairU (core_pair (core_fst_of core_fst)
      (core_pair (core_snd_of core_fst) core_snd))).of_eq fun p => by
        simp only [fstWord_pairWord, sndWord_pairWord]
  have hinner : CorePolyTimeFn (fun q => [Ps (fstWord q) (sndWord q)]) :=
    (core_forAllRange (P := Pe) (core_fst_of core_fst)
      ((core_iteBool hdp (core_const [false]) (core_const [true])).of_eq fun p => by
        dsimp only [Pe]; cases isDyckPairU (fstWord (fstWord (fstWord p)))
          (sndWord (fstWord (fstWord p))) (sndWord (fstWord p)) (sndWord p) <;> rfl)).of_eq fun _ => rfl
  exact (core_iteBool (core_forAllRange (P := Ps) core_fst hinner) (core_const [false]) (core_const [true])).of_eq
    fun z => by unfold isDtkMarkedDyckU Ps; cases forAllRange (fstWord z).length _ <;> rfl

/-- Uniform clocked `Type 0` `BinaryMachine` evaluator for `isDtkMarkedDyck`. -/
theorem bmPolyTimeFn_isDtkMarkedDyck : BMPolyTimeFn (fun z => [isDtkMarkedDyck (fstWord z) (sndWord z).length]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp <| core_isDtkMarkedDyckU.of_eq fun z => by
    rw [show isDtkMarkedDyckU (fstWord z) (sndWord z) = isDtkMarkedDyckU (fstWord z)
        (List.replicate (sndWord z).length true) by
      unfold isDtkMarkedDyckU; congr 2; ext sU; congr 1; ext eU; congr 1; unfold isDyckPairU; simp [leU_eq_decide],
      isDtkMarkedDyckU_eq]

/-- Unary count of unmarked zeros in `dtkMark x`. -/
def unmarkedFalseU (x : Word) : Word := countRangeU x.length fun kU => !isDtkMarkedDyckU x kU && !(bitB x kU)

/-- Unary count of unmarked ones in `dtkMark x`. -/
def unmarkedTrueU (x : Word) : Word := countRangeU x.length fun kU => !isDtkMarkedDyckU x kU && bitB x kU

/-- Exact length of `unmarkedFalseU x` and `unmarkedTrueU x`. -/
theorem unmarkedCountsU_eq (x : Word) : unmarkedFalseU x = List.replicate (countUnmarked (dtkMark x) false)
    true ∧ unmarkedTrueU x = List.replicate (countUnmarked (dtkMark x) true) true := by
  let df : MarkedBit := { bit := false, marked := false }
  have hcount : ∀ (t : List MarkedBit) (y : List Bool) (tgt : Bool) (hy : t.length = y.length),
      t.map MarkedBit.bit = y → (Finset.univ.filter fun k : Fin y.length =>
        !(t.getD k.val df).marked && (y.getD k.val false == tgt) = true).card = countUnmarked t tgt := fun t => by
    induction t with
    | nil => intro y tgt hy _; cases y with | nil => rfl | cons _ _ => simp at hy
    | cons m ms ih =>
      intro y tgt hy hm; cases y with | nil => simp at hy | cons b bs =>
        have hbm : m.bit = b := (by simp at hm; exact hm.1)
        have ih' := ih bs tgt (by simp at hy; omega) (by simp at hm; exact hm.2)
        rw [Finset.card_filter, List.length_cons, Fin.sum_univ_succ]; rw [Finset.card_filter] at ih'
        have hunm : unmarkedBits (m :: ms) = if m.marked then unmarkedBits ms else m.bit :: unmarkedBits ms := by
          cases hm_m : m.marked <;> simp [unmarkedBits, hm_m]
        unfold countUnmarked at ih' ⊢
        simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ] at ih' ⊢
        rw [ih', hunm]; cases m.marked <;> cases b <;> cases tgt <;> simp [hbm] <;> try omega
  have hm_eq : ∀ k : Fin x.length,
      isDtkMarkedDyckU x (List.replicate k.val true) = ((dtkMark x).getD k.val df).marked := fun k => by
    rw [isDtkMarkedDyckU_eq, list_getD_of_lt (dtkMark x) (by simp [dtkMark_length, k.isLt]),
      dtkMark_isMarked_eq_isDtkMarkedDyck x (by omega)]
  have hcm := hcount (dtkMark x) x; refine ⟨?_, ?_⟩ <;>
  · first | unfold unmarkedFalseU | unfold unmarkedTrueU
    rw [countRangeU_eq_replicate, ← hcm _ (by simp [dtkMark_length]) (markedBits_dtkMark x)]
    congr 1; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm_eq k, bitB_replicate,
      list_getD_of_lt x k.isLt]
    cases ((dtkMark x).getD k.val df).marked <;> cases x[k.val] <;> simp

/-- Exact length of `unmarkedFalseU x` and `unmarkedTrueU x`. -/
theorem unmarkedCountsU_length (x : Word) : (unmarkedFalseU x).length = countUnmarked (dtkMark x) false ∧
    (unmarkedTrueU x).length = countUnmarked (dtkMark x) true :=
  ⟨by rw [(unmarkedCountsU_eq x).1, List.length_replicate], by rw [(unmarkedCountsU_eq x).2, List.length_replicate]⟩

/-- `unmarkedFalseU` lies in `CorePolyTimeFn`. -/
theorem core_unmarkedFalseU : CorePolyTimeFn unmarkedFalseU :=
  core_countRangeU core_id <| (core_iteBool core_isDtkMarkedDyckU (core_const [false])
    (core_iteBool (core_comp2_bool core_bitB core_fst core_snd) (core_const [false]) (core_const [true]))).of_eq
    fun z => by cases isDtkMarkedDyckU (fstWord z) (sndWord z) <;> cases bitB (fstWord z) (sndWord z) <;> rfl

/-- `unmarkedTrueU` lies in `CorePolyTimeFn`. -/
theorem core_unmarkedTrueU : CorePolyTimeFn unmarkedTrueU :=
  core_countRangeU core_id <| (core_iteBool core_isDtkMarkedDyckU (core_const [false])
    (core_comp2_bool core_bitB core_fst core_snd)).of_eq fun z => by
      cases isDtkMarkedDyckU (fstWord z) (sndWord z) <;> rfl

/-- Uniform unmarked-threshold bit replacer over `y`: keeps marked positions of `dtkMark y` and sets
unmarked positions with rank `r` to `decide (threshU.length ≤ r)`. -/
def replaceThresholdLoop (y threshU : Word) : Word :=
  reverseW <| forRange y.length [] fun jU acc => (if isDtkMarkedDyckU y jU then bitB y jU
    else leU threshU (countRangeU jU.length fun kU => !isDtkMarkedDyckU y kU)) :: acc

/-- Exact equivalence of `replaceThresholdLoop` with `markedBits (replaceUnmarked (dtkMark y) (0^p ++ 1^q))`. -/
theorem replaceThresholdLoop_eq (y : Word) (p q : Nat) (hpq : unmarkedCount (dtkMark y) ≤ p + q) :
    replaceThresholdLoop y (List.replicate p true) =
      markedBits (replaceUnmarked (dtkMark y) (List.replicate p false ++ List.replicate q true)) := by
  let bitAt : Word → Bool := fun jU => if isDtkMarkedDyckU y jU then bitB y jU
    else leU (List.replicate p true) (countRangeU jU.length fun kU => !isDtkMarkedDyckU y kU)
  have haux : ∀ (r k : Nat) (acc : Word), k + r = y.length →
      forRangeAux r k acc (fun jU s => bitAt jU :: s) =
        ((List.range r).map (fun t => bitAt (List.replicate (k + t) true))).reverse ++ acc := fun r => by
    induction r with | zero => intro k acc _; simp [forRangeAux] | succ r ih =>
      intro k acc hkr; simp only [forRangeAux, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.reverse_cons, List.append_assoc]; rw [ih (k + 1) (bitAt (List.replicate k true) :: acc) (by omega)]
      simp [Function.comp_def, show ∀ t, k + 1 + t = k + (t + 1) by intro t; omega]
  have hrev : replaceThresholdLoop y (List.replicate p true) =
      (List.range y.length).map (fun j => bitAt (List.replicate j true)) := by
    unfold replaceThresholdLoop
    rw [reverseW_eq, show (forRange y.length [] fun jU acc => _) = forRangeAux y.length 0 [] (fun jU s =>
        bitAt jU :: s) from rfl, haux y.length 0 [] (Nat.zero_add _), List.append_nil, List.reverse_reverse]
    simp
  rw [hrev]; apply List.ext_getElem (by simp [markedBits, dtkMark_length]); intro j hj1 _
  have hjy : j < y.length := (by simpa using hj1); have hjt : j < (dtkMark y).length := by simp [dtkMark_length, hjy]
  rw [List.getElem_map, List.getElem_range, getElem_markedBits_replaceUnmarked_threshold (dtkMark y) p q hpq j hjt]
  dsimp only [bitAt]
  rw [isDtkMarkedDyckU_eq, dtkMark_isMarked_eq_isDtkMarkedDyck y (by omega), bitB_replicate, list_getD_of_lt y hjy,
    leU_eq_decide, List.length_replicate, countRangeU_eq_replicate, List.length_replicate]
  have hrank : (Finset.univ.filter fun k : Fin j => (!isDtkMarkedDyckU y (List.replicate k.val true)) = true).card =
      (((dtkMark y).take j).filter (fun m => !m.marked)).length := by
    have htake : ∀ (t : List MarkedBit) (m : Nat), m ≤ t.length → ((t.take m).filter (fun b => !b.marked)).length =
        (Finset.univ.filter fun k : Fin m =>
          (!(t.getD k.val { bit := false, marked := false }).marked) = true).card := fun t => by
      induction t with
      | nil => intro m hm; simp only [List.length_nil, Nat.le_zero] at hm; subst hm; simp
      | cons hd tl ih =>
        intro m hm; cases m with | zero => simp | succ m' =>
          have ih' := ih m' (by simp at hm; omega)
          rw [Finset.card_filter, Fin.sum_univ_succ, List.take_succ_cons, List.filter_cons]
          simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
            Finset.card_filter] at ih' ⊢; rw [← ih']; (cases hd.marked <;> simp); omega
    rw [htake (dtkMark y) j (le_of_lt hjt)]; congr 1; ext k; have hk_lt := Nat.lt_trans k.isLt hjy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isDtkMarkedDyckU_eq, list_getD_of_lt (dtkMark y) (by simp [dtkMark_length, hk_lt]),
      dtkMark_isMarked_eq_isDtkMarkedDyck y hk_lt]
  have hbit_j := dtkMark_getElem_bit y hjy hjt
  cases isDtkMarkedDyck y j
  · simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; congr 1
    have hj_eq : (List.replicate j true).length = j := List.length_replicate
    exact (Finset.card_bij (fun i _ => ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hj_eq⟩)
      (fun _ hi => by simpa using hi) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun k hk => ⟨⟨k.val, Nat.lt_of_lt_of_eq k.isLt hj_eq.symm⟩, by simpa using hk, rfl⟩)).trans hrank
  · simp only [↓reduceIte, hbit_j]

/-- `replaceThresholdLoop` lies in `CorePolyTimeFn2`. -/
theorem core_replaceThresholdLoop : CorePolyTimeFn2 replaceThresholdLoop := by
  let PnotMark : Word → Word → Bool := fun z kU => !isDtkMarkedDyckU (fstWord (fstWord z)) kU
  have hnotMark : CorePolyTimeFn (fun z => [!isDtkMarkedDyckU (fstWord z) (sndWord z)]) :=
    (core_iteBool core_isDtkMarkedDyckU (core_const [false]) (core_const [true])).of_eq fun z => by
      cases isDtkMarkedDyckU (fstWord z) (sndWord z) <;> rfl
  have hnotMarkQ : CorePolyTimeFn (fun p => [PnotMark (fstWord p) (sndWord p)]) :=
    (core_comp hnotMark (core_pair (core_fst_of (core_fst_of core_fst)) core_snd)).of_eq fun p => by
      dsimp only [PnotMark]; simp only [fstWord_pairWord, sndWord_pairWord]
  have hrank : CorePolyTimeFn (fun q =>
      countRangeU (fstWord (sndWord q)).length fun kU => !isDtkMarkedDyckU (fstWord (fstWord q)) kU) :=
    core_countRangeU (P := PnotMark) (core_fst_of core_snd) hnotMarkQ
  have hm : CorePolyTimeFn (fun q => [isDtkMarkedDyckU (fstWord (fstWord q)) (fstWord (sndWord q))]) :=
    (core_comp core_isDtkMarkedDyckU (core_pair (core_fst_of core_fst) (core_fst_of core_snd))).of_eq fun q => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hbit : CorePolyTimeFn (fun q => [if isDtkMarkedDyckU (fstWord (fstWord q)) (fstWord (sndWord q))
        then bitB (fstWord (fstWord q)) (fstWord (sndWord q)) else leU (sndWord (fstWord q))
          (countRangeU (fstWord (sndWord q)).length fun kU => !isDtkMarkedDyckU (fstWord (fstWord q)) kU)]) :=
    (core_iteBool hm (core_comp2_bool core_bitB (core_fst_of core_fst) (core_fst_of core_snd))
      (core_comp2_bool core_leU (core_snd_of core_fst) hrank)).of_eq fun q => by
        cases isDtkMarkedDyckU (fstWord (fstWord q)) (fstWord (sndWord q)) <;> rfl
  have hbody : CorePolyTimeFn (fun q => (if isDtkMarkedDyckU (fstWord (fstWord q)) (fstWord (sndWord q))
        then bitB (fstWord (fstWord q)) (fstWord (sndWord q)) else leU (sndWord (fstWord q))
          (countRangeU (fstWord (sndWord q)).length fun kU => !isDtkMarkedDyckU (fstWord (fstWord q)) kU)) ::
        sndWord (sndWord q)) :=
    (core_iteBool hbit (core_consBit_of (core_snd_of core_snd) true)
      (core_consBit_of (core_snd_of core_snd) false)).of_eq fun q => by
        cases isDtkMarkedDyckU (fstWord (fstWord q)) (fstWord (sndWord q)) <;>
          cases bitB (fstWord (fstWord q)) (fstWord (sndWord q)) <;> cases leU (sndWord (fstWord q))
            (countRangeU (fstWord (sndWord q)).length fun kU => !isDtkMarkedDyckU (fstWord (fstWord q)) kU) <;> rfl
  exact core_comp core_reverseW <| core_forRange core_fst (core_const []) hbody (fun _ k acc => acc.length ≤ k) 1 1
    (fun _ => Nat.le_refl _) (fun _ _ _ _ _ => by simp; omega)
    (fun z _ _ _ _ => by have := fstWord_length_le z; rw [Nat.one_mul, Nat.pow_one]; omega)

/-- **`Prop 1.5` (Uniformity of `ψ`):** `bcsPsiList` lies in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_bcsPsiList : BMPolyTimeFn bcsPsiList := by
  refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_; have ha := core_unmarkedFalseU
  exact (core_append (core_comp2 core_replaceThresholdLoop core_id (core_comp core_halveW ha))
    (core_comp core_isEvenU ha)).of_eq fun x => by
    have hab : unmarkedCount (dtkMark x) ≤ countUnmarked (dtkMark x) false / 2 + (countUnmarked (dtkMark x) false -
        countUnmarked (dtkMark x) false / 2 + countUnmarked (dtkMark x) true) :=
      (by have := countUnmarked_add (dtkMark x); omega)
    dsimp only [bcsPsiList]; rw [(unmarkedCountsU_eq x).1, halveW_eq_replicate, List.length_replicate, isEvenU_eq,
      List.length_replicate, replaceThresholdLoop_eq x _ _ hab]

/-- **`Prop 1.5` (Uniformity of `ψ⁻¹`):** `bcsPsiInvList` lies in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_bcsPsiInvList : BMPolyTimeFn bcsPsiInvList := by
  refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
  have hy := core_dropLastW; have ha' := core_comp core_unmarkedFalseU hy; have hzlast := core_headBit_of core_reverseW
  have hthresh := core_append (core_append ha' ha')
    (core_iteBool (core_eq hzlast (core_const [true])) (core_const []) (core_const [true]))
  exact (core_iteBool core_isNil (core_const []) (core_comp2 core_replaceThresholdLoop hy hthresh)).of_eq fun z => by
    cases z with | nil => rfl | cons c cs =>
      set z' := c :: cs; have hne : z' ≠ [] := (by simp [z'])
      have hab : unmarkedCount (dtkMark z'.dropLast) ≤ (2 * countUnmarked (dtkMark z'.dropLast) false +
          (if z'.getLast hne then 0 else 1)) + (countUnmarked (dtkMark z'.dropLast) true -
            (countUnmarked (dtkMark z'.dropLast) false + (if z'.getLast hne then 0 else 1))) :=
        (by have := countUnmarked_add (dtkMark z'.dropLast); omega)
      change (if z'.isEmpty then [] else replaceThresholdLoop (dropLastW z') _) = bcsPsiInvList z'
      have hne_emp : z'.isEmpty = false := (by simp [z']); rw [hne_emp]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hinv_eq : replaceThresholdLoop z'.dropLast (List.replicate
          (2 * countUnmarked (dtkMark z'.dropLast) false + if z'.getLast hne then 0 else 1) true) =
          bcsPsiInvList z' := by
        rw [replaceThresholdLoop_eq z'.dropLast _ _ hab]; simp [bcsPsiInvList, hne, bcsPsiInvBody]
      rw [← hinv_eq]; refine congrArg₂ replaceThresholdLoop (dropLastW_eq z') ?_
      rw [dropLastW_eq, (unmarkedCountsU_eq z'.dropLast).1, reverseW_eq, show z'.reverse = z'.getLast hne ::
          z'.dropLast.reverse by conv_lhs => rw [← List.dropLast_append_getLast hne]; rw [List.reverse_append]; simp]
      cases hzl : z'.getLast hne <;> [simp only [Bool.false_eq_true, ↓reduceIte]; simp only [↓reduceIte]] <;>
        [apply List.ext_getElem (by simp; omega) (fun i _ _ => by simp [List.getElem_append]);
         apply List.ext_getElem (by simp; omega) (fun i _ _ => by simp)]

/-- **`Prop 1.5` (Uniformity of `φ`):** `bcsPhiList` lies in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_bcsPhiList : BMPolyTimeFn bcsPhiList := by
  refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_; have ha := core_unmarkedFalseU; have hb := core_unmarkedTrueU
  exact (core_iteBool (core_comp2_bool core_leU hb ha) (core_append (core_comp2 core_replaceThresholdLoop core_id hb)
    (core_const [true])) (core_append core_id (core_const [false]))).of_eq fun x => by
    have hab : unmarkedCount (dtkMark x) ≤ countUnmarked (dtkMark x) true + countUnmarked (dtkMark x) false :=
      (by have := countUnmarked_add (dtkMark x); omega)
    dsimp only [bcsPhiList]; rw [(unmarkedCountsU_eq x).1, (unmarkedCountsU_eq x).2, leU_eq_decide,
      List.length_replicate, List.length_replicate]
    by_cases hle : countUnmarked (dtkMark x) true ≤ countUnmarked (dtkMark x) false <;>
      simp [hle, replaceThresholdLoop_eq x _ _ hab]

/-- Self-delimiting unary encoding of a natural number (`k` ones terminated by `false`). -/
def encUnaryDelim (k : Nat) : Word := List.replicate k true ++ [false]

/-- Self-delimiting signed integer encoding (`sign :: encUnaryDelim |z|`). -/
def encIntDelim (z : Int) : Word := decide (0 ≤ z) :: encUnaryDelim z.natAbs

/-- Prefix-delimited list encoding of natural numbers. -/
def encNatListDelim (xs : List Nat) : Word := encUnaryDelim xs.length ++ xs.flatMap encUnaryDelim

/-- Prefix-delimited list encoding of integers. -/
def encIntListDelim (ws : List Int) : Word := encUnaryDelim ws.length ++ ws.flatMap encIntDelim

/-- Canonical self-delimiting binary encoding of a `TC0GateOp`. -/
def encTC0GateDelim : TC0GateOp → Word
  | .const b => [false, false, false, b] | .input idx => [false, false, true] ++ encUnaryDelim idx
  | .neg s => [false, true, false] ++ encUnaryDelim s | .maj srcs => [false, true, true] ++ encNatListDelim srcs
  | .ltf srcs ws th => [true, false, false] ++ encNatListDelim srcs ++ encIntListDelim ws ++ encIntDelim th

/-- Canonical self-delimiting binary encoding of a `TC0Circuit`. -/
def encTC0CircuitU (C : TC0Circuit) : Word :=
  encUnaryDelim C.varCount ++ encUnaryDelim C.output ++ encUnaryDelim C.gates.length ++ C.gates.flatMap encTC0GateDelim

/-- Helper rewriting `forRange m init (fun idx acc => acc ++ f idx.length)` as `init ++ (List.range m).flatMap f`. -/
theorem forRange_append_eq_flatMap (m : Nat) (init : Word) (f : Nat → Word) :
    forRange m init (fun idx acc => acc ++ f idx.length) = init ++ (List.range m).flatMap f := by
  have haux : ∀ (r k : Nat) (acc : Word), forRangeAux r k acc (fun idx s => s ++ f idx.length) =
      acc ++ ((List.range r).map (fun t => k + t)).flatMap f := fun r => by
    induction r with | zero => intro k acc; simp [forRangeAux] | succ r ih =>
      intro k acc; simp only [forRangeAux, List.length_replicate, List.range_succ_eq_map, List.map_cons,
        List.map_map, List.flatMap_cons]; rw [ih (k + 1) (acc ++ f k)]
      simp [Function.comp_def, show ∀ t, k + 1 + t = k + (t + 1) by intro t; omega]
  simpa [forRange] using haux m 0 init

/-- Canonical unary generator `unaryW w = List.replicate w.length true`. -/
def unaryW (w : Word) : Word := forRange w.length [] fun _ acc => true :: acc

/-- `unaryW w = List.replicate w.length true`. -/
theorem unaryW_eq (w : Word) : unaryW w = List.replicate w.length true := by
  have haux : ∀ r k n : Nat,
      forRangeAux r k (List.replicate n true) (fun _ s => true :: s) = List.replicate (n + r) true := fun r => by
    induction r with | zero => intro _ n; simp [forRangeAux] | succ r ih =>
      intro k n; simp only [forRangeAux, ← List.replicate_succ]; rw [ih (k + 1) (n + 1)]; congr 1; omega
  simpa [unaryW, forRange] using haux w.length 0 0

/-- `unaryW` lies in `CorePolyTimeFn`. -/
theorem core_unaryW : CorePolyTimeFn unaryW :=
  core_forRange core_id (core_const []) (core_consBit_of (core_snd_of core_snd) true)
    (fun _ k acc => acc.length ≤ k) 1 1 (fun _ => Nat.le_refl _) (fun _ _ _ _ _ => by simp; omega)
    (fun _ _ _ _ hk => by rw [Nat.one_mul, Nat.pow_one]; omega)

/-- Unary multiplication `mulU a b = List.replicate (a.length * b.length) true`. -/
def mulU (a b : Word) : Word := forRange a.length [] fun _ acc => acc ++ unaryW b

/-- `mulU a b = List.replicate (a.length * b.length) true`. -/
theorem mulU_eq (a b : Word) : mulU a b = List.replicate (a.length * b.length) true := by
  have haux : ∀ (r k : Nat) (acc : Word), forRangeAux r k acc (fun _ s => s ++ List.replicate b.length true) =
      acc ++ List.replicate (r * b.length) true := fun r => by
    induction r with | zero => intro _ acc; simp [forRangeAux] | succ r ih =>
      intro k acc; simp only [forRangeAux, ih (k + 1) _, List.append_assoc, ← List.replicate_add]; congr 2; ring
  unfold mulU; simp_rw [unaryW_eq]; simpa [forRange] using haux a.length 0 []

/-- `mulU` lies in `CorePolyTimeFn2`. -/
theorem core_mulU : CorePolyTimeFn2 mulU :=
  core_forRange core_fst (core_const []) ((core_append (core_snd_of core_snd) (core_comp core_unaryW
    (core_snd_of core_fst))).of_eq fun _ => rfl) (fun z k acc => acc.length ≤ k * (sndWord z).length) 1 2
    (fun _ => Nat.zero_le _) (fun z _ acc hle _ => by
      rw [List.length_append, unaryW_eq, List.length_replicate, Nat.add_mul, Nat.one_mul]; omega)
    (fun z k acc hle hk => calc acc.length ≤ k * (sndWord z).length := hle
      _ ≤ z.length * z.length := Nat.mul_le_mul (le_trans hk (fstWord_length_le z)) (sndWord_length_le z)
      _ ≤ 1 * (z.length + 1) ^ 2 := by rw [Nat.one_mul, Nat.pow_two]; nlinarith)

/-- Boolean conjunction combinator in `CorePolyTimeFn`. -/
theorem core_andBool {p q : Word → Bool} (hp : CorePolyTimeFn (fun z => [p z]))
    (hq : CorePolyTimeFn (fun z => [q z])) : CorePolyTimeFn (fun z => [p z && q z]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun z => by cases p z <;> rfl

/-- Boolean negation combinator in `CorePolyTimeFn`. -/
theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun z => [p z])) :
    CorePolyTimeFn (fun z => [!p z]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun z => by cases p z <;> rfl

/-- Composition wrapper for `isEvenU` in `CorePolyTimeFn`. -/
theorem core_isEvenU_of {g : Word → Word} (hg : CorePolyTimeFn g) : CorePolyTimeFn (fun z => [isEvenU (g z)]) :=
  (core_comp core_isEvenU hg).of_eq fun _ => rfl

/-- `List.flatMap` congruence on list elements. -/
theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with | nil => rfl | cons a _ ih =>
    simp only [List.flatMap_cons]; rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- Universal polynomial-time flat-map loop `(List.range (mFn u).length).flatMap (fun k => f u 1^k)`. -/
theorem core_forRange_append {mFn : Word → Word} {f : Word → Word → Word}
    (hm : CorePolyTimeFn mFn) (hf : CorePolyTimeFn (fun z => f (fstWord z) (sndWord z))) :
    CorePolyTimeFn (fun u => (List.range (mFn u).length).flatMap fun k => f u (List.replicate k true)) := by
  rcases hm with ⟨wm⟩; rcases hf with ⟨wf⟩
  have hm' : CorePolyTimeFn mFn := ⟨wm⟩; have hf' : CorePolyTimeFn (fun z => f (fstWord z) (sndWord z)) := ⟨wf⟩
  let dm := max wm.deg 1; let B := wm.coeff * wf.coeff * (wm.coeff + 4) ^ wf.deg; let K := dm + dm * wf.deg
  let stepF : Word → Word → Word → Word := fun u idx acc => acc ++ f u idx
  have hbody : CorePolyTimeFn (fun p => stepF (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_append (core_snd_of core_snd) (core_comp hf' (core_pair core_fst (core_fst_of core_snd)))).of_eq
      fun p => by dsimp only [stepF]; simp only [fstWord_pairWord, sndWord_pairWord]
  have hm_bd : ∀ u, (mFn u).length ≤ wm.coeff * (u.length + 1) ^ dm := fun u =>
    (wm.toPolyWitness.len_le u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
  have hloop := core_forRange (body := stepF) hm' (core_const []) hbody (fun u k acc => acc.length ≤ k *
    (wf.coeff * ((wm.coeff + 4) * (u.length + 1) ^ dm) ^ wf.deg)) B K (fun _ => Nat.zero_le _) (fun u k acc hle hk => by
      have hud : u.length + 1 ≤ (u.length + 1) ^ dm :=
        (by simpa using Nat.pow_le_pow_right (Nat.succ_pos u.length) (le_max_right wm.deg 1))
      have hpair_le : (pairWord u (List.replicate k true)).length + 1 ≤ (wm.coeff + 4) * (u.length + 1) ^ dm := by
        rw [pairWord_length, List.length_replicate, Nat.add_mul]
        have hk' : k ≤ wm.coeff * (u.length + 1) ^ dm := le_of_lt (lt_of_lt_of_le hk (hm_bd u))
        have : 1 ≤ (u.length + 1) ^ dm := Nat.one_le_pow dm _ (Nat.succ_pos _); nlinarith
      have hf_k : (f u (List.replicate k true)).length ≤
          wf.coeff * ((wm.coeff + 4) * (u.length + 1) ^ dm) ^ wf.deg := by
        have hlen := wf.toPolyWitness.len_le (pairWord u (List.replicate k true))
        simp only [fstWord_pairWord, sndWord_pairWord] at hlen
        exact hlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair_le _))
      dsimp only [stepF]; rw [List.length_append, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hle hf_k)
    (fun u k acc hle hk => calc acc.length ≤ k * (wf.coeff * ((wm.coeff + 4) * (u.length + 1) ^ dm) ^ wf.deg) := hle
      _ ≤ wm.coeff * (u.length + 1) ^ dm * (wf.coeff * ((wm.coeff + 4) * (u.length + 1) ^ dm) ^ wf.deg) :=
        Nat.mul_le_mul_right _ (le_trans hk (hm_bd u))
      _ = B * (u.length + 1) ^ K := by dsimp only [B, K]; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add]; ring)
  have haux : ∀ (u : Word) (r k : Nat) (acc : Word), forRangeAux r k acc (stepF u) =
      acc ++ ((List.range r).map (fun t => k + t)).flatMap (fun m => f u (List.replicate m true)) := fun u r => by
    induction r with | zero => intro k acc; simp [forRangeAux] | succ r ih =>
      intro k acc; simp only [forRangeAux, stepF, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.flatMap_cons]; rw [ih (k + 1) (acc ++ f u (List.replicate k true))]
      simp [Function.comp_def, show ∀ t, k + 1 + t = k + (t + 1) by intro t; omega]
  exact hloop.of_eq fun u => by simpa [forRange] using haux u (mFn u).length 0 []

/-- `(List.replicate m a).flatMap f = (List.range m).flatMap (fun _ => f a)`. -/
theorem flatMap_replicate_eq_range_flatMap {α β : Type} (m : Nat) (a : α) (f : α → List β) :
    (List.replicate m a).flatMap f = (List.range m).flatMap (fun _ => f a) := by
  have hrep : List.replicate m a = (List.range m).map (fun _ => a) := by
    induction m with | zero => rfl | succ m ih => rw [List.replicate_succ', List.range_succ, List.map_append, ih]; rfl
  rw [hrep, List.flatMap_map]

/-- Uniform unary encoding `encUnaryDelimU u = unaryW u ++ [false]`. -/
def encUnaryDelimU (u : Word) : Word := unaryW u ++ [false]

/-- `encUnaryDelimU u = encUnaryDelim u.length`. -/
theorem encUnaryDelimU_eq (u : Word) : encUnaryDelimU u = encUnaryDelim u.length := by
  simp [encUnaryDelimU, encUnaryDelim, unaryW_eq]

/-- `encUnaryDelimU` lies in `CorePolyTimeFn`. -/
theorem core_encUnaryDelimU : CorePolyTimeFn encUnaryDelimU := core_append core_unaryW (core_const [false])

/-- Uniform non-positive integer encoding `-(u.length : Int)`. -/
def encNonPosIntDelimU (u : Word) : Word := if u.isEmpty then [true, false] else false :: unaryW u ++ [false]

/-- `encNonPosIntDelimU u = encIntDelim (-(u.length : Int))`. -/
theorem encNonPosIntDelimU_eq (u : Word) : encNonPosIntDelimU u = encIntDelim (-(u.length : Int)) := by
  cases u with | nil => rfl | cons _ ts =>
    unfold encNonPosIntDelimU encIntDelim encUnaryDelim; rw [List.isEmpty_cons]
    simp only [Bool.false_eq_true, ↓reduceIte, unaryW_eq, List.length_cons]
    have hneg : decide (0 ≤ -((ts.length + 1 : Nat) : Int)) = false := decide_eq_false (by omega)
    have habs : (-((ts.length + 1 : Nat) : Int)).natAbs = ts.length + 1 := (by omega); rw [hneg, habs]; rfl

/-- `encNonPosIntDelimU` lies in `CorePolyTimeFn`. -/
theorem core_encNonPosIntDelimU : CorePolyTimeFn encNonPosIntDelimU :=
  (core_iteBool core_isNil (core_const [true, false])
    (core_consBit_of (core_append core_unaryW (core_const [false])) false)).of_eq fun u => by cases u <;> rfl

/-- Uniform encoding of `1 - (u.length : Int)`. -/
def encOneMinusU (u : Word) : Word :=
  if u.isEmpty then [true, true, false] else if u.tail.isEmpty then [true, false] else false :: unaryW u.tail ++ [false]

/-- `encOneMinusU u = encIntDelim (1 - (u.length : Int))`. -/
theorem encOneMinusU_eq (u : Word) : encOneMinusU u = encIntDelim (1 - (u.length : Int)) := by
  cases u with | nil => rfl | cons _ ts => cases ts with | nil => rfl | cons _ rs =>
    unfold encOneMinusU encIntDelim encUnaryDelim; rw [List.isEmpty_cons, List.tail_cons, List.isEmpty_cons]
    simp only [Bool.false_eq_true, ↓reduceIte, unaryW_eq, List.length_cons]
    have hneg : decide (0 ≤ (1 : Int) - ((rs.length + 2 : Nat) : Int)) = false := decide_eq_false (by omega)
    have habs : ((1 : Int) - ((rs.length + 2 : Nat) : Int)).natAbs = rs.length + 1 := by omega
    rw [hneg, habs]; rfl

/-- `encOneMinusU` lies in `CorePolyTimeFn`. -/
theorem core_encOneMinusU : CorePolyTimeFn encOneMinusU :=
  (core_iteBool core_isNil (core_const [true, true, false]) (core_iteBool (core_isNil_of core_tailW)
    (core_const [true, false]) (core_consBit_of (core_append (core_comp core_unaryW core_tailW)
      (core_const [false])) false))).of_eq fun u => by cases u with | nil => rfl | cons _ ts => cases ts <;> rfl

/-- Uniform encoding of `(List.range mU.length).flatMap (fun t => encUnaryDelim (offU.length + t))`. -/
def encNatRangeFlatU (mU offU : Word) : Word :=
  (List.range mU.length).flatMap fun t => encUnaryDelimU (offU ++ List.replicate t true)

/-- `encNatRangeFlatU` matches `(List.range mU.length).map (fun t => offU.length + t)`. -/
theorem encNatRangeFlatU_eq (mU offU : Word) :
    encNatRangeFlatU mU offU = ((List.range mU.length).map (fun t => offU.length + t)).flatMap encUnaryDelim := by
  unfold encNatRangeFlatU; rw [List.flatMap_map]; congr 1; funext t; simp [encUnaryDelimU_eq]

/-- `encNatRangeFlatU` lies in `CorePolyTimeFn2`. -/
theorem core_encNatRangeFlatU : CorePolyTimeFn2 encNatRangeFlatU :=
  core_forRange_append (f := fun z tU => encUnaryDelimU (sndWord z ++ tU)) core_fst
    (core_comp core_encUnaryDelimU (core_append (core_snd_of core_fst) core_snd))

/-- Uniform encoding of `(List.replicate mU.length elt).flatten`. -/
def encRepFlatU (mU elt : Word) : Word := (List.range mU.length).flatMap fun _ => elt

/-- `encRepFlatU` lies in `CorePolyTimeFn2`. -/
theorem core_encRepFlatU : CorePolyTimeFn2 encRepFlatU :=
  core_forRange_append (f := fun z _ => sndWord z) core_fst (core_snd_of core_fst)

/-- Uniform gate encoding of a single `dyckGeGate` (`sign = true`) or `dyckLeGate` (`sign = false`). -/
def encDyckBoundGateU (sign : Bool) (nU pU : Word) : Word :=
  let dm := unaryDivModU pU nU; let sU := fstWord dm; let kU := sndWord dm
  if !nU.isEmpty && leU sU kU && ltU kU nU then let lenU := true :: dropU sU kU
    let th := if sign then [true] ++ encUnaryDelimU (halveW (true :: lenU)) else encNonPosIntDelimU (halveW lenU)
    [true, false, false] ++ encUnaryDelimU lenU ++ encNatRangeFlatU lenU sU ++ encUnaryDelimU lenU ++
      encRepFlatU lenU (if sign then [true, true, false] else [false, true, false]) ++ th
  else [true, false, false, false, false, true, true, false]

/-- `encDyckBoundGateU sign` matches `encTC0GateDelim` of `dyckGeGate` / `dyckLeGate`. -/
theorem encDyckBoundGateU_eq (sign : Bool) (nU pU : Word) (hp : pU.length < nU.length * nU.length) :
    encDyckBoundGateU sign nU pU = encTC0GateDelim (if sign then
      dyckGeGate nU.length (pU.length / nU.length) (pU.length % nU.length)
      else dyckLeGate nU.length (pU.length / nU.length) (pU.length % nU.length)) := by
  have hn : 0 < nU.length := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hp; omega
  have hne : nU.isEmpty = false := by cases nU with | nil => simp at hn | cons _ _ => rfl
  have hdm := unaryDivModU_eq pU nU hn; unfold encDyckBoundGateU dyckGeGate dyckLeGate; dsimp only
  rw [hdm, fstWord_pairWord, sndWord_pairWord, hne, leU_eq_decide, ltU_eq_decide,
    List.length_replicate, List.length_replicate]
  by_cases hc : pU.length / nU.length ≤ pU.length % nU.length ∧ pU.length % nU.length < nU.length
  · have htrue : (!false && decide (pU.length / nU.length ≤ pU.length % nU.length) &&
        decide (pU.length % nU.length < nU.length)) = true := by simp [hc]
    have hlen_eq : pU.length % nU.length - pU.length / nU.length + 1 =
        pU.length % nU.length + 1 - pU.length / nU.length := by omega
    simp only [htrue, ↓reduceIte]; rw [encNatRangeFlatU_eq]; cases sign
    · simp only [Bool.false_eq_true, ↓reduceIte, hc, and_self, encTC0GateDelim, encNatListDelim, encIntListDelim,
        encRepFlatU, encNonPosIntDelimU_eq, halveW_eq_replicate, encUnaryDelimU_eq, flatMap_replicate_eq_range_flatMap,
        List.length_cons, List.length_replicate, dropU_eq_drop, List.length_drop, List.length_map, List.length_range,
        hlen_eq, List.append_assoc, show encIntDelim (-1) = [false, true, false] from rfl]
    · simp only [↓reduceIte, hc, and_self, encTC0GateDelim, encNatListDelim, encIntListDelim, encRepFlatU,
        halveW_eq_replicate, encUnaryDelimU_eq, flatMap_replicate_eq_range_flatMap, List.length_cons,
        List.length_replicate, dropU_eq_drop, List.length_drop, List.length_map, List.length_range, hlen_eq,
        List.append_assoc, show encIntDelim 1 = [true, true, false] from rfl]
      rw [encIntDelim, decide_eq_true (Int.natCast_nonneg _), Int.natAbs_natCast]; rfl
  · have hfalse : (!false && decide (pU.length / nU.length ≤ pU.length % nU.length) &&
        decide (pU.length % nU.length < nU.length)) = false := Bool.eq_false_iff.mpr fun ht => by
      simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at ht; omega
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    cases sign <;> simp [hc, encTC0GateDelim, encNatListDelim, encIntListDelim, encUnaryDelim, encIntDelim]

/-- `encDyckBoundGateU sign` lies in `CorePolyTimeFn2`. -/
theorem core_encDyckBoundGateU (sign : Bool) : CorePolyTimeFn2 (encDyckBoundGateU sign) := by
  have hdm : CorePolyTimeFn (fun z => unaryDivModU (sndWord z) (fstWord z)) :=
    (core_comp core_unaryDivModU (core_pair core_snd core_fst)).of_eq fun z => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hs := core_fst_of hdm; have hk := core_snd_of hdm; have hn := core_fst
  have hcond := core_andBool (core_andBool (core_notBool (core_isNil_of hn))
    (core_comp2_bool core_leU hs hk)) (core_comp2_bool core_ltU hk hn)
  have hlenU := core_consBit_of (core_comp2 core_dropU hs hk) true
  have hth : CorePolyTimeFn (fun z => if sign then [true] ++ encUnaryDelimU (halveW (true :: (true :: dropU
        (fstWord (unaryDivModU (sndWord z) (fstWord z))) (sndWord (unaryDivModU (sndWord z) (fstWord z))))))
      else encNonPosIntDelimU (halveW (true :: dropU (fstWord (unaryDivModU (sndWord z) (fstWord z)))
        (sndWord (unaryDivModU (sndWord z) (fstWord z)))))) := by
    cases sign
    · exact core_comp core_encNonPosIntDelimU (core_comp core_halveW hlenU)
    · exact core_append (core_const [true]) (core_comp core_encUnaryDelimU (core_comp core_halveW
        (core_consBit_of hlenU true)))
  let wC := core_const (if sign then [true, true, false] else [false, true, false])
  have htrue := core_append (core_append (core_append (core_append (core_append (core_const [true, false, false])
    (core_comp core_encUnaryDelimU hlenU)) (core_comp2 core_encNatRangeFlatU hlenU hs))
    (core_comp core_encUnaryDelimU hlenU)) (core_comp2 core_encRepFlatU hlenU wC)) hth
  exact (core_iteBool hcond htrue (core_const [true, false, false, false, false, true, true, false])).of_eq
    fun _ => rfl

/-- Uniform encoding of `dyckAndGate n (q / nn) ((q % nn) / n) ((q % nn) % n)`. -/
def encAllDyckAndGateU (nU qU : Word) : Word :=
  let nnU := mulU nU nU; let dm1 := unaryDivModU qU nnU; let kU := fstWord dm1; let rU := sndWord dm1
  let dm2 := unaryDivModU rU nU; let sU := fstWord dm2; let eU := sndWord dm2; let lenU := true :: dropU sU eU
  if !nnU.isEmpty && !nU.isEmpty && leU sU kU && leU kU eU && ltU sU eU && ltU eU nU && isEvenU lenU then
    let headSrcU := nU ++ nnU ++ mulU sU nU ++ eU; let baseOffU := nU ++ mulU sU nU ++ sU
    [true, false, false] ++ encUnaryDelimU (true :: lenU) ++ encUnaryDelimU headSrcU ++
      encNatRangeFlatU lenU baseOffU ++ encUnaryDelimU (true :: lenU) ++
      encRepFlatU (true :: lenU) [true, true, false] ++ (true :: encUnaryDelimU (true :: lenU))
  else [true, false, false, false, false, true, true, false]

/-- `encAllDyckAndGateU` matches
`encTC0GateDelim (dyckAndGate n (q / (n*n)) ((q % (n*n)) / n) ((q % (n*n)) % n))`. -/
theorem encAllDyckAndGateU_eq (nU qU : Word) (hq : qU.length < nU.length * (nU.length * nU.length)) :
    encAllDyckAndGateU nU qU = encTC0GateDelim (dyckAndGate nU.length (qU.length / (nU.length * nU.length))
      ((qU.length % (nU.length * nU.length)) / nU.length)
      ((qU.length % (nU.length * nU.length)) % nU.length)) := by
  have hn : 0 < nU.length := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hq; omega
  have hnn : 0 < (mulU nU nU).length := by rw [mulU_eq, List.length_replicate]; exact Nat.mul_pos hn hn
  have hne_n : nU.isEmpty = false := by cases nU with | nil => simp at hn | cons _ _ => rfl
  have hne_nn : (mulU nU nU).isEmpty = false := by cases h : mulU nU nU with | nil => simp [h] at hnn | cons _ _ => rfl
  have hnn_len : (mulU nU nU).length = nU.length * nU.length := by rw [mulU_eq, List.length_replicate]
  have hdm1 := unaryDivModU_eq qU (mulU nU nU) hnn; rw [hnn_len] at hdm1
  have hdm2 := unaryDivModU_eq (List.replicate (qU.length % (nU.length * nU.length)) true) nU hn
  rw [List.length_replicate] at hdm2; unfold encAllDyckAndGateU dyckAndGate; dsimp only
  rw [hdm1, fstWord_pairWord, sndWord_pairWord, hdm2, fstWord_pairWord, sndWord_pairWord, hne_nn, hne_n]
  simp only [leU_eq_decide, ltU_eq_decide, isEvenU_eq, List.length_cons, dropU_eq_drop, List.length_drop,
    List.length_replicate, Bool.not_false, Bool.true_and]
  set k := qU.length / (nU.length * nU.length); set s := (qU.length % (nU.length * nU.length)) / nU.length
  set e := (qU.length % (nU.length * nU.length)) % nU.length
  by_cases hc : s ≤ k ∧ k ≤ e ∧ s < e ∧ e < nU.length ∧ (e + 1 - s) % 2 = 0
  · have htrue : ((((decide (s ≤ k) && decide (k ≤ e)) && decide (s < e)) && decide (e < nU.length)) &&
        decide ((e - s + 1) % 2 = 0)) = true := by simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]; omega
    have hlen_sub : e - s + 1 = e + 1 - s := by omega
    rw [htrue]; simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, and_self, ↓reduceIte]
    have hpos : encIntDelim ((e + 1 - s + 1 : Nat) : Int) = true :: encUnaryDelim (e + 1 - s + 1) := by
      rw [encIntDelim, decide_eq_true (Int.natCast_nonneg _), Int.natAbs_natCast]
    have hm1 : (nU ++ mulU nU nU ++ mulU (List.replicate s true) nU ++ List.replicate e true).length =
        nU.length + nU.length * nU.length + (s * nU.length + e) := by simp [mulU_eq, List.length_replicate]; omega
    have hm2 : (List.range (e + 1 - s)).map (fun t =>
          (nU ++ mulU (List.replicate s true) nU ++ List.replicate s true).length + t) =
        (List.range (e + 1 - s)).map (fun t => nU.length + (s * nU.length + (s + t))) :=
      List.map_congr_left fun t _ => by simp [mulU_eq, List.length_replicate]; omega
    simp only [encTC0GateDelim, encNatListDelim, encIntListDelim, encRepFlatU, encUnaryDelimU_eq,
      encNatRangeFlatU_eq, List.length_cons, List.length_drop, List.length_map, List.length_range,
      List.length_replicate, hm1, hlen_sub, hpos]
    rw [hm2, flatMap_replicate_eq_range_flatMap, List.flatMap_cons, List.flatMap_map,
      show encIntDelim 1 = [true, true, false] from rfl]
    simp only [encUnaryDelim, List.append_assoc, List.cons_append, List.nil_append]
  · have hfalse : ((((decide (s ≤ k) && decide (k ≤ e)) && decide (s < e)) && decide (e < nU.length)) &&
        decide ((e - s + 1) % 2 = 0)) = false := Bool.eq_false_iff.mpr fun ht => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; apply hc
      exact ⟨ht.1.1.1.1, ht.1.1.1.2, ht.1.1.2, ht.1.2, by omega⟩
    rw [hfalse]; simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl

/-- `encAllDyckAndGateU` lies in `CorePolyTimeFn2`. -/
theorem core_encAllDyckAndGateU : CorePolyTimeFn2 encAllDyckAndGateU := by
  have hn := core_fst; have hq := core_snd; have hnn := core_comp2 core_mulU hn hn
  have hdm1 := core_comp2 core_unaryDivModU hq hnn; have hk := core_fst_of hdm1; have hr := core_snd_of hdm1
  have hdm2 := core_comp2 core_unaryDivModU hr hn; have hs := core_fst_of hdm2; have he := core_snd_of hdm2
  have hlenU := core_consBit_of (core_comp2 core_dropU hs he) true
  have hcond := core_andBool (core_andBool (core_andBool (core_andBool (core_andBool (core_andBool (core_notBool
    (core_isNil_of hnn)) (core_notBool (core_isNil_of hn))) (core_comp2_bool core_leU hs hk)) (core_comp2_bool
    core_leU hk he)) (core_comp2_bool core_ltU hs he)) (core_comp2_bool core_ltU he hn)) (core_isEvenU_of hlenU)
  have hheadSrc := core_append (core_append (core_append hn hnn) (core_comp2 core_mulU hs hn)) he
  have hbaseOff := core_append (core_append hn (core_comp2 core_mulU hs hn)) hs
  have hlen1 := core_consBit_of hlenU true
  have htrue := core_append (core_append (core_append (core_append (core_append (core_append (core_const
    [true, false, false]) (core_comp core_encUnaryDelimU hlen1)) (core_comp core_encUnaryDelimU hheadSrc)) (core_comp2
    core_encNatRangeFlatU hlenU hbaseOff)) (core_comp core_encUnaryDelimU hlen1)) (core_comp2 core_encRepFlatU hlen1
    (core_const [true, true, false]))) (core_consBit_of (core_comp core_encUnaryDelimU hlen1) true)
  exact (core_iteBool hcond htrue (core_const [true, false, false, false, false, true, true, false])).of_eq fun _ => rfl

/-- Uniform encoding of `(bcsPsiBaseGates nU.length).flatMap encTC0GateDelim`. -/
def encBcsPsiBaseGatesU (nU : Word) : Word :=
  let nnU := mulU nU nU; let o3U := nU ++ nnU ++ nnU ++ mulU nU nnU
  let inputsE := (List.range nU.length).flatMap fun k => [false, false, true] ++ encUnaryDelimU (List.replicate k true)
  let geE := (List.range nnU.length).flatMap fun p => encDyckBoundGateU true nU (List.replicate p true)
  let leE := (List.range nnU.length).flatMap fun p => encDyckBoundGateU false nU (List.replicate p true)
  let andE := (List.range (mulU nU nnU).length).flatMap fun q => encAllDyckAndGateU nU (List.replicate q true)
  let orE := (List.range nU.length).flatMap fun k => [true, false, false] ++ encUnaryDelimU nnU ++
      encNatRangeFlatU nnU (nU ++ nnU ++ nnU ++ mulU (List.replicate k true) nnU) ++
      encUnaryDelimU nnU ++ encRepFlatU nnU [true, true, false] ++ [true, true, false]
  let unmkE := (List.range nU.length).flatMap fun k =>
    [true, false, false, true, true, false] ++ encUnaryDelimU (o3U ++ List.replicate k true) ++
      encUnaryDelimU (List.replicate k true) ++ [true, true, false, false, true, false, false, true, false, true, false]
  inputsE ++ geE ++ leE ++ andE ++ orE ++ unmkE

/-- Length identities for the uniform `bcsOff3`, `bcsOff4`, and `bcsOff5` offset words. -/
theorem bcsPsiOffU_lengths (nU : Word) :
    let nnU := mulU nU nU; let o3U := nU ++ nnU ++ nnU ++ mulU nU nnU
    o3U.length = bcsOff3 nU.length ∧ (o3U ++ nU).length = bcsOff4 nU.length ∧
      (o3U ++ nU ++ nU).length = bcsOff5 nU.length := by
  have hnn : (mulU nU nU).length = nU.length * nU.length := by rw [mulU_eq, List.length_replicate]
  have hnnn : (mulU nU (mulU nU nU)).length = nU.length * (nU.length * nU.length) := by
    rw [mulU_eq, List.length_replicate, hnn]
  simp [bcsOff3, bcsOff4, bcsOff5, hnn, hnnn]; omega

/-- Associativity-normalized wire-offset identities derived from `bcsPsiOffU_lengths`. -/
theorem bcsPsiOffU_eq (nU : Word) :
    nU.length + ((mulU nU nU).length + ((mulU nU nU).length + (mulU nU (mulU nU nU)).length)) = bcsOff3 nU.length ∧
    nU.length + ((mulU nU nU).length + ((mulU nU nU).length +
      ((mulU nU (mulU nU nU)).length + nU.length))) = bcsOff4 nU.length ∧
    nU.length + ((mulU nU nU).length + ((mulU nU nU).length +
      ((mulU nU (mulU nU nU)).length + (nU.length + nU.length)))) = bcsOff5 nU.length := by
  obtain ⟨h3, h4, h5⟩ := bcsPsiOffU_lengths nU
  exact ⟨by simpa [List.length_append, Nat.add_assoc] using h3,
    by simpa [List.length_append, Nat.add_assoc] using h4, by simpa [List.length_append, Nat.add_assoc] using h5⟩

/-- `encBcsPsiBaseGatesU nU = (bcsPsiBaseGates nU.length).flatMap encTC0GateDelim`. -/
theorem encBcsPsiBaseGatesU_eq (nU : Word) :
    encBcsPsiBaseGatesU nU = (bcsPsiBaseGates nU.length).flatMap encTC0GateDelim := by
  have hnn : (mulU nU nU).length = nU.length * nU.length := by rw [mulU_eq, List.length_replicate]
  have hnnn : (mulU nU (mulU nU nU)).length = nU.length * (nU.length * nU.length) := by
    rw [mulU_eq, List.length_replicate, hnn]
  have ho3 := (bcsPsiOffU_lengths nU).1
  unfold encBcsPsiBaseGatesU bcsPsiBaseGates dyckGeLayer dyckLeLayer allDyckAndLayer allDyckOrLayer unmarkedZeroLayer
  simp only [List.flatMap_append, List.flatMap_map, hnn, hnnn]; congr 1; congr 1; congr 1; congr 1; congr 1
  · congr 1; funext k; simp [encTC0GateDelim, encUnaryDelimU_eq]
  · exact flatMap_congr_mem fun p hp => by
      simpa using encDyckBoundGateU_eq true nU (List.replicate p true) (by simp [List.mem_range.mp hp])
  · exact flatMap_congr_mem fun p hp => by
      simpa using encDyckBoundGateU_eq false nU (List.replicate p true) (by simp [List.mem_range.mp hp])
  · exact flatMap_congr_mem fun q hq => by
      simpa using encAllDyckAndGateU_eq nU (List.replicate q true) (by simp [List.mem_range.mp hq])
  · congr 1; funext k
    have hf : (fun a => encUnaryDelim (nU.length + (nU.length * nU.length + (nU.length * nU.length +
          k * (nU.length * nU.length))) + a)) = (fun a => encUnaryDelim (nU.length +
          2 * (nU.length * nU.length) + k * (nU.length * nU.length) + a)) := funext fun a => by congr 1; omega
    simp only [encTC0GateDelim, encNatListDelim, encIntListDelim, encUnaryDelimU_eq, encNatRangeFlatU_eq,
      encRepFlatU, flatMap_replicate_eq_range_flatMap, List.length_append, mulU_eq, List.length_map, List.length_range,
      List.length_replicate, show encIntDelim 1 = [true, true, false] from rfl, List.append_assoc, List.flatMap_map]
    rw [hf]
  · congr 1; funext k; simp only [encTC0GateDelim, encNatListDelim, encIntListDelim, List.length_cons,
      List.length_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, encUnaryDelimU_eq, List.length_append,
      List.length_replicate, ho3]; rw [show encIntDelim (-1) = [false, true, false] from rfl,
      show encIntDelim 0 = [true, false] from rfl]; simp [encUnaryDelim, List.append_assoc]

/-- `encBcsPsiBaseGatesU` lies in `CorePolyTimeFn`. -/
theorem core_encBcsPsiBaseGatesU : CorePolyTimeFn encBcsPsiBaseGatesU := by
  have hnn := core_comp2 core_mulU core_id core_id; have hnnn := core_comp2 core_mulU core_id hnn
  have ho3 := core_append (core_append (core_append core_id hnn) hnn) hnnn
  have h1 := core_forRange_append (f := fun _ kU => [false, false, true] ++ encUnaryDelimU kU) core_id
    (core_append (core_const [false, false, true]) (core_comp core_encUnaryDelimU core_snd))
  have h2 := core_forRange_append (f := encDyckBoundGateU true) hnn
    (core_comp2 (core_encDyckBoundGateU true) core_fst core_snd)
  have h3 := core_forRange_append (f := encDyckBoundGateU false) hnn
    (core_comp2 (core_encDyckBoundGateU false) core_fst core_snd)
  have h4 := core_forRange_append (f := encAllDyckAndGateU) hnnn (core_comp2 core_encAllDyckAndGateU core_fst core_snd)
  have hnnF := core_comp hnn core_fst
  have h5 := core_forRange_append core_id (f := fun nU kU => [true, false, false] ++ encUnaryDelimU (mulU nU nU) ++
      encNatRangeFlatU (mulU nU nU) (nU ++ mulU nU nU ++ mulU nU nU ++ mulU kU (mulU nU nU)) ++ encUnaryDelimU
      (mulU nU nU) ++ encRepFlatU (mulU nU nU) [true, true, false] ++ [true, true, false]) (core_append (core_append
      (core_append (core_append (core_append (core_const [true, false, false]) (core_comp core_encUnaryDelimU hnnF))
      (core_comp2 core_encNatRangeFlatU hnnF (core_append (core_append (core_append core_fst hnnF) hnnF) (core_comp2
      core_mulU core_snd hnnF)))) (core_comp core_encUnaryDelimU hnnF)) (core_comp2 core_encRepFlatU hnnF (core_const
      [true, true, false]))) (core_const [true, true, false]))
  have h6 := core_forRange_append core_id (f := fun nU kU => [true, false, false, true, true, false] ++
      encUnaryDelimU ((nU ++ mulU nU nU ++ mulU nU nU ++ mulU nU (mulU nU nU)) ++ kU) ++ encUnaryDelimU kU ++
      [true, true, false, false, true, false, false, true, false, true, false]) (core_append (core_append (core_append
      (core_const [true, false, false, true, true, false]) (core_comp core_encUnaryDelimU (core_append (core_comp ho3
      core_fst) core_snd))) (core_comp core_encUnaryDelimU core_snd)) (core_const
      [true, true, false, false, true, false, false, true, false, true, false]))
  exact core_append (core_append (core_append (core_append (core_append h1 h2) h3) h4) h5) h6

/-- Uniform encoding of `(shiftedParityLayer o4U.length nU.length).flatMap encTC0GateDelim`. -/
def encShiftedParityLayerU (o4U nU : Word) : Word :=
  (List.range nU.length).flatMap (fun k =>
    let kU := List.replicate k true; let srcsU := encUnaryDelimU nU ++ encNatRangeFlatU nU o4U
    if isEvenU kU then [true, false, false] ++ srcsU ++ encUnaryDelimU nU ++
      encRepFlatU nU [true, true, false] ++ (true :: encUnaryDelimU (true :: kU))
    else [true, false, false] ++ srcsU ++ encUnaryDelimU nU ++ encRepFlatU nU [false, true, false] ++
      encNonPosIntDelimU kU) ++ (if isEvenU nU then [true, false, false, false, false, true, true, false] else [])

/-- `encShiftedParityLayerU` matches `(shiftedParityLayer o4U.length nU.length).flatMap encTC0GateDelim`. -/
theorem encShiftedParityLayerU_eq (o4U nU : Word) :
    encShiftedParityLayerU o4U nU = (shiftedParityLayer o4U.length nU.length).flatMap encTC0GateDelim := by
  unfold encShiftedParityLayerU shiftedParityLayer; rw [List.flatMap_append, List.flatMap_map, isEvenU_eq]; congr 1
  · congr 1; funext k; simp only [shiftedParitySlice, isEvenU_eq, List.length_replicate]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      have hpos : encIntDelim ((k + 1 : Nat) : Int) = true :: encUnaryDelim (k + 1) := by
        rw [encIntDelim, decide_eq_true (Int.natCast_nonneg _), Int.natAbs_natCast]
      simp only [hk, hk1, decide_true, ↓reduceIte, encTC0GateDelim, encNatListDelim, encIntListDelim, encRepFlatU,
        encUnaryDelimU_eq, encNatRangeFlatU_eq, flatMap_replicate_eq_range_flatMap, List.length_cons, List.length_map,
        List.length_range, List.length_replicate, show encIntDelim 1 = [true, true, false] from rfl, hpos,
        List.append_assoc]
    · have hk1 : (k + 1) % 2 ≠ 1 := by omega
      simp only [hk, hk1, decide_false, Bool.false_eq_true, ↓reduceIte, encTC0GateDelim, encNatListDelim,
        encIntListDelim, encRepFlatU, encUnaryDelimU_eq, encNatRangeFlatU_eq, flatMap_replicate_eq_range_flatMap,
        encNonPosIntDelimU_eq, List.length_map, List.length_range, List.length_replicate,
        show encIntDelim (-1) = [false, true, false] from rfl, List.append_assoc]
  · by_cases h : nU.length % 2 = 0 <;> simp [h, encTC0GateDelim, encNatListDelim, encIntListDelim, encUnaryDelim,
      encIntDelim]

/-- `encShiftedParityLayerU` lies in `CorePolyTimeFn2`. -/
theorem core_encShiftedParityLayerU : CorePolyTimeFn2 encShiftedParityLayerU := by
  let sliceBody : Word → Word → Word := fun p kU =>
    let o4U := fstWord p; let nU := sndWord p; let srcsU := encUnaryDelimU nU ++ encNatRangeFlatU nU o4U
    if isEvenU kU then [true, false, false] ++ srcsU ++ encUnaryDelimU nU ++
      encRepFlatU nU [true, true, false] ++ (true :: encUnaryDelimU (true :: kU))
    else [true, false, false] ++ srcsU ++ encUnaryDelimU nU ++ encRepFlatU nU [false, true, false] ++
        encNonPosIntDelimU kU
  have ho4 := core_fst_of core_fst; have hn := core_snd_of core_fst; have hk := core_snd
  have hsrcs := core_append (core_comp core_encUnaryDelimU hn) (core_comp2 core_encNatRangeFlatU hn ho4)
  have hslice : CorePolyTimeFn (fun q => sliceBody (fstWord q) (sndWord q)) :=
    (core_iteBool (core_isEvenU_of hk) (core_append (core_append (core_append (core_append
      (core_const [true, false, false]) hsrcs) (core_comp core_encUnaryDelimU hn))
      (core_comp2 core_encRepFlatU hn (core_const [true, true, false])))
      (core_consBit_of (core_comp core_encUnaryDelimU (core_consBit_of hk true)) true))
      (core_append (core_append (core_append (core_append (core_const [true, false, false]) hsrcs)
        (core_comp core_encUnaryDelimU hn)) (core_comp2 core_encRepFlatU hn (core_const [false, true, false])))
        (core_comp core_encNonPosIntDelimU hk))).of_eq fun _ => rfl
  exact (core_append (core_forRange_append (f := sliceBody) core_snd hslice) (core_iteBool (core_isEvenU_of core_snd)
    (core_const [true, false, false, false, false, true, true, false]) (core_const []))).of_eq fun z => by
    unfold encShiftedParityLayerU; cases isEvenU (sndWord z) <;> rfl

/-- Shared 4-gate tail encoding for coordinate `ψ` (`a0U = o5U`) and `ψ⁻¹` (`a0U = true :: o5U`). -/
def encBcsPsiTail4U (o3U jU a0U : Word) : Word :=
  ([false, true, false] ++ encUnaryDelimU (o3U ++ jU)) ++ ([true, false, false, true, true, false] ++
    encUnaryDelimU (o3U ++ jU) ++ encUnaryDelimU jU ++
    [true, true, false, true, true, false, true, true, false, true, true, true, false]) ++
    ([true, false, false, true, true, false] ++ encUnaryDelimU (true :: a0U) ++ encUnaryDelimU a0U ++
      [true, true, false, true, true, false, true, true, false, true, true, true, false]) ++
    ([true, false, false, true, true, false] ++ encUnaryDelimU ([true, true] ++ a0U) ++
      encUnaryDelimU ([true, true, true] ++ a0U) ++
      [true, true, false, true, true, false, true, true, false, true, true, false])

/-- `encBcsPsiTail4U` matches the encoded 4-gate `bcsMuxTail` output tail of `ψ` and `ψ⁻¹`. -/
theorem encBcsPsiTail4U_eq (o3U jU a0U : Word) : encBcsPsiTail4U o3U jU a0U =
    (bcsMuxTail (o3U.length + jU.length) jU.length a0U.length).flatMap encTC0GateDelim := by
  have hc13 : ([true, true, false, true, true, false, true, true, false, true, true, true, false] : Word) =
      encIntListDelim [1, 1] ++ encIntDelim 2 := by decide
  have hc12 : ([true, true, false, true, true, false, true, true, false, true, true, false] : Word) =
      encIntListDelim [1, 1] ++ encIntDelim 1 := by decide
  have hp6 : ([true, false, false, true, true, false] : Word) = [true, false, false] ++ encUnaryDelim 2 := by decide
  unfold encBcsPsiTail4U bcsMuxTail; rw [hc13, hc12, hp6]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, encTC0GateDelim, encNatListDelim,
    encUnaryDelimU_eq, List.length_append, List.length_cons, List.length_nil, List.append_assoc,
    show 2 + a0U.length = a0U.length + 2 by omega, show 3 + a0U.length = a0U.length + 3 by omega]

/-- `encBcsPsiTail4U` lies in `CorePolyTimeFn`. -/
theorem core_encBcsPsiTail4U {o3Fn jFn a0Fn : Word → Word} (ho3 : CorePolyTimeFn o3Fn) (hj : CorePolyTimeFn jFn)
    (ha0 : CorePolyTimeFn a0Fn) : CorePolyTimeFn (fun z => encBcsPsiTail4U (o3Fn z) (jFn z) (a0Fn z)) := by
  let c13 := core_const [true, true, false, true, true, false, true, true, false, true, true, true, false]
  let c12 := core_const [true, true, false, true, true, false, true, true, false, true, true, false]
  let p6 := core_const [true, false, false, true, true, false]
  exact core_append (core_append (core_append (core_append (core_const [false, true, false])
      (core_comp core_encUnaryDelimU (core_append ho3 hj)))
    (core_append (core_append (core_append p6 (core_comp core_encUnaryDelimU (core_append ho3 hj)))
      (core_comp core_encUnaryDelimU hj)) c13))
    (core_append (core_append (core_append p6 (core_comp core_encUnaryDelimU (core_consBit_of ha0 true)))
      (core_comp core_encUnaryDelimU ha0)) c13))
    (core_append (core_append (core_append p6 (core_comp core_encUnaryDelimU (core_append (core_const [true, true])
      ha0))) (core_comp core_encUnaryDelimU (core_append (core_const [true, true, true]) ha0))) c12)

/-- Uniform circuit compiler producing `encTC0CircuitU (bcsPsiCoordTC0Circuit n j)` from `(nU, jU)`. -/
def bcsPsiCircuitCompilerU (nU jU : Word) : Word :=
  let nnU := mulU nU nU; let o3U := nU ++ nnU ++ nnU ++ mulU nU nnU
  let o4U := o3U ++ nU; let o5U := o4U ++ nU; let baseE := encBcsPsiBaseGatesU nU; if ltU jU nU then
    let outU := [true, true, true, true] ++ o5U
    let rankE := [true, false, false] ++ encUnaryDelimU (jU ++ nU) ++ encNatRangeFlatU jU o3U ++
      encNatRangeFlatU nU o4U ++ encUnaryDelimU (jU ++ nU) ++ encRepFlatU jU [false, true, true, false] ++
      encRepFlatU nU [false, true, false] ++ (false :: encUnaryDelimU (true :: jU ++ jU))
    encUnaryDelimU nU ++ encUnaryDelimU outU ++ encUnaryDelimU (true :: outU) ++ baseE ++ rankE ++
      encBcsPsiTail4U o3U jU o5U else if leU jU nU then
    let botLenU := if isEvenU nU then true :: nU else nU; let outU := true :: o5U ++ botLenU
    let majE := [false, true, true] ++ encUnaryDelimU botLenU ++ encNatRangeFlatU botLenU o5U
    let negE := [false, true, false] ++ encUnaryDelimU (o5U ++ botLenU)
    encUnaryDelimU nU ++ encUnaryDelimU outU ++ encUnaryDelimU (true :: outU) ++ baseE ++
      encShiftedParityLayerU o4U nU ++ majE ++ negE
  else encUnaryDelimU nU ++ [false, true, false, false, false, false, false]

/-- `bcsPsiCircuitCompilerU nU jU = encTC0CircuitU (bcsPsiCoordTC0Circuit nU.length jU.length)`. -/
theorem bcsPsiCircuitCompilerU_eq (nU jU : Word) :
    bcsPsiCircuitCompilerU nU jU = encTC0CircuitU (bcsPsiCoordTC0Circuit nU.length jU.length) := by
  obtain ⟨ho3, ho4, ho5⟩ := bcsPsiOffU_eq nU
  unfold bcsPsiCircuitCompilerU bcsPsiCoordTC0Circuit; dsimp only; rw [ltU_eq_decide, leU_eq_decide]
  by_cases hlt : jU.length < nU.length
  · have hth : encIntDelim (-(2 * (jU.length : Int) + 1)) = false :: encUnaryDelim (jU.length + 1 + jU.length) := by
      rw [encIntDelim, decide_eq_false (by omega)]; congr 2; omega
    rw [decide_eq_true hlt]; simp only [hlt, ↓reduceIte, encTC0CircuitU, encBcsPsiBaseGatesU_eq, encBcsPsiTail4U_eq,
      encNatRangeFlatU_eq, encUnaryDelimU_eq, encRepFlatU, bcsMuxTail, List.length_append, List.length_cons,
      List.length_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      (bcsPsiBaseGates_lengths nU.length).2.2.2, ho3, ho4, ho5, encTC0GateDelim, encNatListDelim, encIntListDelim,
      List.length_map, List.length_range, List.length_replicate, List.append_assoc, flatMap_replicate_eq_range_flatMap,
      List.flatMap_map, hth, show encIntDelim (-2) = [false, true, true, false] from rfl,
      show encIntDelim (-1) = [false, true, false] from rfl,
      show 0 + 1 + 1 + 1 + 1 + bcsOff5 nU.length = bcsOff5 nU.length + 4 by omega,
      show bcsOff5 nU.length + (0 + 1 + 1 + 1 + 1 + 1) = bcsOff5 nU.length + 4 + 1 by omega]
  · by_cases hle : jU.length ≤ nU.length
    · have heq : jU.length = nU.length := (by omega)
      have hbot : (if isEvenU nU then true :: nU else nU).length = 2 * (nU.length / 2) + 1 := by
        rw [isEvenU_eq]; by_cases h2 : nU.length % 2 = 0 <;> simp [h2] <;> omega
      have hneg_len : nU.length + ((mulU nU nU).length + ((mulU nU nU).length +
          ((mulU nU (mulU nU nU)).length + (nU.length + (nU.length + (2 * (nU.length / 2) + 1)))))) =
          bcsOff5 nU.length + (2 * (nU.length / 2) + 1) := by omega
      rw [decide_eq_false hlt, decide_eq_true hle]; simp only [hlt, ↓reduceIte]
      simp only [heq, Bool.false_eq_true, ↓reduceIte, encTC0CircuitU, encBcsPsiBaseGatesU_eq,
        encShiftedParityLayerU_eq, encNatRangeFlatU_eq, encUnaryDelimU_eq, List.length_append, List.length_cons,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hbot,
        (bcsPsiBaseGates_lengths nU.length).2.2.2, shiftedParityLayer_length, encTC0GateDelim,
        encNatListDelim, List.length_map, List.length_range, List.append_assoc, List.flatMap_map, ho4, ho5, hneg_len,
        encUnaryDelim, show bcsOff5 nU.length + 1 + (2 * (nU.length / 2) + 1) =
          bcsOff5 nU.length + (2 * (nU.length / 2) + 1) + 1 by omega]
      rw [show bcsOff5 nU.length + (2 * (nU.length / 2) + 1) + 1 + 1 =
        bcsOff5 nU.length + (2 * (nU.length / 2) + 1 + ([].length + 1 + 1)) by simp; omega]
    · have hne : jU.length ≠ nU.length := (by omega); rw [decide_eq_false hlt, decide_eq_false hle]
      simp [hlt, hne, encTC0CircuitU, encUnaryDelimU_eq, encTC0GateDelim, encUnaryDelim]

/-- **`Prop 1.5` (Uniform `TC⁰` Compiler for `ψ`):** `bcsPsiCoordTC0Circuit n j` compiler in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_bcsPsiCircuitCompiler :
    BMPolyTimeFn (fun z => encTC0CircuitU (bcsPsiCoordTC0Circuit (fstWord z).length (sndWord z).length)) := by
  refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
  have hn := core_fst; have hj := core_snd; have hnn := core_comp2 core_mulU hn hn
  have ho3 := core_append (core_append (core_append hn hnn) hnn) (core_comp2 core_mulU hn hnn)
  have ho4 := core_append ho3 hn; have ho5 := core_append ho4 hn; have hbase := core_comp core_encBcsPsiBaseGatesU hn
  have hout1 := core_append (core_const [true, true, true, true]) ho5
  have hrank := core_append (core_append (core_append (core_append (core_append (core_append (core_append (core_const
    [true, false, false]) (core_comp core_encUnaryDelimU (core_append hj hn))) (core_comp2
    core_encNatRangeFlatU hj ho3)) (core_comp2 core_encNatRangeFlatU hn ho4)) (core_comp core_encUnaryDelimU
    (core_append hj hn))) (core_comp2 core_encRepFlatU hj (core_const [false, true, true, false]))) (core_comp2
    core_encRepFlatU hn (core_const [false, true, false]))) (core_consBit_of (core_comp core_encUnaryDelimU
    (core_consBit_of (core_append hj hj) true)) false)
  have hbr1 := core_append (core_append (core_append (core_append (core_append (core_comp core_encUnaryDelimU hn)
    (core_comp core_encUnaryDelimU hout1)) (core_comp core_encUnaryDelimU (core_consBit_of hout1 true))) hbase) hrank)
    (core_encBcsPsiTail4U ho3 hj ho5)
  have hbotLen := core_iteBool (core_isEvenU_of hn) (core_consBit_of hn true) hn
  have hout2 := core_consBit_of (core_append ho5 hbotLen) true
  have hbr2 := core_append (core_append (core_append (core_append (core_append (core_append (core_comp
    core_encUnaryDelimU hn) (core_comp core_encUnaryDelimU hout2)) (core_comp core_encUnaryDelimU (core_consBit_of hout2
    true))) hbase) (core_comp2 core_encShiftedParityLayerU ho4 hn)) (core_append (core_append (core_const
    [false, true, true]) (core_comp core_encUnaryDelimU hbotLen)) (core_comp2 core_encNatRangeFlatU hbotLen ho5)))
    (core_append (core_const [false, true, false]) (core_comp core_encUnaryDelimU (core_append ho5 hbotLen)))
  have hbr3 := core_append (core_comp core_encUnaryDelimU hn) (core_const [false, true, false, false, false, false,
    false])
  exact (core_iteBool (core_comp2_bool core_ltU hj hn) hbr1
    (core_iteBool (core_comp2_bool core_leU hj hn) hbr2 hbr3)).of_eq fun z => by
    rw [← bcsPsiCircuitCompilerU_eq]; unfold bcsPsiCircuitCompilerU
    cases ltU (sndWord z) (fstWord z) <;> cases leU (sndWord z) (fstWord z) <;> rfl

/-- Uniform circuit compiler producing `encTC0CircuitU (bcsPsiInvCoordTC0Circuit n j)` from `(nU, jU)`. -/
def bcsPsiInvCircuitCompilerU (nU jU : Word) : Word :=
  let nnU := mulU nU nU; let o3U := nU ++ nnU ++ nnU ++ mulU nU nnU; let o4U := o3U ++ nU; let o5U := o4U ++ nU
  if ltU jU nU then
    let outU := [true, true, true, true, true] ++ o5U; let zLastE := [false, false, true] ++ encUnaryDelimU nU
    let invRankE := [true, false, false] ++ encUnaryDelimU (true :: jU ++ nU) ++
      encNatRangeFlatU jU o3U ++ encNatRangeFlatU nU o4U ++ encUnaryDelimU o5U ++
      encUnaryDelimU (true :: jU ++ nU) ++ encRepFlatU jU [false, true, false] ++
      encRepFlatU nU [false, true, true, false] ++ [true, true, false] ++ encOneMinusU jU
    encUnaryDelimU (true :: nU) ++ encUnaryDelimU outU ++ encUnaryDelimU (true :: outU) ++
      encBcsPsiBaseGatesU nU ++ zLastE ++ invRankE ++ encBcsPsiTail4U o3U jU (true :: o5U)
  else encUnaryDelimU (true :: nU) ++ [false, true, false, false, false, false, false]

/-- `bcsPsiInvCircuitCompilerU nU jU = encTC0CircuitU (bcsPsiInvCoordTC0Circuit nU.length jU.length)`. -/
theorem bcsPsiInvCircuitCompilerU_eq (nU jU : Word) :
    bcsPsiInvCircuitCompilerU nU jU = encTC0CircuitU (bcsPsiInvCoordTC0Circuit nU.length jU.length) := by
  obtain ⟨ho3, ho4, ho5⟩ := bcsPsiOffU_eq nU
  unfold bcsPsiInvCircuitCompilerU bcsPsiInvCoordTC0Circuit; dsimp only; rw [ltU_eq_decide]
  by_cases hlt : jU.length < nU.length
  · rw [decide_eq_true hlt]; simp only [hlt, ↓reduceIte, encTC0CircuitU, encBcsPsiBaseGatesU_eq, encBcsPsiTail4U_eq,
      encNatRangeFlatU_eq, encOneMinusU_eq, encUnaryDelimU_eq, encRepFlatU, bcsMuxTail, List.length_append,
      List.length_cons, List.length_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      (bcsPsiBaseGates_lengths nU.length).2.2.2, ho3, ho4, ho5, encTC0GateDelim, encNatListDelim, encIntListDelim,
      List.length_map, List.length_range, List.length_replicate, List.append_assoc, flatMap_replicate_eq_range_flatMap,
      List.flatMap_map, show encIntDelim 1 = [true, true, false] from rfl, show encIntDelim (-1) = [false, true,
      false] from rfl, show encIntDelim (-2) = [false, true, true, false] from rfl, encUnaryDelim, show 0 + 1 + 1 + 1 +
      1 + 1 + bcsOff5 nU.length = bcsOff5 nU.length + 1 + 4 by omega, show bcsOff5 nU.length + (0 + 1 + 1 + 1 + 1 + 1 +
      1) = bcsOff5 nU.length + 5 + 1 by omega, show jU.length + 1 + nU.length = jU.length + nU.length + 1 by omega,
      show jU.length + (nU.length + (0 + 1)) = jU.length + nU.length + 1 by omega, show bcsOff5 nU.length + 1 + 1 =
      bcsOff5 nU.length + 2 by omega, show bcsOff5 nU.length + 1 + 2 = bcsOff5 nU.length + 3 by omega,
      show bcsOff5 nU.length + 1 + 3 = bcsOff5 nU.length + 4 by omega]
  · rw [decide_eq_false hlt]; simp [hlt, encTC0CircuitU, encUnaryDelimU_eq, encTC0GateDelim, encUnaryDelim]

/-- **`Prop 1.5` (Uniform `TC⁰` Compiler for `ψ⁻¹`):** `bcsPsiInvCoordTC0Circuit n j` compiler in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_bcsPsiInvCircuitCompiler :
    BMPolyTimeFn (fun z => encTC0CircuitU (bcsPsiInvCoordTC0Circuit (fstWord z).length (sndWord z).length)) := by
  refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
  have hn := core_fst; have hj := core_snd; have hnn := core_comp2 core_mulU hn hn
  have ho3 := core_append (core_append (core_append hn hnn) hnn) (core_comp2 core_mulU hn hnn)
  have ho4 := core_append ho3 hn; have ho5 := core_append ho4 hn
  have hout1 := core_append (core_const [true, true, true, true, true]) ho5
  have hzLast := core_append (core_const [false, false, true]) (core_comp core_encUnaryDelimU hn)
  have hinvRank := core_append (core_append (core_append (core_append (core_append (core_append (core_append
    (core_append (core_append (core_const [true, false, false]) (core_comp core_encUnaryDelimU (core_consBit_of
    (core_append hj hn) true))) (core_comp2 core_encNatRangeFlatU hj ho3)) (core_comp2 core_encNatRangeFlatU hn ho4))
    (core_comp core_encUnaryDelimU ho5)) (core_comp core_encUnaryDelimU (core_consBit_of (core_append hj hn) true)))
    (core_comp2 core_encRepFlatU hj (core_const [false, true, false]))) (core_comp2 core_encRepFlatU hn (core_const
    [false, true, true, false]))) (core_const [true, true, false])) (core_comp core_encOneMinusU hj)
  have hn1 := core_comp core_encUnaryDelimU (core_consBit_of hn true)
  have hbr1 := core_append (core_append (core_append (core_append (core_append (core_append hn1 (core_comp
    core_encUnaryDelimU hout1)) (core_comp core_encUnaryDelimU (core_consBit_of hout1 true))) (core_comp
    core_encBcsPsiBaseGatesU hn)) hzLast) hinvRank) (core_encBcsPsiTail4U ho3 hj (core_consBit_of ho5 true))
  have hbr2 := core_append hn1 (core_const [false, true, false, false, false, false, false])
  exact (core_iteBool (core_comp2_bool core_ltU hj hn) hbr1 hbr2).of_eq fun z => by
    rw [← bcsPsiInvCircuitCompilerU_eq]; unfold bcsPsiInvCircuitCompilerU; cases ltU (sndWord z) (fstWord z) <;> rfl

/-! ## Section 2: `MAJ` Projection Reduction, `Remark 3.2`, & Pure-`AC⁰` Lower Bounds (`Prop 3.1`) -/

open PNP.AC0AverageSensitivityBoppana97Atlas (majWord ac0GateIsPure IsPureAC0 boppana97_maj_tc0_vs_pure_ac0)
open PNP.AC0ParityLowerBound (AC0GateOp AC0Circuit ac0EvalGates ac0GateDepth ac0Depths)
open PNP.AAR98AC0AndNC0ReductionModelCore (NC0Tree NC0Fn evalNC0Fn NC0FnFamily InNC0Fn IsProjRed
  IsNC0Red wordToVec listNatMax listNatSum le_listNatMax listNatSum_le_length_mul projRed_imp_nc0Red)

/-- BCS13 2-bit gadget encoding `false ↦ [true, false]` (`10`) and `true ↦ [false, false]` (`00`). -/
def bcsPairEncode : Bool → Word | false => [true, false] | true => [false, false]

/-- Pre-marked 2-bit block corresponding to `dtkMark (bcsPairEncode b)`. -/
def bcsPairMarked : Bool → List MarkedBit
  | false => [⟨true, true⟩, ⟨false, true⟩] | true => [⟨false, false⟩, ⟨false, false⟩]

/-- Pads `x` with one trailing `false` iff `x.length` is even, ensuring odd length `padOddLen x.length`. -/
def padOdd (x : Word) : Word := if x.length % 2 = 0 then x ++ [false] else x

/-- Length formula for `padOdd x`: always odd and at most `x.length + 1`. -/
def padOddLen (n : Nat) : Nat := if n % 2 = 0 then n + 1 else n

/-- Length, oddness, `count true`, and `majWord` invariants of `padOdd x`. -/
theorem padOdd_spec (x : Word) : (padOdd x).length = padOddLen x.length ∧ (padOdd x).length % 2 = 1 ∧
    (padOdd x).count true = x.count true ∧ majWord (padOdd x) = majWord x := by
  unfold padOdd padOddLen majWord; by_cases h : x.length % 2 = 0
  · simp [h, show (x.length + 1) / 2 = x.length / 2 by omega]; omega
  · simp [h]; omega

/-- Parameterized BCS13 `MAJ → ψ` reduction word `0^{p+1} 1^{|w|} ∏ (1-w_i)0`. -/
def rGen (p : Nat) (w : Word) : Word :=
  List.replicate (p + 1) false ++ List.replicate w.length true ++ w.flatMap bcsPairEncode

/-- BCS13 paper reduction `rPaper x = 0 1^k ∏ bcsPairEncode (padOdd x)_i` (`p = 0`). -/
def rPaper (x : Word) : Word := rGen 0 (padOdd x)

/-- Fixed-coordinate reduction `rFixedAt j x` embedding `majWord x` at coordinate `ψ_j` (`p = 2 * j`). -/
def rFixedAt (j : Nat) (x : Word) : Word := rGen (2 * j) ((padOdd x).map (!·))

/-- Length of `rGen p w` is `p + 1 + 3 * w.length`. -/
theorem rGen_length (p : Nat) (w : Word) : (rGen p w).length = p + 1 + 3 * w.length := by
  have hfm : (w.flatMap bcsPairEncode).length = 2 * w.length := by
    induction w with | nil => rfl | cons b _ ih => cases b <;> simp [bcsPairEncode, ih] <;> omega
  simp [rGen, hfm]; omega

/-- Partition of `(l.filter p).length` by a Boolean flag `q`. -/
theorem list_filter_partition_bool {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun a => p a && q a)).length + (l.filter (fun a => p a && !q a)).length = (l.filter p).length := by
  induction l with | nil => rfl | cons a _ ih => cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

/-- Cons step law for `countUnmarked`. -/
theorem countUnmarked_cons (m : MarkedBit) (ms : List MarkedBit) (b : Bool) :
    countUnmarked (m :: ms) b = (if !m.marked && (m.bit == b) then 1 else 0) + countUnmarked ms b := by
  rcases m with ⟨bit, mk⟩; cases mk <;> cases bit <;> cases b <;> simp [countUnmarked, unmarkedBits] <;> omega

/-- Distributivity of `countUnmarked` over list append. -/
theorem countUnmarked_append (s₁ s₂ : List MarkedBit) (b : Bool) :
    countUnmarked (s₁ ++ s₂) b = countUnmarked s₁ b + countUnmarked s₂ b := by
  induction s₁ with
  | nil => simp [countUnmarked, unmarkedBits]
  | cons m ms ih => rw [List.cons_append, countUnmarked_cons, countUnmarked_cons, ih]; omega

/-- Equivalence between `countUnmarked s b` and `(s.map (fun m => !m.marked && (m.bit == b))).count true`. -/
theorem countUnmarked_eq_count (s : List MarkedBit) (b : Bool) :
    countUnmarked s b = (s.map (fun m => !m.marked && (m.bit == b))).count true := by
  induction s with
  | nil => simp [countUnmarked, unmarkedBits]
  | cons m ms ih =>
    rw [countUnmarked_cons, List.map_cons, List.count_cons, ih]; (cases !m.marked && (m.bit == b) <;> simp); omega

/-- Fundamental DTK conservation invariant: `a + x.count true = b + x.count false` where
`(a, b) = (countUnmarked (dtkMark x) false, countUnmarked (dtkMark x) true)`. -/
theorem dtkMark_diff_invariant (x : Word) :
    countUnmarked (dtkMark x) false + x.count true = countUnmarked (dtkMark x) true + x.count false := by
  have hbal := balancedMarked_dtkMark x; unfold BalancedMarked unmarkedCount at hbal
  have hcnt_t : ∀ (l : List MarkedBit) (y : Word), l.map MarkedBit.bit = y →
      (l.filter MarkedBit.bit).length = y.count true := fun l => by
    induction l with | nil => intro y hy; rw [← hy]; rfl | cons m _ ih =>
      intro y hy; cases y with | nil => simp at hy | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at hy; rcases hy with ⟨rfl, hy'⟩
        rw [List.filter_cons, List.count_cons]; cases m.bit <;> simp [ih bs hy']
  have hct := hcnt_t (dtkMark x) x (markedBits_dtkMark x)
  have hp1 := list_filter_partition_bool (dtkMark x) MarkedBit.bit MarkedBit.marked
  have hp2 := list_filter_partition_bool (dtkMark x) (fun m => !m.marked) MarkedBit.bit
  have hpart : ∀ l : List MarkedBit, (l.filter (fun m => !m.marked && m.bit)).length = countUnmarked l true ∧
      (l.filter (fun m => !m.marked && !m.bit)).length = countUnmarked l false ∧
      (l.filter (fun m => m.bit && !m.marked)).length = countUnmarked l true := fun l => by
    induction l with | nil => simp [countUnmarked, unmarkedBits] | cons m _ ih =>
      rcases m with ⟨bit, mk⟩; cases mk <;> cases bit <;> simp [countUnmarked, unmarkedBits, ih, Nat.add_comm]
  have hmt : ((dtkMark x).filter (fun m => m.bit && m.marked)).length = ((dtkMark x).filter
      (fun m => m.marked && m.bit)).length := congrArg List.length (List.filter_congr fun m _ => Bool.and_comm _ _)
  have htot := bool_count_true_add_false x; have hlen := dtkMark_length x
  have := (hpart (dtkMark x)).1; have := (hpart (dtkMark x)).2.1; have := (hpart (dtkMark x)).2.2; omega

/-- Length preservation along `DTKReach`. -/
theorem dtkReach_length {s t : List MarkedBit} (hr : DTKReach s t) : t.length = s.length := by
  induction hr with | refl _ => rfl | step hs _ ih => rcases hs with ⟨_, _, _, rfl⟩; simp [ih]

/-- Preserving all-false prefix indices across `DTKStep` and `DTKReach`. -/
theorem dtkReach_false_prefix {L : Nat} {s t : List MarkedBit} (hr : DTKReach s t)
    (hL : L ≤ s.length) (hf : ∀ k (hk : k < L), s[k]'(by omega) = ⟨false, false⟩) :
    L ≤ t.length ∧ ∀ k (hk : k < L), t[k]'(by have := dtkReach_length hr; omega) = ⟨false, false⟩ := by
  induction hr with
  | refl _ => exact ⟨hL, hf⟩
  | step hs _ ih =>
    rcases hs with ⟨i, j, ⟨hij, hi, hj, hsi, hsj, _⟩, rfl⟩
    have hiL : L ≤ i := by by_contra hlt; have h1 := hf i (by omega); rw [h1] at hsi; cases hsi
    refine ih (by simp; omega) fun k hk => ?_
    rw [markPairAt_getElem _ i j k (by simp; omega)]; simp [show ¬ (k = i ∨ k = j) by omega, hf k hk]

/-- Preserving `m.bit = true → m.marked = true` on suffix positions `≥ K` under `DTKReach`. -/
theorem dtkReach_suffix_true_marked {K : Nat} {s t : List MarkedBit} (hr : DTKReach s t)
    (hsuf : ∀ k (hk : k < s.length), K ≤ k → (s[k]).bit = true → (s[k]).marked = true) :
    ∀ k (hk : k < t.length), K ≤ k → (t[k]).bit = true → (t[k]).marked = true := by
  induction hr with | refl _ => exact hsuf | step hs _ ih =>
    rcases hs with ⟨i, j, ⟨hij, hi, hj, hsi, hsj, _⟩, rfl⟩
    refine ih fun k hk hKk hb => ?_; rw [markPairAt_getElem _ i j k (by simpa using hk)] at hb ⊢
    split_ifs with hij'
    · simp
    · exact hsuf k (by simpa using hk) hKk (by simpa [hij'] using hb)

/-- Reachability from `initMarked (w.flatMap bcsPairEncode)` to `w.flatMap bcsPairMarked`. -/
theorem dtkReach_bcsPairMarked (w : Word) :
    DTKReach (initMarked (w.flatMap bcsPairEncode)) (w.flatMap bcsPairMarked) := by
  induction w with | nil => exact .refl _ | cons b bs ih =>
    have hhead : DTKReach (initMarked (bcsPairEncode b)) (bcsPairMarked b) := by cases b with
      | false => exact .step ⟨0, 1, ⟨by omega, by simp [bcsPairEncode, initMarked],
          by simp [bcsPairEncode, initMarked], rfl, rfl, fun _ _ _ _ => by omega⟩, rfl⟩ (.refl _)
      | true => exact .refl _
    have h1 := dtkReach_append_mid [] (initMarked (bs.flatMap bcsPairEncode)) hhead
    have h2 := dtkReach_append_mid (bcsPairMarked b) [] ih; simp only [List.nil_append, List.append_nil] at h1 h2
    simpa [List.flatMap_cons, initMarked_append] using h1.trans h2

/-- Exact unmarked zero/one counts and prefix invariance of `dtkMark (rGen p w)`. -/
theorem dtkMark_rGen_counts (p : Nat) (w : Word) :
    (∀ k (hk : k < p + 1),
      GetElem.getElem (dtkMark (rGen p w)) k (by simp [dtkMark_length, rGen_length]; omega) = ⟨false, false⟩) ∧
    (2 * w.count true < w.length → countUnmarked (dtkMark (rGen p w)) false = p + 1 ∧
      countUnmarked (dtkMark (rGen p w)) true = w.length - 2 * w.count true) ∧
    (w.length ≤ 2 * w.count true → countUnmarked (dtkMark (rGen p w)) false = p + 1 + (2 * w.count true - w.length) ∧
      countUnmarked (dtkMark (rGen p w)) true = 0) := by
  let pref := initMarked (List.replicate (p + 1) false ++ List.replicate w.length true)
  let s0 := pref ++ w.flatMap bcsPairMarked; have h1 : DTKReach (initMarked (rGen p w)) s0 := by
    have h := dtkReach_append_mid pref [] (dtkReach_bcsPairMarked w)
    simp only [List.append_nil] at h; simpa [rGen, s0, pref, initMarked_append, List.append_assoc] using h
  have hr_tot : DTKReach s0 (dtkMark (rGen p w)) := by
    have hr_f := (dtkFinish_spec s0).1; have hfin := dtkMark_eq_of_terminal (h1.trans hr_f) (dtkFinish_spec s0).2
    rwa [hfin] at hr_f
  have hs0_len : s0.length = (rGen p w).length := by rw [dtkReach_length h1, initMarked_length]
  have hs0_pref : ∀ k (hk : k < p + 1), s0[k]'(by rw [hs0_len, rGen_length]; omega) = ⟨false, false⟩ := fun k hk => by
    rw [List.getElem_append_left (by simp [pref, initMarked]; omega)]
    simp only [pref, initMarked, List.map_append, List.map_replicate]; rw [List.getElem_append_left (by simp [hk])]
    simp
  have hpref_t := dtkReach_false_prefix hr_tot (by rw [hs0_len, rGen_length]; omega) hs0_pref
  have hsuf_s0 : ∀ k (hk : k < s0.length), p + 1 + w.length ≤ k → (s0[k]).bit = true →
      (s0[k]).marked = true := fun k hk hKk hb => by
    have hpref_len : pref.length = p + 1 + w.length := (by simp [pref, initMarked])
    have hbm_len : ∀ l : Word, (l.flatMap bcsPairMarked).length = 2 * l.length := fun l => by
      induction l with | nil => rfl | cons c _ ih => cases c <;> simp [bcsPairMarked, ih] <;> omega
    have hpair : ∀ (l : List Bool) (q : Nat) (hq : q < (l.flatMap bcsPairMarked).length),
        (GetElem.getElem (l.flatMap bcsPairMarked) q hq).bit = true →
            (GetElem.getElem (l.flatMap bcsPairMarked) q hq).marked = true := fun l => by
      induction l with | nil => intro q hq; simp at hq | cons c cs ih =>
        intro q hq hcb; simp only [List.flatMap_cons] at hq hcb ⊢; by_cases hqc : q < (bcsPairMarked c).length
        · rw [List.getElem_append_left hqc] at hcb ⊢
          rcases (by cases c <;> simp [bcsPairMarked] at hqc <;> omega : q = 0 ∨ q = 1) with
            rfl | rfl <;> cases c <;> simp_all [bcsPairMarked]
        · rw [List.getElem_append_right (Nat.le_of_not_lt hqc)] at hcb ⊢
          exact ih _ (by rw [List.length_append] at hq; omega) hcb
    rw [List.getElem_append_right (by rw [hpref_len]; exact hKk)] at hb ⊢
    exact hpair w (k - pref.length) (by rw [hpref_len, hbm_len w]; rw [hs0_len, rGen_length] at hk; omega) hb
  have hsuf_t := dtkReach_suffix_true_marked hr_tot hsuf_s0
  have ht_mid_t : ∀ k (hk : k < (dtkMark (rGen p w)).length), p + 1 ≤ k → k < p + 1 + w.length →
      (GetElem.getElem (dtkMark (rGen p w)) k hk).bit = true := fun k hk hlo hhi => by
    rw [dtkMark_getElem_bit (rGen p w) (by rwa [← dtkMark_length]) hk]; simp only [rGen]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega), List.getElem_replicate]
  have hc_cnt : (rGen p w).count true = 2 * w.length - w.count true ∧
      (rGen p w).count false = p + 1 + w.length + w.count true := by
    have hfc : ∀ l : List Bool, (l.flatMap bcsPairEncode).count true = l.count false ∧
        (l.flatMap bcsPairEncode).count false = l.count false + 2 * l.count true := fun l => by
      induction l with | nil => simp | cons c _ ih => cases c <;> simp [bcsPairEncode, ih] <;> omega
    have hwt := bool_count_true_add_false w; simp [rGen, (hfc w).1, (hfc w).2]; omega
  have hdiff : countUnmarked (dtkMark (rGen p w)) false + w.length =
      countUnmarked (dtkMark (rGen p w)) true + (p + 1 + 2 * w.count true) := by
    have hinv := dtkMark_diff_invariant (rGen p w); have hwt_le : w.count true ≤ w.length := List.count_le_length
    rw [hc_cnt.1, hc_cnt.2] at hinv; omega
  have hcu_split : countUnmarked (dtkMark (rGen p w)) false = countUnmarked ((dtkMark (rGen p w)).take (p + 1))
      false + countUnmarked ((dtkMark (rGen p w)).drop (p + 1)) false :=
    (by conv_lhs => rw [← List.take_append_drop (p + 1) (dtkMark (rGen p w))]; exact countUnmarked_append _ _ _)
  have htake_eq : countUnmarked ((dtkMark (rGen p w)).take (p + 1)) false = p + 1 := by
    have hmap : ((dtkMark (rGen p w)).take (p + 1)).map (fun m => !m.marked && (m.bit == false)) =
        List.replicate (p + 1) true := by
      apply List.ext_getElem (by rw [List.length_map, List.length_take_of_le hpref_t.1, List.length_replicate])
      intro k hk1 _; rw [List.length_map, List.length_take_of_le hpref_t.1] at hk1
      simp [List.getElem_map, List.getElem_take, hpref_t.2 k hk1]
    rw [countUnmarked_eq_count, hmap, List.count_replicate]; simp
  have hor : countUnmarked (dtkMark (rGen p w)) true = 0 ∨ countUnmarked (dtkMark (rGen p w)) false = p + 1 := by
    by_cases hb0 : countUnmarked (dtkMark (rGen p w)) true = 0
    · exact Or.inl hb0
    · right; rw [countUnmarked_eq_count] at hb0
      obtain ⟨m, hm, hm1⟩ := List.mem_map.mp (List.count_pos_iff.mp (Nat.pos_of_ne_zero hb0))
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm; have hit := hm1
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hit
      have hi_ge : p + 1 ≤ i := by by_contra hlt; have := hpref_t.2 i (by omega); rw [this] at hit; simp at hit
      have hi_lt : i < p + 1 + w.length := by
        by_contra hge; have := hsuf_t i hi (by omega) hit.2; rw [this] at hit; simp at hit
      have hti : GetElem.getElem (dtkMark (rGen p w)) i hi = ⟨true, false⟩ :=
          (by cases hmb : GetElem.getElem (dtkMark (rGen p w)) i hi; simp_all)
      have hdrop_zero : countUnmarked ((dtkMark (rGen p w)).drop (p + 1)) false = 0 := by
        by_contra hpos; rw [countUnmarked_eq_count] at hpos
        obtain ⟨m', hm', hm1'⟩ := List.mem_map.mp (List.count_pos_iff.mp (Nat.pos_of_ne_zero hpos))
        obtain ⟨k, hk_d, rfl⟩ := List.mem_iff_getElem.mp hm'
        have hkt : let td := (dtkMark (rGen p w)).drop (p + 1); (!(td[k].marked) && (td[k].bit == false)) = true := hm1'
        rw [List.length_drop] at hk_d; have hk_t : p + 1 + k < (dtkMark (rGen p w)).length := (by omega)
        dsimp only at hkt; rw [List.getElem_drop] at hkt
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hkt
        have hgt_mid : p + 1 + w.length ≤ p + 1 + k := by
          by_contra hlt; have := ht_mid_t (p + 1 + k) hk_t (by omega) (by omega); rw [this] at hkt; simp at hkt
        exact dtkTerminal_no_10_unmarked (dtkMark_reach_and_terminal (rGen p w)).2 _ i (p + 1 + k) hi hk_t (by omega)
          rfl hti (by cases hmc : GetElem.getElem (dtkMark (rGen p w)) (p + 1 + k) hk_t; simp_all)
      omega
  exact ⟨fun k hk => hpref_t.2 k hk, fun _ => by rcases hor with _ | _ <;> omega,
      fun _ => by rcases hor with _ | _ <;> omega⟩

/-- Closed form of `bcsPsiLastBitLang` and `bcsPsiCoordLang j` on `rGen (2 * j) w` for odd-length `w`. -/
theorem bcsPsi_rGen_odd (j : Nat) {w : Word} (hodd : w.length % 2 = 1) :
    bcsPsiLastBitLang (rGen (2 * j) w) = majWord w ∧ bcsPsiCoordLang j (rGen (2 * j) w) = !majWord w := by
  obtain ⟨hpref, hlt, hge⟩ := dtkMark_rGen_counts (2 * j) w
  have ha_eq : decide (countUnmarked (dtkMark (rGen (2 * j) w)) false % 2 = 0) = majWord w := by
    unfold majWord; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    by_cases hm : w.length / 2 < w.count true
    · obtain ⟨ha, _⟩ := hge (by omega); rw [ha]; omega
    · obtain ⟨ha, _⟩ := hlt (by omega); rw [ha]; omega
  have hj_lt : j < (rGen (2 * j) w).length := (by rw [rGen_length]; omega)
  have htake_j : (((dtkMark (rGen (2 * j) w)).take j).filter MarkedBit.marked).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro m hm; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
    have hk' : k < j := (by rw [List.length_take_of_le (by simp [dtkMark_length]; omega)] at hk; exact hk)
    rw [List.getElem_take, hpref k (by omega)]; decide
  have hm_j : (GetElem.getElem (dtkMark (rGen (2 * j) w)) j (by simp [dtkMark_length]; omega)).marked = false := by
    rw [hpref j (by omega)]
  have hc_j : bcsPsiCoordLang j (rGen (2 * j) w) = decide (countUnmarked (dtkMark (rGen (2 * j) w)) false / 2 ≤ j) := by
    unfold bcsPsiCoordLang; rw [list_getD_of_lt _ (by simp [bcsPsiList_length]; omega),
      bcsPsiList_getElem_eq _ hj_lt, hm_j]; simp only [Bool.false_eq_true, ↓reduceIte, htake_j, Nat.sub_zero]
  have hc_eq : decide (countUnmarked (dtkMark (rGen (2 * j) w)) false / 2 ≤ j) = !majWord w := by
    unfold majWord; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    by_cases hm : w.length / 2 < w.count true
    · obtain ⟨ha, _⟩ := hge (by omega); rw [ha]; omega
    · obtain ⟨ha, _⟩ := hlt (by omega); rw [ha]; omega
  exact ⟨by rw [bcsPsiLastBitLang_eq, ha_eq], by rw [hc_j, hc_eq]⟩

/-- **BCS13 `Prop 3.1` & `Remark 3.2` Reduction Correctness (`rPaper` & `rFixedAt`):**
For every `x : Word`: (a) `bcsPsiLastBitLang (rPaper x) = majWord x`, (b)
`bcsPsiFirstBitLang (rPaper x) = !majWord x` (polarity inversion on the first bit), and
(c) `∀ j, bcsPsiCoordLang j (rFixedAt j x) = majWord x`. -/
theorem rPaper_and_rFixedAt_spec (x : Word) (j : Nat) : bcsPsiLastBitLang (rPaper x) = majWord x ∧
    bcsPsiFirstBitLang (rPaper x) = !majWord x ∧ bcsPsiCoordLang j (rFixedAt j x) = majWord x := by
  have hp := padOdd_spec x; have h0 := bcsPsi_rGen_odd 0 hp.2.1
  have hj := bcsPsi_rGen_odd j (by simp [hp.2.1] : ((padOdd x).map (!·)).length % 2 = 1)
  have hmaj_inv : majWord ((padOdd x).map (!·)) = !majWord (padOdd x) := by
    unfold majWord
    have hcnt : ((padOdd x).map (!·)).count true = (padOdd x).count false := by
      clear hp h0 hj; induction (padOdd x) with | nil => rfl | cons b _ ih => cases b <;> simp [ih]
    have htot := bool_count_true_add_false (padOdd x); apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hcnt, List.length_map]; omega
  exact ⟨by rw [rPaper, h0.1, hp.2.2.2], by rw [bcsPsiFirstBitLang_eq_coord0, rPaper, h0.2, hp.2.2.2],
    by rw [rFixedAt, hj.2, hmaj_inv, Bool.not_not, hp.2.2.2]⟩

/-- **BCS13 `Remark 3.2` (`n = 3` Concrete Witness):** On `n = 3`, `rPaper` sends `MAJ` to the last
bit `bcsPsiLastBitLang`, whereas the paper's stated `p = 0` reduction outputs `!majWord x` on the
first bit `bcsPsiFirstBitLang`. -/
theorem remark3_2_rPaper_polarity_n3 :
    (∀ x : Word, x.length = 3 →
      bcsPsiLastBitLang (rPaper x) = majWord x ∧ bcsPsiFirstBitLang (rPaper x) = !majWord x) ∧
    (bcsPsiFirstBitLang (rPaper [true, true, false]) = false ∧ majWord [true, true, false] = true) ∧
    (bcsPsiFirstBitLang (rPaper [false, false, true]) = true ∧ majWord [false, false, true] = false) :=
  ⟨fun x _ => ⟨(rPaper_and_rFixedAt_spec x 0).1, (rPaper_and_rFixedAt_spec x 0).2.1⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- Depth-`0` projection `NC0Fn` circuit implementing `rGen p` (with optional input negation
`negIn`) on `n`-bit inputs. -/
def rGenNC0Fn (p : Nat) (negIn : Bool) (n : Nat) : NC0Fn n (p + 1 + 3 * padOddLen n) where
  bits j := if j.val < p + 1 then .const false else if j.val < p + 1 + padOddLen n then .const true else
    let q := j.val - (p + 1 + padOddLen n); if q % 2 = 1 then .const false
    else if hq : q / 2 < n then if negIn then .var ⟨q / 2, hq⟩ else .not (.var ⟨q / 2, hq⟩) else .const (!negIn)

/-- Equivalence between `listNatMax xs ≤ B` and elementwise `∀ x ∈ xs, x ≤ B`. -/
theorem bcs_listNatMax_le_iff (xs : List Nat) (B : Nat) : listNatMax xs ≤ B ↔ ∀ x ∈ xs, x ≤ B := by
  induction xs with | nil => simp [listNatMax] | cons a _ ih => simp [listNatMax, ih]

/-- `rGenNC0Fn` witnesses depth-`0` projections for `rPaper` (`p = 0`) and `rFixedAt j` (`p = 2 * j`). -/
def rGenNC0Family (p : Nat) (negIn : Bool) : NC0FnFamily where
  depthBound := 0; sizeCoeff := 2 * (p + 5); sizeDeg := 1; outLen n := p + 1 + 3 * padOddLen n
  outCoeff := p + 4; outDeg := 1
  out_le n := by have : padOddLen n ≤ n + 1 :=
      (by unfold padOddLen; split_ifs <;> omega); simp only [pow_one]; nlinarith
  circ := rGenNC0Fn p negIn
  depth_le n := by
    rw [NC0Fn.depth, bcs_listNatMax_le_iff]; rintro d hd; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    unfold rGenNC0Fn; dsimp only; by_cases h1 : j.val < p + 1; · simp [h1, NC0Tree.depth]
    · by_cases h2 : j.val < p + 1 + padOddLen n; · simp [h1, h2, NC0Tree.depth]
      · simp only [h1, h2, ↓reduceIte]; split_ifs <;> cases negIn <;> simp [NC0Tree.depth]
  size_le n := by
    have hpow : padOddLen n ≤ n + 1 := (by unfold padOddLen; split_ifs <;> omega)
    have hsum := listNatSum_le_length_mul (xs :=
        List.ofFn fun j : Fin (p + 1 + 3 * padOddLen n) => (rGenNC0Fn p negIn n).bits j |>.size) (B := 2) fun s hs => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs; unfold rGenNC0Fn; dsimp only
      by_cases h1 : j.val < p + 1; · simp [h1, NC0Tree.size]
      · by_cases h2 : j.val < p + 1 + padOddLen n; · simp [h1, h2, NC0Tree.size]
        · simp only [h1, h2, ↓reduceIte]; split_ifs <;> cases negIn <;> simp [NC0Tree.size]
    simp only [List.length_ofFn] at hsum; unfold NC0Fn.size; rw [pow_one]; nlinarith

/-- Exact evaluation agreement between `rGenNC0Family` and `rGen`. -/
theorem rGenNC0Family_eval (p : Nat) (negIn : Bool) (x : Word) :
    (rGenNC0Family p negIn).eval x = if negIn then rGen p ((padOdd x).map (!·)) else rGen p (padOdd x) := by
  let k := padOddLen x.length; let w := if negIn then (padOdd x).map (!·) else padOdd x
  have hpad := padOdd_spec x; have hw_len : w.length = k := (by dsimp only [w, k]; cases negIn <;> simp [hpad.1])
  have hr_len : (rGen p w).length = p + 1 + 3 * k := by rw [rGen_length, hw_len]
  have hw_get : ∀ i (hi : i < k), w[i]'(by omega) =
      if hi_x : i < x.length then (if negIn then !(x[i]) else x[i]) else negIn := fun i hi => by
    have hpad_get : (GetElem.getElem (padOdd x) i (by rw [hpad.1]; exact hi)) =
        if hi_x : i < x.length then x[i] else false := by
      unfold padOdd; by_cases hev : x.length % 2 = 0
      · simp only [hev, ↓reduceIte]; by_cases hix : i < x.length
        · simp [hix, List.getElem_append_left hix]
        · have hk1 : k = x.length + 1 := (by simp [k, padOddLen, hev]); have : i = x.length := (by omega); subst this
          simp [List.getElem_append_right (le_refl _)]
      · have hk0 : k = x.length := (by simp [k, padOddLen, hev]); have hix : i < x.length := (by omega); simp [hev, hix]
    dsimp only [w]; cases negIn
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hpad_get
    · simp only [↓reduceIte, List.getElem_map]; rw [hpad_get]; split_ifs <;> simp
  apply List.ext_getElem; · cases negIn <;> simp [NC0FnFamily.eval, rGenNC0Family, rGen_length, hpad.1]
  · intro idx h1 h2; have hlt : idx < p + 1 + 3 * k := by simpa [NC0FnFamily.eval, rGenNC0Family] using h1
    have hrwg_eq : (if negIn then rGen p ((padOdd x).map (!·)) else rGen p (padOdd x)) = rGen p w :=
      by cases negIn <;> rfl
    let rwg := rGen p w; have h2' : idx < rwg.length := by simpa [rwg, hrwg_eq] using h2
    have hget_rwg : GetElem.getElem (if negIn then rGen p ((padOdd x).map (!·)) else rGen p (padOdd x)) idx h2 =
        GetElem.getElem rwg idx h2' := by cases negIn <;> rfl
    have hpair : ∀ (l : List Bool) (t : Nat) (ht : t < (l.flatMap bcsPairEncode).length),
        let fm := l.flatMap bcsPairEncode; fm[t] = if t % 2 = 1 then false else !(l[t / 2]'(by
          have hfl : (l.flatMap bcsPairEncode).length = 2 * l.length := by
            clear h1 h2 hlt h2' hget_rwg hpad hw_get ht
            induction l with | nil => rfl | cons c _ ih => cases c <;> simp [bcsPairEncode, ih] <;> omega
          omega)) := fun l => by
      induction l with | nil => intro t ht; simp at ht | cons c cs ih =>
        intro t ht; simp only [List.flatMap_cons] at ht ⊢; by_cases htc : t < (bcsPairEncode c).length
        · rw [List.getElem_append_left htc]
          rcases (by cases c <;> simp [bcsPairEncode] at htc <;> omega : t = 0 ∨ t = 1) with
            rfl | rfl <;> cases c <;> simp [bcsPairEncode]
        · have hc2 : (bcsPairEncode c).length = 2 := (by cases c <;> rfl)
          have hfm : t - (bcsPairEncode c).length < (List.flatMap bcsPairEncode cs).length :=
            (by rw [List.length_append, hc2] at ht; omega)
          cases c <;>
            (simp only [bcsPairEncode, List.length_append, List.length_cons, List.length_nil] at htc ht
             rw [List.getElem_append_right (by simp only [bcsPairEncode, List.length_cons, List.length_nil]; omega),
               ih _ hfm]
             simp only [bcsPairEncode, List.length_cons, List.length_nil]; by_cases hm : t % 2 = 1
             · simp [hm, show (t - 2) % 2 = 1 by omega]
             · simp [hm, show (t - 2) % 2 ≠ 1 by omega, show t / 2 = (t - 2) / 2 + 1 by omega])
    dsimp only [NC0FnFamily.eval, rGenNC0Family, evalNC0Fn] at h1 ⊢; rw [List.getElem_ofFn, hget_rwg]
    dsimp only [rwg] at h2' ⊢; unfold rGen at h2' ⊢; unfold rGenNC0Fn; dsimp only; by_cases h1c : idx < p + 1
    · simp only [h1c, ↓reduceIte, NC0Tree.eval]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
    · by_cases h2c : idx < p + 1 + k
      · have h2c' : idx < p + 1 + padOddLen x.length := h2c; simp only [h1c, h2c', ↓reduceIte, NC0Tree.eval]
        have hlen1 : (List.replicate (p + 1) false).length ≤ idx := (by simp; omega)
        have hlen12 : idx < (List.replicate (p + 1) false ++ List.replicate w.length true).length :=
          (by simp [hw_len]; omega)
        rw [List.getElem_append_left hlen12, List.getElem_append_right hlen1]; simp
      · have h2c' : ¬idx < p + 1 + padOddLen x.length := h2c; simp only [h1c, h2c', ↓reduceIte]
        rw [List.getElem_append_right (by simp [hw_len]; omega)]
        have hsub : idx - (List.replicate (p + 1) false ++ List.replicate w.length true).length =
            idx - (p + 1 + k) := (by simp [hw_len])
        have hq_lt : idx - (p + 1 + k) < 2 * k := (by omega)
        rw [hpair w _ (by rw [List.length_append, List.length_append, List.length_replicate,
            List.length_replicate] at h2'; simp only [List.length_append, List.length_replicate]; omega)]
        simp only [hsub]; have hwq := hw_get ((idx - (p + 1 + k)) / 2) (by omega); dsimp only [k] at hwq
        split_ifs with hm hqx hn; · rfl
        all_goals (rw [hwq]; simp [NC0Tree.eval, wordToVec, List.getD_eq_getElem?_getD, *])

/-- **`Prop 3.1` (`MAJ ≤_proj ψ_n`):** `majWord` is projection-reducible to `bcsPsiLastBitLang`. -/
theorem majWord_projRed_bcsPsiLastBitLang : IsProjRed majWord bcsPsiLastBitLang :=
  ⟨rGenNC0Family 0 false, rfl, fun x => by
    rw [rGenNC0Family_eval]; simpa [rPaper] using (rPaper_and_rFixedAt_spec x 0).1.symm⟩

/-- **`Prop 3.1` / `Remark 3.2` (`MAJ ≤_proj ψ₀`):** `majWord` is projection-reducible to `bcsPsiFirstBitLang`. -/
theorem majWord_projRed_bcsPsiFirstBitLang : IsProjRed majWord bcsPsiFirstBitLang :=
  ⟨rGenNC0Family 0 true, rfl, fun x => by
    rw [rGenNC0Family_eval]; simpa [rFixedAt] using (rPaper_and_rFixedAt_spec x 0).2.2.symm.trans
      (bcsPsiFirstBitLang_eq_coord0 _).symm⟩

/-- **`Prop 3.1` (`MAJ ≤_proj ψ_j`):** `majWord` is projection-reducible to every fixed coordinate
`bcsPsiCoordLang j`. -/
theorem majWord_projRed_bcsPsiCoordLang (j : Nat) : IsProjRed majWord (bcsPsiCoordLang j) :=
  ⟨rGenNC0Family (2 * j) true, rfl, fun x => by
    rw [rGenNC0Family_eval]; simpa [rFixedAt] using (rPaper_and_rFixedAt_spec x j).2.2.symm⟩

/-- Language membership in pure `AC⁰` (constant-depth polynomial-size `mod3`-free `AC0Circuit` families). -/
def InPureAC0 (L : Word → Bool) : Prop :=
  ∃ (d A k : Nat) (C : Nat → AC0Circuit),
    (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, IsPureAC0 (C n)) ∧
    (∀ n, (C n).depth ≤ d) ∧ (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

/-- Exact wire-length law for `ac0EvalGates`. -/
theorem ac0EvalGates_length_eq (x : Word) (gs : List AC0GateOp) (prev : List Bool) :
    (ac0EvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => rfl
  | cons _ _ ih =>
      unfold ac0EvalGates at ih ⊢
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]; omega

/-- Single-gate append law for `ac0EvalGates`. -/
theorem ac0EvalGates_snoc (x : Word) (gs : List AC0GateOp) (g : AC0GateOp) (prev : List Bool) :
    ac0EvalGates x (gs ++ [g]) prev = ac0EvalGates x gs prev ++ [g.eval x (ac0EvalGates x gs prev)] := by
  unfold ac0EvalGates; rw [List.foldl_append]; rfl

/-- Single-gate append law for `ac0Depths`. -/
theorem ac0Depths_snoc (gs : List AC0GateOp) (g : AC0GateOp) :
    ac0Depths (gs ++ [g]) = ac0Depths gs ++ [ac0GateDepth (ac0Depths gs) g] := by
  unfold ac0Depths; rw [List.foldl_append]; rfl

/-- Prefix invariance of `ac0EvalGates` lookups. -/
theorem ac0EvalGates_lookup_app (x : Word) (gs₁ gs₂ : List AC0GateOp) (prev : List Bool)
    {i : Nat} (hi : i < prev.length + gs₁.length) :
    OracleCircuit.lookup (ac0EvalGates x (gs₁ ++ gs₂) prev) i = OracleCircuit.lookup (ac0EvalGates x gs₁ prev) i := by
  induction gs₂ using List.reverseRecOn with | nil => simp | append_singleton gs' g ih =>
    rw [← List.append_assoc, ac0EvalGates_snoc, OracleCircuit.lookup,
      List.getElem?_append_left (by rw [ac0EvalGates_length_eq, List.length_append]; omega)]; exact ih

/-- Depth-0 projection preamble (`2 * n + 2` wires): inputs `0..n-1`, negated inputs `n..2n-1`,
and constants `false` (`2n`), `true` (`2n + 1`). -/
def projPrep (n : Nat) : List AC0GateOp :=
  (List.range n).map AC0GateOp.input ++
    (List.range n).map (fun i => AC0GateOp.neg i) ++ [AC0GateOp.const false, AC0GateOp.const true]

/-- Canonical wire index in `projPrep n` whose negation evaluates `t : NC0Tree n` when `t.depth = 0`. -/
def nc0TreeZeroNegWire {n : Nat} : NC0Tree n → Nat
  | .const false => 2 * n + 1 | .const true => 2 * n | .var i => n + i.val
  | .not t => let w := nc0TreeZeroNegWire t
      if w < n then n + w else if w < 2 * n then w - n else if w = 2 * n then 2 * n + 1 else 2 * n
  | .and _ _ | .or _ _ => 2 * n

/-- `nc0TreeZeroNegWire t` is always strictly less than `2 * n + 2`. -/
theorem nc0TreeZeroNegWire_lt {n : Nat} (t : NC0Tree n) : nc0TreeZeroNegWire t < 2 * n + 2 := by
  induction t with
  | const b => cases b <;> simp [nc0TreeZeroNegWire]
  | var i => simp [nc0TreeZeroNegWire]; omega
  | not _ ih => unfold nc0TreeZeroNegWire; dsimp only; split_ifs <;> omega
  | and _ _ | or _ _ => simp [nc0TreeZeroNegWire]

/-- Evaluation, validity, purity, and zero-depth invariants of `projPrep n`. -/
theorem projPrep_spec (n : Nat) : (projPrep n).length = 2 * n + 2 ∧ (projPrep n).all ac0GateIsPure = true ∧
    (∀ i (hi : i < (projPrep n).length), let pp := projPrep n; pp[i].valid n i = true) ∧
    ac0Depths (projPrep n) = List.replicate (2 * n + 2) 0 ∧ (∀ x : Word, let pv := ac0EvalGates x (projPrep n) []
      pv.length = 2 * n + 2 ∧ (∀ i < n, OracleCircuit.lookup pv i = OracleCircuit.lookup x i) ∧
      (∀ i < n, OracleCircuit.lookup pv (n + i) = !(OracleCircuit.lookup x i)) ∧
      OracleCircuit.lookup pv (2 * n) = false ∧ OracleCircuit.lookup pv (2 * n + 1) = true) := by
  let l0 := (List.range n).map AC0GateOp.input; let l1 := (List.range n).map AC0GateOp.neg
  have hval : ∀ i (hi : i < (projPrep n).length), let pp := projPrep n; pp[i].valid n i = true := fun i hi => by
    dsimp only [projPrep] at hi ⊢; simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
      List.length_nil] at hi
    by_cases h1 : i < n
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; exact h1),
        List.getElem_map, List.getElem_range]; simp [AC0GateOp.valid, h1]
    · by_cases h2 : i < 2 * n
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
          List.getElem_map, List.getElem_range]; simp [AC0GateOp.valid]; omega
      · rw [List.getElem_append_right (by simp; omega)]
        have hln : ((List.range n).map AC0GateOp.input ++
            (List.range n).map (fun i => AC0GateOp.neg i)).length = 2 * n := (by simp; omega)
        rcases (by omega : i = 2 * n ∨ i = 2 * n + 1) with rfl | rfl <;> simp [hln, AC0GateOp.valid]
  have hdep0 : ∀ k, ac0Depths ((List.range k).map AC0GateOp.input) = List.replicate k 0 := fun k => by
    induction k with | zero => rfl | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ac0Depths_snoc, ih, ac0GateDepth,
        List.replicate_succ']
  have hdep1 : ∀ k, k ≤ n → ac0Depths (l0 ++ (List.range k).map AC0GateOp.neg) = List.replicate (n + k) 0 := by
    intro k hk; induction k with | zero => simp [l0, hdep0 n] | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, ac0Depths_snoc,
        ih (by omega)]
      simp only [ac0GateDepth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega :
          k < (List.replicate (n + k) 0).length), List.getElem_replicate, Option.getD_some]
      rw [← List.replicate_succ', show n + k + 1 = n + (k + 1) by omega]
  have hdep : ac0Depths (projPrep n) = List.replicate (2 * n + 2) 0 := by
    rw [show projPrep n = ((l0 ++ l1) ++ [.const false]) ++ [.const true] by simp [projPrep, l0, l1],
      ac0Depths_snoc, ac0Depths_snoc, hdep1 n le_rfl]
    simp only [ac0GateDepth, List.replicate_succ']; rw [show n + n = 2 * n by omega]
  refine ⟨by simp [projPrep]; omega, by simp [projPrep, ac0GateIsPure], hval, hdep, fun x => ?_⟩
  have hev0 : ∀ k, ac0EvalGates x ((List.range k).map AC0GateOp.input) [] =
      (List.range k).map (OracleCircuit.lookup x) := fun k => by
    induction k with | zero => rfl | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ac0EvalGates_snoc, ih]; simp [AC0GateOp.eval]
  have hev1 : ∀ k, k ≤ n → ac0EvalGates x (l0 ++ (List.range k).map AC0GateOp.neg) [] =
      (List.range n).map (OracleCircuit.lookup x) ++ (List.range k).map (fun i => !(OracleCircuit.lookup x i)) := by
    intro k hk; induction k with | zero => simp [l0, hev0 n] | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, ac0EvalGates_snoc,
        ih (by omega), List.append_assoc]; congr 2; dsimp only [AC0GateOp.eval]
      rw [OracleCircuit.lookup, List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem
        (by simp; omega : k < ((List.range n).map (OracleCircuit.lookup x)).length), List.getElem_map,
        List.getElem_range, Option.getD_some]; simp
  have hmain := hev1 n le_rfl; dsimp only
  rw [show projPrep n = ((l0 ++ l1) ++ [.const false]) ++ [.const true] by simp [projPrep, l0, l1],
    ac0EvalGates_snoc, ac0EvalGates_snoc, hmain]
  let v0 := (List.range n).map (OracleCircuit.lookup x)
  let v1 := (List.range n).map (fun i => !(OracleCircuit.lookup x i))
  have hc0 : (AC0GateOp.const false).eval x (v0 ++ v1) = false := rfl
  have hc1 : (AC0GateOp.const true).eval x (v0 ++ v1 ++ [false]) = true := rfl
  have hv0 : v0.length = n := (by simp [v0]); have hv1 : v1.length = n := (by simp [v1])
  rw [hc0, hc1]; change (((v0 ++ v1) ++ [false]) ++ [true]).length = 2 * n + 2 ∧ _
  rw [show (((v0 ++ v1) ++ [false]) ++ [true]) = v0 ++ (v1 ++ [false, true]) by simp [List.append_assoc]]
  refine ⟨by simp [hv0, hv1]; omega,
    fun i hi => by rw [OracleCircuit.lookup, List.getElem?_append_left (by rw [hv0]; exact hi),
      List.getElem?_eq_getElem (by rw [hv0]; exact hi), List.getElem_map, List.getElem_range]; rfl,
    fun i hi => by rw [OracleCircuit.lookup, List.getElem?_append_right (by rw [hv0]; omega),
      List.getElem?_append_left (by rw [hv0, hv1]; omega), List.getElem?_eq_getElem (by rw [hv0, hv1]; omega),
      List.getElem_map, List.getElem_range]; simp [hv0, show n + i - n = i by omega],
    by rw [OracleCircuit.lookup, List.getElem?_append_right (by rw [hv0]; omega), List.getElem?_append_right
        (by rw [hv0, hv1]; omega), hv0, hv1]; simp [show 2 * n - n - n = 0 by omega],
    by rw [OracleCircuit.lookup, List.getElem?_append_right (by rw [hv0]; omega), List.getElem?_append_right
        (by rw [hv0, hv1]; omega), hv0, hv1]; simp [show 2 * n + 1 - n - n = 1 by omega]⟩

/-- Correctness of `nc0TreeZeroNegWire t` on `projPrep n` for any depth-`0` `NC0Tree n`. -/
theorem nc0TreeZeroNegWire_eval {n : Nat} (t : NC0Tree n) (hd : t.depth = 0) (x : Word) :
    (!(OracleCircuit.lookup (ac0EvalGates x (projPrep n) []) (nc0TreeZeroNegWire t))) = t.eval (wordToVec x) := by
  obtain ⟨_, _, _, _, hpv⟩ := projPrep_spec n; obtain ⟨_, hi0, hi1, hc0, hc1⟩ := hpv x; induction t with
  | const b => cases b <;> simp [nc0TreeZeroNegWire, hc0, hc1, NC0Tree.eval]
  | var i => rw [nc0TreeZeroNegWire, hi1 i.val i.isLt, Bool.not_not]; rfl
  | not u ih =>
    have ih' := ih (by simpa [NC0Tree.depth] using hd); have hwlt := nc0TreeZeroNegWire_lt u
    unfold nc0TreeZeroNegWire NC0Tree.eval; dsimp only; set w := nc0TreeZeroNegWire u; split_ifs with ha hb hc
    · rw [hi0 _ ha] at ih'; rw [hi1 _ ha, Bool.not_not, ← ih']; simp
    · have hw' : w - n < n := (by omega); have hi1w := hi1 (w - n) hw'
      rw [show n + (w - n) = w by omega] at hi1w; rw [hi1w, Bool.not_not] at ih'; rw [hi0 _ hw', ← ih']
    · rw [hc] at ih'; rw [hc0] at ih'; rw [hc1, ← ih']; rfl
    · have h2n1 : w = 2 * n + 1 := (by omega); rw [h2n1] at ih'; rw [hc1] at ih'; rw [hc0, ← ih']; rfl
  | and _ _ | or _ _ => simp [NC0Tree.depth] at hd

/-- Shifts one `AC0GateOp` from `G.out` (`m`-input) into `projPrep n` (`n`-input). -/
def shiftProjGate {n m : Nat} (G : NC0Fn n m) : AC0GateOp → AC0GateOp
  | .const b => .const b
  | .input idx => if h : idx < m then .neg (nc0TreeZeroNegWire (G.bits ⟨idx, h⟩)) else .const false
  | .neg s => .neg (2 * n + 2 + s) | .andGate srcs => .andGate (srcs.map (2 * n + 2 + ·))
  | .orGate srcs => .orGate (srcs.map (2 * n + 2 + ·)) | .mod3 srcs => .mod3 (srcs.map (2 * n + 2 + ·))

/-- Composes a depth-`0` projection `NC0Fn n m` directly into `C : AC0Circuit` (`varCount = m`). -/
def substProjAC0 {n m : Nat} (G : NC0Fn n m) (C : AC0Circuit) : AC0Circuit :=
  { varCount := n, gates := projPrep n ++ C.gates.map (shiftProjGate G), output := 2 * n + 2 + C.output }

/-- **Exact Projection Substitution (`substProjAC0_spec`):** depth-, purity-, and semantics-preserving
substitution of depth-`0` `NC0Fn` into pure `AC0Circuit`. -/
theorem substProjAC0_spec {n m : Nat} (G : NC0Fn n m) (hG : G.depth = 0) (C : AC0Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = m) (hpure : IsPureAC0 C) :
    (substProjAC0 G C).WellFormed ∧ (substProjAC0 G C).varCount = n ∧ IsPureAC0 (substProjAC0 G C) ∧
    (substProjAC0 G C).depth = C.depth ∧ (substProjAC0 G C).gates.length = 2 * n + 2 + C.gates.length ∧
    ∀ x : Word, (substProjAC0 G C).eval x = C.eval (evalNC0Fn G x) := by
  obtain ⟨hplen, hp_pure, hp_val, hp_dep, hp_ev⟩ := projPrep_spec n
  have hg_dep : ∀ j : Fin m, (G.bits j).depth = 0 := fun j => Nat.eq_zero_of_le_zero (hG ▸ G.bits_depth_le j)
  have hinv : ∀ (gs : List AC0GateOp), (∀ k (hk : k < gs.length), gs[k].valid m k = true) →
      gs.all ac0GateIsPure = true →
      (∀ i (hi : i < gs.length),
          (GetElem.getElem (gs.map (shiftProjGate G)) i (by simp [hi])).valid n (2 * n + 2 + i) = true) ∧
      (gs.map (shiftProjGate G)).all ac0GateIsPure = true ∧
      ac0Depths (projPrep n ++ gs.map (shiftProjGate G)) = List.replicate (2 * n + 2) 0 ++ ac0Depths gs ∧
      (∀ k (hk : k < gs.length), ∀ x : Word, OracleCircuit.lookup (ac0EvalGates x (projPrep n ++
          gs.map (shiftProjGate G)) [])
        (2 * n + 2 + k) = OracleCircuit.lookup (ac0EvalGates (evalNC0Fn G x) gs []) k) := by
    intro gs; induction gs using List.reverseRecOn with
    | nil => intro _ _; exact ⟨fun _ hi => by simp at hi, rfl, by simpa [ac0Depths] using hp_dep,
        fun _ hk => by simp at hk⟩
    | append_singleton gs' g ih =>
      intro hv hp; have hv' : ∀ k (hk : k < gs'.length), gs'[k].valid m k = true := fun k hk => by
        have h := hv k (by simp; omega); rwa [List.getElem_append_left hk] at h
      have hp' : gs'.all ac0GateIsPure = true := (by simp only [List.all_append, Bool.and_eq_true] at hp; exact hp.1)
      obtain ⟨ih_v, ih_p, ih_d, ih_ev⟩ := ih hv' hp'
      have hvg : g.valid m gs'.length = true := by simpa using hv gs'.length (by simp)
      have hpg : ac0GateIsPure g = true := by
        simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp; exact hp.2
      have hgv : (shiftProjGate G g).valid n (2 * n + 2 + gs'.length) = true := by
        cases g with
        | const _ => rfl
        | input idx =>
          have hidx : idx < m := (by simpa [AC0GateOp.valid] using hvg)
          have := nc0TreeZeroNegWire_lt (G.bits ⟨idx, hidx⟩); simp [shiftProjGate, hidx, AC0GateOp.valid]; omega
        | neg s => simp [AC0GateOp.valid] at hvg; simp [shiftProjGate, AC0GateOp.valid]; omega
        | andGate srcs | orGate srcs =>
          simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hvg
          simp only [shiftProjGate, AC0GateOp.valid, List.all_eq_true, List.mem_map, decide_eq_true_eq]
          rintro _ ⟨s, hs, rfl⟩; have := hvg s hs; omega
        | mod3 _ => simp [ac0GateIsPure] at hpg
      have hgp : ac0GateIsPure (shiftProjGate G g) = true := by
        cases g with
        | input idx => by_cases h : idx < m <;> simp [shiftProjGate, h, ac0GateIsPure]
        | mod3 _ => simp [ac0GateIsPure] at hpg
        | _ => rfl
      have hd_step : ac0Depths (projPrep n ++ (gs' ++ [g]).map (shiftProjGate G)) =
          List.replicate (2 * n + 2) 0 ++ ac0Depths (gs' ++ [g]) := by
        rw [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, ac0Depths_snoc, ac0Depths_snoc, ih_d,
          ← List.append_assoc]; congr 2
        have hgetD_rep : ∀ w < 2 * n + 2, (List.replicate (2 * n + 2) 0 ++ ac0Depths gs').getD w 0 = 0 :=
            fun w hw => by
          rw [list_getD_of_lt _ (by simp; omega), List.getElem_append_left (by simp; exact hw), List.getElem_replicate]
        have hgetD_shift : ∀ s, (List.replicate (2 * n + 2) 0 ++ ac0Depths gs').getD (2 * n + 2 + s) 0 =
            (ac0Depths gs').getD s 0 := fun s => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.getD_eq_getElem?_getD]; simp
        cases g with
        | const _ => rfl
        | input idx =>
          by_cases h : idx < m
          · simp only [shiftProjGate, h, ↓reduceDIte, ac0GateDepth, hgetD_rep _ (nc0TreeZeroNegWire_lt _)]
          · simp only [shiftProjGate, h, ↓reduceDIte]; rfl
        | neg s => rw [shiftProjGate, ac0GateDepth, ac0GateDepth, hgetD_shift]
        | andGate srcs | orGate srcs => simp only [shiftProjGate, ac0GateDepth, List.foldl_map, hgetD_shift]
        | mod3 _ => simp [ac0GateIsPure] at hpg
      have hev_step : ∀ x : Word, (shiftProjGate G g).eval x (ac0EvalGates x (projPrep n ++
          gs'.map (shiftProjGate G)) []) = g.eval (evalNC0Fn G x) (ac0EvalGates (evalNC0Fn G x) gs' []) := fun x => by
        cases g with
        | const _ => rfl
        | input idx =>
          have hidx : idx < m := (by simpa [AC0GateOp.valid] using hvg)
          have hlook := ac0EvalGates_lookup_app x (projPrep n) (gs'.map (shiftProjGate G)) []
            (i := nc0TreeZeroNegWire (G.bits ⟨idx, hidx⟩))
            (by rw [List.length_nil, Nat.zero_add, hplen]; exact nc0TreeZeroNegWire_lt _)
          simp only [shiftProjGate, hidx, ↓reduceDIte, AC0GateOp.eval]
          rw [hlook, nc0TreeZeroNegWire_eval (G.bits ⟨idx, hidx⟩) (hg_dep ⟨idx, hidx⟩) x]
          simp [evalNC0Fn, OracleCircuit.lookup, hidx]
        | neg s =>
          have hs : s < gs'.length := (by simpa [AC0GateOp.valid] using hvg)
          simp [shiftProjGate, AC0GateOp.eval, ih_ev s hs x]
        | andGate srcs =>
          simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hvg
          simp only [shiftProjGate, AC0GateOp.eval, List.all_map]; apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, Function.comp_def]
          exact ⟨fun h s hs => ih_ev s (hvg s hs) x ▸ h s hs, fun h s hs => (ih_ev s (hvg s hs) x).symm ▸ h s hs⟩
        | orGate srcs =>
          simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hvg
          simp only [shiftProjGate, AC0GateOp.eval, List.any_map]; apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, Function.comp_def]
          exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, ih_ev s (hvg s hs) x ▸ h⟩,
            fun ⟨s, hs, h⟩ => ⟨s, hs, (ih_ev s (hvg s hs) x).symm ▸ h⟩⟩
        | mod3 _ => simp [ac0GateIsPure] at hpg
      refine ⟨fun i hi => ?_, by rw [List.map_append, List.all_append]; simp [ih_p, hgp], hd_step, fun k hk x => ?_⟩
      · by_cases hi' : i < gs'.length
        · rw [List.getElem_map, List.getElem_append_left hi']; simpa only [List.getElem_map] using ih_v i hi'
        · have hieg : i = gs'.length := (by simp at hi; omega); subst hieg; rw [List.getElem_map]; simp [hgv]
      · rw [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc]; by_cases hk' : k < gs'.length
        · rw [ac0EvalGates_lookup_app x _ [shiftProjGate G g] [] (by simp [hplen]; omega),
            ac0EvalGates_lookup_app (evalNC0Fn G x) gs' [g] [] (by simpa using hk'), ih_ev k hk' x]
        · have hkeg : k = gs'.length := (by simp at hk; omega); subst hkeg
          rw [ac0EvalGates_snoc, ac0EvalGates_snoc, OracleCircuit.lookup, OracleCircuit.lookup,
            List.getElem?_append_right (by rw [ac0EvalGates_length_eq]; simp [hplen]), List.getElem?_append_right
            (by rw [ac0EvalGates_length_eq]; simp), ac0EvalGates_length_eq, ac0EvalGates_length_eq]
          simp [hplen, hev_step x]
  obtain ⟨hv_out, hp_out, hd_out, hev_out⟩ := hinv C.gates (fun k hk => by simpa [hvc] using hwf.2 ⟨k, hk⟩) hpure
  have hwf_sub : (substProjAC0 G C).WellFormed := by
    refine ⟨by have hco := hwf.1; simp [substProjAC0, hplen]; omega, fun ⟨i, hi⟩ => ?_⟩
    change AC0GateOp.valid n i (GetElem.getElem (projPrep n ++ List.map (shiftProjGate G) C.gates) i
      (by simpa [substProjAC0] using hi)) = true
    by_cases hip : i < 2 * n + 2
    · rw [List.getElem_append_left (by rw [hplen]; exact hip)]; exact hp_val i (by rw [hplen]; exact hip)
    · rw [List.getElem_append_right (by rw [hplen]; omega)]
      have hv := hv_out (i - (projPrep n).length) (by simp [substProjAC0] at hi; rw [hplen]; omega)
      rwa [show 2 * n + 2 + (i - (projPrep n).length) = i by rw [hplen]; omega] at hv
  have hdep_eq : (substProjAC0 G C).depth = C.depth := by
    have hz : ∀ k, (List.replicate k 0).foldl max 0 = 0 := fun k => by
      induction k with | zero => rfl | succ k ih => rw [List.replicate_succ, List.foldl_cons]; exact ih
    unfold AC0Circuit.depth substProjAC0; rw [hd_out, List.foldl_append, hz]
  exact ⟨hwf_sub, rfl, by simp [IsPureAC0, substProjAC0, hp_pure, hp_out], hdep_eq, by simp [substProjAC0, hplen],
    fun x => hev_out C.output hwf.1 x⟩

/-- Elementary `Nat` quadratic growth lemma: `m ^ 2 ≤ 2 ^ m` for every `m ≥ 4`. -/
theorem nat_sq_le_pow_two {m : Nat} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m with | zero => omega | succ k ih =>
    rcases (by omega : k = 3 ∨ 4 ≤ k) with rfl | hk4
    · decide
    · calc (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 (ih hk4)
        _ = 2 ^ (k + 1) := by rw [pow_succ', Nat.mul_comm]

/-- Abstract arithmetic domination step for Boppana's lower bound over polynomial-size projections. -/
theorem bcs_ac0_arith_kill (B E e C0 m t : Nat) (hB : 1 ≤ B) (hE : 1 ≤ E) (he : 1 ≤ e)
    (hC0 : C0 = 896 * (B + 2 * E + 1)) (hm : m = 2 * e * (C0 + 2)) (ht : t = 2 ^ m + 1) :
    896 * (B + 2 * E * t + 1) ≤ 2 ^ (C0 + m + 1) ∧ e * (C0 + m + 1) < 2 ^ m := by
  have hm6 : 6 ≤ m := by rw [hm, hC0]; nlinarith
  have hrhs : 896 * (B + 2 * E * t + 1) ≤ 2 ^ (C0 + m + 1) := by
    have hpoly : B + 2 * E * t + 1 ≤ (B + 2 * E + 1) * (t + 1) := by nlinarith
    have h2m : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    calc 896 * (B + 2 * E * t + 1) ≤ 896 * ((B + 2 * E + 1) * (t + 1)) := Nat.mul_le_mul_left 896 hpoly
      _ = C0 * (t + 1) := by rw [hC0, Nat.mul_assoc]
      _ ≤ 2 ^ C0 * 2 ^ (m + 1) := Nat.mul_le_mul (Nat.lt_pow_self (by decide : 1 < 2)).le (by rw [ht, pow_succ']; omega)
      _ = 2 ^ (C0 + m + 1) := by rw [← pow_add, Nat.add_assoc]
  have hexp : e * (C0 + m + 1) < 2 ^ m := by
    calc e * (C0 + m + 1) ≤ e * (2 * m) := Nat.mul_le_mul_left e (by rw [hm, hC0]; nlinarith)
      _ = (2 * e) * m := by ring
      _ < m * m := Nat.mul_lt_mul_of_pos_right (by rw [hm, hC0]; nlinarith) (by linarith [hm6])
      _ ≤ 2 ^ m := nat_sq_le_pow_two (by linarith [hm6])
  exact ⟨hrhs, hexp⟩

/-- **`Prop 3.1` Transfer (`not_inPureAC0_of_projRed_maj`):** if `majWord ≤_proj L`, then `L ∉ InPureAC0`. -/
theorem not_inPureAC0_of_projRed_maj {L : Word → Bool} (hred : IsProjRed majWord L) : ¬ InPureAC0 L := by
  rintro ⟨dC, AC, kC, C, hwf, hvc, hpure, hdep, hsz, hev⟩; rcases hred with ⟨F, hFd0, hred_eval⟩
  let K := F.outCoeff + 2; let B2 := AC * K ^ kC * 2 ^ (F.outDeg * kC)
  let B := max 1 (4 + B2); let E := max 1 (F.outDeg * kC)
  have hBE : ∀ n : Nat, 1 ≤ n → max 1 (2 * n + 2 + (C (F.outLen n)).gates.length) ≤ B * n ^ E := fun n hn => by
    have hpow : 1 ≤ (n + 1) ^ F.outDeg := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hm1 : F.outLen n + 2 ≤ K * (n + 1) ^ F.outDeg := by have := F.out_le n; dsimp only [K]; nlinarith
    have hm2 : (F.outLen n + 2) ^ kC ≤ K ^ kC * (2 * n) ^ (F.outDeg * kC) := by
      have ha := Nat.pow_le_pow_left hm1 kC; rw [mul_pow, ← pow_mul] at ha
      exact ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : n + 1 ≤ 2 * n) _))
    have h1 : (C (F.outLen n)).gates.length ≤ B2 * n ^ E := by
      have hb : AC * (K ^ kC * (2 * n) ^ (F.outDeg * kC)) = B2 * n ^ (F.outDeg * kC) := by
        dsimp only [B2]; rw [mul_pow]; ring
      exact (((hsz _).trans (Nat.mul_le_mul_left AC hm2)).trans_eq hb).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < n) (le_max_right _ _)))
    have hn1 : 1 ≤ n ^ E := Nat.one_le_pow _ _ hn
    have h2n : 2 * n + 2 ≤ 4 * n ^ E := by have := Nat.le_self_pow (by omega : E ≠ 0) n; omega
    have hadd : (4 + B2) * n ^ E ≤ B * n ^ E := Nat.mul_le_mul_right _ (le_max_right _ _)
    rw [Nat.add_mul] at hadd; exact max_le (Nat.le_trans (by omega) (Nat.mul_le_mul (le_max_left _ _) hn1)) (by omega)
  let dTot := max 2 dC; let e := dTot - 1; let C0 := 896 * (B + 2 * E + 1); let m := 2 * e * (C0 + 2)
  let t := 2 ^ m + 1; let n := (2 ^ t) ^ 2; have hn1 : 1 ≤ n := Nat.one_le_pow 2 (2 ^ t) (Nat.one_le_pow t 2 (by omega))
  let D := substProjAC0 (F.circ n) (C (F.outLen n))
  obtain ⟨hDwf, hDvc, hDpure, hDdep, hDsz, hDev⟩ := substProjAC0_spec (F.circ n)
    (Nat.eq_zero_of_le_zero (hFd0 ▸ F.depth_le n)) (C (F.outLen n)) (hwf _) (hvc _) (hpure _)
  have hDcomp : ∀ w ∈ wordsOfLen n, D.eval w = majWord w := fun w hw => by
    rw [hDev w, hev _ _ ((mem_wordsOfLen_iff _ _).mpr (by simp [evalNC0Fn]))]
    have hFe : F.eval w = evalNC0Fn (F.circ n) w := by unfold NC0FnFamily.eval; rw [(mem_wordsOfLen_iff n w).mp hw]
    rw [← hFe, ← hred_eval w]
  let s := max 1 D.gates.length
  have hbopp := boppana97_maj_tc0_vs_pure_ac0.2.1 hn1 (le_max_left 2 _) (le_max_left 1 _)
    D hDwf hDvc hDpure (by rw [hDdep]; exact (hdep _).trans (le_max_right 2 _)) (le_max_right 1 _) hDcomp
  have hs_le : 2 * s ≤ 2 ^ (B + 2 * E * t) := by
    have hsz_b : s ≤ B * n ^ E := max_le (Nat.succ_le_of_lt (Nat.mul_pos (le_max_left 1 _) (Nat.one_le_pow _ _ hn1)))
      (by rw [hDsz]; exact Nat.le_trans (le_max_right 1 _) (hBE n hn1))
    have h2b : 2 * B ≤ 2 ^ B := by
      clear hn1 hDwf hDvc hDpure hDdep hDsz hDev hDcomp hbopp hsz_b
      induction B with | zero => decide | succ k ih => cases k with | zero => decide | succ k' => rw [pow_succ']; omega
    have hn2t : n = 2 ^ (2 * t) := by dsimp only [n]; rw [← pow_mul, Nat.mul_comm]
    calc 2 * s ≤ (2 * B) * (2 ^ (2 * t)) ^ E := by rw [← hn2t]; exact (Nat.mul_le_mul_left 2 hsz_b).trans_eq (by ring)
      _ ≤ 2 ^ B * 2 ^ (2 * E * t) := Nat.mul_le_mul h2b (by rw [← pow_mul, show (2 * t) * E = 2 * E * t by ring])
      _ = 2 ^ (B + 2 * E * t) := (pow_add 2 B (2 * E * t)).symm
  have hlog : Real.logb 2 ((2 * s : Nat) : ℝ) ≤ ((B + 2 * E * t : Nat) : ℝ) := by
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast (by omega : 0 < 2 * s))
      (by exact_mod_cast hs_le : ((2 * s : Nat) : ℝ) ≤ ((2 ^ (B + 2 * E * t) : Nat) : ℝ))
    have h2 : ((2 ^ (B + 2 * E * t) : Nat) : ℝ) = (2 : ℝ) ^ (B + 2 * E * t) := by push_cast; rfl
    rwa [h2, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hl
  obtain ⟨hrhs_nat, hexp_lt⟩ := bcs_ac0_arith_kill B E e C0 m t (le_max_left 1 _) (le_max_left 1 _) (by omega)
    rfl rfl rfl
  have hrhs : (896 * (Real.logb 2 ((2 * s : Nat) : ℝ) + 1)) ^ e ≤ (2 : ℝ) ^ (e * (C0 + m + 1)) := by
    have hlin : 896 * (Real.logb 2 ((2 * s : Nat) : ℝ) + 1) ≤ (2 : ℝ) ^ (C0 + m + 1) :=
      (by push_cast at hlog ⊢; linarith :
        896 * (Real.logb 2 ((2 * s : Nat) : ℝ) + 1) ≤ ((896 * (B + 2 * E * t + 1) : Nat) : ℝ)).trans
      (by exact_mod_cast hrhs_nat)
    have h1r : (1 : ℝ) ≤ ((2 * s : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * s)
    have hnn : 0 ≤ 896 * (Real.logb 2 ((2 * s : Nat) : ℝ) + 1) := by
      linarith [Real.logb_nonneg (b := 2) (by norm_num) h1r]
    calc (896 * (Real.logb 2 ((2 * s : Nat) : ℝ) + 1)) ^ e ≤ ((2 : ℝ) ^ (C0 + m + 1)) ^ e := pow_le_pow_left₀ hnn hlin e
      _ = (2 : ℝ) ^ (e * (C0 + m + 1)) := by rw [← pow_mul, Nat.mul_comm _ e]
  have hlhs : (2 : ℝ) ^ (2 ^ m) = Real.sqrt (n : ℝ) / 2 := by
    have hns : (n : ℝ) = ((2 ^ t : Nat) : ℝ) ^ 2 := by dsimp only [n]; push_cast; rfl
    have h2t : ((2 ^ t : Nat) : ℝ) = (2 : ℝ) ^ (2 ^ m) * 2 := by dsimp only [t]; push_cast; rw [pow_succ]
    rw [hns, Real.sqrt_sq (by positivity), h2t]; ring
  change Real.sqrt (n : ℝ) / 2 ≤ (896 * (Real.logb 2 ((2 * s : Nat) : ℝ) + 1)) ^ e at hbopp
  linarith [hbopp, hrhs, hlhs, (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hexp_lt]

/-- **`Prop 3.1` (`ψ_n ∉ pure AC⁰`):** `bcsPsiLastBitLang ∉ InPureAC0`. -/
theorem bcsPsiLastBitLang_not_pure_ac0 : ¬ InPureAC0 bcsPsiLastBitLang :=
  not_inPureAC0_of_projRed_maj majWord_projRed_bcsPsiLastBitLang

/-- **`Prop 3.1` (`ψ₀ ∉ pure AC⁰`):** `bcsPsiFirstBitLang ∉ InPureAC0`. -/
theorem bcsPsiFirstBitLang_not_pure_ac0 : ¬ InPureAC0 bcsPsiFirstBitLang :=
  not_inPureAC0_of_projRed_maj majWord_projRed_bcsPsiFirstBitLang

/-- **`Prop 3.1` (`ψ_j ∉ pure AC⁰`):** For every coordinate `j`, `bcsPsiCoordLang j ∉ InPureAC0`. -/
theorem bcsPsiCoordLang_not_pure_ac0 (j : Nat) : ¬ InPureAC0 (bcsPsiCoordLang j) :=
  not_inPureAC0_of_projRed_maj (majWord_projRed_bcsPsiCoordLang j)

/-- **Explicit Depth-`d` Pure-`AC⁰` Size Lower Bound for `bcsPsiLastBitLang` (`Prop 3.1`).** -/
theorem bcsPsiLastBitLang_pure_ac0_size_lb {n d s : Nat} (hn : 1 ≤ n) (hd : 2 ≤ d) (hs : 1 ≤ s)
    (C : AC0Circuit) (hwf : C.WellFormed) (hvc : C.varCount = 1 + 3 * padOddLen n)
    (hpure : IsPureAC0 C) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s)
    (hcomp : ∀ w ∈ wordsOfLen (1 + 3 * padOddLen n), C.eval w = bcsPsiLastBitLang w) :
    Real.sqrt (n : ℝ) / 2 ≤ (896 * (Real.logb 2 ((2 * (2 * n + 2 + s) : Nat) : ℝ) + 1)) ^ (d - 1) := by
  let G := rGenNC0Fn 0 false n; let D := substProjAC0 G C
  obtain ⟨hDwf, hDvc, hDpure, hDdep, hDsz, hDev⟩ := substProjAC0_spec G
    (Nat.eq_zero_of_le_zero ((rGenNC0Family 0 false).depth_le n)) C hwf hvc hpure
  have hDcomp : ∀ w ∈ wordsOfLen n, D.eval w = majWord w := fun w hw => by
    have hwl := (mem_wordsOfLen_iff n w).mp hw; rw [hDev w]; have hGev : evalNC0Fn G w = rPaper w := by
      have hf := rGenNC0Family_eval 0 false w; simp only [NC0FnFamily.eval, rGenNC0Family] at hf
      have hcg : ∀ {k₁ k₂ : Nat}, k₁ = k₂ → evalNC0Fn (rGenNC0Fn 0 false k₁) w = evalNC0Fn (rGenNC0Fn 0 false k₂) w :=
        fun h => by subst h; rfl
      rw [show G = rGenNC0Fn 0 false n from rfl, hcg hwl.symm]; simpa [rPaper] using hf
    rw [hGev, hcomp (rPaper w) ((mem_wordsOfLen_iff _ _).mpr (by simp [rPaper, rGen_length, (padOdd_spec w).1, hwl]))]
    exact (rPaper_and_rFixedAt_spec w 0).1
  exact boppana97_maj_tc0_vs_pure_ac0.2.1 hn hd (by omega : 1 ≤ 2 * n + 2 + s) D hDwf hDvc hDpure
    (by rw [hDdep]; exact hdep) (by rw [hDsz]; omega) hDcomp

/-! ## Section 3: Repaired `Proposition 1.4` (Coordinate Bias `1 / 2ⁿ` & `2 / √n` Tail Bound) -/

/-- Number of `x ∈ {0,1}ⁿ` whose `i`-th coordinate changes under `ψ` (`bcsPsiList`). -/
def badCount (n i : Nat) : Nat :=
  ((wordsOfLen n).filter (fun x => decide ((bcsPsiList x).getD i false ≠ x.getD i false))).length

/-- Empirical disagreement probability `Pr_{x ∈ {0,1}ⁿ}[ψ_i(x) ≠ x_i] = badCount n i / 2ⁿ`. -/
noncomputable def badProb (n i : Nat) : ℝ := ((badCount n i : Nat) : ℝ) / (2 : ℝ) ^ n

/-- Splitting `dtkMark (L ++ [false] ++ R)` at the pivot `false`: if `L` has zero unmarked `1`s,
marking commutes cleanly; otherwise the pivot `false` at `L.length` is necessarily marked. -/
theorem dtkMark_split_false (L R : Word) :
    (countUnmarked (dtkMark L) true = 0 →
      dtkMark (L ++ [false] ++ R) = dtkMark L ++ [⟨false, false⟩] ++ dtkMark R) ∧
    (0 < countUnmarked (dtkMark L) true →
      (GetElem.getElem (dtkMark (L ++ [false] ++ R)) L.length (by simp [dtkMark_length])).marked = true) := by
  let x := L ++ [false] ++ R; let s0 := dtkMark L ++ [⟨false, false⟩] ++ dtkMark R
  have hx_len : x.length = L.length + 1 + R.length := (by simp [x]; omega)
  have hs0_len : s0.length = x.length := by simp [s0, x, dtkMark_length]
  have h1 : DTKReach (initMarked L ++ [⟨false, false⟩] ++ initMarked R) (dtkMark L ++ [⟨false, false⟩] ++
      initMarked R) := by
    rw [List.append_assoc (initMarked L), List.append_assoc (dtkMark L)]
    exact dtkReach_append_mid [] ([⟨false, false⟩] ++ initMarked R) (dtkMark_reach_and_terminal L).1
  have h2 : DTKReach (dtkMark L ++ [⟨false, false⟩] ++ initMarked R) s0 :=
    dtkReach_append_mid (dtkMark L ++ [⟨false, false⟩]) [] (dtkMark_reach_and_terminal R).1 |>
      fun h => by simpa only [List.append_nil] using h
  have hr0 : DTKReach (initMarked x) s0 := by
    rw [show initMarked x = initMarked L ++ [⟨false, false⟩] ++ initMarked R by simp [x, initMarked, List.append_assoc]]
    exact h1.trans h2
  have hpref_len : (dtkMark L ++ [(⟨false, false⟩ : MarkedBit)]).length = L.length + 1 := by simp [dtkMark_length]
  refine ⟨fun hb0 => ?_, fun hbpos => ?_⟩
  · have hnoL : ∀ k (hk : k < (dtkMark L).length), GetElem.getElem (dtkMark L) k hk ≠ ⟨true, false⟩ := fun k hk h => by
      rw [countUnmarked_eq_count, List.count_eq_zero, List.mem_map] at hb0
      exact hb0 ⟨⟨true, false⟩, h ▸ List.getElem_mem hk, rfl⟩
    have hterm : DTKTerminal s0 := by
      intro i j ⟨hij, hi, hj, hsi, hsj, hmid⟩; have hLi : L.length + 1 ≤ i := by
        by_contra hlt; by_cases hiL : i < L.length
        · rw [List.getElem_append_left (by rw [hpref_len]; omega), List.getElem_append_left (by simp [dtkMark_length,
            hiL])] at hsi
          exact hnoL i (by simp [dtkMark_length, hiL]) hsi
        · have hieq : i = L.length := (by omega); subst hieq
          rw [List.getElem_append_left (by rw [hpref_len]; omega), List.getElem_append_right
            (by simp [dtkMark_length])] at hsi; simp [dtkMark_length] at hsi
      simp only [s0, List.length_append, List.length_singleton, dtkMark_length] at hi hj
      have hiR : i - (L.length + 1) < (dtkMark R).length := (by rw [dtkMark_length]; omega)
      have hjR : j - (L.length + 1) < (dtkMark R).length := (by rw [dtkMark_length]; omega)
      have hgetR : ∀ t (ht : t < (dtkMark R).length),
          GetElem.getElem s0 (L.length + 1 + t) (by simp [s0, dtkMark_length]; rw [dtkMark_length] at ht; omega) =
            GetElem.getElem (dtkMark R) t ht := fun t _ => by
        simp only [s0]; rw [List.getElem_append_right (by rw [hpref_len]; omega)]
        simp only [hpref_len, Nat.add_sub_cancel_left]
      exact (dtkMark_reach_and_terminal R).2 _ _ ⟨by omega, hiR, hjR,
        (by have hg := hgetR _ hiR
            simp only [show L.length + 1 + (i - (L.length + 1)) = i by omega] at hg; exact hg.symm.trans hsi),
        (by have hg := hgetR _ hjR
            simp only [show L.length + 1 + (j - (L.length + 1)) = j by omega] at hg; exact hg.symm.trans hsj),
        fun k hk _ _ => (congrArg MarkedBit.marked (hgetR k hk).symm).trans (hmid (L.length + 1 + k)
          (by simp [s0, dtkMark_length]; rw [dtkMark_length] at hk; omega) (by omega) (by omega))⟩
    exact (dtkMark_eq_of_terminal hr0 hterm).symm
  · rw [countUnmarked_eq_count] at hbpos; obtain ⟨m, hm, hm_eq⟩ := List.mem_map.mp (List.count_pos_iff.mp hbpos)
    have hm1 : m = ⟨true, false⟩ := (by rcases m with ⟨b, mk⟩; cases mk <;> cases b <;> simp_all)
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := List.mem_iff_getElem.mp (hm1 ▸ hm)
    have hright : ∀ l : List MarkedBit, (∃ i, ∃ hi : i < l.length, l[i] = ⟨true, false⟩) → ∃ p, ∃ hp : p < l.length,
        l[p] = ⟨true, false⟩ ∧ ∀ k, ∀ hk : k < l.length, p < k → l[k] ≠ ⟨true, false⟩ := fun l => by
      induction l with | nil => rintro ⟨_, hi, _⟩; simp at hi | cons _ tl ih =>
        intro hex; by_cases htl : ∃ i, ∃ hi : i < tl.length, tl[i] = ⟨true, false⟩
        · obtain ⟨p, hp, hpt, hno⟩ := ih htl; exact ⟨p + 1, by simp [hp], hpt, fun k hk hpk => by
            cases k with | zero => omega | succ k' => exact hno k' (by simp at hk; omega) (by omega)⟩
        · rcases hex with ⟨i, hi, hit⟩; cases i with
          | zero => exact ⟨0, Nat.succ_pos _, hit, fun k hk _ hkt => by
              cases k with | zero => omega | succ k' => exact htl ⟨k', by simp at hk; omega, hkt⟩⟩
          | succ i' => exact absurd ⟨i', by simp at hi; omega, hit⟩ htl
    obtain ⟨p, hp, hpt, hno⟩ := hright (dtkMark L) ⟨i₀, hi₀, hi₀_eq⟩
    have hpL : p < L.length := by simpa [dtkMark_length] using hp
    have hs0_p : s0[p]'(by omega) = ⟨true, false⟩ := by
      rw [List.getElem_append_left (by rw [hpref_len]; omega), List.getElem_append_left hp]; exact hpt
    have hs0_m : s0[L.length]'(by omega) = ⟨false, false⟩ := by
      rw [List.getElem_append_left (by rw [hpref_len]; omega), List.getElem_append_right (by simp [dtkMark_length])]
      simp [dtkMark_length]
    have hmid_L : ∀ k (hk : k < s0.length), p < k → k < L.length → (s0[k]).marked = true := fun k hk hpk hkL => by
      have hkL' : k < (dtkMark L).length := by simp [dtkMark_length, hkL]
      rw [List.getElem_append_left (by rw [hpref_len]; omega), List.getElem_append_left hkL']
      rcases hmc : GetElem.getElem (dtkMark L) k hkL' with ⟨b, mk⟩; cases mk
      · cases b
        · exact False.elim (dtkTerminal_no_10_unmarked (dtkMark_reach_and_terminal L).2 _ p k hp hkL' hpk rfl hpt hmc)
        · exact False.elim (hno k hkL' hpk hmc)
      · rfl
    let s1 := markPairAt s0 p L.length; have hfin := (dtkFinish_spec s1).1; have hr1 : DTKReach (initMarked x) s1 :=
      hr0.trans (.step ⟨p, L.length, ⟨hpL, by omega, by omega, hs0_p, hs0_m, hmid_L⟩, rfl⟩ (.refl _))
    have hdtk : dtkFinish s1 = dtkMark x := dtkMark_eq_of_terminal (hr1.trans hfin) (dtkFinish_spec s1).2
    have hm1_L : (GetElem.getElem s1 L.length (by simp [s1, hs0_len, hx_len]; omega)).marked = true := by
      rw [markPairAt_getElem s0 p L.length L.length (by simp; rw [hs0_len, hx_len]; omega)]; simp
    simpa only [hdtk] using dtkReach_marked_mono hfin (k := L.length) (by simp [s1, hs0_len, hx_len]; omega)
      (by rw [hdtk, dtkMark_length, hx_len]; omega) hm1_L

/-- Exact characterization of when `ψ` flips coordinate `i < x.length`. -/
theorem bcsPsi_coord_ne_iff {x : Word} {i : Nat} (hi : i < x.length) :
    (bcsPsiList x).getD i false ≠ x[i] ↔ x[i] = false ∧ countUnmarked (dtkMark (x.take i)) true = 0 ∧
      countUnmarked (dtkMark (x.drop (i + 1))) false ≤ countUnmarked (dtkMark (x.take i)) false := by
  have hpsi : (bcsPsiList x).getD i false = GetElem.getElem (bcsPsiList x) i (by simp [bcsPsiList_length]; omega) :=
    list_getD_of_lt _ _ false
  rw [hpsi, bcsPsiList_getElem_eq x hi]
  have hu_le : ∀ l : List MarkedBit, countUnmarked l false ≤ (l.filter (fun m => !m.marked)).length := fun l => by
    induction l with | nil => simp [countUnmarked, unmarkedBits] | cons m _ ih =>
      rw [countUnmarked_cons, List.filter_cons]; cases m.marked <;> cases m.bit <;> simp <;> omega
  have hbit_i := dtkMark_getElem_bit x hi (by simp [dtkMark_length, hi])
  cases hxi : x[i]
  · have hsplit : x = x.take i ++ [false] ++ x.drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i x, List.drop_eq_getElem_cons hi, hxi]
      simp [List.append_assoc]
    have hL_len : (x.take i).length = i := List.length_take_of_le (le_of_lt hi)
    by_cases hb : countUnmarked (dtkMark (x.take i)) true = 0
    · have hm_eq := (dtkMark_split_false (x.take i) (x.drop (i + 1))).1 hb; rw [← hsplit] at hm_eq
      have hmi : GetElem.getElem (dtkMark x) i (by simp [dtkMark_length, hi]) = ⟨false, false⟩ := by
        have hg : GetElem.getElem (dtkMark (x.take i) ++ [⟨false, false⟩] ++ dtkMark (x.drop (i + 1))) i
            (by simp [dtkMark_length, hL_len]) = ⟨false, false⟩ := by
          rw [List.getElem_append_left (by simp [dtkMark_length, hL_len]),
            List.getElem_append_right (by simp [dtkMark_length, hL_len])]; simp [dtkMark_length, hL_len]
        simpa only [← hm_eq] using hg
      have htake_eq : (dtkMark x).take i = dtkMark (x.take i) := by
        rw [hm_eq, List.append_assoc, List.take_append_of_le_length (by simp [dtkMark_length, hL_len])]
        exact List.take_of_length_le (by simp [dtkMark_length, hL_len])
      have hfilt_L : (((dtkMark x).take i).filter (fun m => !m.marked)).length =
          countUnmarked (dtkMark (x.take i)) false := by
        rw [htake_eq]; have hxb := bool_count_true_add_false (unmarkedBits (dtkMark (x.take i)))
        rw [unmarkedBits_length] at hxb
        have huc : unmarkedCount (dtkMark (x.take i)) = ((dtkMark (x.take i)).filter (fun m => !m.marked)).length := rfl
        unfold countUnmarked at hb ⊢; omega
      have hrank_L := unmarked_rank_eq_sub_marked (dtkMark x) (j := i) (by rw [dtkMark_length]; exact le_of_lt hi)
      have ha_eq : countUnmarked (dtkMark x) false =
          countUnmarked (dtkMark (x.take i)) false + 1 + countUnmarked (dtkMark (x.drop (i + 1))) false := by
        rw [hm_eq, countUnmarked_append, countUnmarked_append, show countUnmarked [⟨false, false⟩] false = 1 from rfl]
      simp only [hmi, Bool.false_eq_true, ↓reduceIte, ha_eq, hb, true_and, ne_eq, decide_eq_false_iff_not, not_not]
      omega
    · have hm_true := (dtkMark_split_false (x.take i) (x.drop (i + 1))).2 (Nat.pos_of_ne_zero hb)
      simp only [← hsplit, hL_len] at hm_true
      simp only [hm_true, ↓reduceIte, hb, false_and, and_false, ne_eq, not_true_eq_false]
  · simp only [Bool.true_eq_false, false_and, iff_false, ne_eq, not_not]; split_ifs with hm
    · simp only
    · have hti : GetElem.getElem (dtkMark x) i (by simp [dtkMark_length, hi]) = ⟨true, false⟩ := by
        have hmf : (GetElem.getElem (dtkMark x) i (by simp [dtkMark_length, hi])).marked = false :=
          Bool.eq_false_iff.mpr hm
        cases hcell : GetElem.getElem (dtkMark x) i (by simp [dtkMark_length, hi])
        rw [hcell] at hbit_i hmf; dsimp only at hbit_i hmf; subst hbit_i hmf; rw [hxi]
      have hdrop0 : countUnmarked ((dtkMark x).drop i) false = 0 := by
        rw [countUnmarked_eq_count, List.count_eq_zero, List.mem_map]; rintro ⟨m, hm_d, hm1⟩
        obtain ⟨k, hk_d, rfl⟩ := List.mem_iff_getElem.mp hm_d; rw [List.length_drop] at hk_d
        have hki : i + k < (dtkMark x).length := (by omega)
        rw [List.getElem_drop] at hm1; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hm1
        rcases k with _ | k'
        · simp only [Nat.add_zero] at hm1; rw [hti] at hm1; cases hm1.2
        · exact dtkTerminal_no_10_unmarked (dtkMark_reach_and_terminal x).2 _ i (i + (k' + 1))
            (by simp [dtkMark_length, hi]) hki (by omega) rfl hti
            (by rcases hmc : GetElem.getElem (dtkMark x) (i + (k' + 1)) hki with ⟨b, mk⟩
                simp only [hmc] at hm1; rcases hm1 with ⟨rfl, rfl⟩; rfl)
      have hsplit_c : countUnmarked (dtkMark x) false =
          countUnmarked ((dtkMark x).take i) false + countUnmarked ((dtkMark x).drop i) false :=
        (by conv_lhs => rw [← List.take_append_drop i (dtkMark x)]; exact countUnmarked_append _ _ _)
      have ha_le : countUnmarked (dtkMark x) false ≤ (((dtkMark x).take i).filter (fun m => !m.marked)).length := by
        rw [hsplit_c, hdrop0, Nat.add_zero]; exact hu_le _
      have hrank_i := unmarked_rank_eq_sub_marked (dtkMark x) (j := i) (by rw [dtkMark_length]; exact le_of_lt hi)
      exact decide_eq_true (by omega)

/-- Splitting `wordsOfLen (a + b)` filter counts into prefix-suffix sums. -/
theorem wordsOfLen_add_filter (a b : Nat) (P : Word → Bool) : ((wordsOfLen (a + b)).filter P).length =
    natSum (wordsOfLen a) (fun L => ((wordsOfLen b).filter (fun R => P (L ++ R))).length) := by
  induction a generalizing P with
  | zero => rw [Nat.zero_add]; simp [wordsOfLen, natSum]
  | succ a ih =>
    rw [Nat.add_right_comm, wordsOfLen, List.filter_append, List.length_append, bcs_length_filter_map,
      bcs_length_filter_map, ih (fun x => P (false :: x)), ih (fun x => P (true :: x)), wordsOfLen,
      natSum_append, natSum_map, natSum_map]; rfl

/-- Upper bound `countUnmarked (dtkMark x) false < n + 1` for any `x ∈ wordsOfLen n`. -/
theorem countUnmarked_false_lt_of_mem {n : Nat} {x : Word} (hx : x ∈ wordsOfLen n) :
    countUnmarked (dtkMark x) false < n + 1 := by
  have := unmarkedCount_le_length (dtkMark x); rw [dtkMark_length, (mem_wordsOfLen_iff n x).mp hx] at this
  have hxb := bool_count_true_add_false (unmarkedBits (dtkMark x)); rw [unmarkedBits_length] at hxb
  unfold countUnmarked; omega

/-- Exact `badCount n i` census formula `∑_{u=0}^{min i m} binom(i, ⌊(i-u)/2⌋) * binom(m, ⌊(m-u)/2⌋)`. -/
theorem badCount_eq_sum_choose {n i : Nat} (hi : i < n) :
    badCount n i = natSum (List.range (min i (n - 1 - i) + 1)) fun u =>
      Nat.choose i ((i - u) / 2) * Nat.choose (n - 1 - i) ((n - 1 - i - u) / 2) := by
  let m := n - 1 - i; have hnm : n = i + (1 + m) := by omega
  have hswap : ∀ {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat),
      natSum xs (fun x => natSum ys (fun y => f x y)) = natSum ys (fun y => natSum xs (fun x => f x y)) :=
    fun xs ys f => by induction xs with
      | nil => simp only [natSum_nil]; induction ys with | nil => rfl | cons _ _ ihy => rw [natSum_cons, ← ihy]
      | cons _ _ ihx => simp only [natSum_cons, ihx, natSum_add]
  have hind : ∀ {α : Type} (xs : List α) (p : α → Bool),
      natSum xs (fun x => if p x then 1 else 0) = (xs.filter p).length := fun xs p => by
    induction xs with | nil => rfl | cons x _ ih =>
      simp only [natSum_cons, List.filter_cons, ih]; cases p x <;> (simp; try omega)
  have hsplit : badCount n i = natSum (wordsOfLen i) fun L => if countUnmarked (dtkMark L) true = 0 then
      ((wordsOfLen m).filter fun R =>
        decide (countUnmarked (dtkMark R) false ≤ countUnmarked (dtkMark L) false)).length else 0 := by
    unfold badCount; rw [hnm, wordsOfLen_add_filter]; refine natSum_congr fun L hL => ?_
    have hLl := (mem_wordsOfLen_iff i L).mp hL
    rw [show 1 + m = m + 1 from Nat.add_comm 1 m, wordsOfLen, List.filter_append, List.length_append]
    have hnil_t : ((wordsOfLen m).map (true :: ·)).filter (fun R =>
        decide ((bcsPsiList (L ++ R)).getD i false ≠ (L ++ R).getD i false)) = [] := by
      rw [List.filter_eq_nil_iff]; intro R hRm; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hRm
      have hlt : i < (L ++ true :: r).length := (by simp [hLl])
      have hget : GetElem.getElem (L ++ true :: r) i hlt = true := by
        rw [List.getElem_append_right (by omega)]; simp [hLl]
      rw [list_getD_of_lt _ hlt, decide_eq_true_eq, bcsPsi_coord_ne_iff hlt, hget]; simp
    have hpred : ∀ R : Word,
        decide ((bcsPsiList (L ++ false :: R)).getD i false ≠ (L ++ false :: R).getD i false) =
        if countUnmarked (dtkMark L) true = 0 then
          decide (countUnmarked (dtkMark R) false ≤ countUnmarked (dtkMark L) false) else false := fun R => by
      have hlt : i < (L ++ false :: R).length := (by simp [hLl])
      have hget : GetElem.getElem (L ++ false :: R) i hlt = false := by
        rw [List.getElem_append_right (by omega)]; simp [hLl]
      have htk : (L ++ false :: R).take i = L := by rw [← hLl, List.take_left]
      have hdr : (L ++ false :: R).drop (i + 1) = R := by
        rw [← hLl, show L ++ false :: R = (L ++ [false]) ++ R by simp, List.drop_append_of_le_length (by simp)]; simp
      rw [list_getD_of_lt _ hlt]
      have hiff : ((bcsPsiList (L ++ false :: R)).getD i false ≠ GetElem.getElem (L ++ false :: R) i hlt) ↔
          (countUnmarked (dtkMark L) true = 0 ∧ countUnmarked (dtkMark R) false ≤ countUnmarked (dtkMark L) false) := by
        rw [bcsPsi_coord_ne_iff hlt, hget, htk, hdr]; simp
      by_cases hb : countUnmarked (dtkMark L) true = 0
      · simp only [hb, ↓reduceIte]; exact Bool.eq_iff_iff.mpr (by simpa [hb] using hiff)
      · simp only [hb, ↓reduceIte, Bool.eq_false_iff, ne_eq]; intro h; exact hb (hiff.mp (decide_eq_true_eq.mp h)).1
    rw [hnil_t, List.length_nil, Nat.add_zero, bcs_length_filter_map]; by_cases hb : countUnmarked (dtkMark L) true = 0
    · simp only [hb, ↓reduceIte]; congr 1; exact List.filter_congr fun R _ => by simpa [hb] using hpred R
    · simp only [hb, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro R _; simpa [hb] using hpred R
  have hpart_R : ∀ L ∈ wordsOfLen i, (if countUnmarked (dtkMark L) true = 0 then ((wordsOfLen m).filter fun R =>
          decide (countUnmarked (dtkMark R) false ≤ countUnmarked (dtkMark L) false)).length else 0) =
      natSum (List.range (min i m + 1)) fun u => (if countUnmarked (dtkMark L) true = 0 ∧
          u ≤ countUnmarked (dtkMark L) false then 1 else 0) *
        ((wordsOfLen m).filter fun R => decide (countUnmarked (dtkMark R) false = u)).length := fun L hL => by
    have haL_le := Nat.lt_succ_iff.mp (countUnmarked_false_lt_of_mem hL)
    by_cases hb : countUnmarked (dtkMark L) true = 0
    · simp only [hb, ↓reduceIte, true_and]
      rw [← sum_filter_partition_range (wordsOfLen m) (fun R => decide (countUnmarked (dtkMark R) false ≤
          countUnmarked (dtkMark L) false)) (fun R => countUnmarked (dtkMark R) false) (min i m + 1) fun R hR hle => by
        have := Nat.lt_succ_iff.mp (countUnmarked_false_lt_of_mem hR); have := decide_eq_true_eq.mp hle; omega]
      refine natSum_congr fun u _ => ?_; by_cases hu : u ≤ countUnmarked (dtkMark L) false
      · simp only [hu, ↓reduceIte, Nat.one_mul]; congr 1; apply List.filter_congr; intro R _; apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨le_trans (le_of_eq h) hu, h⟩⟩
      · simp only [hu, ↓reduceIte, Nat.zero_mul, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro R _; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    · simp [hb, natSum_const]
  have hi_sum : ∀ u : Nat, u ≤ min i m → ((wordsOfLen i).filter fun L =>
        decide (countUnmarked (dtkMark L) true = 0 ∧
            u ≤ countUnmarked (dtkMark L) false)).length = Nat.choose i ((i - u) / 2) := fun u hu => by
    have hsp := sum_filter_partition_range (wordsOfLen i)
      (fun L => decide (countUnmarked (dtkMark L) true = 0 ∧ u ≤ countUnmarked (dtkMark L) false))
      (fun L => countUnmarked (dtkMark L) false) (i + 1) fun L hL _ => countUnmarked_false_lt_of_mem hL
    have hns_map : ∀ {α β : Type} (l : List α) (f : α → β) (q : β → Nat),
        natSum (l.map f) q = natSum l (fun x => q (f x)) := fun l f q => by
      induction l with | nil => rfl | cons x xs ih => simp [natSum_cons, ih]
    have hns_rev : ∀ l : List Nat, ∀ f : Nat → Nat, natSum l.reverse f = natSum l f := fun l f => by
      induction l with | nil => rfl | cons x xs ih => simp [natSum_append, ih, Nat.add_comm]
    have hrev_sum : ∀ (N K : Nat) (h : Nat → Nat), K ≤ N →
        natSum (List.range (N + 1)) (fun a => if N - K ≤ a then h (N - a) else 0) =
          natSum (List.range (K + 1)) h := fun N K h hK => by
      let g : Nat → Nat := fun d => if d ≤ K then h d else 0
      have hre : (List.range (N + 1)).map (fun a => N - a) = (List.range (N + 1)).reverse := by
        apply List.ext_getElem (by simp); intro k _ _; simp [List.getElem_reverse]; try omega
      have hcon : natSum (List.range (N + 1)) (fun a => if N - K ≤ a then h (N - a) else 0) =
          natSum (List.range (N + 1)) g := by
        rw [natSum_congr (g := fun a => g (N - a)) fun a ha => by
          have := List.mem_range.mp ha
          by_cases ha' : N - K ≤ a <;> simp [g, ha', show N - a ≤ K ↔ N - K ≤ a by omega]]
        rw [← hns_map, hre, hns_rev]
      have hcut : ∀ M, K ≤ M → natSum (List.range (M + 1)) g = natSum (List.range (K + 1)) h := by
        intro M hM; induction M with
        | zero =>
          obtain rfl : K = 0 := by omega
          exact natSum_congr fun d hd => by simp [g, Nat.lt_one_iff.mp (List.mem_range.mp hd)]
        | succ M' ih =>
          rcases Nat.eq_or_lt_of_le hM with rfl | hlt
          · exact natSum_congr fun d hd => by simp [g, Nat.lt_succ_iff.mp (List.mem_range.mp hd)]
          · rw [List.range_succ, natSum_append, natSum_cons, natSum_nil, show g (M' + 1) = 0 from
              ite_eq_right_iff.mpr (fun hc => by omega), Nat.add_zero, Nat.add_zero, ih (by omega)]
      exact hcon.trans (hcut N hK)
    have heven_sum : ∀ (M : Nat) (g : Nat → Nat), natSum (List.range (M + 1)) (fun d => if d % 2 ≠ 0 then 0 else
        g (d / 2)) = natSum (List.range (M / 2 + 1)) g := fun M g => by
      induction M with | zero => simp [natSum] | succ M' ih =>
        rw [List.range_succ, natSum_append, natSum_cons, natSum_nil, Nat.add_zero, ih]
        by_cases hm : (M' + 1) % 2 ≠ 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hm h), Nat.add_zero, show (M' + 1) / 2 = M' / 2 by omega]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hm), show (M' + 1) / 2 = M' / 2 + 1 by omega]
          conv_rhs => rw [List.range_succ, natSum_append, natSum_cons, natSum_nil, Nat.add_zero]
    rw [← hsp]; have hcongr : natSum (List.range (i + 1)) (fun a => ((wordsOfLen i).filter (fun L =>
          decide (countUnmarked (dtkMark L) true = 0 ∧ u ≤ countUnmarked (dtkMark L) false) &&
          decide (countUnmarked (dtkMark L) false = a))).length) =
        natSum (List.range (i + 1)) (fun a => if i - (i - u) ≤ a then (if (i - a) % 2 ≠ 0 then 0 else
          Nat.choose i ((i - a) / 2) - (if (i - a) / 2 = 0 then 0 else Nat.choose i ((i - a) / 2 - 1))) else 0) := by
      refine natSum_congr fun a ha => ?_; have hai : a ≤ i := Nat.lt_succ_iff.mp (List.mem_range.mp ha)
      by_cases hua : i - (i - u) ≤ a
      · simp only [hua, ↓reduceIte]; have hua' : u ≤ a := by omega
        have hc := corollary4_2_part1 i a 0 (by omega); rw [Nat.add_zero] at hc; rw [← hc]
        congr 1; apply List.filter_congr; intro L _; apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun ⟨⟨ht, _⟩, ha'⟩ => ⟨ha', ht⟩, fun ⟨ha', ht⟩ => ⟨⟨ht, ha'.symm ▸ hua'⟩, ha'⟩⟩
      · simp only [hua, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro L _
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [hcongr, hrev_sum i (i - u) (fun d => if d % 2 ≠ 0 then 0 else Nat.choose i (d / 2) - (if d / 2 = 0 then
        0 else Nat.choose i (d / 2 - 1))) (by omega), heven_sum (i - u) (fun k => Nat.choose i k - (if k = 0
        then 0 else Nat.choose i (k - 1))), choose_telescope_sum i ((i - u) / 2) (by omega)]
  rw [hsplit, natSum_congr hpart_R, hswap]; refine natSum_congr fun u hu => ?_
  have hum : u ≤ min i m := Nat.lt_succ_iff.mp (List.mem_range.mp hu)
  have hm_c : ((wordsOfLen m).filter fun R => decide (countUnmarked (dtkMark R) false = u)).length =
      Nat.choose m ((m - u) / 2) := by simpa using corollary4_2_part2 m u (by omega)
  have hind_L := hind (wordsOfLen i) (fun L => decide (countUnmarked (dtkMark L) true = 0 ∧
      u ≤ countUnmarked (dtkMark L) false)); simp only [decide_eq_true_eq] at hind_L
  rw [natSum_congr (fun L _ => Nat.mul_comm _ _), ← natSum_mul_left, hm_c, hind_L, hi_sum u hum, Nat.mul_comm]

/-- **`[BCS13-E4]` Paper-Claim Refutation (`badProb 2 0 = 1/4 > 1/8`):**
At `n = 2, i = 0`, `badCount 2 0 = 1` and `badProb 2 0 = 1 / 4`, explicitly refuting the
off-by-one `1 / 2^{n + 1}` normalization typo in the paper's `Prop 1.4` formula. -/
theorem badProb_n2_refutes_one_over_pow_two_succ : badCount 2 0 = 1 ∧ badProb 2 0 = (1 : ℝ) / 4 ∧
    badProb 2 0 ≠ (1 : ℝ) / (2 : ℝ) ^ (2 + 1) ∧ (1 : ℝ) / (2 : ℝ) ^ (2 + 1) < badProb 2 0 := by
  have hbc : badCount 2 0 = 1 := (by rw [badCount_eq_sum_choose (n := 2) (i := 0) (by omega)]; norm_num [natSum])
  have hbp : badProb 2 0 = (1 : ℝ) / 4 := (by unfold badProb; rw [hbc]; norm_num)
  refine ⟨hbc, hbp, ?_, ?_⟩ <;> rw [hbp] <;> norm_num

/-- Summing `M.choose ((M - u) / 2)` over `u ≤ M` equals `2 ^ M`. -/
theorem sum_choose_half_eq_pow_two (M : Nat) :
    natSum (List.range (M + 1)) (fun u => Nat.choose M ((M - u) / 2)) = 2 ^ M := by
  have hcongr : natSum (List.range (M + 1)) (fun u => Nat.choose M ((M - u) / 2)) = natSum (List.range (M + 1))
      (fun u => ((wordsOfLen M).filter (fun x => true && decide (countUnmarked (dtkMark x) false = u))).length) :=
    natSum_congr fun u hu => by simpa using (corollary4_2_part2 M u (Nat.lt_succ_iff.mp (List.mem_range.mp hu))).symm
  rw [hcongr, sum_filter_partition_range (wordsOfLen M) (fun _ => true)
    (fun x => countUnmarked (dtkMark x) false) (M + 1) fun x hx _ => countUnmarked_false_lt_of_mem hx]; simp

/-- Tight elementary central-binomial upper bound: `(M + 1) * (M.choose (M / 2)) ^ 2 ≤ 4 ^ M`. -/
theorem mul_central_binom_sq_le_pow_four (M : Nat) : (M + 1) * (Nat.choose M (M / 2)) ^ 2 ≤ 4 ^ M := by
  have hrec : ∀ k : Nat, 2 * (2 * k + 1).choose k = (2 * k + 2).choose (k + 1) ∧
      (k + 1) * (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := fun k => by
    have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      have h1 := Nat.choose_succ_right_eq (2 * k + 1) k; rw [show 2 * k + 1 - k = k + 1 by omega] at h1
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) h1
    have hdbl : 2 * (2 * k + 1).choose k = (2 * k + 2).choose (k + 1) := by
      rw [Nat.choose_succ_succ (2 * k + 1) k, hsym]; omega
    have hmul : (k + 1) * (2 * k + 1).choose (k + 1) = (2 * k + 1) * (2 * k).choose k := by
      linarith [Nat.add_one_mul_choose_eq (2 * k) k]
    refine ⟨hdbl, by calc (k + 1) * (2 * k + 2).choose (k + 1) = (k + 1) * (2 * (2 * k + 1).choose k) := by rw [← hdbl]
      _ = 2 * ((k + 1) * (2 * k + 1).choose (k + 1)) := by rw [hsym]; ring
      _ = 2 * (2 * k + 1) * (2 * k).choose k := by rw [hmul]; ring⟩
  have heven : ∀ k : Nat, (2 * k + 1) * ((2 * k).choose k) ^ 2 ≤ 4 ^ (2 * k) := fun k => by
    induction k with | zero => decide | succ k ih =>
      have hpoly : (2 * k + 3) * (2 * k + 1) ≤ 4 * (k + 1) ^ 2 := by nlinarith
      have hsq : (k + 1) ^ 2 * ((2 * k + 2).choose (k + 1)) ^ 2 = 4 * (2 * k + 1) ^ 2 * ((2 * k).choose k) ^ 2 := by
        rw [← mul_pow, (hrec k).2]; ring
      have hmul : (k + 1) ^ 2 * ((2 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2) ≤
          (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) :=
        calc (k + 1) ^ 2 * ((2 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2)
            = (2 * k + 3) * ((k + 1) ^ 2 * ((2 * k + 2).choose (k + 1)) ^ 2) := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega]; ring
          _ = 4 * ((2 * k + 3) * (2 * k + 1)) * ((2 * k + 1) * ((2 * k).choose k) ^ 2) := by rw [hsq]; ring
          _ ≤ 4 * (4 * (k + 1) ^ 2) * 4 ^ (2 * k) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpoly) ih
          _ = (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) := by rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  rcases Nat.even_or_odd M with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simpa [show k + k = 2 * k by omega, show 2 * k / 2 = k by omega] using heven k
  · have h4 : 4 * ((2 * k + 1 + 1) * ((2 * k + 1).choose ((2 * k + 1) / 2)) ^ 2) ≤ 4 * 4 ^ (2 * k + 1) :=
      calc 4 * ((2 * k + 1 + 1) * ((2 * k + 1).choose ((2 * k + 1) / 2)) ^ 2)
          = 2 * (k + 1) * (2 * (2 * k + 1).choose k) ^ 2 := by rw [show (2 * k + 1) / 2 = k by omega]; ring
        _ ≤ (2 * (k + 1) + 1) * ((2 * k + 2).choose (k + 1)) ^ 2 := by
          rw [(hrec k).1]; exact Nat.mul_le_mul_right _ (by omega)
        _ ≤ 4 ^ (2 * (k + 1)) := heven (k + 1)
        _ = 4 * 4 ^ (2 * k + 1) := by rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']
    exact Nat.le_of_mul_le_mul_left h4 (by decide : 0 < 4)

/-- **`Prop 1.4` Tail Bound (`badProb_le_two_div_sqrt`):** `badProb n i ≤ 1 / √n ≤ 2 / √n` for `1 ≤ n, i < n`. -/
theorem badProb_le_two_div_sqrt {n i : Nat} (hn : 1 ≤ n) (hi : i < n) :
    badProb n i ≤ 1 / Real.sqrt (n : ℝ) ∧ 1 / Real.sqrt (n : ℝ) ≤ 2 / Real.sqrt (n : ℝ) := by
  let m := n - 1 - i; let M := max i m; have him_sum : i + m = n - 1 := by omega
  have hbc : badCount n i ≤ 2 ^ (n - 1 - M) * M.choose (M / 2) := by
    have hsum_bd : ∀ a b : Nat,
        natSum (List.range (b + 1)) (fun u => a.choose ((a - u) / 2) * b.choose ((b - u) / 2)) ≤
          2 ^ b * a.choose (a / 2) := fun a b => by
      calc natSum (List.range (b + 1)) (fun u => a.choose ((a - u) / 2) * b.choose ((b - u) / 2))
          ≤ natSum (List.range (b + 1)) (fun u => a.choose (a / 2) * b.choose ((b - u) / 2)) :=
            natSum_le_natSum fun u _ => Nat.mul_le_mul_right _ (Nat.choose_le_middle _ a)
        _ = a.choose (a / 2) * natSum (List.range (b + 1)) (fun u => b.choose ((b - u) / 2)) :=
            (natSum_mul_left _ _ _).symm
        _ = 2 ^ b * a.choose (a / 2) := by rw [sum_choose_half_eq_pow_two b, Nat.mul_comm]
    rw [badCount_eq_sum_choose hi]; by_cases him : m ≤ i
    · rw [show M = i from max_eq_left him, show min i m = m from min_eq_right him, show n - 1 - i = m by omega]
      exact hsum_bd i m
    · have hmi := Nat.le_of_not_ge him
      rw [show M = m from max_eq_right hmi, show min i m = i from min_eq_left hmi, show n - 1 - m = i by omega]
      exact (natSum_congr fun u _ => Nat.mul_comm _ _).trans_le (hsum_bd m i)
  have hnat_sq : n * badCount n i ^ 2 ≤ (2 ^ n) ^ 2 := by
    have h4pow : ∀ k : Nat, (2 ^ k) ^ 2 = 4 ^ k := fun k => by rw [← pow_mul, Nat.mul_comm k 2, pow_mul]; norm_num
    calc n * badCount n i ^ 2 ≤ (2 * (M + 1)) * (2 ^ (n - 1 - M) * M.choose (M / 2)) ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hbc 2)
      _ = 2 * 4 ^ (n - 1 - M) * ((M + 1) * (M.choose (M / 2)) ^ 2) := by rw [mul_pow, h4pow]; ring
      _ ≤ 2 * 4 ^ (n - 1 - M) * 4 ^ M := Nat.mul_le_mul_left _ (mul_central_binom_sq_le_pow_four M)
      _ = 2 * 4 ^ (n - 1) := by rw [Nat.mul_assoc, ← pow_add, show n - 1 - M + M = n - 1 by omega]
      _ ≤ 4 * 4 ^ (n - 1) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 ^ n) ^ 2 := by rw [← pow_succ', show n - 1 + 1 = n by omega, h4pow]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hbp_sq : (n : ℝ) * (badProb n i) ^ 2 ≤ 1 := by
    unfold badProb; rw [div_pow, show (n : ℝ) * ((badCount n i : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ 2) =
        ((n : ℝ) * (badCount n i : ℝ) ^ 2) / ((2 : ℝ) ^ n) ^ 2 by ring, div_le_one (by positivity)]
    exact_mod_cast hnat_sq
  have hinv_sq : (n : ℝ) * (1 / Real.sqrt (n : ℝ)) ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), mul_one_div_cancel (by exact_mod_cast (by omega : n ≠ 0))]
  have h1 : badProb n i ≤ 1 / Real.sqrt (n : ℝ) := by
    by_contra hgt; push Not at hgt; have hbp_pos : 0 < badProb n i := lt_trans (by positivity) hgt
    nlinarith [show (0 : ℝ) < n by exact_mod_cast (by omega : 0 < n), show 0 < 1 / Real.sqrt (n : ℝ) by positivity]
  exact ⟨h1, div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le⟩

end PNP.BCS13TC0UniformityAndSamplingCore

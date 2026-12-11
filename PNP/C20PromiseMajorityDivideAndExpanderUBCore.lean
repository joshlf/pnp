/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.C20PromiseMajorityLowDepthUBCore
import PNP.MSS15InterlacingRamanujanCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divide-and-Conquer & Parametric Expander Upper Bounds
  (`Cook '20`, `Lemma 23`, `Theorem 6`, `[Cook20-E7]`, & `Theorem 24`)

This module establishes the divide-and-conquer depth-amplification and parametric expander
upper bounds of Joshua Cook, *Size Bounds on Low Depth Circuits for Promise Majority*,
**FSTTCS 2020**, LIPIcs Vol. 182, pp. 19:1–19:14
(`https://doi.org/10.4230/LIPIcs.FSTTCS.2020.19`):

1. **Divide-and-Conquer Depth Amplification (`Section 1`, `Lemma 23` & `Theorem 6`):**
   - Formalizes exact-depth parallel chain replication (`parallelChain`, `stackSingleChain`) and
     wrap-block Markov partition bounds (`wrapBlockPartition_markov`), yielding `Lemma 23`
     (depth `1 + 2 * k`, exponent `1 / (1 - ((α - 1) / α)^k)`), the shared composition helper
     `compose_amp_with_lemma23`, and `Theorem 6` (non-uniform monotone depth `2 + 2 * k`, size
     `Õ(n^{1 / (1 - 2^{-k})})` and `n^{1 / (1 - 2^{-k}) + δ}`).
2. **Repaired `[Cook20-E7]` Parametric Expander Upper Bounds (`Section 2`):**
   - Refutation of `d = 5 ln n` at `n = 10^30`, validity of `d = 16 ln n` at `n ≥ 150`, Cheeger
     link (`MSS15`), `walkConjCircuit`, and parametric `Theorem 24` (`n^{3 + o(1)}`).
   - Unconditional `cubeExpander` instantiations, `Theorem 7`, depth-`6` `Corollary 8`,
     `BMPolyTimeFn` uniformity, and cross-model compilers live in
     `PNP.C20CubeExpanderPromiseMajTheorem`.
-/

set_option autoImplicit false

namespace PNP.C20PromiseMajorityDivideAndExpanderUBCore

open scoped BigOperators
open PNP.C20SmallClauseAndGreedyElimCore
open PNP.C20PromiseMajorityLowDepthUBCore

/-! ## Section 1: Divide-and-Conquer (`Lemma 23`) & Non-Uniform `Theorem 6` -/

section DivideAndConquer

/-- Cast the depth index `d` of a single-output `LayeredMono` circuit along `d = d'`. -/
def castMonoDepth {n d d' : ℕ} {pol : Bool} (h : d = d')
    (C : LayeredMono n d pol) : LayeredMono n d' pol :=
  h ▸ C

/-- Depth-casting preserves `LayeredMono.gateCount`. -/
@[simp] theorem castMonoDepth_gateCount {n d d' : ℕ} {pol : Bool} (h : d = d')
    (C : LayeredMono n d pol) :
    (castMonoDepth h C).gateCount = C.gateCount := by
  subst h; rfl

/-- Depth-casting preserves `LayeredMono.eval`. -/
@[simp] theorem castMonoDepth_eval {n d d' : ℕ} {pol : Bool} (h : d = d')
    (C : LayeredMono n d pol) (x : BoolVec n) :
    (castMonoDepth h C).eval x = C.eval x := by
  subst h; rfl

/-- Cast the output width index `w` of a `LayeredMonoChain` along an equality `w = w'`. -/
def castChainOutW {n d : ℕ} {pol : Bool} {w w' : ℕ} (h : w = w')
    (C : LayeredMonoChain n d pol w) : LayeredMonoChain n d pol w' :=
  h ▸ C

/-- Casting output width preserves gate count. -/
@[simp] theorem castChainOutW_gateCount {n d : ℕ} {pol : Bool} {w w' : ℕ}
    (h : w = w') (C : LayeredMonoChain n d pol w) :
    (castChainOutW h C).gateCount = C.gateCount := by
  subst h; rfl

/-- Casting output width preserves wire evaluation. -/
@[simp] theorem castChainOutW_eval {n d : ℕ} {pol : Bool} {w w' : ℕ}
    (h : w = w') (C : LayeredMonoChain n d pol w) (x : BoolVec n) (i : Fin w') :
    (castChainOutW h C).eval x i = C.eval x ⟨i.val, Nat.lt_of_lt_of_eq i.isLt h.symm⟩ := by
  subst h; rfl

/-- Extend a `LayeredMono n d true` circuit by `2` idempotent pass-through layers (`OR` then
`AND`), preserving evaluation while incrementing depth by `2` and gate count by `2`. -/
def monoAddIdPair {n d : ℕ} (C : LayeredMono n d true) :
    { C' : LayeredMono n (d + 2) true //
      C'.gateCount = C.gateCount + 2 ∧ ∀ x : BoolVec n, C'.eval x = C.eval x } :=
  let l1 : MonoLayer C.outWidth := [[C.outWire]]
  let l2 : MonoLayer l1.length := [[⟨0, by simp [l1]⟩]]
  let c1 : LayeredMonoChain n (d + 1) false l1.length := .step (pol := false) C.chain l1
  let c2 : LayeredMonoChain n (d + 2) true l2.length := .step (pol := true) c1 l2
  ⟨{ outWidth := l2.length, chain := c2, outWire := ⟨0, by simp [l2]⟩ },
    by simp [LayeredMono.gateCount, c2, c1, LayeredMonoChain.gateCount, l1, l2],
    fun x => by
      simp [LayeredMono.eval, c2, c1, LayeredMonoChain.eval, evalMonoGateList, l1, l2]⟩

/-- Extend a `LayeredMono n d true` circuit by `2 * k` idempotent pass-through layers. -/
def monoAddIdPairs {n d : ℕ} (k : ℕ) (C : LayeredMono n d true) :
    { C' : LayeredMono n (d + 2 * k) true //
      C'.gateCount = C.gateCount + 2 * k ∧ ∀ x : BoolVec n, C'.eval x = C.eval x } :=
  match k with
  | 0 => ⟨C, rfl, fun _ => rfl⟩
  | k' + 1 =>
      let prev := monoAddIdPairs k' C
      let step := monoAddIdPair prev.1
      ⟨castMonoDepth (by omega) step.1,
        by rw [castMonoDepth_gateCount, step.2.1, prev.2.1]; omega,
        fun x => by rw [castMonoDepth_eval, step.2.2, prev.2.2]⟩

/-- Row-major index bound `j * w + i < m * w` for `j : Fin m` and `i : Fin w`. -/
theorem finMulAddLt {m w : ℕ} (j : Fin m) (i : Fin w) : j.val * w + i.val < m * w := by
  calc j.val * w + i.val
      < j.val * w + w := Nat.add_lt_add_left i.isLt (j.val * w)
    _ = (j.val + 1) * w := by ring
    _ ≤ m * w := Nat.mul_le_mul_right w j.isLt

/-- Parallel replication of a positive-depth multi-output `LayeredMonoChain` across `m` input
maps `f : Fin m → Fin b → Fin n`, preserving exact depth `d + 1` and top polarity `pol`. -/
def parallelChain {m b n : ℕ} (f : Fin m → Fin b → Fin n) :
    {d : ℕ} → {pol : Bool} → {w : ℕ} →
    (C : LayeredMonoChain b (d + 1) pol w) →
    { res : LayeredMonoChain n (d + 1) pol (m * w) //
      res.gateCount = m * C.gateCount ∧
      ∀ (x : BoolVec n) (j : Fin m) (i : Fin w),
        res.eval x ⟨j.val * w + i.val, finMulAddLt j i⟩ =
          C.eval (fun t => x (f j t)) i }
  | 0, pol, _, .step (.base _ _) layer => by
    by_cases hL : 0 < layer.length
    · let Cnum := layer.length
      let layer' : MonoLayer n :=
        (List.finRange (m * Cnum)).map fun k =>
          let j : Fin m := ⟨k.val / Cnum,
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m Cnum))⟩
          let c : Fin Cnum := ⟨k.val % Cnum, Nat.mod_lt _ hL⟩
          (layer[c.val]).map (f j)
      have hlen : layer'.length = m * layer.length := by simp [layer', Cnum]
      let res : LayeredMonoChain n 1 pol (m * layer.length) :=
        castChainOutW hlen (LayeredMonoChain.step (pol := pol) (.base n (!pol)) layer')
      refine ⟨res, ?_, ?_⟩
      · simp only [res, castChainOutW_gateCount, LayeredMonoChain.gateCount,
          hlen, Nat.zero_add]
      · intro x j i
        simp only [res, castChainOutW_eval]
        change evalMonoGateList pol (fun t => x t) (layer'[j.val * Cnum + i.val]'(by
          rw [hlen]; exact finMulAddLt j i)) =
          evalMonoGateList pol (fun t => x (f j t)) (layer[i.val])
        dsimp [layer']
        rw [List.getElem_map, List.getElem_finRange]
        simp only [Fin.cast_mk]
        have hdiv : (j.val * Cnum + i.val) / Cnum = j.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
        have hmod : (j.val * Cnum + i.val) % Cnum = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        have h1 : (⟨(j.val * Cnum + i.val) / Cnum,
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (finMulAddLt j i)
              (Nat.mul_comm m Cnum))⟩ : Fin m) = j := Fin.ext hdiv
        rw [h1]
        have hgl : layer[(j.val * Cnum + i.val) % Cnum]'(Nat.mod_lt _ hL) = layer[i.val] := by
          congr 1
        rw [hgl]
        cases pol <;> simp [evalMonoGateList, List.any_map, List.all_map, Function.comp_def]
    · have hL0 : layer.length = 0 := by omega
      let res : LayeredMonoChain n 1 pol (m * layer.length) :=
        castChainOutW (by simp [hL0])
          (LayeredMonoChain.step (pol := pol) (.base n (!pol)) ([] : MonoLayer n))
      refine ⟨res, by dsimp [res]; simp [LayeredMonoChain.gateCount, hL0], fun _ _ i =>
        False.elim (Nat.not_lt_zero i.val (hL0 ▸ i.isLt))⟩
  | d' + 1, pol, _, .step (w := wSub) sub layer => by
    obtain ⟨resSub, hgc_sub, hev_sub⟩ := parallelChain f sub
    by_cases hL : 0 < layer.length
    · let Cnum := layer.length
      let layer' : MonoLayer (m * wSub) :=
        (List.finRange (m * Cnum)).map fun k =>
          let j : Fin m := ⟨k.val / Cnum,
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m Cnum))⟩
          let c : Fin Cnum := ⟨k.val % Cnum, Nat.mod_lt _ hL⟩
          (layer[c.val]).map fun u =>
            ⟨j.val * wSub + u.val, finMulAddLt j u⟩
      have hlen : layer'.length = m * layer.length := by simp [layer', Cnum]
      let res : LayeredMonoChain n (d' + 2) pol (m * layer.length) :=
        castChainOutW hlen (LayeredMonoChain.step (pol := pol) resSub layer')
      refine ⟨res, ?_, ?_⟩
      · simp only [res, castChainOutW_gateCount, LayeredMonoChain.gateCount,
          hlen, hgc_sub]
        ring
      · intro x j i
        simp only [res, castChainOutW_eval]
        change evalMonoGateList pol (resSub.eval x) (layer'[j.val * Cnum + i.val]'(by
          rw [hlen]; exact finMulAddLt j i)) =
          evalMonoGateList pol (sub.eval (fun t => x (f j t))) (layer[i.val])
        dsimp [layer']
        rw [List.getElem_map, List.getElem_finRange]
        simp only [Fin.cast_mk]
        have hdiv : (j.val * Cnum + i.val) / Cnum = j.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
        have hmod : (j.val * Cnum + i.val) % Cnum = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        simp only [hdiv, hmod]
        cases pol
        · simp only [evalMonoGateList, Bool.false_eq_true, ↓reduceIte, List.any_map]
          apply congrArg (fun p => (layer[i.val]).any p)
          funext u
          exact hev_sub x j u
        · simp only [evalMonoGateList, ↓reduceIte, List.all_map]
          apply congrArg (fun p => (layer[i.val]).all p)
          funext u
          exact hev_sub x j u
    · have hL0 : layer.length = 0 := by omega
      let res : LayeredMonoChain n (d' + 2) pol (m * layer.length) :=
        castChainOutW (by simp [hL0])
          (LayeredMonoChain.step (pol := pol) resSub ([] : MonoLayer (m * wSub)))
      refine ⟨res, by dsimp [res]; simp [LayeredMonoChain.gateCount, hgc_sub, hL0], fun _ _ i =>
        False.elim (Nat.not_lt_zero i.val (hL0 ▸ i.isLt))⟩

/-- Stack `m` copies of a positive-depth `LayeredMonoChain` output wire `ow` across input maps
`f j : Fin b → Fin n` at identical depth `d + 1`. -/
def stackSingleChainAux {m b n : ℕ} (f : Fin m → Fin b → Fin n) :
    {d : ℕ} → {pol : Bool} → {wOut : ℕ} →
    (ch : LayeredMonoChain b (d + 1) pol wOut) → (ow : Fin wOut) →
    { res : LayeredMonoChain n (d + 1) pol m //
      res.gateCount ≤ m * ch.gateCount ∧
      ∀ (x : BoolVec n) (j : Fin m),
        res.eval x j = ch.eval (fun t => x (f j t)) ow }
  | 0, pol, _, .step (.base _ _) layer, ow => by
    let outL := layer[ow.val]'(ow.isLt)
    let topLayer : MonoLayer n :=
      (List.finRange m).map fun j => outL.map (f j)
    have hlen : topLayer.length = m := by simp [topLayer]
    let res : LayeredMonoChain n 1 pol m :=
      castChainOutW hlen (LayeredMonoChain.step (pol := pol) (.base n (!pol)) topLayer)
    refine ⟨res, ?_, ?_⟩
    · have h1_le : 1 ≤ layer.length := Nat.succ_le_of_lt (Nat.zero_lt_of_lt ow.isLt)
      simp only [res, castChainOutW_gateCount, LayeredMonoChain.gateCount, hlen, Nat.zero_add]
      exact Nat.le_mul_of_pos_right m h1_le
    · intro x j
      simp only [res, castChainOutW_eval]
      change evalMonoGateList pol (fun t => x t) (topLayer[j.val]'(by rw [hlen]; exact j.isLt)) =
        evalMonoGateList pol (fun t => x (f j t)) outL
      dsimp [topLayer]
      rw [List.getElem_map, List.getElem_finRange]
      simp only [Fin.cast_mk]
      cases pol <;> simp [evalMonoGateList, List.any_map, List.all_map, Function.comp_def]
  | d' + 1, pol, _, .step (w := wSub) sub layer, ow => by
    obtain ⟨resSub, hgc_sub, hev_sub⟩ := parallelChain f sub
    let outL := layer[ow.val]'(ow.isLt)
    let topLayer : MonoLayer (m * wSub) :=
      (List.finRange m).map fun j =>
        outL.map fun u => ⟨j.val * wSub + u.val, finMulAddLt j u⟩
    have hlen : topLayer.length = m := by simp [topLayer]
    let res : LayeredMonoChain n (d' + 2) pol m :=
      castChainOutW hlen (LayeredMonoChain.step (pol := pol) resSub topLayer)
    refine ⟨res, ?_, ?_⟩
    · have h1_le : 1 ≤ layer.length := Nat.succ_le_of_lt (Nat.zero_lt_of_lt ow.isLt)
      simp only [res, castChainOutW_gateCount, LayeredMonoChain.gateCount, hlen, hgc_sub, mul_add]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right m h1_le) _
    · intro x j
      simp only [res, castChainOutW_eval]
      change evalMonoGateList pol (resSub.eval x) (topLayer[j.val]'(by rw [hlen]; exact j.isLt)) =
        evalMonoGateList pol (sub.eval (fun t => x (f j t))) outL
      dsimp [topLayer]
      rw [List.getElem_map, List.getElem_finRange]
      simp only [Fin.cast_mk]
      cases pol
      · simp only [evalMonoGateList, Bool.false_eq_true, ↓reduceIte, List.any_map]
        apply congrArg (fun p => outL.any p)
        funext u; exact hev_sub x j u
      · simp only [evalMonoGateList, ↓reduceIte, List.all_map]
        apply congrArg (fun p => outL.all p)
        funext u; exact hev_sub x j u

/-- Stack `m` copies of a single-output positive-depth circuit `C_sub : LayeredMono b (d + 1) pol`
applied to input slices `f j : Fin b → Fin n` into a single multi-output `LayeredMonoChain n
(d + 1) pol m` without increasing depth (`depth = d + 1`, `gateCount ≤ m * C_sub.gateCount`). -/
def stackSingleChain {m b n d : ℕ} {pol : Bool} (f : Fin m → Fin b → Fin n)
    (C_sub : LayeredMono b (d + 1) pol) :
    { res : LayeredMonoChain n (d + 1) pol m //
      res.gateCount ≤ m * C_sub.gateCount ∧
      ∀ (x : BoolVec n) (j : Fin m),
        res.eval x j = C_sub.eval (fun t => x (f j t)) } :=
  stackSingleChainAux f C_sub.chain C_sub.outWire

/-- Polynomial dominance helper: for any real `c` and `p > 0`, there is `N₀ ≥ 16` such that
`c ≤ (n : ℝ) ^ p` for all `n ≥ N₀`. -/
theorem exists_nat_rpow_ge (c p : ℝ) (hp : 0 < p) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → c ≤ (n : ℝ) ^ p := by
  let M : ℝ := max 1 c
  let N₀ : ℕ := max 16 (Nat.ceil (M ^ (1 / p)))
  refine ⟨N₀, le_max_left _ _, fun n hn => ?_⟩
  have hceil : M ^ (1 / p) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hM_nn : 0 ≤ M := by positivity
  have hpow := Real.rpow_le_rpow (by positivity) hceil hp.le
  rw [← Real.rpow_mul hM_nn, one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
  exact (le_max_right 1 c).trans hpow

/-- Ceiling-quotient block decomposition parameters: for `1 ≤ m ≤ n`, `b := (n + m - 1) / m`
satisfies `1 ≤ b`, `n ≤ m * b`, and `m * b < 2 * n`. -/
theorem wrapBlockParams {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    let b := (n + m - 1) / m
    1 ≤ b ∧ n ≤ m * b ∧ m * b < 2 * n := by
  intro b
  have hm_pos : 0 < m := hm1
  have hb1 : 1 ≤ b := Nat.div_pos (by omega : m ≤ n + m - 1) hm_pos
  have hdiv : m * b + (n + m - 1) % m = n + m - 1 := by
    dsimp [b]; exact Nat.div_add_mod (n + m - 1) m
  have hmod_lt : (n + m - 1) % m < m := Nat.mod_lt (n + m - 1) hm_pos
  refine ⟨hb1, ?_⟩
  generalize m * b = mb at hdiv
  generalize (n + m - 1) % m = rem at hdiv hmod_lt
  exact ⟨by omega, by omega⟩

/-- Markov bound on wrap-padded `m` blocks of length `b`: if total `bit`-weight in `x` is at most
`err_n * n`, and every element `j ∈ bad` has `bit`-weight strictly greater than `err_b * b` in
slice `j`, then `|bad| ≤ (2 * err_n / err_b) * m`. -/
theorem wrapBlockPartition_markov {n m b : ℕ} (hn : 0 < n) (_hm1 : 1 ≤ m) (hmb_le : n ≤ m * b)
    (hmb_lt : m * b < 2 * n) (x : BoolVec n) (bit : Bool)
    {err_n err_b : ℝ} (herr_b : 0 < err_b)
    (hx_tot : ((Finset.univ.filter fun i : Fin n => x i = bit).card : ℝ) ≤ err_n * (n : ℝ))
    (bad : Finset (Fin m))
    (hbad : ∀ j ∈ bad, err_b * (b : ℝ) <
      ((Finset.univ.filter fun t : Fin b =>
        x (wrapIdx hn ⟨j.val * b + t.val, finMulAddLt j t⟩) = bit).card : ℝ)) :
    (bad.card : ℝ) ≤ (2 * err_n / err_b) * (m : ℝ) := by
  have hb_pos : 0 < b := by
    by_contra hb0
    have : b = 0 := by omega
    rw [this, mul_zero] at hmb_le
    omega
  let blockCnt (j : Fin m) : ℕ :=
    (Finset.univ.filter fun t : Fin b =>
      x (wrapIdx hn ⟨j.val * b + t.val, finMulAddLt j t⟩) = bit).card
  have hsum_eq : ∑ j : Fin m, blockCnt j =
      (Finset.univ.filter fun k : Fin (m * b) => x (wrapIdx hn k) = bit).card := by
    have hsigma : ∑ j : Fin m, blockCnt j =
        (Finset.univ.filter fun p : Fin m × Fin b =>
          x (wrapIdx hn ⟨p.1.val * b + p.2.val, finMulAddLt p.1 p.2⟩) = bit).card := by
      have hcard_p : (Finset.univ.filter fun p : Fin m × Fin b =>
          x (wrapIdx hn ⟨p.1.val * b + p.2.val, finMulAddLt p.1 p.2⟩) = bit).card =
          ∑ j : Fin m, (Finset.univ.filter fun p : Fin m × Fin b =>
            p.1 = j ∧ x (wrapIdx hn ⟨p.1.val * b + p.2.val,
              finMulAddLt p.1 p.2⟩) = bit).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext p
          simp [Finset.mem_biUnion]
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.1.symm.trans h2.2.1)
      have hrow : ∀ j : Fin m,
          (Finset.univ.filter fun p : Fin m × Fin b =>
            p.1 = j ∧ x (wrapIdx hn ⟨p.1.val * b + p.2.val,
              finMulAddLt p.1 p.2⟩) = bit).card =
            blockCnt j := by
        intro j
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨rfl, hpb⟩
          exact hpb
        · intro p₁ hp₁ p₂ hp₂ h2
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (hp₁.2.1.trans hp₂.2.1.symm) (Fin.ext (congrArg Fin.val h2))
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact ⟨(j, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ht⟩, rfl⟩
      rw [hcard_p]
      simp_rw [hrow]
    rw [hsigma]
    refine Finset.card_bij
      (fun p _ => ⟨p.1.val * b + p.2.val, finMulAddLt p.1 p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      have hdiv : p₁.1.val = p₂.1.val := by
        have hv : p₁.1.val * b + p₁.2.val = p₂.1.val * b + p₂.2.val := congrArg Fin.val h
        have hq₁ : (p₁.1.val * b + p₁.2.val) / b = p₁.1.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt p₁.2.isLt, Nat.add_zero]
        have hq₂ : (p₂.1.val * b + p₂.2.val) / b = p₂.1.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt p₂.2.isLt, Nat.add_zero]
        rw [← hq₁, ← hq₂, hv]
      have hmod : p₁.2.val = p₂.2.val := by
        have hv : p₁.1.val * b + p₁.2.val = p₂.1.val * b + p₂.2.val := congrArg Fin.val h
        have hr₁ : (p₁.1.val * b + p₁.2.val) % b = p₁.2.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.2.isLt]
        have hr₂ : (p₂.1.val * b + p₂.2.val) % b = p₂.2.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p₂.2.isLt]
        rw [← hr₁, ← hr₂, hv]
      exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨(⟨k.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m b))⟩,
        ⟨k.val % b, Nat.mod_lt _ hb_pos⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hdiv : k.val / b * b + k.val % b = k.val := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod k.val b
        have hkeq : (⟨k.val / b * b + k.val % b,
            finMulAddLt
              (⟨k.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m b))⟩ :
                Fin m)
              (⟨k.val % b, Nat.mod_lt _ hb_pos⟩ : Fin b)⟩ : Fin (m * b)) = k := Fin.ext hdiv
        simpa [hkeq] using hk
      · apply Fin.ext; dsimp; rw [Nat.mul_comm]; exact Nat.div_add_mod k.val b
  have hwrap_le := wrap_filter_card_le (N := m * b) hn (fun i : Fin n => x i = bit)
  have hdiv_le1 : m * b / n ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr hmb_lt)
  have hsum_le : (∑ j : Fin m, (blockCnt j : ℝ)) ≤
      2 * ((Finset.univ.filter fun i : Fin n => x i = bit).card : ℝ) := by
    have h1 : ∑ j : Fin m, blockCnt j ≤ 2 * (Finset.univ.filter fun i : Fin n => x i = bit).card := by
      rw [hsum_eq]
      exact hwrap_le.trans (Nat.mul_le_mul_right _ (by omega))
    exact_mod_cast h1
  have hbad_sum : (bad.card : ℝ) * (err_b * (b : ℝ)) ≤ ∑ j : Fin m, (blockCnt j : ℝ) := by
    calc (bad.card : ℝ) * (err_b * (b : ℝ))
        = ∑ _j ∈ bad, (err_b * (b : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ bad, (blockCnt j : ℝ) :=
          Finset.sum_le_sum (fun j hj => (hbad j hj).le)
      _ ≤ ∑ j : Fin m, (blockCnt j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hn_mb : (n : ℝ) ≤ (m : ℝ) * (b : ℝ) := by exact_mod_cast hmb_le
  have hchain : (bad.card : ℝ) * (err_b * (b : ℝ)) ≤ (2 * err_n * (m : ℝ)) * (b : ℝ) := by
    calc (bad.card : ℝ) * (err_b * (b : ℝ))
        ≤ ∑ j : Fin m, (blockCnt j : ℝ) := hbad_sum
      _ ≤ 2 * ((Finset.univ.filter fun i : Fin n => x i = bit).card : ℝ) := hsum_le
      _ ≤ 2 * (err_n * (n : ℝ)) := by linarith only [hx_tot]
      _ ≤ 2 * (err_n * ((m : ℝ) * (b : ℝ))) := by
          have herr_n_nn : 0 ≤ err_n := by
            by_contra hlt
            push Not at hlt
            have hneg : err_n * (n : ℝ) < 0 := mul_neg_of_neg_of_pos hlt (by positivity)
            have h0 : (0 : ℝ) ≤ ((Finset.univ.filter fun i : Fin n => x i = bit).card : ℝ) :=
              Nat.cast_nonneg _
            linarith only [hx_tot, hneg, h0]
          have := mul_le_mul_of_nonneg_left hn_mb herr_n_nn
          linarith only [this]
      _ = (2 * err_n * (m : ℝ)) * (b : ℝ) := by ring
  have hcancel : (bad.card : ℝ) * err_b ≤ 2 * err_n * (m : ℝ) := by
    have hmul : ((bad.card : ℝ) * err_b) * (b : ℝ) ≤ (2 * err_n * (m : ℝ)) * (b : ℝ) := by
      linarith only [hchain, show (bad.card : ℝ) * (err_b * (b : ℝ)) =
        ((bad.card : ℝ) * err_b) * (b : ℝ) by ring]
    exact le_of_mul_le_mul_right hmul hb_r
  rw [div_mul_eq_mul_div, le_div_iff₀ herr_b]
  linarith only [hcancel]

/-- Divide-and-conquer exponent `1 / (1 - ((α - 1) / α) ^ k)` appearing in `Lemma 23`. -/
noncomputable def monoRecExp (α : ℝ) (k : ℕ) : ℝ :=
  1 / (1 - ((α - 1) / α) ^ k)

/-- Elementary `k`-induction bound showing `(1 - β) < k / (k + 1)` and `2 * c^k < 1` for
the `Lemma 23` divide-and-conquer split `β = 1 / (α * (1 - ((α - 1) / α)^(k + 1)))`. -/
theorem lemma23_exponent_algebra {α : ℝ} (hα : 1 < α) (k : ℕ) (hk : 1 ≤ k) :
    let r := (α - 1) / α
    let β := 1 / (α * (1 - r ^ (k + 1)))
    0 < β ∧ β < 1 ∧
    β * α = monoRecExp α (k + 1) ∧
    β + (1 - β) * monoRecExp α k = monoRecExp α (k + 1) ∧
    ∃ c_sl : ℝ, 1 - β < c_sl ∧ 2 * c_sl ^ k < 1 := by
  intro r β
  have hα_pos : 0 < α := by linarith only [hα]
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hr_pos : 0 < r := div_pos (by linarith only [hα]) hα_pos
  have hr_lt1 : r < 1 := by dsimp [r]; rw [div_lt_one hα_pos]; linarith only [hα]
  have hr_k : r ^ k < 1 := pow_lt_one₀ hr_pos.le hr_lt1 (by omega)
  have hr_k1 : r ^ (k + 1) < 1 := pow_lt_one₀ hr_pos.le hr_lt1 (by omega)
  have hr_k1_lt_r : r ^ (k + 1) < r := by
    calc r ^ (k + 1) = r * r ^ k := pow_succ' r k
      _ < r * 1 := mul_lt_mul_of_pos_left hr_k hr_pos
      _ = r := mul_one r
  have h1mr : 1 - r = 1 / α := by dsimp [r]; field_simp [hα_ne]; ring
  have hden_gt1 : 1 < α * (1 - r ^ (k + 1)) := by
    have h1 : 1 - r < 1 - r ^ (k + 1) := by linarith only [hr_k1_lt_r]
    have hmul := mul_lt_mul_of_pos_left h1 hα_pos
    have h1a : α * (1 - r) = 1 := by rw [h1mr]; field_simp [hα_ne]
    linarith only [hmul, h1a]
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hβ_lt1 : β < 1 := by
    dsimp [β]; rw [div_lt_one (by linarith only [hden_gt1])]; exact hden_gt1
  have hβ_alpha : β * α = monoRecExp α (k + 1) := by
    dsimp [β, monoRecExp, r]
    have hden0 : 1 - ((α - 1) / α) ^ (k + 1) ≠ 0 := by linarith only [hr_k1]
    field_simp [hα_ne, hden0]
  have h1_sub : 1 - β = r * (1 - r ^ k) / (1 - r ^ (k + 1)) := by
    dsimp [β]
    have hα_mul : α * (1 - r ^ (k + 1)) ≠ 0 := by linarith only [hden_gt1]
    rw [one_sub_div hα_mul, pow_succ']
    have har : α * r = α - 1 := by dsimp [r]; field_simp [hα_ne]
    have heq : α * (1 - r * r ^ k) - 1 = α * (r * (1 - r ^ k)) := by
      have hid : α * (1 - r * r ^ k) - 1 - α * (r * (1 - r ^ k)) = α - 1 - α * r := by ring
      linarith only [hid, har]
    rw [heq]
    field_simp [hα_ne, (by linarith only [hr_k1] : 1 - r ^ (k + 1) ≠ 0)]
  have hβ_sum : β + (1 - β) * monoRecExp α k = monoRecExp α (k + 1) := by
    dsimp [monoRecExp]
    change β + (1 - β) * (1 / (1 - r ^ k)) = 1 / (1 - r ^ (k + 1))
    rw [h1_sub]
    dsimp [β]
    have hdk0 : 1 - r ^ k ≠ 0 := by linarith only [hr_k]
    have hdk10 : 1 - r ^ (k + 1) ≠ 0 := by linarith only [hr_k1]
    have hcancel : (r * (1 - r ^ k) / (1 - r ^ (k + 1))) * (1 / (1 - r ^ k)) =
        r / (1 - r ^ (k + 1)) := by
      field_simp [hdk0, hdk10]
    rw [hcancel]
    have har : 1 / α + r = 1 := by linarith only [h1mr]
    have h1d : 1 / (α * (1 - r ^ (k + 1))) = (1 / α) / (1 - r ^ (k + 1)) := by
      rw [div_div, mul_comm α]
    rw [h1d, ← add_div, har]
  have hkey_ind : ∀ m : ℕ, 1 ≤ m → r * (1 - r ^ m) < (m : ℝ) * (1 - r) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [pow_one, Nat.cast_one, one_mul]
      have : r * (1 - r) < 1 * (1 - r) := mul_lt_mul_of_pos_right hr_lt1 (by linarith only [hr_lt1])
      linarith only [this]
    | succ m hm ih =>
      have hrm1 : r ^ (m + 1) < 1 := pow_lt_one₀ hr_pos.le hr_lt1 (by omega)
      have hstep : r * (1 - r ^ (m + 1)) - r * (1 - r ^ m) = r ^ (m + 1) * (1 - r) := by
        rw [pow_succ']; ring
      have hpos_step : r ^ (m + 1) * (1 - r) < 1 - r := by
        have := mul_lt_mul_of_pos_right hrm1 (by linarith only [hr_lt1] : 0 < 1 - r)
        linarith only [this]
      push_cast
      linarith only [ih, hstep, hpos_step]
  have h1β_lt_ratio : 1 - β < (k : ℝ) / ((k : ℝ) + 1) := by
    have hind := hkey_ind k hk
    have hdiff : r * (1 - r ^ k) * ((k : ℝ) + 1) < (k : ℝ) * (1 - r ^ (k + 1)) := by
      have hid : (k : ℝ) * (1 - r ^ (k + 1)) - r * (1 - r ^ k) * ((k : ℝ) + 1) =
          (k : ℝ) * (1 - r) - r * (1 - r ^ k) := by
        rw [pow_succ']; ring
      linarith only [hind, hid]
    rw [h1_sub, div_lt_div_iff₀ (by linarith only [hr_k1]) (by positivity)]
    exact hdiff
  let c_sl : ℝ := (1 - β + (k : ℝ) / ((k : ℝ) + 1)) / 2
  refine ⟨hβ_pos, hβ_lt1, hβ_alpha, hβ_sum, c_sl, by dsimp [c_sl]; linarith only [h1β_lt_ratio], ?_⟩
  have hc_lt : c_sl < (k : ℝ) / ((k : ℝ) + 1) := by dsimp [c_sl]; linarith only [h1β_lt_ratio]
  have hc_nn : 0 ≤ c_sl := by
    have : 0 ≤ 1 - β := by linarith only [hβ_lt1]
    dsimp [c_sl]; positivity
  have hpow_lt : c_sl ^ k < ((k : ℝ) / ((k : ℝ) + 1)) ^ k :=
    pow_lt_pow_left₀ hc_lt hc_nn (by omega)
  have hbern : (2 : ℝ) ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ k := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have heq : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by field_simp [hk_pos.ne']
    rw [heq]
    have hge_neg2 : (-2 : ℝ) ≤ 1 / (k : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith only [this]
    have hb := one_add_mul_le_pow hge_neg2 k
    have hmul : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
    linarith only [hb, hmul]
  have hinv_le : ((k : ℝ) / ((k : ℝ) + 1)) ^ k ≤ 1 / 2 := by
    have hflip : ((k : ℝ) / ((k : ℝ) + 1)) ^ k = ((((k : ℝ) + 1) / (k : ℝ)) ^ k)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hflip, one_div]
    exact (inv_anti₀ (by norm_num) hbern)
  linarith only [hpow_lt, hinv_le]

/-- **`Lemma 23` (`Cook '20`, Iterative Divide-and-Conquer Depth Amplification):**
If depth-`3` `AND-OR-AND` monotone circuits of size `≤ C₀ * n^α` (`α > 1`, `C₀ ≥ 1`) solve
`1 / ln n`-promise majority for all `n ≥ N_base`, then for every integer `k ≥ 1`, there exist
monotone circuits of exact depth `1 + 2 * k` and size `O(n ^ monoRecExp α k)` solving
`1 / (ln n)^k`-promise majority (`ComputesPromiseMaj n (1 / (Real.log n)^k) C.eval`). -/
theorem lemma_23_divide_and_conquer {α C₀ : ℝ} (hα : 1 < α) (_hC0 : 1 ≤ C₀) (N_base : ℕ)
    (h_base : ∀ b : ℕ, N_base ≤ b →
      ∃ C : LayeredMono b 3 true,
        ComputesPromiseMaj b (1 / Real.log (b : ℝ)) C.eval ∧
        (C.gateCount : ℝ) ≤ C₀ * (b : ℝ) ^ α) :
    ∀ k : ℕ, 1 ≤ k →
      ∃ (N₀ : ℕ) (K : ℝ), 16 ≤ N₀ ∧ 0 < K ∧
        ∀ n : ℕ, N₀ ≤ n →
          ∃ C : LayeredMono n (1 + 2 * k) true,
            ComputesPromiseMaj n (1 / (Real.log (n : ℝ)) ^ k) C.eval ∧
            (C.gateCount : ℝ) ≤ K * (n : ℝ) ^ monoRecExp α k := by
  have hC0_pos : 0 < C₀ := by linarith only [_hC0]
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨max 16 N_base, C₀, le_max_left _ _, hC0_pos, fun n hn => ?_⟩
    obtain ⟨C, hcomp, hgc⟩ := h_base n (le_trans (le_max_right _ _) hn)
    have hexp : monoRecExp α 1 = α := by
      dsimp [monoRecExp]
      have hα0 : α ≠ 0 := by linarith only [hα]
      field_simp [hα0]
      ring
    refine ⟨C, ?_, ?_⟩
    · simpa only [pow_one] using hcomp
    · rw [hexp]; exact hgc
  | succ k hk ih =>
    obtain ⟨N_k, K_k, hNk16, hKk_pos, hprev⟩ := ih
    obtain ⟨hβ_pos, hβ_lt1, hβ_alpha, hβ_sum, c_sl, hc_gt, hc_pow⟩ :=
      lemma23_exponent_algebra hα k hk
    let r : ℝ := (α - 1) / α
    let β : ℝ := 1 / (α * (1 - r ^ (k + 1)))
    change 0 < β at hβ_pos
    change β < 1 at hβ_lt1
    change β * α = monoRecExp α (k + 1) at hβ_alpha
    change β + (1 - β) * monoRecExp α k = monoRecExp α (k + 1) at hβ_sum
    change 1 - β < c_sl at hc_gt
    change 2 * c_sl ^ k < 1 at hc_pow
    let δ_sl : ℝ := c_sl - (1 - β)
    have hδ_pos : 0 < δ_sl := by dsimp [δ_sl]; linarith only [hc_gt]
    obtain ⟨N_b1, hNb1_16, hN_b1⟩ :=
      exists_nat_rpow_ge ((max 2 N_base : ℕ) : ℝ) β hβ_pos
    obtain ⟨N_b2, _hNb2_16, hN_b2⟩ :=
      exists_nat_rpow_ge 2 (1 - β) (by linarith only [hβ_lt1])
    obtain ⟨N_b3, _hNb3_16, hN_b3⟩ :=
      exists_nat_rpow_ge (2 * (N_k : ℝ)) (1 - β) (by linarith only [hβ_lt1])
    obtain ⟨N_b4, _hNb4_16, hN_b4⟩ :=
      exists_nat_rpow_ge ((2 : ℝ) ^ (1 / δ_sl)) 1 one_pos
    let e_k : ℝ := monoRecExp α k
    let e_k1 : ℝ := monoRecExp α (k + 1)
    have he_k_nn : 0 ≤ e_k := by
      have hr0 : 0 ≤ r := div_nonneg (by linarith only [hα]) (by linarith only [hα])
      have hr1 : r < 1 := by dsimp [r]; rw [div_lt_one (by linarith only [hα])]; linarith only [hα]
      have hk1 : r ^ k < 1 := pow_lt_one₀ hr0 hr1 (by omega)
      dsimp [e_k, monoRecExp]; positivity
    let K_new : ℝ := C₀ * (2 : ℝ) ^ α + K_k * (2 : ℝ) ^ (1 + e_k)
    let N_new : ℕ := max N_b1 (max N_b2 (max N_b3 N_b4))
    have hNnew16 : 16 ≤ N_new := le_trans hNb1_16 (le_max_left _ _)
    refine ⟨N_new, K_new, hNnew16, by positivity, fun n hn => ?_⟩
    have hn16 : 16 ≤ n := le_trans hNnew16 hn
    have hn_pos : 0 < n := by omega
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hb1 := hN_b1 n (le_trans (le_max_left _ _) hn)
    have hb2 := hN_b2 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
    have hb3 := hN_b3 n (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
    have hb4 := hN_b4 n (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
    let m : ℕ := Nat.ceil ((n : ℝ) ^ β)
    have hm_ge_rpow : (n : ℝ) ^ β ≤ (m : ℝ) := Nat.le_ceil _
    have hm_pos_r : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn_r hβ_pos.le
    have hm_ge1 : 1 ≤ m := by exact_mod_cast (hm_pos_r.trans hm_ge_rpow)
    have hm_le_2rpow : (m : ℝ) ≤ 2 * (n : ℝ) ^ β := by
      have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ β)
      linarith only [hc, hm_pos_r]
    have hm_le_n : m ≤ n := by
      have hmul : 2 * (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 - β) * (n : ℝ) ^ β :=
        mul_le_mul_of_nonneg_right hb2 (by positivity)
      rw [← Real.rpow_add hn_pos_r, sub_add_cancel, Real.rpow_one] at hmul
      exact_mod_cast hm_le_2rpow.trans hmul
    have hm_ge_max : max 2 N_base ≤ m := by
      have hle_m : ((max 2 N_base : ℕ) : ℝ) ≤ (m : ℝ) := hb1.trans hm_ge_rpow
      exact_mod_cast hle_m
    have hm_ge2 : 2 ≤ m := le_trans (le_max_left _ _) hm_ge_max
    have hm_ge_Nbase : N_base ≤ m := le_trans (le_max_right _ _) hm_ge_max
    obtain ⟨hb1_le, hn_mb, hmb_lt⟩ := wrapBlockParams hm_ge1 hm_le_n
    let b : ℕ := (n + m - 1) / m
    have hb_ge_div : (n : ℝ) ≤ (m : ℝ) * (b : ℝ) := by exact_mod_cast hn_mb
    have hb_ge_Nk : N_k ≤ b := by
      have hdiv : (n : ℝ) / (m : ℝ) ≤ (b : ℝ) := (div_le_iff₀ (by exact_mod_cast hm_ge1)).mpr (by
        linarith only [hb_ge_div, show (m : ℝ) * (b : ℝ) = (b : ℝ) * (m : ℝ) by ring])
      have hlb : (n : ℝ) ^ (1 - β) / 2 ≤ (n : ℝ) / (m : ℝ) := by
        have h1 : (n : ℝ) / (2 * (n : ℝ) ^ β) ≤ (n : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hm_le_2rpow
        have h2 : (n : ℝ) / (2 * (n : ℝ) ^ β) = (n : ℝ) ^ (1 - β) / 2 := by
          rw [Real.rpow_sub hn_pos_r, Real.rpow_one]; ring
        linarith only [h1, h2]
      have hnk_le : (N_k : ℝ) ≤ (n : ℝ) ^ (1 - β) / 2 := by linarith only [hb3]
      exact_mod_cast hnk_le.trans (hlb.trans hdiv)
    have hb_le_2rpow : (b : ℝ) ≤ 2 * (n : ℝ) ^ (1 - β) := by
      have hmb_r : (m : ℝ) * (b : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hmb_lt.le
      have hdiv_mb : (b : ℝ) ≤ 2 * (n : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hm_ge1)]
        linarith only [hmb_r, show (b : ℝ) * (m : ℝ) = (m : ℝ) * (b : ℝ) by ring]
      have h2 : 2 * (n : ℝ) / (m : ℝ) ≤ 2 * (n : ℝ) / (n : ℝ) ^ β :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge_rpow
      have h3 : 2 * (n : ℝ) / (n : ℝ) ^ β = 2 * (n : ℝ) ^ (1 - β) := by
        rw [Real.rpow_sub hn_pos_r, Real.rpow_one]; ring
      exact hdiv_mb.trans (h2.trans_eq h3)
    have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
      have he1 : Real.exp 1 < 16 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h := Real.log_lt_log (Real.exp_pos 1)
        (lt_of_lt_of_le he1 (by exact_mod_cast hn16 : (16 : ℝ) ≤ (n : ℝ)))
      rwa [Real.log_exp] at h
    have hlogb_gt0 : 0 < Real.log (b : ℝ) := by
      have he1 : Real.exp 1 < 16 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hb16 : 16 ≤ b := hNk16.trans hb_ge_Nk
      have h := Real.log_lt_log (Real.exp_pos 1)
        (lt_of_lt_of_le he1 (by exact_mod_cast hb16 : (16 : ℝ) ≤ (b : ℝ)))
      rw [Real.log_exp] at h
      linarith only [h]
    have hlogm_gt0 : 0 < Real.log (m : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hlogm_le_logn : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm_ge1) (by exact_mod_cast hm_le_n)
    have hlogb_le_csl : Real.log (b : ℝ) ≤ c_sl * Real.log (n : ℝ) := by
      have hb4' : (2 : ℝ) ^ (1 / δ_sl) ≤ (n : ℝ) := by simpa using hb4
      have hlog2_le : Real.log 2 ≤ δ_sl * Real.log (n : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hb4'
        rw [Real.log_rpow (by norm_num)] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hδ_pos.le
        rw [← mul_assoc, mul_one_div_cancel hδ_pos.ne', one_mul] at h2
        exact h2
      have hb_r_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1_le
      have hlogb := Real.log_le_log hb_r_pos hb_le_2rpow
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos_r] at hlogb
      have hc_eq : c_sl = 1 - β + δ_sl := by dsimp [δ_sl]; ring
      linarith only [hlogb, hlog2_le, hc_eq]
    have h2_err_ratio : 2 * (1 / (Real.log (n : ℝ)) ^ (k + 1)) / (1 / (Real.log (b : ℝ)) ^ k) ≤
        1 / Real.log (m : ℝ) := by
      have hratio_le : Real.log (b : ℝ) / Real.log (n : ℝ) ≤ c_sl := by
        rw [div_le_iff₀ (by linarith only [hlogn_gt1])]
        linarith only [hlogb_le_csl, show c_sl * Real.log (n : ℝ) = Real.log (n : ℝ) * c_sl by ring]
      have hpow_ratio : (Real.log (b : ℝ) / Real.log (n : ℝ)) ^ k ≤ c_sl ^ k :=
        pow_le_pow_left₀ (div_nonneg hlogb_gt0.le (by positivity)) hratio_le k
      have hrew : 2 * (1 / (Real.log (n : ℝ)) ^ (k + 1)) / (1 / (Real.log (b : ℝ)) ^ k) =
          (2 * (Real.log (b : ℝ) / Real.log (n : ℝ)) ^ k) / Real.log (n : ℝ) := by
        rw [div_pow, pow_succ']
        have hln0 : Real.log (n : ℝ) ≠ 0 := by linarith only [hlogn_gt1]
        have hlb0 : Real.log (b : ℝ) ≠ 0 := by linarith only [hlogb_gt0]
        field_simp [hln0, hlb0]
      have hnum_lt1 : 2 * (Real.log (b : ℝ) / Real.log (n : ℝ)) ^ k ≤ 1 := by
        linarith only [hpow_ratio, hc_pow]
      have h1 : (2 * (Real.log (b : ℝ) / Real.log (n : ℝ)) ^ k) / Real.log (n : ℝ) ≤
          1 / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right hnum_lt1 (by linarith only [hlogn_gt1])
      have h2 : 1 / Real.log (n : ℝ) ≤ 1 / Real.log (m : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hlogm_gt0 hlogm_le_logn
      exact hrew ▸ h1.trans h2
    obtain ⟨C_outer, houter_maj, houter_gc⟩ := h_base m hm_ge_Nbase
    obtain ⟨C_prev, hprev_maj, hprev_gc⟩ := hprev b hb_ge_Nk
    let f_slice : Fin m → Fin b → Fin n := fun j t =>
      wrapIdx hn_pos ⟨j.val * b + t.val, finMulAddLt j t⟩
    let C_prev' : LayeredMono b (2 * k + 1) true := castMonoDepth (by omega) C_prev
    obtain ⟨C_stack, hstack_gc, hstack_eval⟩ := stackSingleChain f_slice C_prev'
    have hpol : chainBottomPol (2 + 1) true = true := by
      unfold chainBottomPol; decide
    obtain ⟨C_comp, hcomp_gc, hcomp_eval⟩ :=
      LayeredMono.compose (d_out := 2) (d_in := 2 * k) C_outer C_stack hpol
    let C : LayeredMono n (1 + 2 * (k + 1)) true :=
      castMonoDepth (by omega) C_comp
    refine ⟨C, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rw [castMonoDepth_eval, hcomp_eval]
      apply houter_maj.1
      let bad : Finset (Fin m) := Finset.univ.filter (fun j => C_stack.eval x j = true)
      have hbad : ∀ j ∈ bad, (1 / (Real.log (b : ℝ)) ^ k) * (b : ℝ) <
          ((Finset.univ.filter fun t : Fin b => x (f_slice j t) = true).card : ℝ) := by
        intro j hj
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hcp : C_prev.eval (fun t => x (f_slice j t)) = true := by
          simpa [C_prev', hstack_eval x j] using hj
        by_contra hle
        push Not at hle
        have hmz : MajZero b (1 / (Real.log (b : ℝ)) ^ k) (fun t => x (f_slice j t)) := by
          unfold MajZero hamWeight; exact hle
        have hf := hprev_maj.1 (fun t => x (f_slice j t)) hmz
        rw [hcp] at hf
        cases hf
      have hx_tot : ((Finset.univ.filter fun i : Fin n => x i = true).card : ℝ) ≤
          (1 / (Real.log (n : ℝ)) ^ (k + 1)) * (n : ℝ) := by
        simpa [MajZero, hamWeight] using hx
      have hmark := wrapBlockPartition_markov hn_pos hm_ge1 hn_mb hmb_lt x true
        (by positivity : 0 < 1 / (Real.log (b : ℝ)) ^ k) hx_tot bad hbad
      unfold MajZero hamWeight
      exact hmark.trans (mul_le_mul_of_nonneg_right h2_err_ratio (Nat.cast_nonneg m))
    · intro x hx
      rw [castMonoDepth_eval, hcomp_eval]
      apply houter_maj.2
      let bad : Finset (Fin m) := Finset.univ.filter (fun j => C_stack.eval x j = false)
      have hbad : ∀ j ∈ bad, (1 / (Real.log (b : ℝ)) ^ k) * (b : ℝ) <
          ((Finset.univ.filter fun t : Fin b => x (f_slice j t) = false).card : ℝ) := by
        intro j hj
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hcp : C_prev.eval (fun t => x (f_slice j t)) = false := by
          simpa [C_prev', hstack_eval x j] using hj
        by_contra hle
        push Not at hle
        have hpart : (Finset.univ.filter fun t : Fin b => x (f_slice j t) = true).card +
            (Finset.univ.filter fun t : Fin b => x (f_slice j t) = false).card = b := by
          have hu : (Finset.univ.filter fun t : Fin b => x (f_slice j t) = true) ∪
              (Finset.univ.filter fun t : Fin b => x (f_slice j t) = false) = Finset.univ := by
            ext t; cases ht : x (f_slice j t) <;> simp [ht]
          have hd : Disjoint (Finset.univ.filter fun t : Fin b => x (f_slice j t) = true)
              (Finset.univ.filter fun t : Fin b => x (f_slice j t) = false) := by
            rw [Finset.disjoint_left]; intro t h1 h2
            simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        have hmo : MajOne b (1 / (Real.log (b : ℝ)) ^ k) (fun t => x (f_slice j t)) := by
          rw [majOne_iff_zeros_le]
          have hzf : b - hamWeight (fun t => x (f_slice j t)) =
              (Finset.univ.filter fun t : Fin b => x (f_slice j t) = false).card := by
            have hhw : hamWeight (fun t => x (f_slice j t)) =
                (Finset.univ.filter fun t : Fin b => x (f_slice j t) = true).card := rfl
            rw [hhw]
            omega
          rw [hzf]
          exact hle
        have hf := hprev_maj.2 (fun t => x (f_slice j t)) hmo
        rw [hcp] at hf
        cases hf
      have hx_zeros : ((Finset.univ.filter fun i : Fin n => x i = false).card : ℝ) ≤
          (1 / (Real.log (n : ℝ)) ^ (k + 1)) * (n : ℝ) := by
        have hz := (majOne_iff_zeros_le x).mp hx
        have hpart : (Finset.univ.filter fun i : Fin n => x i = true).card +
            (Finset.univ.filter fun i : Fin n => x i = false).card = n := by
          have hu : (Finset.univ.filter fun i : Fin n => x i = true) ∪
              (Finset.univ.filter fun i : Fin n => x i = false) = Finset.univ := by
            ext i; cases hi : x i <;> simp [hi]
          have hd : Disjoint (Finset.univ.filter fun i : Fin n => x i = true)
              (Finset.univ.filter fun i : Fin n => x i = false) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        have hzf : n - hamWeight x =
            (Finset.univ.filter fun i : Fin n => x i = false).card := by
          unfold hamWeight; omega
        rwa [← hzf]
      have hmark := wrapBlockPartition_markov hn_pos hm_ge1 hn_mb hmb_lt x false
        (by positivity : 0 < 1 / (Real.log (b : ℝ)) ^ k) hx_zeros bad hbad
      rw [majOne_iff_zeros_le]
      have hcard_f : m - hamWeight (C_stack.eval x) = bad.card := by
        unfold hamWeight
        have hpart : (Finset.univ.filter fun j : Fin m => C_stack.eval x j = true).card +
            bad.card = m := by
          have hu : (Finset.univ.filter fun j : Fin m => C_stack.eval x j = true) ∪
              bad = Finset.univ := by
            ext j; cases hj : C_stack.eval x j <;> simp [bad, hj]
          have hd : Disjoint (Finset.univ.filter fun j : Fin m => C_stack.eval x j = true) bad := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [bad, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        omega
      rw [hcard_f]
      exact hmark.trans (mul_le_mul_of_nonneg_right h2_err_ratio (Nat.cast_nonneg m))
    · have hout_bound : (C_outer.gateCount : ℝ) ≤ C₀ * (2 : ℝ) ^ α * (n : ℝ) ^ e_k1 := by
        have hma : (m : ℝ) ^ α ≤ (2 * (n : ℝ) ^ β) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_2rpow (by linarith only [hα])
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos_r.le, hβ_alpha] at hma
        calc (C_outer.gateCount : ℝ) ≤ C₀ * (m : ℝ) ^ α := houter_gc
          _ ≤ C₀ * ((2 : ℝ) ^ α * (n : ℝ) ^ e_k1) :=
              mul_le_mul_of_nonneg_left hma hC0_pos.le
          _ = C₀ * (2 : ℝ) ^ α * (n : ℝ) ^ e_k1 := by ring
      have hst_bound : (C_stack.gateCount : ℝ) ≤ K_k * (2 : ℝ) ^ (1 + e_k) * (n : ℝ) ^ e_k1 := by
        have hgc_m : (C_stack.gateCount : ℝ) ≤ (m : ℝ) * (C_prev.gateCount : ℝ) := by
          simpa [C_prev'] using (Nat.cast_le (α := ℝ)).mpr hstack_gc
        have hba : (b : ℝ) ^ e_k ≤ (2 * (n : ℝ) ^ (1 - β)) ^ e_k :=
          Real.rpow_le_rpow (Nat.cast_nonneg b) hb_le_2rpow he_k_nn
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos_r.le] at hba
        have hprod : (m : ℝ) * (K_k * (b : ℝ) ^ e_k) ≤
            (2 * (n : ℝ) ^ β) * (K_k * ((2 : ℝ) ^ e_k * (n : ℝ) ^ ((1 - β) * e_k))) := by
          refine mul_le_mul hm_le_2rpow (mul_le_mul_of_nonneg_left hba hKk_pos.le)
            (by positivity) (by positivity)
        have hsum_rpow : (n : ℝ) ^ β * (n : ℝ) ^ ((1 - β) * e_k) = (n : ℝ) ^ e_k1 := by
          rw [← Real.rpow_add hn_pos_r, hβ_sum]
        have h2pow : (2 : ℝ) * (2 : ℝ) ^ e_k = (2 : ℝ) ^ (1 + e_k) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        calc (C_stack.gateCount : ℝ)
            ≤ (m : ℝ) * (C_prev.gateCount : ℝ) := hgc_m
          _ ≤ (m : ℝ) * (K_k * (b : ℝ) ^ e_k) :=
              mul_le_mul_of_nonneg_left hprev_gc (Nat.cast_nonneg m)
          _ ≤ (2 * (n : ℝ) ^ β) * (K_k * ((2 : ℝ) ^ e_k * (n : ℝ) ^ ((1 - β) * e_k))) := hprod
          _ = K_k * (2 * (2 : ℝ) ^ e_k) * ((n : ℝ) ^ β * (n : ℝ) ^ ((1 - β) * e_k)) := by ring
          _ = K_k * (2 : ℝ) ^ (1 + e_k) * (n : ℝ) ^ e_k1 := by rw [h2pow, hsum_rpow]
      have hC_gc : (C.gateCount : ℝ) ≤ (C_stack.gateCount : ℝ) + (C_outer.gateCount : ℝ) := by
        rw [castMonoDepth_gateCount]
        exact_mod_cast hcomp_gc
      dsimp [K_new, e_k1] at hout_bound hst_bound ⊢
      linarith only [hC_gc, hout_bound, hst_bound]

/-- Shared composition helper combining `expander_amp_depth2_theorem` (`depth 2`) with any
depth-`3` `1 / ln n`-promise majority upper bound (`O(n^α)`, `α > 1`) via `lemma_23_divide_and_conquer`
into monotone circuits of exact depth `2 + 2 * k` solving `ε`-promise majority. -/
theorem compose_amp_with_lemma23 {eps : ℝ} (heps0 : 0 < eps) (heps_half : eps < 1 / 2)
    (k : ℕ) (hk : 1 ≤ k) {α C₀ : ℝ} (hα : 1 < α) (hC0 : 1 ≤ C₀) (N_base : ℕ)
    (h_base : ∀ b : ℕ, N_base ≤ b →
      ∃ C : LayeredMono b 3 true,
        ComputesPromiseMaj b (1 / Real.log (b : ℝ)) C.eval ∧
        (C.gateCount : ℝ) ≤ C₀ * (b : ℝ) ^ α)
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ (N₀ : ℕ) (K_q D_q : ℝ), 16 ≤ N₀ ∧ 0 < K_q ∧ 0 ≤ D_q ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ C : LayeredMono n (2 + 2 * k) true,
          ComputesPromiseMaj n eps C.eval ∧
          (C.gateCount : ℝ) ≤
            K_q * (n : ℝ) ^ monoRecExp α k *
              (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) ∧
          (C.gateCount : ℝ) ≤ (n : ℝ) ^ (monoRecExp α k + delta) := by
  obtain ⟨N_k, K_k, _hNk16, hKk_pos, hrec⟩ :=
    lemma_23_divide_and_conquer hα hC0 N_base h_base k hk
  let e_k : ℝ := monoRecExp α k
  have he_k_gt1 : 1 < e_k := by
    have hr_pos : 0 < (α - 1) / α := div_pos (by linarith only [hα]) (by linarith only [hα])
    have hr_lt1 : (α - 1) / α < 1 := by
      rw [div_lt_one (by linarith only [hα])]; linarith only [hα]
    have hrk_pos : 0 < ((α - 1) / α) ^ k := pow_pos hr_pos k
    have hrk_lt1 : ((α - 1) / α) ^ k < 1 := pow_lt_one₀ hr_pos.le hr_lt1 (by omega)
    dsimp [e_k, monoRecExp]
    rw [one_div, one_lt_inv₀ (by linarith only [hrk_lt1])]
    linarith only [hrk_pos]
  have he_k_pos : 0 < e_k := by linarith only [he_k_gt1]
  let delta_amp : ℝ := min (delta / (2 * e_k)) 1
  have hda_pos : 0 < delta_amp := lt_min (by positivity) one_pos
  have hda_le1 : delta_amp ≤ 1 := min_le_right _ _
  obtain ⟨N_amp, C_fac, D_exp, hNamp16, hCfac_pos, hDexp_nn, hamp⟩ :=
    expander_amp_depth2_theorem heps0 heps_half (k + 1) (by omega) delta_amp hda_pos
  let K_q : ℝ := C_fac + 2 * (k : ℝ) + K_k * C_fac ^ e_k
  let D_q : ℝ := D_exp * e_k
  have hKq_pos : 0 < K_q := by positivity
  have hDq_nn : 0 ≤ D_q := mul_nonneg hDexp_nn he_k_pos.le
  obtain ⟨N_thr1, _hNt1_16, hNt1⟩ :=
    exists_nat_rpow_ge K_q (delta / 2) (by linarith only [hdelta])
  let u_min : ℝ := max (2 ^ k : ℝ) ((N_k : ℝ) + 1)
  let N_log : ℕ := max 32 (Nat.ceil (Real.exp u_min))
  let L_loglog : ℝ := max 16 (12 * D_q / (delta / 2) + 1)
  let N_ll : ℕ := max 32 (Nat.ceil (Real.exp (Real.exp L_loglog)))
  let N₀ : ℕ := max N_amp (max N_thr1 (max N_log N_ll))
  have hN016 : 16 ≤ N₀ := le_trans hNamp16 (le_max_left _ _)
  refine ⟨N₀, K_q, D_q, hN016, hKq_pos, hDq_nn, fun n hn => ?_⟩
  have hn_amp : N_amp ≤ n := le_trans (le_max_left _ _) hn
  have hn_t1 : N_thr1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_log : N_log ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_ll : N_ll ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 16) (le_trans hN016 hn)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (by norm_num : 1 ≤ 16) (le_trans hN016 hn)
  obtain ⟨M_w, C_amp, hMw_pos, hgc_ql, _, hMw_rpow, hm0_amp, hm1_amp⟩ := hamp n hn_amp
  have hM_le_gc : (M_w : ℝ) ≤ (C_amp.gateCount : ℝ) := by
    exact_mod_cast C_amp.outWidth_le_gateCount
  have hM_le_ql : (M_w : ℝ) ≤
      C_fac * (n : ℝ) * (Real.log (n : ℝ)) ^ (D_exp * Real.log (Real.log (n : ℝ))) :=
    hM_le_gc.trans hgc_ql
  have hlogn_ge_u : u_min ≤ Real.log (n : ℝ) := by
    have hce : Real.exp u_min ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn_log)
    have h := Real.log_le_log (Real.exp_pos u_min) hce
    rwa [Real.log_exp] at h
  have h2k_le_logn : (2 : ℝ) ^ k ≤ Real.log (n : ℝ) :=
    (le_max_left _ _).trans hlogn_ge_u
  have hNk_lt_logn : (N_k : ℝ) < Real.log (n : ℝ) := by
    have h1 := (le_max_right (2 ^ k : ℝ) ((N_k : ℝ) + 1)).trans hlogn_ge_u
    linarith only [h1]
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
      le_self_pow₀ (by norm_num) (by omega)
    linarith only [h2, h2k_le_logn]
  have hloglog_ge_L : L_loglog ≤ Real.log (Real.log (n : ℝ)) := by
    have hce : Real.exp (Real.exp L_loglog) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn_ll)
    have h1 : Real.exp L_loglog ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hce; rwa [Real.log_exp] at this
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hu_ge16 : 16 ≤ Real.log (Real.log (n : ℝ)) :=
    (le_max_left _ _).trans hloglog_ge_L
  have hloglog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := by linarith only [hu_ge16]
  have hql_to_delta : (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) ≤
      (n : ℝ) ^ (delta / 2) := by
    let u := Real.log (Real.log (n : ℝ))
    have hlogn_eq : Real.exp u = Real.log (n : ℝ) := Real.exp_log (by linarith only [hlogn_gt1])
    have hu3 : u ^ 3 / 6 ≤ Real.log (n : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg hloglog_nn 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        div_one] at hsum
      have h3 : (3 : ℕ).factorial = 6 := by decide
      rw [h3] at hsum; push_cast at hsum
      have hsq : 0 ≤ u ^ 2 / 2 := by positivity
      exact ((by linarith only [hloglog_nn, hsq] : u ^ 3 / 6 ≤ _).trans hsum).trans hlogn_eq.le
    have hL2 : 12 * D_q / (delta / 2) + 1 ≤ u :=
      (le_max_right _ _).trans hloglog_ge_L
    have hmul1 : 12 * D_q ≤ (delta / 2) * u := by
      have hdiv : 12 * D_q / (delta / 2) ≤ u := by linarith only [hL2]
      have h := (div_le_iff₀ (by linarith only [hdelta] : 0 < delta / 2)).mp hdiv
      linarith only [h, show u * (delta / 2) = (delta / 2) * u by ring]
    have hmul2 : D_q * u ^ 2 ≤ (delta / 2) * (u ^ 3 / 6) := by
      have hsq := mul_le_mul_of_nonneg_right hmul1 (sq_nonneg u)
      have hu3_eq : (delta / 2) * u * u ^ 2 = (delta / 2) * u ^ 3 := by ring
      have hDq_u2 : 0 ≤ D_q * u ^ 2 := by positivity
      linarith only [hsq, hu3_eq, hDq_u2]
    have hlogn_ge_u3 : D_q * u * u ≤ (delta / 2) * Real.log (n : ℝ) := by
      have h1 : (delta / 2) * (u ^ 3 / 6) ≤ (delta / 2) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hu3 (by linarith only [hdelta])
      linarith only [hmul2, h1, show D_q * u * u = D_q * u ^ 2 by ring]
    rw [Real.rpow_def_of_pos (by linarith only [hlogn_gt1]), Real.rpow_def_of_pos hn_pos]
    have hexp_comm : Real.log (Real.log (n : ℝ)) * (D_q * Real.log (Real.log (n : ℝ))) =
        D_q * u * u := by dsimp [u]; ring
    rw [hexp_comm]
    exact Real.exp_le_exp.mpr (by rw [mul_comm (Real.log (n : ℝ)) (delta / 2)]; exact hlogn_ge_u3)
  have hKq_le_delta : K_q ≤ (n : ℝ) ^ (delta / 2) := hNt1 n hn_t1
  have hpow_ge1_ql : 1 ≤ (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) :=
    Real.one_le_rpow hlogn_gt1.le (by positivity)
  have hpow_ge1_ek : 1 ≤ (n : ℝ) ^ e_k := Real.one_le_rpow hn_ge1 he_k_pos.le
  have hDexp_le_Dq : (Real.log (n : ℝ)) ^ (D_exp * Real.log (Real.log (n : ℝ))) ≤
      (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) := by
    apply Real.rpow_le_rpow_of_exponent_le hlogn_gt1.le
    have hmul : D_exp * Real.log (Real.log (n : ℝ)) ≤
        (D_exp * e_k) * Real.log (Real.log (n : ℝ)) := by
      have : D_exp ≤ D_exp * e_k := le_mul_of_one_le_right hDexp_nn he_k_gt1.le
      exact mul_le_mul_of_nonneg_right this hloglog_nn
    exact hmul
  have hn_le_ek : (n : ℝ) ≤ (n : ℝ) ^ e_k := by
    have h := Real.rpow_le_rpow_of_exponent_le hn_ge1 he_k_gt1.le
    simpa [Real.rpow_one] using h
  have hCamp_ql : (C_amp.gateCount : ℝ) ≤
      C_fac * (n : ℝ) ^ e_k * (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) := by
    calc (C_amp.gateCount : ℝ)
        ≤ C_fac * (n : ℝ) * (Real.log (n : ℝ)) ^ (D_exp * Real.log (Real.log (n : ℝ))) := hgc_ql
      _ ≤ C_fac * (n : ℝ) ^ e_k * (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn_le_ek hCfac_pos.le) hDexp_le_Dq
            (by positivity) (by positivity)
  have hgc_lift : ∀ C : LayeredMono n (2 + 2 * k) true,
      (C.gateCount : ℝ) ≤
        K_q * (n : ℝ) ^ e_k * (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) →
      (C.gateCount : ℝ) ≤ (n : ℝ) ^ (e_k + delta) := by
    intro C hql
    have hprod : K_q * (n : ℝ) ^ e_k *
        (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) ≤
        (n : ℝ) ^ (delta / 2) * (n : ℝ) ^ e_k * (n : ℝ) ^ (delta / 2) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right hKq_le_delta (by positivity))
        hql_to_delta (by positivity) (by positivity)
    have hrhs : (n : ℝ) ^ (delta / 2) * (n : ℝ) ^ e_k * (n : ℝ) ^ (delta / 2) =
        (n : ℝ) ^ (e_k + delta) := by
      calc (n : ℝ) ^ (delta / 2) * (n : ℝ) ^ e_k * (n : ℝ) ^ (delta / 2)
          = (n : ℝ) ^ e_k * ((n : ℝ) ^ (delta / 2) * (n : ℝ) ^ (delta / 2)) := by ring
        _ = (n : ℝ) ^ e_k * (n : ℝ) ^ (delta / 2 + delta / 2) := by rw [← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (e_k + delta) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    exact hql.trans (hprod.trans_eq hrhs)
  by_cases hMw_ge : N_k ≤ M_w
  · -- Case 1: `N_k ≤ M_w`, compose `Lemma 23` circuit directly onto `C_amp`.
    obtain ⟨C_rec, hrec_maj, hrec_gc⟩ := hrec M_w hMw_ge
    have hM_le_n2 : (M_w : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : (n : ℝ) ^ (1 + delta_amp) ≤ (n : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hda_le1])
      exact hMw_rpow.trans (h1.trans_eq (Real.rpow_two (n : ℝ)))
    have hM16 : 16 ≤ M_w := _hNk16.trans hMw_ge
    have hlogM_pos : 0 < Real.log (M_w : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M_w))
    have hlogM_le : Real.log (M_w : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast hMw_pos) hM_le_n2
      rw [Real.log_pow] at h1
      push_cast at h1
      exact h1
    have herr_cmp : 1 / (Real.log (n : ℝ)) ^ (k + 1) ≤ 1 / (Real.log (M_w : ℝ)) ^ k := by
      have hpow1 : (Real.log (M_w : ℝ)) ^ k ≤ (2 * Real.log (n : ℝ)) ^ k :=
        pow_le_pow_left₀ hlogM_pos.le hlogM_le k
      have hpow2 : (2 * Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (k + 1) := by
        rw [mul_pow, pow_succ']
        exact mul_le_mul_of_nonneg_right h2k_le_logn (by positivity)
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hlogM_pos k) (hpow1.trans hpow2)
    let C_rec' : LayeredMono M_w (2 * k + 1) true := castMonoDepth (by omega) C_rec
    have hpol : chainBottomPol (2 * k + 1) true = true := by
      unfold chainBottomPol
      have : (2 * k + 1) % 2 = 1 := by omega
      simp [this]
    obtain ⟨C_comp, hcomp_gc, hcomp_eval⟩ :=
      LayeredMono.compose (d_out := 2 * k) (d_in := 1) C_rec' C_amp hpol
    let C : LayeredMono n (2 + 2 * k) true := castMonoDepth (by omega) C_comp
    have hcomp : ComputesPromiseMaj n eps C.eval := by
      constructor
      · intro x hx
        rw [castMonoDepth_eval, hcomp_eval, castMonoDepth_eval]
        apply hrec_maj.1
        have hm0 := hm0_amp x hx
        unfold MajZero at hm0 ⊢
        exact hm0.trans (mul_le_mul_of_nonneg_right herr_cmp (Nat.cast_nonneg M_w))
      · intro x hx
        rw [castMonoDepth_eval, hcomp_eval, castMonoDepth_eval]
        apply hrec_maj.2
        have hm1 := (majOne_iff_zeros_le (C_amp.eval x)).mp (hm1_amp x hx)
        rw [majOne_iff_zeros_le]
        exact hm1.trans (mul_le_mul_of_nonneg_right herr_cmp (Nat.cast_nonneg M_w))
    have hCrec_ql : (C_rec.gateCount : ℝ) ≤
        K_k * C_fac ^ e_k * (n : ℝ) ^ e_k *
          (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) := by
      have hM_ek : (M_w : ℝ) ^ e_k ≤
          (C_fac * (n : ℝ) * (Real.log (n : ℝ)) ^ (D_exp * Real.log (Real.log (n : ℝ)))) ^ e_k :=
        Real.rpow_le_rpow (Nat.cast_nonneg M_w) hM_le_ql he_k_pos.le
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by linarith only [hlogn_gt1] : 0 ≤ Real.log (n : ℝ))] at hM_ek
      have hexp_eq : D_exp * Real.log (Real.log (n : ℝ)) * e_k =
          D_q * Real.log (Real.log (n : ℝ)) := by
        dsimp [D_q]; ring
      rw [hexp_eq] at hM_ek
      calc (C_rec.gateCount : ℝ) ≤ K_k * (M_w : ℝ) ^ e_k := hrec_gc
        _ ≤ K_k * (C_fac ^ e_k * (n : ℝ) ^ e_k *
              (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left hM_ek hKk_pos.le
        _ = K_k * C_fac ^ e_k * (n : ℝ) ^ e_k *
              (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) := by ring
    have hql : (C.gateCount : ℝ) ≤
        K_q * (n : ℝ) ^ e_k * (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) := by
      have hcr : (C.gateCount : ℝ) ≤ (C_amp.gateCount : ℝ) + (C_rec.gateCount : ℝ) := by
        rw [castMonoDepth_gateCount]
        have := hcomp_gc
        rw [castMonoDepth_gateCount] at this
        exact_mod_cast this
      have h2k_nn : 0 ≤ 2 * (k : ℝ) * (n : ℝ) ^ e_k *
          (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) := by positivity
      dsimp [K_q]
      linarith only [hcr, hCamp_ql, hCrec_ql, h2k_nn, show
        (C_fac + 2 * (k : ℝ) + K_k * C_fac ^ e_k) * (n : ℝ) ^ e_k *
            (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) =
          C_fac * (n : ℝ) ^ e_k * (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) +
          K_k * C_fac ^ e_k * (n : ℝ) ^ e_k *
            (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) +
          2 * (k : ℝ) * (n : ℝ) ^ e_k *
            (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) by ring]
    exact ⟨C, hcomp, hql, hgc_lift C hql⟩
  · -- Case 2: `M_w < N_k < log n ≤ (log n)^(k + 1)`, so wire `0` of `C_amp` already decides!
    let C₀_amp : LayeredMono n 2 true := ⟨M_w, C_amp, ⟨0, hMw_pos⟩⟩
    obtain ⟨C, hC_gc, hC_eval⟩ := monoAddIdPairs k C₀_amp
    have hM_lt_logk1 : (M_w : ℝ) < (Real.log (n : ℝ)) ^ (k + 1) := by
      have hMN : (M_w : ℝ) < (N_k : ℝ) := by exact_mod_cast Nat.lt_of_not_le hMw_ge
      have hlog_pow : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (k + 1) :=
        le_self_pow₀ hlogn_gt1.le (by omega)
      linarith only [hMN, hNk_lt_logn, hlog_pow]
    have hcomp : ComputesPromiseMaj n eps C.eval := by
      constructor
      · intro x hx
        rw [hC_eval]
        have hm0 := hm0_amp x hx
        have hlt1 : (hamWeight (C_amp.eval x) : ℝ) < 1 := by
          have h1 : (hamWeight (C_amp.eval x) : ℝ) ≤
              (1 / (Real.log (n : ℝ)) ^ (k + 1)) * (M_w : ℝ) := hm0
          have hdiv_lt : (M_w : ℝ) / (Real.log (n : ℝ)) ^ (k + 1) < 1 :=
            (div_lt_one (by positivity)).mpr hM_lt_logk1
          linarith only [h1, hdiv_lt, show (1 / (Real.log (n : ℝ)) ^ (k + 1)) * (M_w : ℝ) =
            (M_w : ℝ) / (Real.log (n : ℝ)) ^ (k + 1) by ring]
        have hw0 : hamWeight (C_amp.eval x) = 0 := by
          by_contra hne
          have : (1 : ℝ) ≤ (hamWeight (C_amp.eval x) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          linarith only [this, hlt1]
        by_contra htrue
        have hnt : C_amp.eval x ⟨0, hMw_pos⟩ = true := Bool.eq_true_of_not_eq_false htrue
        have hpos : 0 < hamWeight (C_amp.eval x) := by
          unfold hamWeight
          exact Finset.card_pos.mpr ⟨⟨0, hMw_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt⟩⟩
        omega
      · intro x hx
        rw [hC_eval]
        have hm1 := (majOne_iff_zeros_le (C_amp.eval x)).mp (hm1_amp x hx)
        have hlt1 : ((M_w - hamWeight (C_amp.eval x) : ℕ) : ℝ) < 1 := by
          have hdiv_lt : (M_w : ℝ) / (Real.log (n : ℝ)) ^ (k + 1) < 1 :=
            (div_lt_one (by positivity)).mpr hM_lt_logk1
          linarith only [hm1, hdiv_lt, show (1 / (Real.log (n : ℝ)) ^ (k + 1)) * (M_w : ℝ) =
            (M_w : ℝ) / (Real.log (n : ℝ)) ^ (k + 1) by ring]
        have hz0 : M_w - hamWeight (C_amp.eval x) = 0 := by
          by_contra hne
          have : (1 : ℝ) ≤ ((M_w - hamWeight (C_amp.eval x) : ℕ) : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero hne
          linarith only [this, hlt1]
        have hfull : hamWeight (C_amp.eval x) = M_w := by
          have hle : hamWeight (C_amp.eval x) ≤ M_w := by
            simpa [hamWeight] using Finset.card_filter_le (Finset.univ : Finset (Fin M_w))
              (fun i => C_amp.eval x i = true)
          omega
        have huniv : Finset.univ.filter (fun i : Fin M_w => C_amp.eval x i = true) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Fintype.card_fin]
          exact hfull
        have hmem : (⟨0, hMw_pos⟩ : Fin M_w) ∈
            Finset.univ.filter (fun i : Fin M_w => C_amp.eval x i = true) := by
          rw [huniv]; exact Finset.mem_univ _
        exact (Finset.mem_filter.mp hmem).2
    have hql : (C.gateCount : ℝ) ≤
        K_q * (n : ℝ) ^ e_k * (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) := by
      have hcr : (C.gateCount : ℝ) = (C_amp.gateCount : ℝ) + 2 * (k : ℝ) := by
        exact_mod_cast hC_gc
      have h2k_ql : 2 * (k : ℝ) ≤
          2 * (k : ℝ) * (n : ℝ) ^ e_k * (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) := by
        have h1 : 1 ≤ (n : ℝ) ^ e_k * (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) :=
          one_le_mul_of_one_le_of_one_le hpow_ge1_ek hpow_ge1_ql
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (k : ℝ))
        linarith only [this]
      have hrem_nn : 0 ≤ K_k * C_fac ^ e_k * (n : ℝ) ^ e_k *
          (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) := by positivity
      dsimp [K_q]
      linarith only [hcr, hCamp_ql, h2k_ql, hrem_nn, show
        (C_fac + 2 * (k : ℝ) + K_k * C_fac ^ e_k) * (n : ℝ) ^ e_k *
            (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) =
          C_fac * (n : ℝ) ^ e_k * (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) +
          2 * (k : ℝ) * (n : ℝ) ^ e_k *
            (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) +
          K_k * C_fac ^ e_k * (n : ℝ) ^ e_k *
            (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) by ring]
    exact ⟨C, hcomp, hql, hgc_lift C hql⟩

/-- **`Theorem 6` (`Cook '20`, Non-Uniform Monotone Depth-`(2 + 2k)` Subquadratic Promise
Majority):** For any constant `ε ∈ (0, 1/2)`, integer `k ≥ 1`, and `δ > 0`, there exist monotone
circuits of exact depth `2 + 2 * k` solving `ε`-promise majority with size
`Õ(n ^ (1 / (1 - 2⁻¹ ^ k)))` (and `≤ n ^ (1 / (1 - 2⁻¹ ^ k) + δ)` for all sufficiently large
`n`), strictly subquadratic (`< n²`) whenever `k ≥ 2`. -/
theorem theorem_6_nonuniform_subquadratic {eps : ℝ} (heps0 : 0 < eps) (heps_half : eps < 1 / 2)
    (k : ℕ) (hk : 1 ≤ k) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ (N₀ : ℕ) (K_q D_q : ℝ), 16 ≤ N₀ ∧ 0 < K_q ∧ 0 ≤ D_q ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ C : LayeredMono n (2 + 2 * k) true,
          ComputesPromiseMaj n eps C.eval ∧
          (C.gateCount : ℝ) ≤
            K_q * (n : ℝ) ^ (1 / (1 - (1 / 2 : ℝ) ^ k)) *
              (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) ∧
          (C.gateCount : ℝ) ≤ (n : ℝ) ^ (1 / (1 - (1 / 2 : ℝ) ^ k) + delta) := by
  obtain ⟨N_aj, K_aj, _, hKaj_pos, haj⟩ := ajtai_corollary_21 (c := 1) (by norm_num)
  let C₀ : ℝ := max K_aj 1
  let N_base : ℕ := max N_aj 32
  have h_base : ∀ b : ℕ, N_base ≤ b →
      ∃ C : LayeredMono b 3 true,
        ComputesPromiseMaj b (1 / Real.log (b : ℝ)) C.eval ∧
        (C.gateCount : ℝ) ≤ C₀ * (b : ℝ) ^ (2 : ℝ) := by
    intro b hb
    have hb_aj : N_aj ≤ b := le_trans (le_max_left _ _) hb
    have hb32 : 32 ≤ b := le_trans (le_max_right _ _) hb
    have hlogb_gt3 : 3 < Real.log (b : ℝ) := by
      have he3 : Real.exp 3 < 32 := by
        have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        have hpow : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
        rw [← h3] at hpow; linarith only [hpow]
      have h := Real.log_lt_log (Real.exp_pos 3)
        (lt_of_lt_of_le he3 (by exact_mod_cast hb32 : (32 : ℝ) ≤ b))
      rwa [Real.log_exp] at h
    have hloglog_gt1 : 1 < Real.log (Real.log (b : ℝ)) := by
      have he1 : Real.exp 1 < Real.log (b : ℝ) := by
        have h1 := Real.exp_one_lt_d9; linarith only [h1, hlogb_gt3]
      have h := Real.log_lt_log (Real.exp_pos 1) he1; rwa [Real.log_exp] at h
    have hγ0 : 0 < 1 / Real.log (b : ℝ) := by positivity
    have hγ_half : 1 / Real.log (b : ℝ) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith only [hlogb_gt3])]; linarith only [hlogb_gt3]
    have hγ_ub : 1 / Real.log (b : ℝ) ≤ 1 * Real.log (Real.log (b : ℝ)) / Real.log (b : ℝ) := by
      have h1 : (1 : ℝ) ≤ 1 * Real.log (Real.log (b : ℝ)) := by linarith only [hloglog_gt1]
      exact div_le_div_of_nonneg_right h1 (by linarith only [hlogb_gt3] : 0 ≤ Real.log (b : ℝ))
    obtain ⟨C, hcomp, hgc⟩ := haj b (1 / Real.log (b : ℝ)) hb_aj hγ0 hγ_half hγ_ub
    refine ⟨C, hcomp, ?_⟩
    rw [Real.rpow_two]
    have hK_le : K_aj ≤ C₀ := le_max_left _ _
    exact hgc.trans (mul_le_mul_of_nonneg_right hK_le (sq_nonneg _))
  have hexp_eq : monoRecExp 2 k = 1 / (1 - (1 / 2 : ℝ) ^ k) := by
    dsimp [monoRecExp]; norm_num
  obtain ⟨N₀, K_q, D_q, hN16, hKq, hDq, hmain⟩ :=
    compose_amp_with_lemma23 heps0 heps_half k hk (by norm_num : (1 : ℝ) < 2)
      (le_max_right K_aj 1) N_base h_base delta hdelta
  rw [hexp_eq] at hmain
  exact ⟨N₀, K_q, D_q, hN16, hKq, hDq, hmain⟩

end DivideAndConquer

/-! ## Section 2: Repaired `[Cook20-E7]` Explicit Expander Upper Bounds & `BMPolyTimeFn` Uniformity -/

section ExpanderUpperBounds

open PNP.AKS87ExpanderWalkHittingCore
open PNP.MSS15InterlacingRamanujanCore
open Matrix
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)

/-- Elementary natural-logarithm bounds (`ln 2 ∈ (1/2, 1)`, `ln 3 < 2`, `ln 32 < 4`,
`ln 3600 < 9`) proved directly from `Real.exp_one_gt_d9` and `Real.exp_one_lt_d9`. -/
theorem c20_log_consts :
    Real.log 2 < 1 ∧ (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 3 < 2 ∧
    Real.log 32 < 4 ∧ Real.log 3600 < 9 := by
  have he_gt2 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.log 2 < 1 := by
    have h := Real.log_lt_log (by norm_num) (lt_trans (by norm_num) he_gt2 : (2 : ℝ) < Real.exp 1)
    rwa [Real.log_exp] at h
  have h2lo : (1 / 2 : ℝ) < Real.log 2 := by
    have he1 : Real.exp (1 / 2) < 2 := by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith only [h1, hpow, Real.exp_pos (1 / 2)]
    have h := Real.log_lt_log (Real.exp_pos _) he1
    rwa [Real.log_exp] at h
  have h3 : Real.log 3 < 2 := by
    have he2 : (3 : ℝ) < Real.exp 2 := by
      have h1 : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
        pow_lt_pow_left₀ he_gt2 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at h1; norm_num at h1 ⊢; linarith only [h1]
    have h := Real.log_lt_log (by norm_num) he2
    rwa [Real.log_exp] at h
  have h32 : Real.log 32 < 4 := by
    have he4 : (32 : ℝ) < Real.exp 4 := by
      have h1 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ he_gt2 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at h1; norm_num at h1 ⊢; linarith only [h1]
    have h := Real.log_lt_log (by norm_num) he4
    rwa [Real.log_exp] at h
  have h3600 : Real.log 3600 < 9 := by
    have he9 : (3600 : ℝ) < Real.exp 9 := by
      have h1 : (2.7 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
        pow_lt_pow_left₀ he_gt2 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at h1; norm_num at h1 ⊢; linarith only [h1]
    have h := Real.log_lt_log (by norm_num) he9
    rwa [Real.log_exp] at h
  exact ⟨h2, h2lo, h3, h32, h3600⟩

/-- Second-order Taylor lower bound `u^2 / 2 ≤ exp u = L_n` for `u = ln L_n > 0`. -/
theorem c20_log_exp_sq_le {L_n u : ℝ} (hu_pos : 0 < u) (hL_pos : 0 < L_n)
    (hu_eq : u = Real.log L_n) : u ^ 2 / 2 ≤ L_n := by
  have hexpu : Real.exp u = L_n := by rw [hu_eq, Real.exp_log hL_pos]
  have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one] at hsum
  have hsq : u ^ 2 / 2 ≤ 1 + u + u ^ 2 / 2 := by linarith only [hu_pos]
  exact (hsq.trans hsum).trans hexpu.le

/-- **`[Cook20-E7]` Counterexample Refutation (`d = 5 ln n` fails at `n = 10 ^ 30`):**
The published degree choice `d = 5 ln n` requires `1 / ln n + 2 / √(5 ln n) < 1 / √(ln n)`,
equivalently `√(ln n) > 5 + 2√5` (`ln n > 45 + 20√5 > 89`). At `n = 10 ^ 30`, we have
`10 ^ 30 < exp 70` (hence `0 < ln(10 ^ 30) < 70`), falsifying `1 / ln n + 2 / √(5 ln n) < 1 / √(ln n)`. -/
theorem e7_five_ln_refutation_at_10e30 :
    let n : ℕ := 10 ^ 30
    (n : ℝ) < Real.exp 70 ∧
    0 < Real.log (n : ℝ) ∧
    Real.log (n : ℝ) < 70 ∧
    ¬ (1 / Real.log (n : ℝ) + 2 / Real.sqrt (5 * Real.log (n : ℝ)) <
        1 / Real.sqrt (Real.log (n : ℝ))) := by
  intro n
  have hexp27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h1000 : (10 : ℝ) ^ 3 < (2.7 : ℝ) ^ 7 := by norm_num
  have hexp70 : (n : ℝ) < Real.exp 70 := by
    have hn_eq : (n : ℝ) = ((10 : ℝ) ^ 3) ^ 10 := by dsimp [n]; ring
    have hpow10 : ((10 : ℝ) ^ 3) ^ 10 < ((2.7 : ℝ) ^ 7) ^ 10 :=
      pow_lt_pow_left₀ h1000 (by norm_num) (by decide)
    have hpow70 : (2.7 : ℝ) ^ 70 < (Real.exp 1) ^ 70 :=
      pow_lt_pow_left₀ hexp27 (by norm_num) (by decide)
    have h70 : (Real.exp 1) ^ 70 = Real.exp 70 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow_mul : ((2.7 : ℝ) ^ 7) ^ 10 = (2.7 : ℝ) ^ 70 := by norm_num
    calc (n : ℝ) = ((10 : ℝ) ^ 3) ^ 10 := hn_eq
      _ < ((2.7 : ℝ) ^ 7) ^ 10 := hpow10
      _ = (2.7 : ℝ) ^ 70 := hpow_mul
      _ < (Real.exp 1) ^ 70 := hpow70
      _ = Real.exp 70 := h70
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have h100 : (1 : ℝ) < (10 : ℝ) ^ 3 := by norm_num
    have h1 : (1 : ℝ) ^ 10 < ((10 : ℝ) ^ 3) ^ 10 := pow_lt_pow_left₀ h100 (by norm_num) (by decide)
    have hn_eq : (n : ℝ) = ((10 : ℝ) ^ 3) ^ 10 := by dsimp [n]; ring
    linarith only [h1, hn_eq]
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hlog_lt : Real.log (n : ℝ) < 70 := by
    have h := Real.log_lt_log (by positivity) hexp70
    rwa [Real.log_exp] at h
  refine ⟨hexp70, hlog_pos, hlog_lt, fun hlt => ?_⟩
  let L : ℝ := Real.log (n : ℝ)
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hlog_pos
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hmul_sq : Real.sqrt (5 * L) = Real.sqrt 5 * Real.sqrt L := Real.sqrt_mul (by norm_num) L
  have hLL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hlog_pos.le
  have h55 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hmulL : 1 + 2 * (Real.sqrt L / Real.sqrt 5) < Real.sqrt L := by
    have h := mul_lt_mul_of_pos_left hlt hlog_pos
    have hlhs : L * (1 / L + 2 / Real.sqrt (5 * L)) = 1 + 2 * (Real.sqrt L / Real.sqrt 5) := by
      rw [hmul_sq, mul_add]
      have hL0 : L ≠ 0 := hlog_pos.ne'
      have h1 : L * (1 / L) = 1 := mul_one_div_cancel hL0
      have h2 : L * (2 / (Real.sqrt 5 * Real.sqrt L)) = 2 * (Real.sqrt L / Real.sqrt 5) := by
        calc L * (2 / (Real.sqrt 5 * Real.sqrt L))
            = (Real.sqrt L * Real.sqrt L) * (2 / (Real.sqrt 5 * Real.sqrt L)) := by rw [hLL]
          _ = 2 * (Real.sqrt L / Real.sqrt 5) := by
              field_simp [hsqL_pos.ne', hsq5_pos.ne']
      rw [h1, h2]
    have hrhs : L * (1 / Real.sqrt L) = Real.sqrt L := by
      calc L * (1 / Real.sqrt L)
          = (Real.sqrt L * Real.sqrt L) * (1 / Real.sqrt L) := by rw [hLL]
        _ = Real.sqrt L := by field_simp [hsqL_pos.ne']
    rw [hlhs, hrhs] at h
    exact h
  have hfactor : Real.sqrt 5 * (Real.sqrt 5 + 2) < Real.sqrt L := by
    have hfac_pos : 0 < Real.sqrt 5 * (Real.sqrt 5 + 2) := by positivity
    have h1 : Real.sqrt 5 * (Real.sqrt 5 + 2) <
        Real.sqrt 5 * (Real.sqrt 5 + 2) * (1 - 2 / Real.sqrt 5) * Real.sqrt L := by
      have hstep : 1 < (1 - 2 / Real.sqrt 5) * Real.sqrt L := by
        have hid : (1 - 2 / Real.sqrt 5) * Real.sqrt L =
            Real.sqrt L - 2 * (Real.sqrt L / Real.sqrt 5) := by ring
        linarith only [hmulL, hid]
      have := mul_lt_mul_of_pos_left hstep hfac_pos
      linarith only [this]
    have hid : Real.sqrt 5 * (Real.sqrt 5 + 2) * (1 - 2 / Real.sqrt 5) * Real.sqrt L =
        Real.sqrt L := by
      calc Real.sqrt 5 * (Real.sqrt 5 + 2) * (1 - 2 / Real.sqrt 5) * Real.sqrt L
          = ((Real.sqrt 5 + 2) * (Real.sqrt 5 * (1 - 2 / Real.sqrt 5))) * Real.sqrt L := by ring
        _ = ((Real.sqrt 5 + 2) * (Real.sqrt 5 - 2)) * Real.sqrt L := by
            have : Real.sqrt 5 * (1 - 2 / Real.sqrt 5) = Real.sqrt 5 - 2 := by
              field_simp [hsq5_pos.ne']
            rw [this]
        _ = (Real.sqrt 5 * Real.sqrt 5 - 4) * Real.sqrt L := by ring
        _ = (5 - 4) * Real.sqrt L := by rw [h55]
        _ = Real.sqrt L := by ring
    linarith only [h1, hid]
  have hsq_lt : (5 + 2 * Real.sqrt 5) ^ 2 < L := by
    have hlin : 5 + 2 * Real.sqrt 5 < Real.sqrt L := by
      have : Real.sqrt 5 * (Real.sqrt 5 + 2) = 5 + 2 * Real.sqrt 5 := by
        calc Real.sqrt 5 * (Real.sqrt 5 + 2) = Real.sqrt 5 * Real.sqrt 5 + 2 * Real.sqrt 5 := by ring
          _ = 5 + 2 * Real.sqrt 5 := by rw [h55]
      linarith only [hfactor, this]
    have hp := pow_lt_pow_left₀ hlin (by positivity) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt hlog_pos.le] at hp
    exact hp
  have hsqrt5_gt : (2.2 : ℝ) < Real.sqrt 5 := by
    have h484 : (2.2 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [h484, hsq5_pos]
  have h89_lt : (89 : ℝ) < L := by
    have hexp : (5 + 2 * Real.sqrt 5) ^ 2 = 45 + 20 * Real.sqrt 5 := by
      calc (5 + 2 * Real.sqrt 5) ^ 2 = 25 + 20 * Real.sqrt 5 + 4 * (Real.sqrt 5 * Real.sqrt 5) := by ring
        _ = 45 + 20 * Real.sqrt 5 := by rw [h55]; ring
    nlinarith only [hsq_lt, hexp, hsqrt5_gt]
  change L < 70 at hlog_lt
  linarith only [h89_lt, hlog_lt]

/-- **`[Cook20-E7]` Repair (`d = 16 ln n` suffices for all `n ≥ 150`):**
Since `Real.exp 5 < 150`, every `n ≥ 150` satisfies `4 < ln n` and hence
`1 / ln n + lam < 1 / √(ln n)` whenever `16 * ln n ≤ d` and `lam ≤ 2 / √d`. -/
theorem e7_sixteen_ln_valid_ge_150 {n : ℕ} (hn : 150 ≤ n) {d lam : ℝ}
    (hd : 16 * Real.log (n : ℝ) ≤ d) (hlam : lam ≤ 2 / Real.sqrt d) :
    Real.exp 5 < (n : ℝ) ∧
    4 < Real.log (n : ℝ) ∧
    1 / Real.log (n : ℝ) + lam < 1 / Real.sqrt (Real.log (n : ℝ)) := by
  have hexp5_lt : Real.exp 5 < (n : ℝ) := by
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
    have h5 : (Real.exp 1) ^ 5 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    have h150 : (2.72 : ℝ) ^ 5 < 150 := by norm_num
    have hn150 : (150 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hpow, h5, h150, hn150]
  have hlog_gt4 : 4 < Real.log (n : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 5) hexp5_lt
    rw [Real.log_exp] at h
    linarith only [h]
  refine ⟨hexp5_lt, hlog_gt4, ?_⟩
  let L : ℝ := Real.log (n : ℝ)
  have hL_pos : 0 < L := by linarith only [hlog_gt4]
  have hsqL_gt2 : 2 < Real.sqrt L := by
    have h4 : (2 : ℝ) ^ 2 < (Real.sqrt L) ^ 2 := by
      rw [Real.sq_sqrt hL_pos.le]; linarith only [hlog_gt4]
    nlinarith only [h4, Real.sqrt_nonneg L]
  have hd_pos : 0 < d := by linarith only [hd, hL_pos]
  have hlam_ub : lam ≤ 1 / (2 * Real.sqrt L) := by
    have hsq_le : 4 * Real.sqrt L ≤ Real.sqrt d := by
      have h16 : Real.sqrt (16 * L) ≤ Real.sqrt d := Real.sqrt_le_sqrt hd
      have h16eq : Real.sqrt (16 * L) = 4 * Real.sqrt L := by
        rw [Real.sqrt_mul (by norm_num) L, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith only [h16, h16eq]
    have hdiv : 2 / Real.sqrt d ≤ 2 / (4 * Real.sqrt L) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith only [hsqL_gt2]) hsq_le
    have heq : 2 / (4 * Real.sqrt L) = 1 / (2 * Real.sqrt L) := by ring
    exact hlam.trans (hdiv.trans_eq heq)
  have hdiff_pos : 0 < 1 / Real.sqrt L - (1 / L + 1 / (2 * Real.sqrt L)) := by
    have hLL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have hsqL_pos : 0 < Real.sqrt L := by linarith only [hsqL_gt2]
    have hnum_pos : 0 < (Real.sqrt L - 2) := by linarith only [hsqL_gt2]
    have hden_pos : 0 < 2 * L := by positivity
    have hid : 1 / Real.sqrt L - (1 / L + 1 / (2 * Real.sqrt L)) =
        (Real.sqrt L - 2) / (2 * L) := by
      calc 1 / Real.sqrt L - (1 / L + 1 / (2 * Real.sqrt L))
          = 1 / (2 * Real.sqrt L) - 1 / L := by ring
        _ = (Real.sqrt L) / (2 * (Real.sqrt L * Real.sqrt L)) - 2 / (2 * L) := by
            field_simp [hsqL_pos.ne', hL_pos.ne']
        _ = (Real.sqrt L - 2) / (2 * L) := by rw [hLL]; ring
    rw [hid]
    exact div_pos hnum_pos hden_pos
  linarith only [hlam_ub, hdiff_pos]

/-- **Ramanujan–Cheeger Bridge (`[Cook20-E7]` / `MSS15InterlacingRamanujanCore`):**
Connects `cheeger_edge_expansion_of_spectral_gap` on a `d`-regular graph (`λ₂ ≤ 2√(d-1)`) directly
to the normalized Cheeger cut bound and verifies `λ₂ / d ≤ 2 / √d` (feeding
`e7_sixteen_ln_valid_ge_150` whenever `d ≥ 16 ln n` and `n ≥ 150`). -/
theorem e7_ramanujan_cheeger_link {n d : ℕ} (hd1 : 1 ≤ d) (G : SimpleGraphSpec n)
    (hreg : ∀ u : Fin n, (Finset.univ.filter fun v => G.adj u v = true).card = d)
    {lam₂ : ℝ} (hlam₂ : lam₂ ≤ 2 * Real.sqrt ((d : ℝ) - 1))
    (hgap : ∀ w : Fin n → ℝ, (∑ u : Fin n, w u = 0) →
      dotProduct w (signedAdjMatrix G (fun _ => true) *ᵥ w) ≤ lam₂ * dotProduct w w)
    (S : Finset (Fin n)) :
    ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * (S.card : ℝ) * ((n - S.card : ℕ) : ℝ) ≤
      (n : ℝ) * ((Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ∈ S ∧ p.2 ∉ S ∧ G.adj p.1 p.2 = true).card : ℝ) ∧
    lam₂ / (d : ℝ) ≤ 2 / Real.sqrt (d : ℝ) ∧
    (150 ≤ n → 16 * Real.log (n : ℝ) ≤ (d : ℝ) →
      1 / Real.log (n : ℝ) + lam₂ / (d : ℝ) < 1 / Real.sqrt (Real.log (n : ℝ))) := by
  have hcheeg := cheeger_edge_expansion_of_spectral_gap G hreg hgap S
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hcut_lb : ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * (S.card : ℝ) *
      ((n - S.card : ℕ) : ℝ) ≤
      (n : ℝ) * ((Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ∈ S ∧ p.2 ∉ S ∧ G.adj p.1 p.2 = true).card : ℝ) := by
    have hcoeff : (d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1) ≤ (d : ℝ) - lam₂ := by linarith only [hlam₂]
    have hprod_nn : 0 ≤ (S.card : ℝ) * ((n - S.card : ℕ) : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hcoeff hprod_nn
    linarith only [h1, hcheeg, show ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * (S.card : ℝ) *
        ((n - S.card : ℕ) : ℝ) = ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) *
        ((S.card : ℝ) * ((n - S.card : ℕ) : ℝ)) by ring,
      show ((d : ℝ) - lam₂) * (S.card : ℝ) * ((n - S.card : ℕ) : ℝ) =
        ((d : ℝ) - lam₂) * ((S.card : ℝ) * ((n - S.card : ℕ) : ℝ)) by ring]
  have hlam_norm : lam₂ / (d : ℝ) ≤ 2 / Real.sqrt (d : ℝ) := by
    have hsq_le : Real.sqrt ((d : ℝ) - 1) ≤ Real.sqrt (d : ℝ) :=
      Real.sqrt_le_sqrt (by linarith only [hd_pos])
    have hsq_d : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    have hdiv : lam₂ / (d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hlam₂, hsq_le]) hd_pos.le
    have heq : 2 * Real.sqrt (d : ℝ) / (d : ℝ) = 2 / Real.sqrt (d : ℝ) := by
      have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
      calc 2 * Real.sqrt (d : ℝ) / (d : ℝ)
          = 2 * Real.sqrt (d : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by rw [hsq_d]
        _ = 2 / Real.sqrt (d : ℝ) := by field_simp [hsq_pos.ne']
    exact hdiv.trans_eq heq
  refine ⟨hcut_lb, hlam_norm, fun hn hd_16 => (e7_sixteen_ln_valid_ge_150 hn hd_16 hlam_norm).2.2⟩

/-- Canonical wrap-padding projection from any finite vertex type `V` onto `Fin n`. -/
noncomputable def wrapV {n : ℕ} {V : Type} [Fintype V] (hn : 0 < n) (v : V) : Fin n :=
  wrapIdx hn (Fintype.equivFin V v)

/-- Fiber-counting bound for `wrapV` when `Fintype.card V < 2 * n`. -/
theorem wrapV_filter_card_le {n : ℕ} {V : Type} [Fintype V] (hn : 0 < n)
    (hN_lt : Fintype.card V < 2 * n) (q : Fin n → Prop) [DecidablePred q] :
    (Finset.univ.filter fun v : V => q (wrapV hn v)).card ≤
      2 * (Finset.univ.filter q).card := by
  let e := Fintype.equivFin V
  have hbij : (Finset.univ.filter fun v : V => q (wrapV hn v)).card =
      (Finset.univ.filter fun k : Fin (Fintype.card V) => q (wrapIdx hn k)).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      simpa [wrapV, e] using hv
    · intro v₁ _ v₂ _ h; exact e.injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply k⟩
      simpa [wrapV, e] using hk
  have hdiv : Fintype.card V / n ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr hN_lt)
  rw [hbij]
  exact (wrap_filter_card_le hn q).trans (Nat.mul_le_mul_right _ (by omega))

/-- **Depth-3 Expander-Walk Conjunction-of-Disjunctions-of-Conjunctions Circuit (`walkConjCircuit`):**
`⋀_{es : Fin t → L} ⋁_{v₀ : V} ⋀_{i : Fin (t + 1)} x_{mapV(walkPath G t v₀ es i)}`.
Exact depth `3` (`AND-OR-AND`, `LayeredMono n 3 true`) and gate count `(|V| + 1) * |L|^t + 1`. -/
noncomputable def walkConjCircuit {n : ℕ} {V L : Type} [Fintype V] [Fintype L] [Nonempty L]
    (G : LabelledGraph V L) (t : ℕ) (mapV : V → Fin n) : LayeredMono n 3 true :=
  let NV := Fintype.card V
  let NW := Fintype.card (Fin t → L)
  let eV := Fintype.equivFin V
  let eEs := Fintype.equivFin (Fin t → L)
  let layer1 : MonoLayer n :=
    (List.finRange (NV * NW)).map fun k =>
      let iv : Fin NV := ⟨k.val / NW,
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm NV NW))⟩
      let iw : Fin NW := ⟨k.val % NW, Nat.mod_lt _ Fintype.card_pos⟩
      (List.finRange (t + 1)).map fun step => mapV (walkPath G t (eV.symm iv) (eEs.symm iw) step)
  have hlen1 : layer1.length = NV * NW := by simp [layer1]
  let c1 : LayeredMonoChain n 1 true (NV * NW) :=
    castChainOutW hlen1 (.step (pol := true) (.base n false) layer1)
  let layer2 : MonoLayer (NV * NW) :=
    (List.finRange NW).map fun iw =>
      (List.finRange NV).map fun iv => ⟨iv.val * NW + iw.val, finMulAddLt iv iw⟩
  have hlen2 : layer2.length = NW := by simp [layer2]
  let c2 : LayeredMonoChain n 2 false NW :=
    castChainOutW hlen2 (.step (pol := false) c1 layer2)
  let layer3 : MonoLayer NW := [List.finRange NW]
  let c3 : LayeredMonoChain n 3 true layer3.length := .step (pol := true) c2 layer3
  { outWidth := layer3.length, chain := c3, outWire := ⟨0, by simp [layer3]⟩ }

/-- Exact gate count of `walkConjCircuit`: `(|V| + 1) * |L|^t + 1`. -/
theorem walkConjCircuit_gateCount {n : ℕ} {V L : Type} [Fintype V] [Fintype L] [Nonempty L]
    (G : LabelledGraph V L) (t : ℕ) (mapV : V → Fin n) :
    (walkConjCircuit G t mapV).gateCount =
      (Fintype.card V + 1) * (Fintype.card L) ^ t + 1 := by
  dsimp [walkConjCircuit, LayeredMono.gateCount]
  simp only [castChainOutW_gateCount, LayeredMonoChain.gateCount, List.length_map,
    List.length_finRange, List.length_singleton, Nat.zero_add, Fintype.card_fun, Fintype.card_fin]
  ring

/-- Exact semantic characterization of `walkConjCircuit`: outputs `true` iff every label sequence
`es : Fin t → L` has at least one start vertex `v₀ : V` whose entire `(t + 1)`-vertex walk
maps onto `true` coordinates of `x`. -/
theorem walkConjCircuit_eval_iff {n : ℕ} {V L : Type} [Fintype V] [Fintype L] [Nonempty L]
    (G : LabelledGraph V L) (t : ℕ) (mapV : V → Fin n) (x : BoolVec n) :
    (walkConjCircuit G t mapV).eval x = true ↔
      ∀ es : Fin t → L, ∃ v₀ : V, ∀ i : Fin (t + 1), x (mapV (walkPath G t v₀ es i)) = true := by
  let eV := Fintype.equivFin V
  let eEs := Fintype.equivFin (Fin t → L)
  have hNW : 0 < Fintype.card (Fin t → L) := Fintype.card_pos
  dsimp only [walkConjCircuit, LayeredMono.eval]
  simp only [LayeredMonoChain.eval, castChainOutW_eval, evalMonoGateList,
    Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, List.getElem_singleton, List.any_map, List.getElem_map,
    List.getElem_finRange, Fin.cast_mk]
  rw [List.all_eq_true]
  constructor
  · intro h es
    have hiw := h (eEs es) (List.mem_finRange _)
    rw [List.any_eq_true] at hiw
    obtain ⟨iv, _, hiv⟩ := hiw
    refine ⟨eV.symm iv, fun s => ?_⟩
    have hNW' : 0 < Fintype.card L ^ t := by simpa only [Fintype.card_fun, Fintype.card_fin] using hNW
    have hlt' : (eEs es).val < Fintype.card L ^ t := by
      simpa only [Fintype.card_fun, Fintype.card_fin] using (eEs es).isLt
    have hdiv :
        (iv.val * Fintype.card L ^ t + (eEs es).val) / Fintype.card L ^ t = iv.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hNW', Nat.div_eq_of_lt hlt', Nat.add_zero]
    have hmod :
        (iv.val * Fintype.card L ^ t + (eEs es).val) % Fintype.card L ^ t = (eEs es).val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt']
    simp only [Function.comp_apply, List.all_map, Function.comp_def, List.all_eq_true] at hiv
    have hs := hiv s (List.mem_finRange s)
    simpa [hdiv, hmod, eV, eEs] using hs
  · intro h iw _
    obtain ⟨v₀, hv₀⟩ := h (eEs.symm iw)
    rw [List.any_eq_true]
    refine ⟨eV v₀, List.mem_finRange _, ?_⟩
    have hNW' : 0 < Fintype.card L ^ t := by simpa only [Fintype.card_fun, Fintype.card_fin] using hNW
    have hlt' : iw.val < Fintype.card L ^ t := by
      simpa only [Fintype.card_fun, Fintype.card_fin] using iw.isLt
    have hdiv :
        ((eV v₀).val * Fintype.card L ^ t + iw.val) / Fintype.card L ^ t = (eV v₀).val := by
      rw [Nat.mul_comm, Nat.mul_add_div hNW', Nat.div_eq_of_lt hlt', Nat.add_zero]
    have hmod :
        ((eV v₀).val * Fintype.card L ^ t + iw.val) % Fintype.card L ^ t = iw.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt']
    simp only [Function.comp_apply, List.all_map, Function.comp_def, List.all_eq_true]
    intro s _
    simpa [hdiv, hmod, eV] using hv₀ s

/-- `MajZero` soundness of `walkConjCircuit` via `AKS87ExpanderWalkHittingCore`:
if `density {v | x (mapV v) = true} + lam ≤ ρ_hit` and `|V| * ρ_hit^(t+1) < 1`, then
`walkConjCircuit` outputs `false`. -/
theorem walkConjCircuit_majZero {n : ℕ} {V L : Type} [Fintype V] [Fintype L]
    [Nonempty V] [Nonempty L] [DecidableEq V]
    {G : LabelledGraph V L} {lam : ℝ} (hG : IsSpectral G lam) (hlam1 : lam ≤ 1)
    (t : ℕ) (mapV : V → Fin n) (x : BoolVec n) {ρ_hit : ℝ}
    (hρ_ub : density (Finset.univ.filter fun v : V => x (mapV v) = true) + lam ≤ ρ_hit)
    (hρ_lt : (Fintype.card V : ℝ) * ρ_hit ^ (t + 1) < 1) :
    (walkConjCircuit G t mapV).eval x = false := by
  by_contra hne
  have htrue : (walkConjCircuit G t mapV).eval x = true := Bool.eq_true_of_not_eq_false hne
  rw [walkConjCircuit_eval_iff] at htrue
  let B : Finset V := Finset.univ.filter fun v : V => x (mapV v) = true
  let S_good : Finset (V × (Fin t → L)) :=
    Finset.univ.filter fun p : V × (Fin t → L) => ∀ i : Fin (t + 1), walkPath G t p.1 p.2 i ∈ B
  have hS_ge : (Fintype.card L) ^ t ≤ S_good.card := by
    let f : (Fin t → L) → V × (Fin t → L) := fun es => (Classical.choose (htrue es), es)
    have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin t → L)) S_good := by
      intro es _
      dsimp only [f]
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i => ?_⟩
      dsimp only [B]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Classical.choose_spec (htrue es) i⟩
    have hinj : Set.InjOn f (Finset.univ : Finset (Fin t → L)) := by
      intro a _ b _ h; exact congrArg Prod.snd h
    have hcard := Finset.card_le_card_of_injOn f hmaps hinj
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hcard
  have hprob_ge : (1 : ℝ) / (Fintype.card V : ℝ) ≤ walkProb G t (fun _ => B) := by
    unfold walkProb avg
    have hsum_ge : (S_good.card : ℝ) ≤
        ∑ p : V × (Fin t → L), ∏ i : Fin (t + 1), ind B (walkPath G t p.1 p.2 i) := by
      have h1 : (S_good.card : ℝ) = ∑ _p ∈ S_good, (1 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ _p ∈ S_good, (1 : ℝ) =
          ∑ p ∈ S_good, ∏ i : Fin (t + 1), ind B (walkPath G t p.1 p.2 i) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [S_good, Finset.mem_filter] at hp
        exact (Finset.prod_eq_one fun i _ => by simp [ind, hp.2 i]).symm
      have h3 : ∑ p ∈ S_good, ∏ i : Fin (t + 1), ind B (walkPath G t p.1 p.2 i) ≤
          ∑ p : V × (Fin t → L), ∏ i : Fin (t + 1), ind B (walkPath G t p.1 p.2 i) :=
        Finset.sum_le_univ_sum_of_nonneg fun p => Finset.prod_nonneg fun i _ => ind_nonneg B _
      linarith only [h1, h2, h3]
    have hcard_eq : (Fintype.card (V × (Fin t → L)) : ℝ) =
        (Fintype.card V : ℝ) * (Fintype.card L : ℝ) ^ t := by
      rw [card_walk_space, Nat.cast_mul, Nat.cast_pow]
    rw [hcard_eq]
    have hLt_pos : (0 : ℝ) < (Fintype.card L : ℝ) ^ t := by
      exact_mod_cast pow_pos (Fintype.card_pos (α := L)) t
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    have hS_r : (Fintype.card L : ℝ) ^ t ≤ (S_good.card : ℝ) := by exact_mod_cast hS_ge
    calc (1 : ℝ) / (Fintype.card V : ℝ)
        = (Fintype.card L : ℝ) ^ t / ((Fintype.card V : ℝ) * (Fintype.card L : ℝ) ^ t) := by
          field_simp [hV_pos.ne', hLt_pos.ne']
      _ ≤ (S_good.card : ℝ) / ((Fintype.card V : ℝ) * (Fintype.card L : ℝ) ^ t) :=
          div_le_div_of_nonneg_right hS_r (by positivity)
      _ ≤ (∑ p : V × (Fin t → L), ∏ i : Fin (t + 1), ind B (walkPath G t p.1 p.2 i)) /
            ((Fintype.card V : ℝ) * (Fintype.card L : ℝ) ^ t) :=
          div_le_div_of_nonneg_right hsum_ge (by positivity)
  have haks := (aks87_expander_walk_hitting hG hlam1 t B).2
  have hdens_nn : 0 ≤ density B + lam := add_nonneg (density_nonneg B) hG.1
  have hpow_le : (density B + lam) ^ (t + 1) ≤ ρ_hit ^ (t + 1) :=
    pow_le_pow_left₀ hdens_nn hρ_ub (t + 1)
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hcontra : (1 : ℝ) ≤ (Fintype.card V : ℝ) * ρ_hit ^ (t + 1) := by
    have h1 : (1 : ℝ) / (Fintype.card V : ℝ) ≤ ρ_hit ^ (t + 1) :=
      hprob_ge.trans (haks.trans hpow_le)
    rwa [div_le_iff₀ hV_pos, mul_comm] at h1
  linarith only [hcontra, hρ_lt]

/-- If every label step `v ↦ G.nbr v e` is bijective, then for every fixed label word `es` and
time step `i ≤ t`, the map `v₀ ↦ walkPath G t v₀ es i` is a bijection `V → V`. -/
theorem walkPath_bijective_of_nbr_bijective {V L : Type} (G : LabelledGraph V L)
    (hbij : ∀ e : L, Function.Bijective (fun v : V => G.nbr v e)) :
    ∀ (t : ℕ) (es : Fin t → L) (i : Fin (t + 1)),
      Function.Bijective (fun v₀ : V => walkPath G t v₀ es i)
  | t, es, i => by
    induction i using Fin.inductionOn with
    | zero =>
      simp only [walkPath_zero]
      exact ⟨fun _ _ h => h, fun v => ⟨v, rfl⟩⟩
    | @succ j ih =>
      have hfun : (fun v₀ : V => walkPath G t v₀ es j.succ) =
          (fun v : V => G.nbr v (es j)) ∘ (fun v₀ : V => walkPath G t v₀ es j.castSucc) := by
        funext v₀; exact walkPath_succ G t v₀ es j
      rw [hfun]
      exact (hbij (es j)).comp ih

/-- `MajOne` soundness of `walkConjCircuit` for any expander with bijective transition maps:
if `(t + 1) * |{v | x (mapV v) = false}| < |V|`, then `walkConjCircuit` outputs `true`. -/
theorem walkConjCircuit_majOne {n : ℕ} {V L : Type} [Fintype V] [Fintype L]
    [Nonempty L] [DecidableEq V]
    {G : LabelledGraph V L} (hbij : ∀ e : L, Function.Bijective (fun v : V => G.nbr v e))
    (t : ℕ) (mapV : V → Fin n) (x : BoolVec n)
    (hbad_lt : ((t + 1 : ℕ) : ℝ) *
        ((Finset.univ.filter fun v : V => x (mapV v) = false).card : ℝ) <
      (Fintype.card V : ℝ)) :
    (walkConjCircuit G t mapV).eval x = true := by
  rw [walkConjCircuit_eval_iff]
  intro es
  let BadV : Finset V := Finset.univ.filter fun v : V => x (mapV v) = false
  let BadStart (i : Fin (t + 1)) : Finset V :=
    Finset.univ.filter fun v₀ : V => walkPath G t v₀ es i ∈ BadV
  have hstep_card : ∀ i : Fin (t + 1), (BadStart i).card = BadV.card := by
    intro i
    have hbi := walkPath_bijective_of_nbr_bijective G hbij t es i
    refine Finset.card_bij (fun v₀ _ => walkPath G t v₀ es i) ?_ ?_ ?_
    · intro v₀ hv₀
      simp only [BadStart, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
      exact hv₀
    · intro a _ b _ hab; exact hbi.1 hab
    · intro u hu
      obtain ⟨v₀, hv₀⟩ := hbi.2 u
      exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hv₀] using hu⟩, hv₀⟩
  let BadUnion : Finset V := (Finset.univ : Finset (Fin (t + 1))).biUnion BadStart
  have hlt_nat : BadUnion.card < Fintype.card V := by
    have hle1 : BadUnion.card ≤ ∑ i : Fin (t + 1), (BadStart i).card :=
      Finset.card_biUnion_le
    have hsum : ∑ i : Fin (t + 1), (BadStart i).card = (t + 1) * BadV.card := by
      simp_rw [hstep_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hlt_nat' : (t + 1) * BadV.card < Fintype.card V := by exact_mod_cast hbad_lt
    exact lt_of_le_of_lt (hle1.trans_eq hsum) hlt_nat'
  have hex : ∃ v₀ : V, v₀ ∉ BadUnion := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset V) ⊆ BadUnion := fun v _ => hall v
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ] at hc
    omega
  obtain ⟨v₀, hv₀⟩ := hex
  refine ⟨v₀, fun i => ?_⟩
  have hnot : v₀ ∉ BadStart i := fun hi => hv₀ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
  simp only [BadStart, BadV, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
  exact Bool.eq_true_of_not_eq_false hnot

/-- Shared `ComputesPromiseMaj` wrapper for `walkConjCircuit` with wrap-padding (`n ≤ |V| < 2 * n`),
combining `walkConjCircuit_majZero`, `walkConjCircuit_majOne`, and `wrapV_filter_card_le`. -/
theorem walkConjCircuit_computesPromiseMaj_of_params {n : ℕ} {V L : Type} [Fintype V] [Fintype L]
    [Nonempty V] [Nonempty L] [DecidableEq V]
    (hn : 0 < n) (hn_V : n ≤ Fintype.card V) (hV_2n : Fintype.card V < 2 * n)
    {G : LabelledGraph V L} {lam err_n ρ_hit : ℝ}
    (hG : IsSpectral G lam) (hlam1 : lam ≤ 1)
    (hbij : ∀ e : L, Function.Bijective (fun v : V => G.nbr v e))
    (t : ℕ) (hρ_ub : 2 * err_n + lam ≤ ρ_hit)
    (hρ_lt : (Fintype.card V : ℝ) * ρ_hit ^ (t + 1) < 1)
    (herr_lt : ((t + 1 : ℕ) : ℝ) * (2 * err_n) < 1) :
    ComputesPromiseMaj n err_n (walkConjCircuit G t (wrapV hn)).eval := by
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hn_le_V : (n : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_V
  refine ⟨fun x hx0 => ?_, fun x hx1 => ?_⟩
  · have hwrap : ((Finset.univ.filter fun v : V => x (wrapV hn v) = true).card : ℝ) ≤
        2 * ((Finset.univ.filter fun i : Fin n => x i = true).card : ℝ) := by
      exact_mod_cast wrapV_filter_card_le hn hV_2n (fun i : Fin n => x i = true)
    have hxt : ((Finset.univ.filter fun i : Fin n => x i = true).card : ℝ) ≤ err_n * (n : ℝ) := by
      simpa [MajZero, hamWeight] using hx0
    have herr_nn : 0 ≤ err_n := by
      by_contra hlt
      push Not at hlt
      have : err_n * (n : ℝ) < 0 := mul_neg_of_neg_of_pos hlt (by positivity)
      have : (0 : ℝ) ≤ ((Finset.univ.filter fun i : Fin n => x i = true).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    have hdens : density (Finset.univ.filter fun v : V => x (wrapV hn v) = true) ≤ 2 * err_n := by
      rw [density_eq_card, div_le_iff₀ hV_pos]
      have h1 : ((Finset.univ.filter fun v : V => x (wrapV hn v) = true).card : ℝ) ≤
          2 * (err_n * (n : ℝ)) := by linarith only [hwrap, hxt]
      have h2 : 2 * (err_n * (n : ℝ)) ≤ 2 * err_n * (Fintype.card V : ℝ) := by
        calc 2 * (err_n * (n : ℝ)) = (2 * err_n) * (n : ℝ) := by ring
          _ ≤ (2 * err_n) * (Fintype.card V : ℝ) :=
              mul_le_mul_of_nonneg_left hn_le_V (by linarith only [herr_nn])
      exact h1.trans h2
    exact walkConjCircuit_majZero hG hlam1 t (wrapV hn) x (by linarith only [hdens, hρ_ub]) hρ_lt
  · have hz_x := (majOne_iff_zeros_le x).mp hx1
    have hzf : ((Finset.univ.filter fun i : Fin n => x i = false).card : ℝ) ≤ err_n * (n : ℝ) := by
      have hpart : (Finset.univ.filter fun i : Fin n => x i = true).card +
          (Finset.univ.filter fun i : Fin n => x i = false).card = n := by
        have hu : (Finset.univ.filter fun i : Fin n => x i = true) ∪
            (Finset.univ.filter fun i : Fin n => x i = false) = Finset.univ := by
          ext i; cases hi : x i <;> simp [hi]
        have hd : Disjoint (Finset.univ.filter fun i : Fin n => x i = true)
            (Finset.univ.filter fun i : Fin n => x i = false) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
      have hcard_eq : (Finset.univ.filter fun i : Fin n => x i = false).card =
          n - hamWeight x := by
        have hhw : hamWeight x = (Finset.univ.filter fun i : Fin n => x i = true).card := rfl
        rw [hhw]; omega
      rw [hcard_eq]
      exact hz_x
    have hwrap : ((Finset.univ.filter fun v : V => x (wrapV hn v) = false).card : ℝ) ≤
        2 * ((Finset.univ.filter fun i : Fin n => x i = false).card : ℝ) := by
      exact_mod_cast wrapV_filter_card_le hn hV_2n (fun i : Fin n => x i = false)
    have herr_nn : 0 ≤ err_n := by
      by_contra hlt
      push Not at hlt
      have : err_n * (n : ℝ) < 0 := mul_neg_of_neg_of_pos hlt (by positivity)
      have : (0 : ℝ) ≤ ((Finset.univ.filter fun i : Fin n => x i = false).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    have hbad_V : ((Finset.univ.filter fun v : V => x (wrapV hn v) = false).card : ℝ) ≤
        (2 * err_n) * (Fintype.card V : ℝ) := by
      have h1 : ((Finset.univ.filter fun v : V => x (wrapV hn v) = false).card : ℝ) ≤
          2 * (err_n * (n : ℝ)) := by linarith only [hwrap, hzf]
      have h2 : 2 * (err_n * (n : ℝ)) ≤ (2 * err_n) * (Fintype.card V : ℝ) := by
        calc 2 * (err_n * (n : ℝ)) = (2 * err_n) * (n : ℝ) := by ring
          _ ≤ (2 * err_n) * (Fintype.card V : ℝ) :=
              mul_le_mul_of_nonneg_left hn_le_V (by linarith only [herr_nn])
      exact h1.trans h2
    have hbad_lt : ((t + 1 : ℕ) : ℝ) *
        ((Finset.univ.filter fun v : V => x (wrapV hn v) = false).card : ℝ) <
        (Fintype.card V : ℝ) := by
      have h1 : ((t + 1 : ℕ) : ℝ) *
          ((Finset.univ.filter fun v : V => x (wrapV hn v) = false).card : ℝ) ≤
          ((t + 1 : ℕ) : ℝ) * ((2 * err_n) * (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_left hbad_V (Nat.cast_nonneg _)
      have h2 : ((t + 1 : ℕ) : ℝ) * ((2 * err_n) * (Fintype.card V : ℝ)) <
          1 * (Fintype.card V : ℝ) := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right herr_lt hV_pos
      linarith only [h1, h2]
    exact walkConjCircuit_majOne hbij t (wrapV hn) x hbad_lt

/-- **Parametric `Theorem 24` (`Cook '20`, Repaired `[Cook20-E7]` `d = 16 ln n`, `n^{3 + o(1)}`):**
For any `δ > 0`, there is `N₀ ≥ 150` such that for all `n ≥ N₀` and any `d`-regular `λ`-spectral
expander `G` with bijective step maps (`n ≤ |V| < 2n`, `16 ln n ≤ |L| ≤ 32 ln n`, `λ ≤ 2 / √|L|`),
`walkConjCircuit` yields a monotone depth-`3` circuit computing `1 / ln n`-promise majority in size
`≤ n ^ (3 + δ)`. -/
theorem theorem_24_parametric {delta : ℝ} (hdelta : 0 < delta) :
    ∃ N₀ : ℕ, 150 ≤ N₀ ∧
      ∀ (n : ℕ) {V L : Type} [Fintype V] [Fintype L] [Nonempty V] [Nonempty L] [DecidableEq V]
        (G : LabelledGraph V L) (lam : ℝ),
        N₀ ≤ n →
        n ≤ Fintype.card V → Fintype.card V < 2 * n →
        16 * Real.log (n : ℝ) ≤ (Fintype.card L : ℝ) →
        (Fintype.card L : ℝ) ≤ 32 * Real.log (n : ℝ) →
        IsSpectral G lam → lam ≤ 2 / Real.sqrt (Fintype.card L : ℝ) →
        (∀ e : L, Function.Bijective (fun v : V => G.nbr v e)) →
        ∃ C : LayeredMono n 3 true,
          ComputesPromiseMaj n (1 / Real.log (n : ℝ)) C.eval ∧
          (C.gateCount : ℝ) ≤ (n : ℝ) ^ (3 + delta) := by
  let delta' : ℝ := min delta 1
  have hdelta' : 0 < delta' := lt_min hdelta one_pos
  have hdelta'_le : delta' ≤ delta := min_le_left _ _
  let u_min : ℝ := max 16 (max (4 * Real.log 32 / delta') (16 / delta'))
  let N₀ : ℕ := max 150 (Nat.ceil (Real.exp (Real.exp u_min)))
  refine ⟨N₀, le_max_left _ _, fun n V L _ _ _ _ _ G lam hn hNV hV2n hd16 hd32 hG hlam hbij => ?_⟩
  have hn150 : 150 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 0 < n := by omega
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hexp_exp : Real.exp (Real.exp u_min) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hexp_u : Real.exp u_min ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_exp; rwa [Real.log_exp] at h
  let L_n : ℝ := Real.log (n : ℝ)
  let u : ℝ := Real.log L_n
  have hu_ge : u_min ≤ u := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_u; rwa [Real.log_exp] at h
  have hu16 : 16 ≤ u := (le_max_left _ _).trans hu_ge
  have hu_pos : 0 < u := by linarith only [hu16]
  have hu_4log32 : 4 * Real.log 32 / delta' ≤ u :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hu_ge
  have hu_16d : 16 / delta' ≤ u := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hu_ge
  have hL_gt16 : 16 < L_n := by
    have he2 : (16 : ℝ) < Real.exp 16 := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 16) 2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h1
      linarith only [h1]
    have hexp_le : Real.exp 16 ≤ Real.exp u_min := Real.exp_le_exp.mpr (le_max_left _ _)
    exact lt_of_lt_of_le (lt_of_lt_of_le he2 hexp_le) hexp_u
  have hL_pos : 0 < L_n := by linarith only [hL_gt16]
  have hsqL_pos : 0 < Real.sqrt L_n := Real.sqrt_pos.mpr hL_pos
  have hsq_sq_u : u ^ 2 / 2 ≤ L_n := c20_log_exp_sq_le hu_pos hL_pos rfl
  have hρ_ub : 2 * (1 / L_n) + lam ≤ 1 / Real.sqrt L_n := by
    have h1 : lam ≤ 1 / (2 * Real.sqrt L_n) := by
      have h16_le : 4 * Real.sqrt L_n ≤ Real.sqrt (Fintype.card L : ℝ) := by
        have hs := Real.sqrt_le_sqrt hd16
        have h16eq : Real.sqrt (16 * L_n) = 4 * Real.sqrt L_n := by
          rw [Real.sqrt_mul (by norm_num) L_n, show (16 : ℝ) = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        linarith only [hs, h16eq]
      have hdiv : 2 / Real.sqrt (Fintype.card L : ℝ) ≤ 2 / (4 * Real.sqrt L_n) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h16_le
      exact hlam.trans (hdiv.trans_eq (by ring))
    have h2 : 2 * (1 / L_n) ≤ 1 / (2 * Real.sqrt L_n) := by
      have hsq_le : 4 * Real.sqrt L_n ≤ L_n := by
        have h4 : (4 * Real.sqrt L_n) ^ 2 ≤ L_n ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hL_pos.le]
          nlinarith only [hL_gt16]
        nlinarith only [h4, hsqL_pos, hL_pos]
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hsq_le
      have heq : 2 / (4 * Real.sqrt L_n) = 1 / (2 * Real.sqrt L_n) := by ring
      have h2eq : 2 * (1 / L_n) = 2 / L_n := by ring
      linarith only [hdiv, heq, h2eq]
    have heq2 : 1 / (2 * Real.sqrt L_n) + 1 / (2 * Real.sqrt L_n) = 1 / Real.sqrt L_n := by ring
    linarith only [h1, h2, heq2]
  have hlam1 : lam ≤ 1 := by
    have h1 := (e7_sixteen_ln_valid_ge_150 hn150 hd16 hlam).2.2
    have hsq1 : 1 / Real.sqrt L_n < 1 := by
      rw [div_lt_one hsqL_pos]
      have h14 : (1 : ℝ) ^ 2 < (Real.sqrt L_n) ^ 2 := by
        rw [Real.sq_sqrt hL_pos.le]; linarith only [hL_gt16]
      nlinarith only [h14, hsqL_pos]
    have h0 : 0 ≤ 1 / L_n := by positivity
    linarith only [h1, hsq1, h0]
  let t : ℕ := Nat.ceil (2 * Real.log (2 * (n : ℝ)) / u)
  have ht_ge : 2 * Real.log (2 * (n : ℝ)) / u ≤ (t : ℝ) := Nat.le_ceil _
  have ht_lt : (t : ℝ) < 2 * Real.log (2 * (n : ℝ)) / u + 1 :=
    Nat.ceil_lt_add_one (by
      have h2n : (1 : ℝ) ≤ 2 * (n : ℝ) := by linarith only [hn_ge1]
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg h2n)) hu_pos.le)
  have hρ_lt : (Fintype.card V : ℝ) * (1 / Real.sqrt L_n) ^ (t + 1) < 1 := by
    have ht1_gt : 2 * Real.log (2 * (n : ℝ)) / u < ((t + 1 : ℕ) : ℝ) := by
      push_cast; linarith only [ht_ge]
    have hmul : Real.log (2 * (n : ℝ)) < ((t + 1 : ℕ) : ℝ) * (u / 2) := by
      have h1 := mul_lt_mul_of_pos_right ht1_gt hu_pos
      rw [div_mul_cancel₀ _ hu_pos.ne'] at h1
      linarith only [h1]
    have hexp_lt : 2 * (n : ℝ) < Real.exp (((t + 1 : ℕ) : ℝ) * (u / 2)) := by
      have h := Real.exp_lt_exp.mpr hmul
      rwa [Real.exp_log (by positivity)] at h
    have hrhs_eq : Real.exp (((t + 1 : ℕ) : ℝ) * (u / 2)) = (Real.sqrt L_n) ^ (t + 1) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hL_pos]
      rw [← Real.exp_nat_mul]
      congr 1; dsimp [u]; ring
    have hV_lt : (Fintype.card V : ℝ) < (Real.sqrt L_n) ^ (t + 1) := by
      have hV2 : (Fintype.card V : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hV2n
      linarith only [hV2, hexp_lt, hrhs_eq]
    have hpow_pos : 0 < (Real.sqrt L_n) ^ (t + 1) := pow_pos hsqL_pos (t + 1)
    calc (Fintype.card V : ℝ) * (1 / Real.sqrt L_n) ^ (t + 1)
        = (Fintype.card V : ℝ) / (Real.sqrt L_n) ^ (t + 1) := by rw [one_div, inv_pow, div_eq_mul_inv]
      _ < 1 := (div_lt_one hpow_pos).mpr hV_lt
  obtain ⟨hlog2_lt1, _, hlog3_lt2, hlog32_lt4, _⟩ := c20_log_consts
  have hlog2n : Real.log (2 * (n : ℝ)) = Real.log 2 + L_n :=
    Real.log_mul (by norm_num) hn_pos_r.ne'
  have herr_lt : ((t + 1 : ℕ) : ℝ) * (2 * (1 / L_n)) < 1 := by
    have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ 4 * L_n / u + 2 := by
      have h2n_le : Real.log (2 * (n : ℝ)) ≤ 2 * L_n := by linarith only [hlog2n, hlog2_lt1, hL_gt16]
      have hdiv : 2 * Real.log (2 * (n : ℝ)) / u ≤ 4 * L_n / u :=
        div_le_div_of_nonneg_right (by linarith only [h2n_le]) hu_pos.le
      push_cast; linarith only [ht_lt, hdiv]
    have h1 : ((t + 1 : ℕ) : ℝ) * (2 / L_n) ≤ (4 * L_n / u + 2) * (2 / L_n) :=
      mul_le_mul_of_nonneg_right ht1_le (by positivity)
    have h2eq : 2 * (1 / L_n) = 2 / L_n := by ring
    have hid : (4 * L_n / u + 2) * (2 / L_n) = 8 / u + 4 / L_n := by
      field_simp [hu_pos.ne', hL_pos.ne']; ring
    have h8 : 8 / u ≤ 1 / 2 := by rw [div_le_iff₀ hu_pos]; linarith only [hu16]
    have h4 : 4 / L_n ≤ 1 / 4 := by rw [div_le_iff₀ hL_pos]; linarith only [hL_gt16]
    rw [h2eq]
    linarith only [h1, hid, h8, h4]
  refine ⟨walkConjCircuit G t (wrapV hn_pos),
    walkConjCircuit_computesPromiseMaj_of_params hn_pos hNV hV2n hG hlam1 hbij t
      hρ_ub hρ_lt herr_lt, ?_⟩
  have hgc_eq : ((walkConjCircuit G t (wrapV hn_pos)).gateCount : ℝ) =
      ((Fintype.card V : ℝ) + 1) * (Fintype.card L : ℝ) ^ t + 1 := by
    exact_mod_cast walkConjCircuit_gateCount G t (wrapV hn_pos)
  have hL_ge1 : (1 : ℝ) ≤ (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos (α := L)
  have hLt_ge1 : (1 : ℝ) ≤ (Fintype.card L : ℝ) ^ t := one_le_pow₀ hL_ge1
  have hgc_le : ((walkConjCircuit G t (wrapV hn_pos)).gateCount : ℝ) ≤
      3 * (n : ℝ) * (32 * L_n) ^ t := by
    have hV1 : (Fintype.card V : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : Fintype.card V + 1 ≤ 2 * n := hV2n
      exact_mod_cast this
    have h1_le : (1 : ℝ) ≤ (n : ℝ) * (Fintype.card L : ℝ) ^ t :=
      one_le_mul_of_one_le_of_one_le hn_ge1 hLt_ge1
    have hpowL : (Fintype.card L : ℝ) ^ t ≤ (32 * L_n) ^ t :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hd32 t
    have h2n_lt : ((Fintype.card V : ℝ) + 1) * (Fintype.card L : ℝ) ^ t + 1 ≤
        3 * (n : ℝ) * (Fintype.card L : ℝ) ^ t := by
      have hmul := mul_le_mul_of_nonneg_right hV1 (by positivity : 0 ≤ (Fintype.card L : ℝ) ^ t)
      linarith only [hmul, h1_le]
    have h3n_le := mul_le_mul_of_nonneg_left hpowL (by positivity : 0 ≤ 3 * (n : ℝ))
    linarith only [hgc_eq, h2n_lt, h3n_le]
  have hlog_gc : Real.log (3 * (n : ℝ) * (32 * L_n) ^ t) ≤ (3 + delta') * L_n := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hn_pos_r.ne',
      Real.log_pow, Real.log_mul (by norm_num) hL_pos.ne']
    have hlog_n_eq : Real.log (n : ℝ) = L_n := rfl
    rw [hlog_n_eq]
    have hu_32 : 2 * Real.log 32 / u ≤ delta' / 2 := by
      have hu1 := (div_le_iff₀ hdelta').mp hu_4log32
      have h1 : 4 * Real.log 32 ≤ delta' * u := by
        linarith only [hu1, show u * delta' = delta' * u by ring]
      rw [div_le_iff₀ hu_pos]
      linarith only [h1, show delta' / 2 * u = delta' * u / 2 by ring]
    have hc_prod : (2 * Real.log (2 * (n : ℝ)) / u + 1) * (Real.log 32 + u) =
        (2 + 2 * Real.log 32 / u) * L_n +
          (2 * Real.log 2 * Real.log 32 / u + 2 * Real.log 2 + Real.log 32 + u) := by
      rw [hlog2n]; field_simp [hu_pos.ne']; ring
    have ht_prod : (t : ℝ) * (Real.log 32 + u) ≤
        (2 * Real.log (2 * (n : ℝ)) / u + 1) * (Real.log 32 + u) :=
      mul_le_mul_of_nonneg_right ht_lt.le (add_nonneg (Real.log_nonneg (by norm_num)) hu_pos.le)
    have hconst_err : Real.log 3 +
        (2 * Real.log 2 * Real.log 32 / u + 2 * Real.log 2 + Real.log 32 + u) ≤
        2 * u := by
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hdiv_le : 2 * Real.log 2 * Real.log 32 / u ≤ 8 / 16 := by
        have hnum : 2 * Real.log 2 * Real.log 32 ≤ 8 := by nlinarith only [hlog2_lt1, hlog32_lt4, hlog2_nn]
        have h1 : 2 * Real.log 2 * Real.log 32 / u ≤ 8 / u :=
          div_le_div_of_nonneg_right hnum hu_pos.le
        have h2 : 8 / u ≤ 8 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu16
        linarith only [h1, h2]
      linarith only [hlog3_lt2, hdiv_le, hlog2_lt1, hlog32_lt4, hu16]
    have h2u_le : 2 * u ≤ (delta' / 2) * L_n := by
      have h16d : 16 ≤ delta' * u := by rwa [div_le_iff₀ hdelta', mul_comm u delta'] at hu_16d
      have hmul := mul_le_mul_of_nonneg_right h16d hu_pos.le
      have h2u : 2 * u ≤ (delta' / 2) * (u ^ 2 / 2) := by nlinarith only [hmul, hu_pos]
      have hsq : (delta' / 2) * (u ^ 2 / 2) ≤ (delta' / 2) * L_n :=
        mul_le_mul_of_nonneg_left hsq_sq_u (by linarith only [hdelta'])
      exact h2u.trans hsq
    have hmain : Real.log 3 + L_n + (t : ℝ) * (Real.log 32 + u) ≤
        (2 + delta' / 2) * L_n + L_n + (delta' / 2) * L_n := by
      have hterm1 : (2 + 2 * Real.log 32 / u) * L_n ≤ (2 + delta' / 2) * L_n :=
        mul_le_mul_of_nonneg_right (by linarith only [hu_32]) hL_pos.le
      linarith only [ht_prod, hc_prod, hterm1, hconst_err, h2u_le]
    linarith only [hmain]
  have hrpow : 3 * (n : ℝ) * (32 * L_n) ^ t ≤ (n : ℝ) ^ (3 + delta') := by
    rw [← Real.exp_log (by positivity : 0 < 3 * (n : ℝ) * (32 * L_n) ^ t),
      Real.rpow_def_of_pos hn_pos_r]
    have hexp_eq : Real.log (n : ℝ) * (3 + delta') = (3 + delta') * L_n := by
      dsimp [L_n]; ring
    exact Real.exp_le_exp.mpr (by linarith only [hlog_gc, hexp_eq])
  have hrpow_d : (n : ℝ) ^ (3 + delta') ≤ (n : ℝ) ^ (3 + delta) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hdelta'_le])
  exact hgc_le.trans (hrpow.trans hrpow_d)

end ExpanderUpperBounds

end PNP.C20PromiseMajorityDivideAndExpanderUBCore

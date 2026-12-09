/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Kumar23GC0AndLTFBalanceCore
import PNP.Hastad14OptimalParityCorrelationTheorem

/-!
# Explicit `GC⁰(k)` Parity Upper Bounds and Exact Tightness Correlation (`Kumar '23`, Thm 54/55)

This module formalizes the explicit upper-bound (tightness) constructions of Theorems 54 and 55 of
Vinayak M. Kumar, *"Tight Correlation Bounds for Circuits Between `AC⁰` and `TC⁰`"*, CCC 2023,
LIPIcs Vol. 264, Article 18, `https://doi.org/10.4230/LIPIcs.CCC.2023.18` (full version
`https://eccc.weizmann.ac.il/report/2023/045/`), over the layered circuits `LayeredGC0` of
`PNP.Kumar23GC0AndLTFBalanceCore`, with every constant explicit in `ℕ`/`ℚ`.

1. **Interval XOR and parity bridges (Section 1):** `rangeXor`, zero extension `zext`,
   `parityFn_eq_rangeXor`, `parityFn_eq_decide_hw`, and the block bridge
   `parityFn_eq_parityFn_blocks`.
2. **Chunked parity layering (Section 2, `(A)`):** `chunkTreeCircuit n k B hB d` has `d - 1`
   bottom layers of exact `PAR` gates over consecutive chunks of size `≤ B ≤ k` and one top
   repaired cutoff gate `parityCutoffG k r` over `r = chunkWidth n B (d - 1) = ⌈n / B^(d-1)⌉`
   block parities (`chunkTreeCircuit_wellFormed`, `chunkTreeCircuit_depth`,
   `chunkTreeCircuit_eval`); Section 6 (`kumar23_chunkLayering_blocks`) identifies the `r` block
   values with parities of pairwise disjoint, nonempty index sets covering all `n` variables.
3. **Exact accounting and the input-wire floor (Section 3):** exact gate count, exact literal-wire
   count `n`, exact total wire count `∑_{ℓ < d} ⌈n / B^ℓ⌉`, and
   `litWireCount_ge_of_computes_parity` (every circuit computing `PAR_n` has `≥ n` literal wires).
   `kumar23_thm54_small` is repaired Theorem 54 in the regime `n ≤ k^d`.
4. **Exact correlation (Section 4):** block-parity averaging (`sum_blockVec`, `corr_blockVec`),
   `corr_parityCutoffG` (`2^{1-r} · ∑_{j < k, j + k odd} C(r, j)`), the headline
   `kumar23_thm55_blockParity`, and the `k = 1` instance `corr_or_parity`.
5. **General Theorem 54 (Section 5):** `blockComposeCircuit` places `c ≤ k` relabeled copies of a
   parity circuit side by side under one `PAR_c` gate; `kumar23_thm54_general` instantiates it
   with the `AC⁰_{d-1}` parity circuits of
   `PNP.Hastad14OptimalParityCorrelationTheorem.parity_ac0_exact_upper_bound`.

**Mandatory errata.**
- `[KUM23-E6]` (Thm 54): hypotheses `d ≥ 2` (`d ≥ 3` for the `AC⁰`-block form) and `1 ≤ k` are
  explicit, and the size accounting carries the `+ n` literal-wire term
  (`litWireCount_ge_of_computes_parity`, `chunkTreeCircuit_litWireCount`), without which the
  stated `2^{O(n/k)}` bound fails at `d = 2`, `k = n / 2`.
- `[KUM23-E7]` (Thm 55): `d ≥ 2`; the size is the block sum `(d - 1) · k^(d-2) · r + 1` with
  `r = ⌈n / k^(d-1)⌉` rather than a single sub-circuit size; the top gate is the repaired
  `parityCutoffG` outputting `k mod 2` at Hamming weight `≥ k`, so it lies in `G(k)` for odd `k`.
  The correlation is computed exactly instead of being lower-bounded by `0` above the cutoff.

**Scoped out.** The Lemma-30 merge of the top two layers (needed for Kumar's exponent `1/(d-1)`
in the general Theorem 54 and for the `M = c_d log m` branch of Theorem 55): the general form here
has the honest exponent `1/(d-2)` and Theorem 55 is proved for the `M = k` branch. The asymptotic
restatement `2^{Ω(k)} · 2^{-O(n/(k + log m)^{d-1})}` is not derived from the exact formula.
-/

set_option autoImplicit false

namespace PNP.Kumar23BlockParityTightnessCore

open scoped BigOperators
open PNP.Hastad14CommonDecisionTreeCore
open PNP.Hastad14CircuitCollapseCore
open PNP.Kumar23GC0AndLTFBalanceCore

/-! ## Section 1: Interval XOR, Zero Extension, and Parity Bridges -/

/-- XOR of the `len` consecutive values `f a, f (a + 1), …, f (a + len - 1)`. -/
def rangeXor (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => false
  | len + 1 => xor (rangeXor f a len) (f (a + len))

/-- Splitting an interval XOR at an interior point. -/
theorem rangeXor_add (f : ℕ → Bool) (a p q : ℕ) :
    rangeXor f a (p + q) = xor (rangeXor f a p) (rangeXor f (a + p) q) := by
  induction q with
  | zero => simp [rangeXor]
  | succ q ih =>
      rw [show p + (q + 1) = (p + q) + 1 from rfl]
      simp only [rangeXor, ih, Bool.xor_assoc, Nat.add_assoc]

/-- Interval XOR only depends on the values inside the interval. -/
theorem rangeXor_congr {f g : ℕ → Bool} {a L : ℕ} (h : ∀ t < L, f (a + t) = g (a + t)) :
    rangeXor f a L = rangeXor g a L := by
  induction L with
  | zero => rfl
  | succ L ih =>
      simp only [rangeXor]
      rw [ih (fun t ht => h t (by omega)), h L (by omega)]

/-- Interval XOR of a function vanishing on the interval is `false`. -/
theorem rangeXor_eq_false {f : ℕ → Bool} {a L : ℕ} (h : ∀ t < L, f (a + t) = false) :
    rangeXor f a L = false := by
  induction L with
  | zero => rfl
  | succ L ih =>
      simp only [rangeXor]
      rw [ih (fun t ht => h t (by omega)), h L (by omega)]
      rfl

/-- Shifting the function argument shifts the interval start. -/
theorem rangeXor_shift (f : ℕ → Bool) (s a L : ℕ) :
    rangeXor (fun t => f (s + t)) a L = rangeXor f (s + a) L := by
  induction L with
  | zero => rfl
  | succ L ih => simp only [rangeXor, ih, Nat.add_assoc]

/-- Block decomposition: XOR over `c` blocks of length `m` equals XOR of the `c` block XORs. -/
theorem rangeXor_mul (f : ℕ → Bool) (m s c : ℕ) :
    rangeXor (fun i => rangeXor f (i * m) m) s c = rangeXor f (s * m) (c * m) := by
  induction c with
  | zero => simp [rangeXor]
  | succ c ih =>
      rw [Nat.succ_mul, rangeXor_add f (s * m) (c * m) m, ← ih]
      simp only [rangeXor, Nat.add_mul]

/-- Interval XOR is `xor`-linear in the function. -/
theorem rangeXor_xor (f g : ℕ → Bool) (a L : ℕ) :
    rangeXor (fun i => xor (f i) (g i)) a L = xor (rangeXor f a L) (rangeXor g a L) := by
  induction L with
  | zero => rfl
  | succ L ih =>
      simp only [rangeXor, ih]
      generalize rangeXor f a L = u
      generalize rangeXor g a L = v
      cases u <;> cases v <;> cases f (a + L) <;> cases g (a + L) <;> rfl

/-- Interval XOR of a function supported on the interval's first point. -/
theorem rangeXor_single {f : ℕ → Bool} {a L : ℕ} (hL : 1 ≤ L)
    (h : ∀ t, 0 < t → t < L → f (a + t) = false) : rangeXor f a L = f a := by
  induction L with
  | zero => omega
  | succ L ih =>
      simp only [rangeXor]
      rcases Nat.eq_zero_or_pos L with hL0 | hLpos
      · subst hL0; simp [rangeXor]
      · rw [ih hLpos (fun t ht0 htL => h t ht0 (by omega)), h L hLpos (by omega)]
        simp

/-- Extending an interval by a stretch on which the function vanishes. -/
theorem rangeXor_extend {f : ℕ → Bool} {a L L' : ℕ} (hLL : L ≤ L')
    (h : ∀ t, L ≤ t → t < L' → f (a + t) = false) : rangeXor f a L' = rangeXor f a L := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hLL
  rw [rangeXor_add, rangeXor_eq_false (f := f) (a := a + L) (L := e) (fun t ht => by
    rw [Nat.add_assoc]; exact h (L + t) (by omega) (by omega))]
  simp

/-- Zero extension of `x : Fin n → Bool` to `ℕ → Bool` (`false` at indices `≥ n`). -/
def zext {n : ℕ} (x : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then x ⟨i, h⟩ else false

/-- `zext x` vanishes at every index `≥ n`. -/
theorem zext_of_ge {n : ℕ} (x : Fin n → Bool) {i : ℕ} (hi : n ≤ i) : zext x i = false := by
  simp [zext, Nat.not_lt.mpr hi]

/-- `zext x` agrees with `x` below `n`. -/
theorem zext_of_lt {n : ℕ} (x : Fin n → Bool) {i : ℕ} (hi : i < n) : zext x i = x ⟨i, hi⟩ := by
  simp [zext, hi]

private theorem foldl_xor_range (g : ℕ → Bool) (n : ℕ) :
    (List.range n).foldl (fun acc j => xor acc (g j)) false = rangeXor g 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, List.foldl_append, ih, rangeXor]

/-- `parityOn U x` as an interval XOR of the `U`-masked zero extension of `x`. -/
theorem parityOn_eq_rangeXor {n : ℕ} (U : Finset (Fin n)) (x : Fin n → Bool) :
    parityOn U x =
      rangeXor (fun i => if h : i < n then (decide (⟨i, h⟩ ∈ U) && x ⟨i, h⟩) else false) 0 n := by
  rw [← foldl_xor_range, ← List.map_coe_finRange_eq_range, List.foldl_map]
  unfold parityOn
  congr 1
  funext acc i
  by_cases hi : i ∈ U <;> simp [hi]

/-- Full parity as an interval XOR of the zero extension. -/
theorem parityFn_eq_rangeXor {n : ℕ} (x : Fin n → Bool) : parityFn x = rangeXor (zext x) 0 n := by
  unfold parityFn
  rw [parityOn_eq_rangeXor]
  apply rangeXor_congr
  intro t _
  simp [zext]

private theorem foldl_xor_count (l : List Bool) (b : Bool) :
    l.foldl (fun acc c => xor acc c) b = xor b (decide (l.count true % 2 = 1)) := by
  induction l generalizing b with
  | nil => simp
  | cons c l ih =>
      rw [List.foldl_cons, ih, List.count_cons]
      rcases Nat.mod_two_eq_zero_or_one (l.count true) with h | h <;>
        cases c <;> cases b <;> simp [h, Nat.add_mod]

/-- Full parity equals the parity of the Hamming weight. -/
theorem parityFn_eq_decide_hw {m : ℕ} (y : Fin m → Bool) :
    parityFn y = decide (boolHammingWeight y % 2 = 1) := by
  rw [boolHammingWeight_eq_list_count, ← Bool.false_xor (decide _), ← foldl_xor_count,
    List.ofFn_eq_map, List.foldl_map]
  unfold parityFn parityOn
  simp

/-- The exact parity gate `parityExactGKGate` evaluates to `parityFn`. -/
theorem parityExactGKGate_eval {m k : ℕ} (hm : m ≤ k) (y : Fin m → Bool) :
    (parityExactGKGate m k hm).eval y = parityFn y := by
  rw [parityFn_eq_decide_hw]; rfl

/-- The repaired cutoff gate equals parity below Hamming weight `k` and `k mod 2` above. -/
theorem parityCutoffG_eval (k m : ℕ) (y : Fin m → Bool) :
    (parityCutoffG k m).eval y =
      if boolHammingWeight y < k then parityFn y else decide (k % 2 = 1) := by
  rw [parityFn_eq_decide_hw]; rfl

/-- Ceiling-division characterization: `⌈x / a⌉ ≤ c ↔ x ≤ a * c`. -/
theorem cdiv_le_iff {x a c : ℕ} (ha : 1 ≤ a) : (x + a - 1) / a ≤ c ↔ x ≤ a * c := by
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

/-- `x ≤ a * ⌈x / a⌉`. -/
theorem le_mul_cdiv {x a : ℕ} (ha : 1 ≤ a) : x ≤ a * ((x + a - 1) / a) :=
  (cdiv_le_iff ha).mp le_rfl

/-- Block-parity bridge: if `n ≤ M * r`, then `PAR_n(x)` equals the parity of the `r`
consecutive length-`M` block XORs of the zero extension of `x`. -/
theorem parityFn_eq_parityFn_blocks {n M r : ℕ} (hn : n ≤ M * r)
    (x : Fin n → Bool) :
    parityFn x = parityFn (fun t : Fin r => rangeXor (zext x) (t.val * M) M) := by
  rw [parityFn_eq_rangeXor, parityFn_eq_rangeXor]
  have h1 : rangeXor (zext x) 0 n = rangeXor (zext x) 0 (r * M) := by
    refine (rangeXor_extend (by rw [Nat.mul_comm]; exact hn) (fun t ht _ => ?_)).symm
    exact zext_of_ge x (by omega)
  have h2 := rangeXor_mul (zext x) M 0 r
  rw [Nat.zero_mul] at h2
  rw [h1, ← h2]
  apply rangeXor_congr
  intro t ht
  rw [zext_of_lt _ (by omega)]

/-! ## Section 2: Chunked `PAR_B` Layering with a Repaired Parity-Cutoff Top Gate -/

/-- Width of level `ℓ` of the chunked parity tree: `w₀ = n` and `w_{ℓ+1} = ⌈w_ℓ / B⌉`. -/
def chunkWidth (n B : ℕ) : ℕ → ℕ
  | 0 => n
  | ℓ + 1 => (chunkWidth n B ℓ + B - 1) / B

/-- `chunkWidth n B ℓ ≤ c ↔ n ≤ B ^ ℓ * c` for `1 ≤ B`. -/
theorem chunkWidth_le_iff {n B : ℕ} (hB : 1 ≤ B) (ℓ c : ℕ) :
    chunkWidth n B ℓ ≤ c ↔ n ≤ B ^ ℓ * c := by
  induction ℓ generalizing c with
  | zero => simp [chunkWidth]
  | succ ℓ ih =>
      rw [chunkWidth, cdiv_le_iff hB, ih, pow_succ, Nat.mul_assoc]

/-- `n ≤ B ^ ℓ * chunkWidth n B ℓ`. -/
theorem le_pow_mul_chunkWidth {n B : ℕ} (hB : 1 ≤ B) (ℓ : ℕ) : n ≤ B ^ ℓ * chunkWidth n B ℓ :=
  (chunkWidth_le_iff hB ℓ _).mp le_rfl

/-- Closed form `chunkWidth n B ℓ = ⌈n / B ^ ℓ⌉`. -/
theorem chunkWidth_eq_cdiv {n B : ℕ} (hB : 1 ≤ B) (ℓ : ℕ) :
    chunkWidth n B ℓ = (n + B ^ ℓ - 1) / B ^ ℓ := by
  have hp : 1 ≤ B ^ ℓ := Nat.one_le_pow ℓ B hB
  refine Nat.le_antisymm ((chunkWidth_le_iff hB ℓ _).mpr (le_mul_cdiv hp)) ?_
  exact (cdiv_le_iff hp).mpr (le_pow_mul_chunkWidth hB ℓ)

/-- Level-`ℓ` block value `j`: XOR of the length-`B ^ ℓ` block of `zext x` starting at
`j * B ^ ℓ`. -/
def blockVal {n : ℕ} (x : Fin n → Bool) (B ℓ j : ℕ) : Bool :=
  rangeXor (zext x) (j * B ^ ℓ) (B ^ ℓ)

/-- Level-`0` block values are the zero-extended input bits. -/
theorem blockVal_zero {n : ℕ} (x : Fin n → Bool) (B j : ℕ) : blockVal x B 0 j = zext x j := by
  simp [blockVal, rangeXor]

/-- Level-`(ℓ + 1)` block value `j` is the XOR of level-`ℓ` values `j * B, …, j * B + B - 1`. -/
theorem blockVal_succ {n : ℕ} (x : Fin n → Bool) (B ℓ j : ℕ) :
    blockVal x B (ℓ + 1) j = rangeXor (blockVal x B ℓ) (j * B) B := by
  unfold blockVal
  rw [rangeXor_mul, pow_succ', ← Nat.mul_assoc]

/-- Level-`ℓ` block values vanish at indices `≥ chunkWidth n B ℓ`. -/
theorem blockVal_of_ge {n : ℕ} (x : Fin n → Bool) {B : ℕ} (hB : 1 ≤ B) {ℓ j : ℕ}
    (hj : chunkWidth n B ℓ ≤ j) : blockVal x B ℓ j = false := by
  apply rangeXor_eq_false
  intro t _
  apply zext_of_ge
  have h1 := le_pow_mul_chunkWidth (n := n) hB ℓ
  have h2 : B ^ ℓ * chunkWidth n B ℓ ≤ B ^ ℓ * j := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_comm j]
  omega

/-- Source wire for index `i` of level `ℓ`: input literal `x_i` (or `false` past `n`) at level
`0`, and previous-layer gate `i` at higher levels. -/
def chunkSrc (n ℓ i : ℕ) : LayerWire n :=
  match ℓ with
  | 0 => if h : i < n then .lit ⟨⟨i, h⟩, false⟩ else .const false
  | _ + 1 => .prev i

/-- Inputs of chunk gate `j` reading level `ℓ` of width `w`: the `min B (w - j * B)` sources
`j * B, …`. -/
def chunkInputs (n ℓ w B j : ℕ) : List (LayerWire n) :=
  (List.range (min B (w - j * B))).map (fun t => chunkSrc n ℓ (j * B + t))

/-- Chunk gate `j` reading level `ℓ` of width `w`: an exact `PAR` gate of fan-in
`min B (w - j * B) ≤ B ≤ k`. -/
def chunkNode (n k ℓ w B : ℕ) (hB : B ≤ k) (j : ℕ) : LayeredGNode n k where
  inputs := chunkInputs n ℓ w B j
  gate := parityExactGKGate _ k (by simp only [chunkInputs, List.length_map, List.length_range]; omega)

/-- Layer `ℓ` of the chunked tree: `chunkWidth n B (ℓ + 1)` chunk gates over level `ℓ`. -/
def chunkLayer (n k B : ℕ) (hB : B ≤ k) (ℓ : ℕ) : List (LayeredGNode n k) :=
  (List.range (chunkWidth n B (ℓ + 1))).map (chunkNode n k ℓ (chunkWidth n B ℓ) B hB)

/-- The `c` consecutive chunk layers `ℓ, ℓ + 1, …, ℓ + c - 1`. -/
def chunkLayers (n k B : ℕ) (hB : B ≤ k) : ℕ → ℕ → List (List (LayeredGNode n k))
  | _, 0 => []
  | ℓ, c + 1 => chunkLayer n k B hB ℓ :: chunkLayers n k B hB (ℓ + 1) c

/-- Top node: the repaired cutoff gate `parityCutoffG k r` over the `r` previous-layer values. -/
def topCutoffNode (n k r : ℕ) : LayeredGNode n k where
  inputs := (List.range r).map LayerWire.prev
  gate := (parityCutoffG k r).castLen (by simp)

/-- **Chunked block-parity circuit (`[KUM23-E7]` shape).** Bottom `d - 1` layers: exact `PAR`
gates over consecutive chunks of size `≤ B ≤ k`; top layer: a single `parityCutoffG k r` gate over
the `r = chunkWidth n B (d - 1) = ⌈n / B ^ (d - 1)⌉` block parities. -/
def chunkTreeCircuit (n k B : ℕ) (hB : B ≤ k) (d : ℕ) : LayeredGC0 n k where
  layers := chunkLayers n k B hB 0 (d - 1) ++ [[topCutoffNode n k (chunkWidth n B (d - 1))]]
  output := .prev 0

/-- The list of level-`ℓ` block values. -/
def levelVals {n : ℕ} (x : Fin n → Bool) (B ℓ : ℕ) : List Bool :=
  (List.range (chunkWidth n B ℓ)).map (blockVal x B ℓ)

/-- Evaluating layers over an append. -/
theorem evalLayers_append {n k : ℕ} (x : Fin n → Bool) (A R : List (List (LayeredGNode n k)))
    (P : List Bool) :
    LayeredGC0.evalLayers x (A ++ R) P = LayeredGC0.evalLayers x R (LayeredGC0.evalLayers x A P) := by
  induction A generalizing P with
  | nil => rfl
  | cons L A ih => exact ih _

private theorem getD_levelVals {n : ℕ} (x : Fin n → Bool) (B ℓ i : ℕ)
    (hi : i < chunkWidth n B ℓ) : (levelVals x B ℓ).getD i false = blockVal x B ℓ i := by
  simp [levelVals, List.getD_eq_getElem?_getD, hi]

/-- Source-wire semantics hypothesis for level `ℓ` with previous-layer values `P`. -/
def SrcOK {n : ℕ} (x : Fin n → Bool) (B ℓ : ℕ) (P : List Bool) : Prop :=
  ∀ i < chunkWidth n B ℓ, (chunkSrc n ℓ i).eval x P = blockVal x B ℓ i

private theorem srcOK_zero {n : ℕ} (x : Fin n → Bool) (B : ℕ) (P : List Bool) : SrcOK x B 0 P := by
  intro i hi
  have hi' : i < n := hi
  simp [chunkSrc, hi', LayerWire.eval, Lit.eval, blockVal_zero, zext]

private theorem srcOK_succ {n : ℕ} (x : Fin n → Bool) (B ℓ : ℕ) :
    SrcOK x B (ℓ + 1) (levelVals x B (ℓ + 1)) := by
  intro i hi
  simp only [chunkSrc, LayerWire.eval]
  exact getD_levelVals x B (ℓ + 1) i hi

/-- Semantics of a chunk gate: it outputs the next-level block value. -/
theorem chunkNode_eval {n k B : ℕ} (hB1 : 1 ≤ B) (hB : B ≤ k) (x : Fin n → Bool) (ℓ j : ℕ)
    (P : List Bool) (hsrc : SrcOK x B ℓ P) :
    (chunkNode n k ℓ (chunkWidth n B ℓ) B hB j).eval x P = blockVal x B (ℓ + 1) j := by
  unfold LayeredGNode.eval
  dsimp only [chunkNode]
  rw [parityExactGKGate_eval, parityFn_eq_rangeXor, blockVal_succ]
  have hlen : (chunkInputs n ℓ (chunkWidth n B ℓ) B j).length =
      min B (chunkWidth n B ℓ - j * B) := by
    simp [chunkInputs]
  rw [rangeXor_congr (g := fun t => blockVal x B ℓ (j * B + t)) (fun t ht => ?_), rangeXor_shift,
    Nat.add_zero]
  · exact (rangeXor_extend (by omega) (fun t ht1 _ => blockVal_of_ge x hB1 (by omega))).symm
  · rw [zext_of_lt _ (by omega)]
    simp only [chunkInputs, List.getElem_map, List.getElem_range, Nat.zero_add]
    exact hsrc _ (by omega)

/-- Semantics of a chunk layer: it outputs the full list of next-level block values. -/
theorem chunkLayer_eval {n k B : ℕ} (hB1 : 1 ≤ B) (hB : B ≤ k) (x : Fin n → Bool) (ℓ : ℕ)
    (P : List Bool) (hsrc : SrcOK x B ℓ P) :
    (chunkLayer n k B hB ℓ).map (fun g => g.eval x P) = levelVals x B (ℓ + 1) := by
  unfold chunkLayer levelVals
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  exact chunkNode_eval hB1 hB x ℓ j P hsrc

/-- Unfolding `chunkLayers` by one layer. -/
theorem chunkLayers_succ (n k B : ℕ) (hB : B ≤ k) (ℓ c : ℕ) :
    chunkLayers n k B hB ℓ (c + 1) = chunkLayer n k B hB ℓ :: chunkLayers n k B hB (ℓ + 1) c := rfl

/-- Semantics of `c + 1` consecutive chunk layers followed by arbitrary further layers `R`. -/
theorem chunkLayers_eval {n k B : ℕ} (hB1 : 1 ≤ B) (hB : B ≤ k) (x : Fin n → Bool)
    (R : List (List (LayeredGNode n k))) :
    ∀ (c ℓ : ℕ) (P : List Bool), SrcOK x B ℓ P →
      LayeredGC0.evalLayers x (chunkLayers n k B hB ℓ (c + 1) ++ R) P =
        LayeredGC0.evalLayers x R (levelVals x B (ℓ + c + 1))
  | 0, ℓ, P, h => by
      rw [chunkLayers_succ, List.cons_append, LayeredGC0.evalLayers, chunkLayer_eval hB1 hB x ℓ P h]
      rfl
  | c + 1, ℓ, P, h => by
      rw [chunkLayers_succ, List.cons_append, LayeredGC0.evalLayers, chunkLayer_eval hB1 hB x ℓ P h,
        chunkLayers_eval hB1 hB x R c (ℓ + 1) _ (srcOK_succ x B ℓ)]
      rw [show ℓ + 1 + c + 1 = ℓ + (c + 1) + 1 by omega]

/-- Number of layers of `chunkLayers`. -/
theorem chunkLayers_length (n k B : ℕ) (hB : B ≤ k) : ∀ ℓ c, (chunkLayers n k B hB ℓ c).length = c
  | _, 0 => rfl
  | ℓ, c + 1 => by rw [chunkLayers_succ, List.length_cons, chunkLayers_length n k B hB (ℓ + 1) c]

/-- Width of a chunk layer. -/
theorem chunkLayer_length (n k B : ℕ) (hB : B ≤ k) (ℓ : ℕ) :
    (chunkLayer n k B hB ℓ).length = chunkWidth n B (ℓ + 1) := by
  simp [chunkLayer]

private theorem chunkNode_valid {n k B : ℕ} (hB : B ≤ k) (ℓ j pw : ℕ)
    (hpw : ℓ = 0 ∨ chunkWidth n B ℓ ≤ pw) :
    (chunkNode n k ℓ (chunkWidth n B ℓ) B hB j).valid pw = true := by
  unfold LayeredGNode.valid
  rw [List.all_eq_true]
  intro w hw
  simp only [chunkNode, chunkInputs, List.mem_map, List.mem_range] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  cases ℓ with
  | zero => by_cases h : j * B + t < n <;> simp [chunkSrc, h]
  | succ ℓ =>
      simp only [chunkSrc, decide_eq_true_eq]
      rcases hpw with h | h
      · omega
      · omega

/-- Layer-validity of `c + 1` chunk layers followed by layers `R`. -/
theorem chunkLayers_valid {n k B : ℕ} (hB : B ≤ k) (R : List (List (LayeredGNode n k))) :
    ∀ (c ℓ pw : ℕ), (ℓ = 0 ∨ chunkWidth n B ℓ ≤ pw) →
      LayeredGC0.layersValid R (chunkWidth n B (ℓ + c + 1)) →
      LayeredGC0.layersValid (chunkLayers n k B hB ℓ (c + 1) ++ R) pw
  | c, ℓ, pw, hpw, hR => by
      rw [chunkLayers_succ, List.cons_append]
      refine ⟨fun g hg => ?_, ?_⟩
      · simp only [chunkLayer, List.mem_map, List.mem_range] at hg
        obtain ⟨j, _, rfl⟩ := hg
        exact chunkNode_valid hB ℓ j pw hpw
      · rw [chunkLayer_length]
        cases c with
        | zero => simpa [chunkLayers] using hR
        | succ c =>
            exact chunkLayers_valid hB R c (ℓ + 1) _ (Or.inr le_rfl)
              (by rw [show ℓ + 1 + c + 1 = ℓ + (c + 1) + 1 by omega]; exact hR)

/-- Validity of the top cutoff node over a previous layer of width `≥ r`. -/
theorem topCutoffNode_valid (n k r pw : ℕ) (hr : r ≤ pw) : (topCutoffNode n k r).valid pw = true := by
  unfold LayeredGNode.valid
  rw [List.all_eq_true]
  intro w hw
  simp only [topCutoffNode, List.mem_map, List.mem_range] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  simp only [decide_eq_true_eq]
  omega

/-- The chunked block-parity circuit is well formed for `d ≥ 2`. -/
theorem chunkTreeCircuit_wellFormed {n k B : ℕ} (hB : B ≤ k) {d : ℕ} (hd : 2 ≤ d) :
    (chunkTreeCircuit n k B hB d).WellFormed := by
  obtain ⟨c, hc⟩ : ∃ c, d - 1 = c + 1 := ⟨d - 2, by omega⟩
  unfold chunkTreeCircuit LayeredGC0.WellFormed
  dsimp only
  rw [hc]
  refine ⟨chunkLayers_valid hB _ c 0 0 (Or.inl rfl) ?_, ?_⟩
  · refine ⟨fun g hg => ?_, trivial⟩
    rw [List.mem_singleton] at hg
    subst hg
    exact topCutoffNode_valid n k _ _ (by rw [Nat.zero_add])
  · simp

/-- The chunked block-parity circuit has depth exactly `d` (for `d ≥ 1`). -/
theorem chunkTreeCircuit_depth {n k B : ℕ} (hB : B ≤ k) {d : ℕ} (hd : 1 ≤ d) :
    (chunkTreeCircuit n k B hB d).depth = d := by
  simp only [chunkTreeCircuit, LayeredGC0.depth, List.length_append, chunkLayers_length,
    List.length_singleton]
  omega

/-- **Block structure of the bottom `d - 1` layers (`(A)`):** evaluating the chunk layers yields
exactly the `r = chunkWidth n B (d - 1)` level-`(d - 1)` block values. -/
theorem chunkLayers_eval_blocks {n k B : ℕ} (hB1 : 1 ≤ B) (hB : B ≤ k) {d : ℕ} (hd : 2 ≤ d)
    (x : Fin n → Bool) :
    LayeredGC0.evalLayers x (chunkLayers n k B hB 0 (d - 1)) [] = levelVals x B (d - 1) := by
  obtain ⟨c, hc⟩ : ∃ c, d - 1 = c + 1 := ⟨d - 2, by omega⟩
  have h := chunkLayers_eval hB1 hB x [] c 0 [] (srcOK_zero x B [])
  rw [List.append_nil] at h
  rw [hc, h, Nat.zero_add]
  rfl

/-- **Semantics of the chunked circuit:** its output is `parityCutoffG k r` applied to the `r`
level-`(d - 1)` block parities. -/
theorem chunkTreeCircuit_eval {n k B : ℕ} (hB1 : 1 ≤ B) (hB : B ≤ k) {d : ℕ} (hd : 2 ≤ d)
    (x : Fin n → Bool) :
    (chunkTreeCircuit n k B hB d).eval x =
      (parityCutoffG k (chunkWidth n B (d - 1))).eval (fun t => blockVal x B (d - 1) t.val) := by
  unfold LayeredGC0.eval chunkTreeCircuit
  dsimp only
  rw [evalLayers_append, chunkLayers_eval_blocks hB1 hB hd]
  simp only [LayeredGC0.evalLayers, List.map_cons, List.map_nil, LayerWire.eval]
  simp only [List.getD_cons_zero]
  unfold LayeredGNode.eval topCutoffNode
  dsimp only
  rw [GKGate.castLen_eval]
  congr 1
  funext t
  simp only [List.getElem_map, List.getElem_range, LayerWire.eval]
  exact getD_levelVals x B (d - 1) t.val t.isLt

/-- Parity of all `n` inputs equals the parity of the level-`ℓ` block values. -/
theorem parityFn_eq_parityFn_blockVal {n B : ℕ} (hB1 : 1 ≤ B) (ℓ : ℕ) (x : Fin n → Bool) :
    parityFn x = parityFn (fun t : Fin (chunkWidth n B ℓ) => blockVal x B ℓ t.val) :=
  parityFn_eq_parityFn_blocks (le_pow_mul_chunkWidth hB1 ℓ) x

/-- `parityCutoffG k r` is exact parity on all inputs when `r ≤ k`. -/
theorem parityCutoffG_eq_parityFn_of_le {k r : ℕ} (hr : r ≤ k) (y : Fin r → Bool) :
    (parityCutoffG k r).eval y = parityFn y := by
  rw [parityCutoffG_eq_parity_of_le k r y ?_, parityFn_eq_decide_hw]
  have := boolHammingWeight_add_boolZeroCount y
  omega

/-- When `r = chunkWidth n B (d - 1) ≤ k`, the chunked circuit computes `PAR_n` exactly. -/
theorem chunkTreeCircuit_eval_parity {n k B : ℕ} (hB1 : 1 ≤ B) (hB : B ≤ k) {d : ℕ} (hd : 2 ≤ d)
    (hr : chunkWidth n B (d - 1) ≤ k) (x : Fin n → Bool) :
    (chunkTreeCircuit n k B hB d).eval x = parityFn x := by
  rw [chunkTreeCircuit_eval hB1 hB hd, parityCutoffG_eq_parityFn_of_le hr,
    ← parityFn_eq_parityFn_blockVal hB1]

/-! ## Section 3: Exact Gate and Wire Accounting, and the Input-Wire Floor (`[KUM23-E6]`) -/

/-- Total gate count of `c` chunk layers starting at level `ℓ`. -/
theorem chunkLayers_gateCount (n k B : ℕ) (hB : B ≤ k) : ∀ ℓ c,
    ((chunkLayers n k B hB ℓ c).map List.length).sum = ∑ i ∈ Finset.range c, chunkWidth n B (ℓ + i + 1)
  | _, 0 => rfl
  | ℓ, c + 1 => by
      rw [chunkLayers_succ, List.map_cons, List.sum_cons, chunkLayer_length,
        chunkLayers_gateCount n k B hB (ℓ + 1) c, Finset.sum_range_succ', Nat.add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [show ℓ + 1 + i + 1 = ℓ + (i + 1) + 1 by omega]

/-- **Exact gate count** of the chunked circuit: `1 + ∑_{1 ≤ ℓ ≤ d - 1} ⌈n / B ^ ℓ⌉`. -/
theorem chunkTreeCircuit_gateCount (n k B : ℕ) (hB : B ≤ k) (d : ℕ) :
    (chunkTreeCircuit n k B hB d).gateCount =
      (∑ i ∈ Finset.range (d - 1), chunkWidth n B (i + 1)) + 1 := by
  simp only [chunkTreeCircuit, LayeredGC0.gateCount, List.map_append, List.sum_append,
    chunkLayers_gateCount, Nat.zero_add, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_singleton, Nat.add_zero]

/-- Level widths shrink geometrically: `chunkWidth n B ℓ ≤ B ^ (D - ℓ) * chunkWidth n B D`
for `ℓ ≤ D`. -/
theorem chunkWidth_le_pow_mul {n B : ℕ} (hB1 : 1 ≤ B) {ℓ D : ℕ} (hℓ : ℓ ≤ D) :
    chunkWidth n B ℓ ≤ B ^ (D - ℓ) * chunkWidth n B D := by
  rw [chunkWidth_le_iff hB1, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hℓ]
  exact le_pow_mul_chunkWidth hB1 D

/-- **Size bound (`[KUM23-E7]` block-sum form):** with `r = chunkWidth n B (d - 1)` top blocks,
the chunked circuit has at most `(d - 1) · B ^ (d - 2) · r + 1` gates, i.e. `r` blocks of size
`≤ (d - 1) · B ^ (d - 2)` each plus the top gate. -/
theorem chunkTreeCircuit_gateCount_le {n k B : ℕ} (hB1 : 1 ≤ B) (hB : B ≤ k) (d : ℕ) :
    (chunkTreeCircuit n k B hB d).gateCount ≤
      (d - 1) * (B ^ (d - 2) * chunkWidth n B (d - 1)) + 1 := by
  rw [chunkTreeCircuit_gateCount]
  refine Nat.add_le_add_right ?_ 1
  calc (∑ i ∈ Finset.range (d - 1), chunkWidth n B (i + 1))
      ≤ ∑ _i ∈ Finset.range (d - 1), B ^ (d - 2) * chunkWidth n B (d - 1) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        refine le_trans (chunkWidth_le_pow_mul hB1 (by omega : i + 1 ≤ d - 1)) ?_
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB1 (by omega))
    _ = (d - 1) * (B ^ (d - 2) * chunkWidth n B (d - 1)) := by
        simp

/-- Variable read by a layer wire (`some i` exactly for a literal on `x_i`). -/
def wireLitVar? {n : ℕ} : LayerWire n → Option (Fin n)
  | .lit l => some l.var
  | _ => none

/-- All literal input-wire occurrences of a layered circuit (with multiplicity), including the
output wire. -/
def litVars {n k : ℕ} (C : LayeredGC0 n k) : List (Fin n) :=
  C.layers.flatMap (fun L => L.flatMap (fun g => g.inputs.filterMap wireLitVar?)) ++
    (wireLitVar? C.output).toList

/-- Number of literal input wires of a layered circuit (the `+ n` term of `[KUM23-E6]`). -/
def litWireCount {n k : ℕ} (C : LayeredGC0 n k) : ℕ := (litVars C).length

/-- Total number of gate-input wires of a layered circuit. -/
def totalWireCount {n k : ℕ} (C : LayeredGC0 n k) : ℕ :=
  (C.layers.map (fun L => (L.map (fun g => g.inputs.length)).sum)).sum

private theorem wire_eval_update {n : ℕ} (w : LayerWire n) (i : Fin n)
    (hi : wireLitVar? w ≠ some i) (x : Fin n → Bool) (b : Bool) (P : List Bool) :
    w.eval (Function.update x i b) P = w.eval x P := by
  rcases w with c | l | idx
  · rfl
  · have hne : l.var ≠ i := fun h => hi (by simp [wireLitVar?, h])
    simp [LayerWire.eval, Lit.eval, Function.update_of_ne hne]
  · rfl

private theorem node_eval_update {n k : ℕ} (g : LayeredGNode n k) (i : Fin n)
    (hi : i ∉ g.inputs.filterMap wireLitVar?) (x : Fin n → Bool) (b : Bool) (P : List Bool) :
    g.eval (Function.update x i b) P = g.eval x P := by
  unfold LayeredGNode.eval
  congr 1
  funext j
  exact wire_eval_update _ i (fun h => hi (List.mem_filterMap.mpr ⟨_, List.getElem_mem _, h⟩)) x b P

private theorem evalLayers_update {n k : ℕ} (i : Fin n) (x : Fin n → Bool) (b : Bool) :
    ∀ (layers : List (List (LayeredGNode n k))) (P : List Bool),
      (∀ L ∈ layers, ∀ g ∈ L, i ∉ g.inputs.filterMap wireLitVar?) →
      LayeredGC0.evalLayers (Function.update x i b) layers P = LayeredGC0.evalLayers x layers P
  | [], _, _ => rfl
  | L :: rest, P, h => by
      simp only [LayeredGC0.evalLayers]
      rw [List.map_congr_left (fun g hg => node_eval_update g i (h L List.mem_cons_self g hg) x b P)]
      exact evalLayers_update i x b rest _ (fun L' hL' => h L' (List.mem_cons_of_mem _ hL'))

/-- A layered circuit that never reads `x_i` is insensitive to `x_i`. -/
theorem eval_update_of_not_mem_litVars {n k : ℕ} (C : LayeredGC0 n k) (i : Fin n)
    (hi : i ∉ litVars C) (x : Fin n → Bool) (b : Bool) :
    C.eval (Function.update x i b) = C.eval x := by
  unfold LayeredGC0.eval
  rw [evalLayers_update i x b C.layers [] (fun L hL g hg hmem => hi (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨L, hL, List.mem_flatMap.mpr ⟨g, hg, hmem⟩⟩)))]
  exact wire_eval_update _ i (fun h => hi (List.mem_append_right _ (by simp [h]))) x b _

/-- **Every variable is read:** any layered `GC⁰(k)` circuit computing `PAR_n` (well formed or
not) has a literal wire on every `x_i`. -/
theorem mem_litVars_of_computes_parity {n k : ℕ} (C : LayeredGC0 n k)
    (hC : ∀ x, C.eval x = parityFn x) (i : Fin n) : i ∈ litVars C := by
  by_contra hi
  have h := eval_update_of_not_mem_litVars C i hi (fun _ => false) (!(fun _ : Fin n => false) i)
  rw [hC, hC, parityFn_update_not] at h
  cases hp : parityFn (fun _ : Fin n => false) <;> simp [hp] at h

/-- **Input-wire floor (`[KUM23-E6]`):** any layered `GC⁰(k)` circuit computing `PAR_n` has at
least `n` literal input wires, so a size bound for `PAR_n` that counts only gates must carry an
explicit `+ n` input-wire term. -/
theorem litWireCount_ge_of_computes_parity {n k : ℕ} (C : LayeredGC0 n k)
    (hC : ∀ x, C.eval x = parityFn x) : n ≤ litWireCount C := by
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ (litVars C).toFinset :=
    fun i _ => List.mem_toFinset.mpr (mem_litVars_of_computes_parity C hC i)
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (litVars C).toFinset.card := Finset.card_le_card hsub
    _ ≤ litWireCount C := List.toFinset_card_le _

private theorem length_filterMap_of_isSome {α β : Type} (f : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, (f a).isSome) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: l, h => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
      rw [List.filterMap_cons, hb]
      simp [length_filterMap_of_isSome f l (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]

private theorem sum_min_chunks (B w : ℕ) :
    ∀ c, ((List.range c).map (fun j => min B (w - j * B))).sum = min (c * B) w
  | 0 => by simp
  | c + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, sum_min_chunks B w c]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        Nat.succ_mul]
      generalize c * B = P
      omega

private theorem chunkLayer_wires (n k B : ℕ) (hB1 : 1 ≤ B) (hB : B ≤ k) (ℓ : ℕ) :
    ((chunkLayer n k B hB ℓ).map (fun g => g.inputs.length)).sum = chunkWidth n B ℓ := by
  simp only [chunkLayer, List.map_map]
  have h : ∀ j, (fun g : LayeredGNode n k => g.inputs.length) (chunkNode n k ℓ (chunkWidth n B ℓ) B hB j)
      = min B (chunkWidth n B ℓ - j * B) := fun j => by simp [chunkNode, chunkInputs]
  simp only [Function.comp_def, h, sum_min_chunks]
  have h1 := le_pow_mul_chunkWidth (n := chunkWidth n B ℓ) hB1 1
  have h2 : chunkWidth n B (ℓ + 1) = chunkWidth (chunkWidth n B ℓ) B 1 := rfl
  rw [pow_one] at h1
  rw [h2, Nat.mul_comm]
  omega

private theorem filterMap_eq_nil_of {α β : Type} (f : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, f a = none) → l.filterMap f = []
  | [], _ => rfl
  | a :: l, h => by
      rw [List.filterMap_cons, h a List.mem_cons_self]
      exact filterMap_eq_nil_of f l (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem flatMap_eq_nil_of {α β : Type} (f : α → List β) :
    ∀ l : List α, (∀ a ∈ l, f a = []) → l.flatMap f = []
  | [], _ => rfl
  | a :: l, h => by
      rw [List.flatMap_cons, h a List.mem_cons_self, List.nil_append]
      exact flatMap_eq_nil_of f l (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem chunkLayers_succ_noLit (n k B : ℕ) (hB : B ≤ k) :
    ∀ ℓ c, ∀ L ∈ chunkLayers n k B hB (ℓ + 1) c, ∀ g ∈ L, g.inputs.filterMap wireLitVar? = []
  | _, 0, L, hL => by simp [chunkLayers] at hL
  | ℓ, c + 1, L, hL => by
      rw [chunkLayers_succ, List.mem_cons] at hL
      rcases hL with rfl | hL
      · intro g hg
        simp only [chunkLayer, List.mem_map, List.mem_range] at hg
        obtain ⟨j, _, rfl⟩ := hg
        refine filterMap_eq_nil_of _ _ (fun a ha => ?_)
        simp only [chunkNode, chunkInputs, List.mem_map, List.mem_range] at ha
        obtain ⟨t, _, rfl⟩ := ha
        rfl
      · exact chunkLayers_succ_noLit n k B hB (ℓ + 1) c L hL

private theorem chunkLayer_zero_lits (n k B : ℕ) (hB1 : 1 ≤ B) (hB : B ≤ k) :
    ((chunkLayer n k B hB 0).flatMap (fun g => g.inputs.filterMap wireLitVar?)).length = n := by
  rw [List.length_flatMap]
  simp only [chunkLayer, List.map_map]
  have h : ∀ j, (fun g : LayeredGNode n k => (g.inputs.filterMap wireLitVar?).length)
      (chunkNode n k 0 (chunkWidth n B 0) B hB j) = min B (n - j * B) := by
    intro j
    simp only
    rw [length_filterMap_of_isSome]
    · simp [chunkNode, chunkInputs, chunkWidth]
    · intro a ha
      simp only [chunkNode, chunkInputs, List.mem_map, List.mem_range] at ha
      obtain ⟨t, ht, rfl⟩ := ha
      have hlt : j * B + t < n := by simp only [chunkWidth] at ht; omega
      simp [chunkSrc, hlt, wireLitVar?]
  simp only [Function.comp_def, h, sum_min_chunks]
  have h1 : n ≤ B * chunkWidth n B (0 + 1) := by simpa using le_pow_mul_chunkWidth (n := n) hB1 1
  rw [Nat.mul_comm]
  omega

/-- **Exact literal-wire count:** the chunked circuit reads each of the `n` variables exactly once,
so it meets the input-wire floor `litWireCount_ge_of_computes_parity` with equality. -/
theorem chunkTreeCircuit_litWireCount {n k B : ℕ} (hB1 : 1 ≤ B) (hB : B ≤ k) {d : ℕ}
    (hd : 2 ≤ d) : litWireCount (chunkTreeCircuit n k B hB d) = n := by
  obtain ⟨c, hc⟩ : ∃ c, d - 1 = c + 1 := ⟨d - 2, by omega⟩
  unfold litWireCount litVars chunkTreeCircuit
  dsimp only
  rw [hc, chunkLayers_succ, List.cons_append, List.flatMap_cons, List.flatMap_append,
    flatMap_eq_nil_of _ (chunkLayers n k B hB 1 c) (fun L hL =>
      flatMap_eq_nil_of _ L (chunkLayers_succ_noLit n k B hB 0 c L hL))]
  have htop : (topCutoffNode n k (chunkWidth n B (c + 1))).inputs.filterMap wireLitVar? = [] := by
    refine filterMap_eq_nil_of _ _ (fun a ha => ?_)
    simp only [topCutoffNode, List.mem_map, List.mem_range] at ha
    obtain ⟨t, _, rfl⟩ := ha
    rfl
  simp [htop, wireLitVar?, chunkLayer_zero_lits n k B hB1 hB]

private theorem chunkLayers_wires (n k B : ℕ) (hB1 : 1 ≤ B) (hB : B ≤ k) : ∀ ℓ c,
    ((chunkLayers n k B hB ℓ c).map (fun L => (L.map (fun g => g.inputs.length)).sum)).sum =
      ∑ i ∈ Finset.range c, chunkWidth n B (ℓ + i)
  | _, 0 => rfl
  | ℓ, c + 1 => by
      rw [chunkLayers_succ, List.map_cons, List.sum_cons, chunkLayer_wires n k B hB1 hB,
        chunkLayers_wires n k B hB1 hB (ℓ + 1) c, Finset.sum_range_succ', Nat.add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [show ℓ + 1 + i = ℓ + (i + 1) by omega]

/-- **Exact total wire count:** `∑_{ℓ < d} ⌈n / B ^ ℓ⌉ = n + ∑_{1 ≤ ℓ ≤ d - 1} ⌈n / B ^ ℓ⌉`
gate-input wires (the `n` bottom literal wires plus one wire per non-input value). -/
theorem chunkTreeCircuit_totalWireCount {n k B : ℕ} (hB1 : 1 ≤ B) (hB : B ≤ k) {d : ℕ}
    (hd : 1 ≤ d) : totalWireCount (chunkTreeCircuit n k B hB d) =
      ∑ ℓ ∈ Finset.range d, chunkWidth n B ℓ := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  unfold totalWireCount chunkTreeCircuit
  simp only [List.map_append, List.sum_append, Nat.add_sub_cancel, chunkLayers_wires n k B hB1 hB,
    Nat.zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Finset.sum_range_succ]
  simp [topCutoffNode]

/-- **Repaired Theorem 54, `n ≤ k ^ d` regime (`[KUM23-E6]`: `d ≥ 2`, `1 ≤ k`).** The chunked
`PAR_k` tree with a cutoff top gate is a well-formed depth-`d` `GC⁰(k)` circuit computing `PAR_n`
exactly, with at most `(d - 1) · k ^ (d - 1) + 1` gates and exactly `n` literal input wires (the
explicit `+ n` input-wire term, which no gate-only bound can avoid). -/
theorem kumar23_thm54_small {n k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) (hn : n ≤ k ^ d) :
    (chunkTreeCircuit n k k le_rfl d).WellFormed ∧
      (chunkTreeCircuit n k k le_rfl d).depth = d ∧
      (chunkTreeCircuit n k k le_rfl d).gateCount ≤ (d - 1) * k ^ (d - 1) + 1 ∧
      litWireCount (chunkTreeCircuit n k k le_rfl d) = n ∧
      ∀ x, (chunkTreeCircuit n k k le_rfl d).eval x = parityFn x := by
  have hr : chunkWidth n k (d - 1) ≤ k := by
    rw [chunkWidth_le_iff hk, ← pow_succ, Nat.sub_add_cancel (by omega)]
    exact hn
  refine ⟨chunkTreeCircuit_wellFormed le_rfl hd, chunkTreeCircuit_depth le_rfl (by omega), ?_,
    chunkTreeCircuit_litWireCount hk le_rfl hd, chunkTreeCircuit_eval_parity hk le_rfl hd hr⟩
  refine le_trans (chunkTreeCircuit_gateCount_le hk le_rfl d) (Nat.add_le_add_right ?_ 1)
  refine Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ hr) (le_of_eq ?_))
  rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]

/-! ## Section 4: Block-Parity Averaging and the Exact Cutoff Correlation (`[KUM23-E7]`) -/

/-- Pointwise XOR of Boolean vectors. -/
def bxor {m : ℕ} (u v : Fin m → Bool) : Fin m → Bool := fun i => xor (u i) (v i)

/-- Translation invariance of sums over `{0,1}^m`. -/
theorem sum_bxor_right {m : ℕ} (v : Fin m → Bool) (F : (Fin m → Bool) → ℚ) :
    ∑ u, F (bxor u v) = ∑ u, F u := by
  have hinv : Function.Involutive (fun u : Fin m → Bool => bxor u v) := by
    intro u; funext i; simp [bxor]
  exact Fintype.sum_equiv (Function.Involutive.toPerm _ hinv) _ _ (fun _ => rfl)

/-- The `r` consecutive length-`M` block XORs of the zero extension of `x`. -/
def blockVec {n : ℕ} (r M : ℕ) (x : Fin n → Bool) : Fin r → Bool :=
  fun j => rangeXor (zext x) (j.val * M) M

/-- Representative-flip vector: bit `i` is set iff `i = j * M` (the first bit of block `j`) for a
block `j` with `z j = true`. -/
def repFlip {n r : ℕ} (M : ℕ) (z : Fin r → Bool) : Fin n → Bool :=
  fun i => (i.val % M == 0) && zext z (i.val / M)

private theorem zext_bxor {n : ℕ} (x δ : Fin n → Bool) (i : ℕ) :
    zext (bxor x δ) i = xor (zext x i) (zext δ i) := by
  by_cases h : i < n <;> simp [zext, h, bxor]

private theorem rangeXor_repFlip {n r M : ℕ} (hM : 1 ≤ M) (z : Fin r → Bool) (j : Fin r)
    (hj : j.val * M < n) : rangeXor (zext (repFlip (n := n) M z)) (j.val * M) M = z j := by
  rw [rangeXor_single hM]
  · rw [zext_of_lt _ hj]
    simp [repFlip, Nat.mul_div_cancel _ (by omega : 0 < M), zext]
  · intro t ht0 htM
    by_cases h : j.val * M + t < n
    · rw [zext_of_lt _ h]
      have hmod : (j.val * M + t) % M = t := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htM]
      have ht : t ≠ 0 := by omega
      simp [repFlip, hmod, ht]
    · exact zext_of_ge _ (by omega)

private theorem blockVec_bxor_repFlip {n r M : ℕ} (hM : 1 ≤ M) (hne : ∀ j < r, j * M < n)
    (x : Fin n → Bool) (z : Fin r → Bool) :
    blockVec r M (bxor x (repFlip M z)) = bxor (blockVec r M x) z := by
  funext j
  simp only [blockVec]
  rw [rangeXor_congr (g := fun i => xor (zext x i) (zext (repFlip (n := n) M z) i))
    (fun t _ => zext_bxor x _ _), rangeXor_xor, rangeXor_repFlip hM z j (hne j j.isLt)]
  rfl

/-- **Block-parity averaging:** if each of the `r` length-`M` blocks starts below `n`, then as `x`
ranges over `{0,1}^n` the block-XOR vector is uniform on `{0,1}^r`:
`2 ^ r · ∑_x F (blockVec x) = 2 ^ n · ∑_y F y`. -/
theorem sum_blockVec {n r M : ℕ} (hM : 1 ≤ M) (hne : ∀ j < r, j * M < n)
    (F : (Fin r → Bool) → ℚ) :
    (2 : ℚ) ^ r * ∑ x : Fin n → Bool, F (blockVec r M x) = 2 ^ n * ∑ y : Fin r → Bool, F y := by
  have key : ∀ z : Fin r → Bool, ∑ x : Fin n → Bool, F (blockVec r M x) =
      ∑ x : Fin n → Bool, F (bxor (blockVec r M x) z) := by
    intro z
    rw [← sum_bxor_right (repFlip M z) (fun x => F (blockVec r M x))]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [blockVec_bxor_repFlip hM hne]
  have hcomm : ∀ u v : Fin r → Bool, bxor u v = bxor v u := fun u v => by
    funext i; simp [bxor, Bool.xor_comm]
  calc (2 : ℚ) ^ r * ∑ x : Fin n → Bool, F (blockVec r M x)
      = ∑ _z : Fin r → Bool, ∑ x : Fin n → Bool, F (blockVec r M x) := by simp
    _ = ∑ z : Fin r → Bool, ∑ x : Fin n → Bool, F (bxor (blockVec r M x) z) :=
        Finset.sum_congr rfl (fun z _ => key z)
    _ = ∑ x : Fin n → Bool, ∑ z : Fin r → Bool, F (bxor (blockVec r M x) z) := Finset.sum_comm
    _ = ∑ _x : Fin n → Bool, ∑ y : Fin r → Bool, F y :=
        Finset.sum_congr rfl (fun x _ =>
          (Finset.sum_congr rfl (fun z _ => by rw [hcomm])).trans (sum_bxor_right _ F))
    _ = 2 ^ n * ∑ y : Fin r → Bool, F y := by simp

/-- **Correlation transfer:** for `n ≤ M * r` and nonempty blocks, the correlation of
`x ↦ G (blockVec x)` with `PAR_n` equals the correlation of `G` with `PAR_r`. -/
theorem corr_blockVec {n r M : ℕ} (hM : 1 ≤ M) (hne : ∀ j < r, j * M < n) (hn : n ≤ M * r)
    (G : (Fin r → Bool) → Bool) :
    corr (fun x : Fin n → Bool => G (blockVec r M x)) parityFn = corr G parityFn := by
  unfold corr
  have h := sum_blockVec hM hne (fun y => chi (xor (G y) (parityFn y)))
  have hs : ∑ x : Fin n → Bool, chi (xor (G (blockVec r M x)) (parityFn x)) =
      ∑ x : Fin n → Bool, chi (xor (G (blockVec r M x)) (parityFn (blockVec r M x))) :=
    Finset.sum_congr rfl (fun x _ => by rw [parityFn_eq_parityFn_blocks hn x]; rfl)
  rw [hs, div_eq_div_iff (by positivity) (by positivity)]
  linarith [h]

/-- Kumar's cutoff sum `S(r, k) = ∑_{j < k, j + k odd} C(r, j)`. -/
def cutoffOddSum (r k : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range k).filter (fun j => (j + k) % 2 = 1), r.choose j

/-- Sums of Hamming-weight functions over `{0,1}^r` via binomial coefficients. -/
theorem sum_hw (r : ℕ) (h : ℕ → ℚ) :
    ∑ y : Fin r → Bool, h (boolHammingWeight y) =
      ∑ m ∈ Finset.range (r + 1), (r.choose m : ℚ) * h m := by
  let e : (Fin r → Bool) ≃ Finset (Fin r) :=
    { toFun := fun y => Finset.univ.filter (fun i => y i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun y => by funext i; cases hy : y i <;> simp [hy]
      right_inv := fun s => by ext i; simp }
  rw [show ∑ y : Fin r → Bool, h (boolHammingWeight y) = ∑ s : Finset (Fin r), h s.card from
    Fintype.sum_equiv e _ _ (fun y => rfl), ← Finset.powerset_univ, Finset.sum_powerset_apply_card]
  simp

private theorem neg_one_pow_eq (a : ℕ) : (-1 : ℚ) ^ a = if a % 2 = 1 then -1 else 1 := by
  conv_lhs => rw [← Nat.div_add_mod a 2]
  rw [pow_add, pow_mul]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

private theorem chi_xor_parity (a b : ℕ) :
    chi (xor (decide (a % 2 = 1)) (decide (b % 2 = 1))) = (-1 : ℚ) ^ (b + a) := by
  rw [pow_add, neg_one_pow_eq, neg_one_pow_eq]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb, chi]

private theorem sum_range_eq_of_vanish (g : ℕ → ℚ) {A N : ℕ} (hAN : A ≤ N)
    (h : ∀ m, A ≤ m → m < N → g m = 0) : ∑ m ∈ Finset.range A, g m = ∑ m ∈ Finset.range N, g m :=
  Finset.sum_subset (Finset.range_subset_range.mpr hAN)
    (fun m hm hm' => h m (by simpa using hm') (by simpa using hm))

private theorem sum_cutoff_eq {r k : ℕ} (hr : 1 ≤ r) :
    ∑ m ∈ Finset.range (r + 1), (r.choose m : ℚ) * (if m < k then 1 else (-1) ^ (m + k)) =
      2 * (cutoffOddSum r k : ℚ) := by
  have halt : ∑ m ∈ Finset.range (r + 1), (r.choose m : ℚ) * (-1) ^ (m + k) = 0 := by
    have h := Int.alternating_sum_range_choose_of_ne (n := r) (by omega)
    have h' : ((∑ m ∈ Finset.range (r + 1), ((-1) ^ m * (r.choose m : ℤ)) : ℤ) : ℚ) = 0 := by
      rw [h]; simp
    push_cast at h'
    rw [show ∑ m ∈ Finset.range (r + 1), (r.choose m : ℚ) * (-1) ^ (m + k) =
        (-1) ^ k * ∑ m ∈ Finset.range (r + 1), ((-1) ^ m * (r.choose m : ℚ)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun m _ => by ring)]
    rw [h', mul_zero]
  let g : ℕ → ℚ := fun m => if m < k ∧ (m + k) % 2 = 1 then (r.choose m : ℚ) else 0
  have hsplit : ∀ m, (r.choose m : ℚ) * (if m < k then 1 else (-1) ^ (m + k)) =
      (r.choose m : ℚ) * (-1) ^ (m + k) + 2 * g m := by
    intro m
    simp only [g]
    rw [neg_one_pow_eq]
    by_cases h1 : m < k <;> by_cases h2 : (m + k) % 2 = 1 <;> simp [h1, h2]
    ring
  rw [Finset.sum_congr rfl (fun m _ => hsplit m), Finset.sum_add_distrib, halt, zero_add,
    ← Finset.mul_sum]
  congr 1
  have e1 : ∑ m ∈ Finset.range (r + 1), g m = ∑ m ∈ Finset.range (r + 1 + k), g m :=
    sum_range_eq_of_vanish g (by omega) (fun m h1 _ => by
      simp [g, Nat.choose_eq_zero_of_lt (by omega : r < m)])
  have e2 : (cutoffOddSum r k : ℚ) = ∑ m ∈ Finset.range (r + 1 + k), g m := by
    rw [← sum_range_eq_of_vanish g (by omega : k ≤ r + 1 + k) (fun m h1 _ => by
      simp [g, show ¬ m < k by omega])]
    unfold cutoffOddSum
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mem_range] at hm
    simp [g, hm]
  rw [e1, e2]

/-- **Exact cutoff correlation (`[KUM23-E7]`):** for `1 ≤ r`,
`corr(parityCutoffG k r, PAR_r) = 2^{1-r} · ∑_{j < k, j + k odd} C(r, j)`. -/
theorem corr_parityCutoffG {r k : ℕ} (hr : 1 ≤ r) :
    corr (parityCutoffG k r).eval parityFn = 2 / 2 ^ r * (cutoffOddSum r k : ℚ) := by
  unfold corr
  have hpt : ∀ y : Fin r → Bool, chi (xor ((parityCutoffG k r).eval y) (parityFn y)) =
      (fun m => if m < k then (1 : ℚ) else (-1) ^ (m + k)) (boolHammingWeight y) := by
    intro y
    rw [parityCutoffG_eval, parityFn_eq_decide_hw]
    by_cases h : boolHammingWeight y < k
    · simp [h, chi]
    · simp only [h, ↓reduceIte]
      exact chi_xor_parity k _
  rw [Finset.sum_congr rfl (fun y _ => hpt y),
    sum_hw r (fun m => if m < k then (1 : ℚ) else (-1) ^ (m + k)), sum_cutoff_eq hr]
  ring

/-- `C(r, k - 1) ≤ S(r, k)` for `1 ≤ k` (the `j = k - 1` term). -/
theorem choose_le_cutoffOddSum (r : ℕ) {k : ℕ} (hk : 1 ≤ k) : r.choose (k - 1) ≤ cutoffOddSum r k :=
  Finset.single_le_sum (f := fun j => r.choose j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)

/-- `1 ≤ S(r, k)` whenever `1 ≤ r` and `1 ≤ k`. -/
theorem one_le_cutoffOddSum {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) : 1 ≤ cutoffOddSum r k := by
  have key : ∃ j, j ∈ (Finset.range k).filter (fun j => (j + k) % 2 = 1) ∧ j ≤ r := by
    by_cases h1 : k - 1 ≤ r
    · exact ⟨k - 1, Finset.mem_filter.mpr ⟨by simp; omega, by omega⟩, h1⟩
    · by_cases h2 : (r + k) % 2 = 1
      · exact ⟨r, Finset.mem_filter.mpr ⟨by simp; omega, h2⟩, le_rfl⟩
      · exact ⟨r - 1, Finset.mem_filter.mpr ⟨by simp; omega, by omega⟩, by omega⟩
  obtain ⟨j, hj, hjr⟩ := key
  exact le_trans (Nat.succ_le_of_lt (Nat.choose_pos hjr))
    (Finset.single_le_sum (f := fun j => r.choose j) (fun _ _ => Nat.zero_le _) hj)

/-- The top-block count is at least `1` once `1 ≤ n`. -/
theorem one_le_chunkWidth {n B : ℕ} (hB1 : 1 ≤ B) (hn : 1 ≤ n) (ℓ : ℕ) : 1 ≤ chunkWidth n B ℓ := by
  by_contra h0
  have h := le_pow_mul_chunkWidth (n := n) hB1 ℓ
  rw [show chunkWidth n B ℓ = 0 by omega, Nat.mul_zero] at h
  omega

/-- Every level-`ℓ` block below `chunkWidth n B ℓ` is nonempty (starts below `n`). -/
theorem chunkWidth_blocks_nonempty {n B : ℕ} (hB1 : 1 ≤ B) (ℓ : ℕ) :
    ∀ j < chunkWidth n B ℓ, j * B ^ ℓ < n := by
  intro j hj
  by_contra hcon
  have : chunkWidth n B ℓ ≤ j := (chunkWidth_le_iff hB1 ℓ j).mpr (by rw [Nat.mul_comm]; omega)
  omega

/-- **Exact correlation of the chunked circuit (`[KUM23-E7]`):** with
`r = chunkWidth n B (d - 1)` top blocks,
`corr(C, PAR_n) = 2^{1-r} · ∑_{j < k, j + k odd} C(r, j)`. -/
theorem chunkTreeCircuit_corr {n k B : ℕ} (hB1 : 1 ≤ B) (hB : B ≤ k) {d : ℕ} (hd : 2 ≤ d)
    (hn : 1 ≤ n) :
    corr (chunkTreeCircuit n k B hB d).eval parityFn =
      2 / 2 ^ chunkWidth n B (d - 1) * (cutoffOddSum (chunkWidth n B (d - 1)) k : ℚ) := by
  have hfun : (chunkTreeCircuit n k B hB d).eval = fun x =>
      (parityCutoffG k (chunkWidth n B (d - 1))).eval
        (blockVec (chunkWidth n B (d - 1)) (B ^ (d - 1)) x) :=
    funext (fun x => chunkTreeCircuit_eval hB1 hB hd x)
  rw [hfun, corr_blockVec (Nat.one_le_pow _ _ hB1) (chunkWidth_blocks_nonempty hB1 (d - 1))
    (le_pow_mul_chunkWidth hB1 (d - 1)), corr_parityCutoffG (one_le_chunkWidth hB1 hn (d - 1))]

/-- **Repaired Theorem 55, `M = k` regime (`[KUM23-E7]`: `d ≥ 2`, block-sum size, `k mod 2`
cutoff).** For `1 ≤ k`, `2 ≤ d`, `1 ≤ n`, the chunked circuit `C` (bottom `d - 1` layers of exact
`PAR_k` gates, top `parityCutoffG k r` over `r = ⌈n / k ^ (d - 1)⌉` blocks) is a well-formed
depth-`d` `GC⁰(k)` circuit with at most `(d - 1) · k ^ (d - 2) · r + 1` gates (`r` sub-circuits of
size `≤ (d - 1) · k ^ (d - 2)`, i.e. `O((n / k ^ (d - 1)) · k ^ (d - 1))` for fixed `d`), whose
exact correlation with `PAR_n` is `2^{1-r} · ∑_{j < k, j + k odd} C(r, j)`; in particular it is at
least `2^{1-r} · C(r, k - 1)` and at least `2^{1-r} > 0`. -/
theorem kumar23_thm55_blockParity {n k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (chunkTreeCircuit n k k le_rfl d).WellFormed ∧
      (chunkTreeCircuit n k k le_rfl d).depth = d ∧
      chunkWidth n k (d - 1) = (n + k ^ (d - 1) - 1) / k ^ (d - 1) ∧
      (chunkTreeCircuit n k k le_rfl d).gateCount ≤
        (d - 1) * (k ^ (d - 2) * chunkWidth n k (d - 1)) + 1 ∧
      corr (chunkTreeCircuit n k k le_rfl d).eval parityFn =
        2 / 2 ^ chunkWidth n k (d - 1) * (cutoffOddSum (chunkWidth n k (d - 1)) k : ℚ) ∧
      2 / 2 ^ chunkWidth n k (d - 1) * ((chunkWidth n k (d - 1)).choose (k - 1) : ℚ) ≤
        corr (chunkTreeCircuit n k k le_rfl d).eval parityFn ∧
      2 / 2 ^ chunkWidth n k (d - 1) ≤ corr (chunkTreeCircuit n k k le_rfl d).eval parityFn ∧
      0 < corr (chunkTreeCircuit n k k le_rfl d).eval parityFn := by
  have hcorr := chunkTreeCircuit_corr (d := d) hk (le_rfl : k ≤ k) hd hn
  have hpos : (0 : ℚ) < 2 / 2 ^ chunkWidth n k (d - 1) := by positivity
  have h1 : ((chunkWidth n k (d - 1)).choose (k - 1) : ℚ) ≤
      (cutoffOddSum (chunkWidth n k (d - 1)) k : ℚ) := by
    exact_mod_cast choose_le_cutoffOddSum _ hk
  have h2 : (1 : ℚ) ≤ (cutoffOddSum (chunkWidth n k (d - 1)) k : ℚ) := by
    exact_mod_cast one_le_cutoffOddSum (one_le_chunkWidth hk hn (d - 1)) hk
  refine ⟨chunkTreeCircuit_wellFormed le_rfl hd, chunkTreeCircuit_depth le_rfl (by omega),
    chunkWidth_eq_cdiv hk (d - 1), chunkTreeCircuit_gateCount_le hk le_rfl d, hcorr, ?_, ?_, ?_⟩
  · rw [hcorr]; exact mul_le_mul_of_nonneg_left h1 hpos.le
  · rw [hcorr]; nlinarith
  · rw [hcorr]; nlinarith

/-- **`k = 1` sanity instance:** `corr(OR_r, PAR_r) = 2^{1-r}` for `1 ≤ r` (the `G(1)` cutoff gate
is exactly `OR_r`). -/
theorem corr_or_parity {r : ℕ} (hr : 1 ≤ r) : corr (orGKGate r 1 le_rfl).eval parityFn = 2 / 2 ^ r := by
  have h : (orGKGate r 1 le_rfl).eval = (parityCutoffG 1 r).eval := by
    funext y
    rw [parityCutoffG_eval, parityFn_eq_decide_hw]
    show (List.finRange r).any y = _
    by_cases h0 : boolHammingWeight y < 1
    · have hall : ∀ i, y i = false := by
        intro i
        by_contra hi
        have hc : 0 < (Finset.univ.filter (fun i : Fin r => y i = true)).card :=
          Finset.card_pos.mpr ⟨i, by simpa using hi⟩
        have : 1 ≤ boolHammingWeight y := hc
        omega
      have hw0 : boolHammingWeight y = 0 := by omega
      simp [hw0, hall]
    · have hc : 0 < (Finset.univ.filter (fun i : Fin r => y i = true)).card := by
        have : 1 ≤ boolHammingWeight y := by omega
        exact this
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hc
      simp only [h0, ↓reduceIte]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simpa using ⟨i, hi⟩
  rw [h, corr_parityCutoffG hr]
  simp [cutoffOddSum, Finset.sum_filter]

/-! ## Section 5: Parallel Block Composition and the General Theorem 54 Construction -/

/-- Relabels a wire of an `m`-variable layered circuit as a wire of block `j` of an `n`-variable
circuit: literal `x_t` becomes `x_{j m + t}` (the constant `neg` past `n`, matching zero
extension), and previous-layer gate `idx` becomes `j * pw + idx`. -/
def blockWire (n m j pw : ℕ) : LayerWire m → LayerWire n
  | .const b => .const b
  | .lit l =>
      if h : j * m + l.var.val < n then .lit ⟨⟨j * m + l.var.val, h⟩, l.neg⟩ else .const l.neg
  | .prev idx => .prev (j * pw + idx)

/-- Relabels a layered gate as a gate of block `j` (previous-layer width `pw` per block). -/
def blockNode {m k : ℕ} (n j pw : ℕ) (g : LayeredGNode m k) : LayeredGNode n k where
  inputs := g.inputs.map (blockWire n m j pw)
  gate := g.gate.castLen (List.length_map _).symm

/-- Side-by-side composition of `c` relabeled copies of the layers of an `m`-variable circuit. -/
def blockLayers {m k : ℕ} (n c : ℕ) :
    List (List (LayeredGNode m k)) → ℕ → List (List (LayeredGNode n k))
  | [], _ => []
  | L :: rest, pw =>
      ((List.range c).flatMap (fun j => L.map (blockNode n j pw))) :: blockLayers n c rest L.length

/-- Top gate of the block composition: exact `PAR_c` (`c ≤ k`) over the `c` block outputs. -/
def blockTop {m k : ℕ} (n c : ℕ) (hc : c ≤ k) (D : LayeredGC0 m k) : LayeredGNode n k where
  inputs := (List.range c).map (fun j => blockWire n m j (D.layers.getLastD []).length D.output)
  gate := (parityExactGKGate c k hc).castLen (by simp)

/-- **Block composition:** `c ≤ k` relabeled copies of `D` on the consecutive blocks
`[j m, j m + m)` of the `n` inputs, joined by one exact `PAR_c` gate. -/
def blockComposeCircuit {m k : ℕ} (n c : ℕ) (hc : c ≤ k) (D : LayeredGC0 m k) : LayeredGC0 n k where
  layers := blockLayers n c D.layers 0 ++ [[blockTop n c hc D]]
  output := .prev 0

/-- Block-`j` restriction of the zero-extended input: `t ↦ x_{j m + t}`. -/
def blockInput {n : ℕ} (m j : ℕ) (x : Fin n → Bool) : Fin m → Bool := fun t => zext x (j * m + t.val)

private theorem length_flatMap_range_const {α : Type} (P : ℕ → List α) (pw : ℕ)
    (hP : ∀ j, (P j).length = pw) : ∀ c, ((List.range c).flatMap P).length = c * pw
  | 0 => by simp
  | c + 1 => by
      rw [List.range_succ, List.flatMap_append, List.length_append,
        length_flatMap_range_const P pw hP c]
      simp [hP, Nat.succ_mul]

private theorem getD_flatMap_range (P : ℕ → List Bool) (pw : ℕ) (hP : ∀ j, (P j).length = pw) :
    ∀ c j idx, j < c → idx < pw →
      ((List.range c).flatMap P).getD (j * pw + idx) false = (P j).getD idx false
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | c + 1, j, idx, hj, hidx => by
      rw [List.range_succ, List.flatMap_append]
      have hlen := length_flatMap_range_const P pw hP c
      rcases Nat.lt_or_ge j c with hjc | hjc
      · have hm : (j + 1) * pw ≤ c * pw := Nat.mul_le_mul_right pw hjc
        rw [Nat.succ_mul] at hm
        rw [List.getD_append _ _ _ _ (by omega)]
        exact getD_flatMap_range P pw hP c j idx hjc hidx
      · have hj' : j = c := by omega
        subst hj'
        rw [List.getD_append_right _ _ _ _ (by omega)]
        simp [hlen]

private theorem flatMap_range_congr {β : Type} {f g : ℕ → List β} :
    ∀ c, (∀ j < c, f j = g j) → (List.range c).flatMap f = (List.range c).flatMap g
  | 0, _ => rfl
  | c + 1, h => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_append,
        flatMap_range_congr c (fun j hj => h j (by omega))]
      simp [h c (by omega)]

private theorem blockWire_eval {n m c pw : ℕ} (x : Fin n → Bool) (P : ℕ → List Bool)
    (hP : ∀ j, (P j).length = pw) {j : ℕ} (hj : j < c) (w : LayerWire m)
    (hw : ∀ idx, w = .prev idx → idx < pw) :
    (blockWire n m j pw w).eval x ((List.range c).flatMap P) = w.eval (blockInput m j x) (P j) := by
  rcases w with b | l | idx
  · rfl
  · by_cases h : j * m + l.var.val < n <;> simp [blockWire, h, LayerWire.eval, Lit.eval, blockInput, zext]
  · exact getD_flatMap_range P pw hP c j idx hj (hw idx rfl)

private theorem blockNode_eval {n m k c pw : ℕ} (x : Fin n → Bool) (P : ℕ → List Bool)
    (hP : ∀ j, (P j).length = pw) {j : ℕ} (hj : j < c) (g : LayeredGNode m k)
    (hg : g.valid pw = true) :
    (blockNode n j pw g).eval x ((List.range c).flatMap P) = g.eval (blockInput m j x) (P j) := by
  unfold LayeredGNode.eval blockNode
  dsimp only
  rw [GKGate.castLen_eval]
  congr 1
  funext t
  simp only [List.getElem_map]
  refine blockWire_eval x P hP hj _ (fun idx hidx => ?_)
  have h0 := List.all_eq_true.mp hg _ (List.getElem_mem t.isLt)
  rw [hidx] at h0
  simpa using h0

private theorem blockLayers_eval {n m k c : ℕ} (x : Fin n → Bool) :
    ∀ (layers : List (List (LayeredGNode m k))) (pw : ℕ) (P : ℕ → List Bool),
      (∀ j, (P j).length = pw) → LayeredGC0.layersValid layers pw →
      LayeredGC0.evalLayers x (blockLayers n c layers pw) ((List.range c).flatMap P) =
        (List.range c).flatMap (fun j => LayeredGC0.evalLayers (blockInput m j x) layers (P j))
  | [], _, _, _, _ => rfl
  | L :: rest, pw, P, hP, hv => by
      simp only [blockLayers, LayeredGC0.evalLayers]
      have hlayer : ((List.range c).flatMap (fun j => L.map (blockNode n j pw))).map
          (fun g => g.eval x ((List.range c).flatMap P)) =
          (List.range c).flatMap (fun j => L.map (fun g => g.eval (blockInput m j x) (P j))) := by
        rw [List.map_flatMap]
        refine flatMap_range_congr c (fun j hj => ?_)
        rw [List.map_map]
        exact List.map_congr_left (fun g hg => blockNode_eval x P hP hj g (hv.1 g hg))
      rw [hlayer]
      exact blockLayers_eval x rest L.length _ (fun j => by simp) hv.2

private theorem evalLayers_length {n k : ℕ} (x : Fin n → Bool) :
    ∀ (layers : List (List (LayeredGNode n k))) (L0 : List (LayeredGNode n k)) (P : List Bool),
      P.length = L0.length →
      (LayeredGC0.evalLayers x layers P).length = (layers.getLastD L0).length
  | [], _, _, h => h
  | L :: rest, _, P, _ => by
      simp only [LayeredGC0.evalLayers, List.getLastD_cons]
      exact evalLayers_length x rest L _ (by simp)

/-- **Semantics of block composition:** if `D` computes `PAR_m` and `n ≤ m * c`, then the block
composition computes `PAR_n`. -/
theorem blockComposeCircuit_eval {m k c n : ℕ} (hc : c ≤ k) (D : LayeredGC0 m k)
    (hwf : D.WellFormed) (hD : ∀ y, D.eval y = parityFn y) (hn : n ≤ m * c) (x : Fin n → Bool) :
    (blockComposeCircuit n c hc D).eval x = parityFn x := by
  unfold LayeredGC0.eval blockComposeCircuit
  dsimp only
  have h0 : (List.range c).flatMap (fun _ : ℕ => ([] : List Bool)) = [] :=
    flatMap_eq_nil_of _ _ (fun _ _ => rfl)
  have hb := blockLayers_eval (c := c) x D.layers 0 (fun _ => []) (fun _ => rfl) hwf.1
  rw [h0] at hb
  rw [evalLayers_append, hb]
  simp only [LayeredGC0.evalLayers, List.map_cons, List.map_nil, LayerWire.eval,
    List.getD_cons_zero]
  unfold LayeredGNode.eval blockTop
  dsimp only
  rw [GKGate.castLen_eval, parityExactGKGate_eval, parityFn_eq_parityFn_blocks hn x]
  congr 1
  funext t
  simp only [List.getElem_map, List.getElem_range]
  rw [blockWire_eval x _ (fun j => evalLayers_length _ D.layers [] [] rfl) t.isLt D.output
    (fun idx hidx => by have h := hwf.2; rw [hidx] at h; exact h)]
  change D.eval (blockInput m t x) = _
  rw [hD, parityFn_eq_rangeXor,
    rangeXor_congr (g := fun i => zext x (t.val * m + i)) (fun i hi => by rw [zext_of_lt _ (by omega)]; rfl),
    rangeXor_shift, Nat.add_zero]

private theorem blockLayer_length {m k : ℕ} (n c pw : ℕ) (L : List (LayeredGNode m k)) :
    ((List.range c).flatMap (fun j => L.map (blockNode n j pw))).length = c * L.length :=
  length_flatMap_range_const _ _ (fun _ => List.length_map _) c

private theorem blockLayers_valid {m k : ℕ} (n c : ℕ) (R : List (List (LayeredGNode n k))) :
    ∀ (layers : List (List (LayeredGNode m k))) (pw : ℕ) (L0 : List (LayeredGNode m k)),
      L0.length = pw → LayeredGC0.layersValid layers pw →
      LayeredGC0.layersValid R (c * (layers.getLastD L0).length) →
      LayeredGC0.layersValid (blockLayers n c layers pw ++ R) (c * pw)
  | [], pw, L0, hL0, _, hR => by simpa [blockLayers, ← hL0] using hR
  | L :: rest, pw, L0, hL0, hv, hR => by
      simp only [blockLayers, List.cons_append]
      refine ⟨fun g hg => ?_, ?_⟩
      · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hg
        obtain ⟨j, hj, g0, hg0, rfl⟩ := hg
        unfold LayeredGNode.valid blockNode
        rw [List.all_eq_true]
        intro w hw
        simp only [List.mem_map] at hw
        obtain ⟨w0, hw0, rfl⟩ := hw
        have h0 := List.all_eq_true.mp (hv.1 g0 hg0) w0 hw0
        rcases w0 with b | l | idx
        · rfl
        · by_cases h : j * m + l.var.val < n <;> simp [blockWire, h]
        · simp only [blockWire, decide_eq_true_eq] at h0 ⊢
          have hm : (j + 1) * pw ≤ c * pw := Nat.mul_le_mul_right pw hj
          rw [Nat.succ_mul] at hm
          omega
      · rw [blockLayer_length]
        rw [List.getLastD_cons] at hR
        exact blockLayers_valid n c R rest L.length L rfl hv.2 hR

/-- Block composition of a well-formed circuit is well formed. -/
theorem blockComposeCircuit_wellFormed {m k : ℕ} (n c : ℕ) (hc : c ≤ k) (D : LayeredGC0 m k)
    (hwf : D.WellFormed) : (blockComposeCircuit n c hc D).WellFormed := by
  refine ⟨?_, by simp [blockComposeCircuit]⟩
  have htop : (blockTop n c hc D).valid (c * (D.layers.getLastD []).length) = true := by
    unfold LayeredGNode.valid blockTop
    rw [List.all_eq_true]
    intro w hw
    simp only [List.mem_map, List.mem_range] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    have h2 := hwf.2
    rcases ho : D.output with b | l | idx
    · rfl
    · by_cases h : j * m + l.var.val < n <;> simp [blockWire, h]
    · rw [ho] at h2
      simp only [blockWire, decide_eq_true_eq]
      have hm : (j + 1) * (D.layers.getLastD []).length ≤ c * (D.layers.getLastD []).length :=
        Nat.mul_le_mul_right _ hj
      rw [Nat.succ_mul] at hm
      simp only at h2
      omega
  have h := blockLayers_valid n c [[blockTop n c hc D]] D.layers 0 [] rfl hwf.1
    ⟨fun g hg => by rw [List.mem_singleton] at hg; subst hg; exact htop, trivial⟩
  rwa [Nat.mul_zero] at h

private theorem blockLayers_length {m k : ℕ} (n c : ℕ) :
    ∀ (layers : List (List (LayeredGNode m k))) (pw : ℕ),
      (blockLayers n c layers pw).length = layers.length
  | [], _ => rfl
  | _ :: rest, _ => by simp [blockLayers, blockLayers_length n c rest]

private theorem blockLayers_gateCount {m k : ℕ} (n c : ℕ) :
    ∀ (layers : List (List (LayeredGNode m k))) (pw : ℕ),
      ((blockLayers n c layers pw).map List.length).sum = c * (layers.map List.length).sum
  | [], _ => by simp [blockLayers]
  | L :: rest, pw => by
      simp only [blockLayers, List.map_cons, List.sum_cons, blockLayer_length,
        blockLayers_gateCount n c rest, Nat.mul_add]

/-- Block composition adds exactly one layer. -/
theorem blockComposeCircuit_depth {m k : ℕ} (n c : ℕ) (hc : c ≤ k) (D : LayeredGC0 m k) :
    (blockComposeCircuit n c hc D).depth = D.depth + 1 := by
  simp [blockComposeCircuit, LayeredGC0.depth, blockLayers_length]

/-- Block composition has exactly `c · size(D) + 1` gates. -/
theorem blockComposeCircuit_gateCount {m k : ℕ} (n c : ℕ) (hc : c ≤ k) (D : LayeredGC0 m k) :
    (blockComposeCircuit n c hc D).gateCount = c * D.gateCount + 1 := by
  simp [blockComposeCircuit, LayeredGC0.gateCount, blockLayers_gateCount]

/-- **Repaired Theorem 54, general regime (`[KUM23-E6]`: `1 ≤ k`; honest exponent `1/(d-2)`).**
For `1 ≤ k`, `3 ≤ d`, `2 ≤ b` and `n ≤ k · b ^ (d - 2)`, there is a well-formed depth-`d`
`GC⁰(k)` circuit computing `PAR_n` exactly with at most
`k · (d - 1) · (2 · b ^ (d - 3) · 2 ^ b + 1) + 1` gates: a top `PAR_k` gate over `k` blocks, each
block an `AC⁰_{d-1}` parity circuit (`parity_ac0_exact_upper_bound`) embedded into `GC⁰(k)`.
Taking `b ≈ (n / k)^{1/(d-2)}` gives size `k · 2^{O((n/k)^{1/(d-2)})}`; Kumar's sharper exponent
`1/(d-1)` additionally needs the Lemma-30 top-two-layer merge, which is scoped out here. Any such
circuit still has `≥ n` literal input wires (`litWireCount_ge_of_computes_parity`). -/
theorem kumar23_thm54_general {n k d b : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (hb : 2 ≤ b)
    (hn : n ≤ k * b ^ (d - 2)) :
    ∃ C : LayeredGC0 n k, C.WellFormed ∧ C.depth = d ∧
      C.gateCount ≤ k * ((d - 1) * (2 * b ^ (d - 3) * 2 ^ b + 1)) + 1 ∧
      n ≤ litWireCount C ∧ ∀ x, C.eval x = parityFn x := by
  obtain ⟨A, hAwf, hAdep, hAsize, hAeval⟩ :=
    PNP.Hastad14OptimalParityCorrelationTheorem.parity_ac0_exact_upper_bound
      (n := b ^ (d - 2)) (d := d - 1) (b := b) (by omega) hb
      (by rw [show d - 1 - 1 = d - 2 by omega])
  rw [show d - 1 - 2 = d - 3 by omega] at hAsize
  have hGwf := ac0DagToGC0Dag_wellFormed (k := k) hk A hAwf
  have hGdep : (ac0DagToGC0Dag (k := k) hk A).depth ≤ d - 1 := by
    rw [ac0DagToGC0Dag_depth]; exact hAdep
  have hDwf := GC0Dag.toLayered_wellFormed hk _ hGwf hGdep
  have hDeval : ∀ y, ((ac0DagToGC0Dag (k := k) hk A).toLayered hk (d - 1)).eval y = parityFn y :=
    fun y => by rw [GC0Dag.toLayered_eval hk _ hGwf hGdep, ac0DagToGC0Dag_eval, hAeval]
  have hev := blockComposeCircuit_eval (n := n) le_rfl _ hDwf hDeval (by rw [Nat.mul_comm]; exact hn)
  refine ⟨_, blockComposeCircuit_wellFormed n k le_rfl _ hDwf, ?_, ?_,
    litWireCount_ge_of_computes_parity _ hev, hev⟩
  · rw [blockComposeCircuit_depth, GC0Dag.toLayered_depth]; omega
  · rw [blockComposeCircuit_gateCount, GC0Dag.toLayered_gateCount, ac0DagToGC0Dag_gateCount]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hAsize)) 1

/-! ## Section 6: Finset Form of the Block Structure (`(A)`) -/

/-- Index set of level-`ℓ` block `j`: `{i : Fin n | j B^ℓ ≤ i < j B^ℓ + B^ℓ}`. -/
def blockSet (n B ℓ j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => j * B ^ ℓ ≤ i.val ∧ i.val < j * B ^ ℓ + B ^ ℓ)

private theorem rangeXor_window (f : ℕ → Bool) (a L N : ℕ) (hf : ∀ i, N ≤ i → f i = false) :
    rangeXor (fun i => decide (a ≤ i ∧ i < a + L) && f i) 0 N = rangeXor f a L := by
  set h : ℕ → Bool := fun i => decide (a ≤ i ∧ i < a + L) && f i with hh
  have hz : ∀ i, N ≤ i → h i = false := fun i hi => by simp [hh, hf i hi]
  have e1 : rangeXor h 0 N = rangeXor h 0 (a + L + N) :=
    (rangeXor_extend (by omega) (fun t ht _ => hz _ (by omega))).symm
  rw [e1, rangeXor_add, rangeXor_add,
    rangeXor_eq_false (f := h) (a := 0) (L := a) (fun t ht => by simp [hh]; omega),
    rangeXor_eq_false (f := h) (a := 0 + (a + L)) (L := N) (fun t ht => by simp [hh]),
    Nat.zero_add]
  simp only [Bool.false_xor, Bool.xor_false]
  exact rangeXor_congr (fun t ht => by simp [hh]; omega)

/-- Each level-`ℓ` block value is the parity of `x` on the block index set. -/
theorem blockVal_eq_parityOn {n : ℕ} (x : Fin n → Bool) (B ℓ j : ℕ) :
    blockVal x B ℓ j = parityOn (blockSet n B ℓ j) x := by
  rw [parityOn_eq_rangeXor, blockVal]
  rw [← rangeXor_window (zext x) (j * B ^ ℓ) (B ^ ℓ) n (fun i hi => zext_of_ge x hi)]
  apply rangeXor_congr
  intro t _
  simp only [Nat.zero_add]
  by_cases ht : t < n <;> simp [ht, blockSet, zext]

/-- Distinct blocks are disjoint. -/
theorem blockSet_disjoint (n B ℓ : ℕ) {j j' : ℕ} (hjj : j ≠ j') :
    Disjoint (blockSet n B ℓ j) (blockSet n B ℓ j') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
  rcases Nat.lt_or_gt_of_ne hjj with h | h
  · have hm : (j + 1) * B ^ ℓ ≤ j' * B ^ ℓ := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at hm
    omega
  · have hm : (j' + 1) * B ^ ℓ ≤ j * B ^ ℓ := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at hm
    omega

/-- Every block below `chunkWidth n B ℓ` is nonempty. -/
theorem blockSet_nonempty {n B : ℕ} (hB1 : 1 ≤ B) (ℓ : ℕ) {j : ℕ} (hj : j < chunkWidth n B ℓ) :
    (blockSet n B ℓ j).Nonempty := by
  have hlt := chunkWidth_blocks_nonempty hB1 ℓ j hj
  have hp : 1 ≤ B ^ ℓ := Nat.one_le_pow _ _ hB1
  exact ⟨⟨j * B ^ ℓ, hlt⟩, by simp [blockSet]; omega⟩

/-- The blocks `j < chunkWidth n B ℓ` cover all `n` variables. -/
theorem exists_blockSet_mem {n B : ℕ} (hB1 : 1 ≤ B) (ℓ : ℕ) (i : Fin n) :
    ∃ j < chunkWidth n B ℓ, i ∈ blockSet n B ℓ j := by
  have hp : 0 < B ^ ℓ := Nat.pos_of_ne_zero (by have := Nat.one_le_pow ℓ B hB1; omega)
  refine ⟨i.val / B ^ ℓ, ?_, ?_⟩
  · by_contra hcon
    have h1 := (chunkWidth_le_iff (n := n) hB1 ℓ (i.val / B ^ ℓ)).mp (by omega)
    have h2 := Nat.mul_div_le i.val (B ^ ℓ)
    omega
  · have h1 := Nat.div_add_mod i.val (B ^ ℓ)
    have h2 := Nat.mod_lt i.val hp
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize i.val / B ^ ℓ = q at *
    generalize i.val % B ^ ℓ = s at *
    rw [Nat.mul_comm] at h1
    omega

/-- **Chunked parity layering (`(A)`):** for `2 ≤ d`, the bottom `d - 1` layers of the chunked
circuit output exactly the parities of the `r = chunkWidth n B (d - 1)` index sets
`blockSet n B (d - 1) j` (`j < r`), which are pairwise disjoint, nonempty, and cover all `n`
variables. -/
theorem kumar23_chunkLayering_blocks {n k B : ℕ} (hB1 : 1 ≤ B) (hB : B ≤ k) {d : ℕ} (hd : 2 ≤ d)
    (x : Fin n → Bool) :
    LayeredGC0.evalLayers x (chunkLayers n k B hB 0 (d - 1)) [] =
        (List.range (chunkWidth n B (d - 1))).map (fun j => parityOn (blockSet n B (d - 1) j) x) ∧
      (∀ j j', j ≠ j' → Disjoint (blockSet n B (d - 1) j) (blockSet n B (d - 1) j')) ∧
      (∀ j < chunkWidth n B (d - 1), (blockSet n B (d - 1) j).Nonempty) ∧
      (∀ i : Fin n, ∃ j < chunkWidth n B (d - 1), i ∈ blockSet n B (d - 1) j) := by
  refine ⟨?_, fun j j' h => blockSet_disjoint n B (d - 1) h, fun j hj => blockSet_nonempty hB1 _ hj,
    exists_blockSet_mem hB1 _⟩
  rw [chunkLayers_eval_blocks hB1 hB hd]
  exact List.map_congr_left (fun j _ => blockVal_eq_parityOn x B (d - 1) j)

end PNP.Kumar23BlockParityTightnessCore

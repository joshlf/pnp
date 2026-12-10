/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TR23203LogRankRefutationXOR
import PNP.DeterministicQueryLiftingCore
import PNP.UnconditionalXORToPDTAtlas
import PNP.BinaryMachine
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Complete-Binary-Tree Folding Counterexamples & Barriers (`HHLO '24`, Sec. 4)

This module formalizes Section 4 (ECCC Section 3) and the Section 5 / barrier connections of
Hatami, Hosseini, Lovett, and Ostuni, *Refuting Approaches to the Log-Rank Conjecture for XOR
Functions*, ICALP 2024 (`https://doi.org/10.4230/LIPIcs.ICALP.2024.82`), arXiv:2312.09400v2
(`https://doi.org/10.48550/arXiv.2312.09400`), ECCC `TR23-203`
(`https://eccc.weizmann.ac.il/report/2023/203/`):

1. **Complete Binary Decision Tree `T_d` on `n = 2^d - 1` Bits (`d ≥ 1`):**
   - Indexes internal nodes via 1-based binary heap prefixes `heapPrefix`, constructs the
     explicit decision tree `fullTreeDT` and Boolean function `fullTreeFn`, and proves exact
     complexity bounds `HasDTDepth ≤ d`, `HasPDTDepth ≤ d`, and `HasCCCost ≤ 2d`.
   - Expands `boolSign ℚ (fullTreeFn hd)` into leaf indicators and executes sibling-leaf
     cancellation algebraically, giving exact Fourier support `S` indexed bijectively by
     `(bInit, U) : (Fin (d - 1) → Bool) × Finset (Fin (d - 1))` with `|S| = 2^{2d-2}`.
2. **Repaired `Claim 3.2 / 4.2` & Unconditional `Theorem 1.6 / 3.1 / 4.1` (`∀ d ≥ 1, k ≥ 1`):**
   - Defines lowest-common-ancestor divergence depth `lcaDepth b₁ b₂ < d - 1` (`0 ≤ l ≤ d - 2`),
     proving `|(S + γ₁) ∩ (S + γ₂)| ≤ 2^{l+2}` (contrapositively forcing `l ≥ k` whenever
     `|(S + γ₁) ∩ (S + γ₂)| ≥ 2^{k+2}`).
   - Replaces conditional division on `N(γ₁) ≠ N(γ₂)` (which degenerates at `d = 1`, where
     `N(γ₁) = N(γ₂)` everywhere) with an unconditional `Finset.card` partition `badSame ∪ badDiff`,
     proving `|(S + γ₁) ∩ (S + γ₂) ≥ 2^{k+2}| · 2^k · 2^{d-1} ≤ (2^{d-1} + 2^k) · |S|^2`
     (hence `Pr ≤ 2^{-k} + 2^{1-d}` in `ℚ` and `ℝ` for every `d ≥ 1` and `k ≥ 1`).
3. **Root-Variable Elimination Contrast, `BinaryMachine.Program` Compiler, & Barrier Synthesis:**
   - Proves that querying/restricting the root variable `e₀` of `fullTreeFn` collapses Fourier
     sparsity by at least half (`≤ 2^{2d-3}`), contrasting Section 3's greedy-folding obstruction.
   - Compiles arbitrary `QueryDT n Bool` trees into explicit `PNP.BinaryMachine.Program` tables
     with verified `BinaryMachine.evaluate` and `Turing.TM0.step` transition soundness,
     instantiated for both `fullTreeFn` and `TR23203LogRankRefutationXOR.subspaceAddrFn`.
   - Synthesizes the `HHLO '24` separations with `UnconditionalXORToPDTAtlas`,
     `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and
     `GrandBarrierSynthesis`, isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     exclusively to the final incompleteness capstone.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TR23203FoldingTreeCounterexamples

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth HasDTDepth HasCCCost)
open PNP.XORCommFourierSparsityCore
open PNP.HHLAffineSubspaceFourierCore
open PNP.TR23203LogRankRefutationXOR
open PNP.UnconditionalXORToPDTAtlas

section
open Classical

/-! ## Section 1: Heap-Indexed Complete Binary Tree Coordinates (`n = 2^d - 1`) -/

/-- One-based binary heap index along branch prefix bits `b 0, ..., b (t - 1)`. -/
def heapPrefix {d : Nat} (b : Fin d → Bool) : Nat → Nat
  | 0 => 1
  | t + 1 => 2 * heapPrefix b t + if h : t < d then (if b ⟨t, h⟩ then 1 else 0) else 0

/-- Exact level bounds `2^t ≤ heapPrefix b t < 2^(t + 1)` for every `t`. -/
theorem heapPrefix_bounds {d : Nat} (b : Fin d → Bool) (t : Nat) :
    2 ^ t ≤ heapPrefix b t ∧ heapPrefix b t < 2 ^ (t + 1) := by
  induction t with
  | zero =>
      dsimp only [heapPrefix]
      norm_num
  | succ t ih =>
      dsimp only [heapPrefix]
      have hpow1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ, mul_comm]
      have hpow2 : 2 ^ (t + 1 + 1) = 2 * 2 ^ (t + 1) := by rw [pow_succ, mul_comm]
      split_ifs <;> omega

/-- Zero-based internal-node coordinate `nodeAt b t : Fin (2^d - 1)` at depth `t : Fin d`. -/
def nodeAt {d : Nat} (b : Fin d → Bool) (t : Fin d) : Fin (2 ^ d - 1) :=
  ⟨heapPrefix b t.1 - 1, by
    have hbd := heapPrefix_bounds b t.1
    have hpow : 2 ^ (t.1 + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) t.isLt
    have hpos : 1 ≤ heapPrefix b t.1 := le_trans (Nat.one_le_pow t.1 2 (by norm_num)) hbd.1
    omega⟩

/-- Two heap indices match iff they occur at the same depth and share identical branch prefixes. -/
theorem heapPrefix_eq_iff {d : Nat} (b₁ b₂ : Fin d → Bool) {t₁ t₂ : Nat}
    (ht₁ : t₁ ≤ d) (_ht₂ : t₂ ≤ d) :
    heapPrefix b₁ t₁ = heapPrefix b₂ t₂ ↔
      t₁ = t₂ ∧ ∀ r : Fin d, r.1 < t₁ → b₁ r = b₂ r := by
  constructor
  · intro heq
    have hbd₁ := heapPrefix_bounds b₁ t₁
    have hbd₂ := heapPrefix_bounds b₂ t₂
    have hteq : t₁ = t₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : 2 ^ (t₁ + 1) ≤ 2 ^ t₂ := Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · have hp : 2 ^ (t₂ + 1) ≤ 2 ^ t₁ := Nat.pow_le_pow_right (by norm_num) hgt
        omega
    rcases hteq with rfl
    refine ⟨rfl, ?_⟩
    clear hbd₁ hbd₂
    induction t₁ with
    | zero => intro r hr; omega
    | succ t ih =>
        dsimp only [heapPrefix] at heq
        have ht' : t < d := ht₁
        simp only [ht', ↓reduceDIte] at heq
        have hprev : heapPrefix b₁ t = heapPrefix b₂ t := by
          split_ifs at heq <;> omega
        have hbit : b₁ ⟨t, ht'⟩ = b₂ ⟨t, ht'⟩ := by
          by_cases h1 : b₁ ⟨t, ht'⟩ <;> by_cases h2 : b₂ ⟨t, ht'⟩ <;> simp_all
        intro r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heqr
        · exact ih (Nat.le_of_lt ht') (Nat.le_of_lt ht') hprev r hlt
        · have hreq : r = ⟨t, ht'⟩ := Fin.ext heqr
          subst hreq
          exact hbit
  · rintro ⟨rfl, hpre⟩
    clear _ht₂
    induction t₁ with
    | zero => rfl
    | succ t ih =>
        dsimp only [heapPrefix]
        have hlt : t < d := ht₁
        simp only [hlt, ↓reduceDIte]
        have hpre' : ∀ r : Fin d, r.1 < t → b₁ r = b₂ r :=
          fun r hr => hpre r (Nat.lt_succ_of_lt hr)
        rw [ih (Nat.le_of_lt hlt) hpre', hpre ⟨t, hlt⟩ (Nat.lt_succ_self t)]

/-- Two internal nodes `nodeAt b₁ t₁` and `nodeAt b₂ t₂` coincide iff `t₁ = t₂` and
`b₁, b₂` agree strictly above depth `t₁`. -/
theorem nodeAt_eq_iff {d : Nat} (b₁ b₂ : Fin d → Bool) (t₁ t₂ : Fin d) :
    nodeAt b₁ t₁ = nodeAt b₂ t₂ ↔
      t₁ = t₂ ∧ ∀ r : Fin d, r.1 < t₁.1 → b₁ r = b₂ r := by
  have h1 : 1 ≤ heapPrefix b₁ t₁.1 :=
    le_trans (Nat.one_le_pow t₁.1 2 (by norm_num)) (heapPrefix_bounds b₁ t₁.1).1
  have h2 : 1 ≤ heapPrefix b₂ t₂.1 :=
    le_trans (Nat.one_le_pow t₂.1 2 (by norm_num)) (heapPrefix_bounds b₂ t₂.1).1
  have hv : nodeAt b₁ t₁ = nodeAt b₂ t₂ ↔ heapPrefix b₁ t₁.1 = heapPrefix b₂ t₂.1 := by
    constructor
    · intro h
      have := congrArg Fin.val h
      dsimp only [nodeAt] at this
      omega
    · intro h
      apply Fin.ext
      dsimp only [nodeAt]
      omega
  rw [hv, heapPrefix_eq_iff b₁ b₂ (Nat.le_of_lt t₁.isLt) (Nat.le_of_lt t₂.isLt)]
  constructor
  · rintro ⟨ht, hpre⟩
    exact ⟨Fin.ext ht, hpre⟩
  · rintro ⟨rfl, hpre⟩
    exact ⟨rfl, hpre⟩

/-- Along any fixed path `b`, depth-to-coordinate mapping `nodeAt b` is injective. -/
theorem nodeAt_injective_depth {d : Nat} (b : Fin d → Bool) : Function.Injective (nodeAt b) := by
  intro t₁ t₂ h
  exact ((nodeAt_eq_iff b b t₁ t₂).mp h).1

/-- `nodeAt b t` depends only on coordinates strictly preceding `t`. -/
theorem nodeAt_depends_only_lt {d : Nat} {b₁ b₂ : Fin d → Bool} {t : Fin d}
    (hpre : ∀ r : Fin d, r.1 < t.1 → b₁ r = b₂ r) :
    nodeAt b₁ t = nodeAt b₂ t :=
  (nodeAt_eq_iff b₁ b₂ t t).mpr ⟨rfl, hpre⟩

/-- Extend `(b : Fin (d - 1) → Bool)` with a final query outcome `last : Bool` to `Fin d → Bool`. -/
def padLast {d : Nat} (_hd : 1 ≤ d) (b : Fin (d - 1) → Bool) (last : Bool) : Fin d → Bool :=
  fun r => if hr : r.1 < d - 1 then b ⟨r.1, hr⟩ else last

/-- Split `Fin d → Bool` equivalently into prefix bits `Fin (d - 1) → Bool` and final bit `Bool`. -/
def initLastEquiv {d : Nat} (hd : 1 ≤ d) : ((Fin (d - 1) → Bool) × Bool) ≃ (Fin d → Bool) where
  toFun p := padLast hd p.1 p.2
  invFun b := (fun r => b ⟨r.1, by omega⟩, b ⟨d - 1, by omega⟩)
  left_inv p := by
    rcases p with ⟨b, last⟩
    refine Prod.ext ?_ ?_
    · funext r
      have hr : r.1 < d - 1 := r.isLt
      simp [padLast, hr]
    · simp [padLast]
  right_inv b := by
    funext r
    dsimp only [padLast]
    by_cases hr : r.1 < d - 1
    · simp [hr]
    · have hrlt : r.1 < d := r.isLt
      have hval : r.1 = d - 1 := by omega
      have hlast : r = ⟨d - 1, by omega⟩ := Fin.ext hval
      simp [hlast]

/-- Internal node along `b : Fin (d - 1) → Bool` at depth `t : Fin d`, independent of the last bit. -/
def initNodeAt {d : Nat} (hd : 1 ≤ d) (b : Fin (d - 1) → Bool) (t : Fin d) : Fin (2 ^ d - 1) :=
  nodeAt (padLast hd b false) t

/-- Extending `b` by any final bit preserves every internal node on the path. -/
theorem nodeAt_padLast {d : Nat} (hd : 1 ≤ d) (b : Fin (d - 1) → Bool) (last : Bool)
    (t : Fin d) :
    nodeAt (padLast hd b last) t = initNodeAt hd b t := by
  refine nodeAt_depends_only_lt fun r hr => ?_
  have hrlt : r.1 < d - 1 := by omega
  simp [padLast, hrlt]

/-- Leaf-adjacent internal node `N(b)` at depth `d - 1` determined by prefix `b : Fin (d - 1) → Bool`. -/
def leafParent {d : Nat} (hd : 1 ≤ d) (b : Fin (d - 1) → Bool) : Fin (2 ^ d - 1) :=
  initNodeAt hd b ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩

/-- Distinct prefixes `b₁ ≠ b₂` have distinct leaf-adjacent parents `N(b₁) ≠ N(b₂)`. -/
theorem leafParent_injective {d : Nat} (hd : 1 ≤ d) :
    Function.Injective (leafParent hd) := by
  intro b₁ b₂ h
  have heq := (nodeAt_eq_iff (padLast hd b₁ false) (padLast hd b₂ false) _ _).mp h
  funext r
  have hlt : r.1 < d - 1 := r.isLt
  have hr := heq.2 ⟨r.1, by omega⟩ hlt
  simpa [padLast, hlt] using hr

/-- No depth `< d - 1` internal node equals any depth-`(d - 1)` leaf parent `N(b₂)`. -/
theorem initNodeAt_ne_leafParent {d : Nat} (hd : 1 ≤ d) (b₁ b₂ : Fin (d - 1) → Bool)
    (t : Fin (d - 1)) :
    initNodeAt hd b₁ ⟨t.1, by omega⟩ ≠ leafParent hd b₂ := by
  intro h
  have hdepth := ((nodeAt_eq_iff _ _ _ _).mp h).1
  have hval := congrArg Fin.val hdepth
  dsimp only at hval
  omega

/-- Ancestor nodes at distinct depths along any two paths never collide. -/
theorem initNodeAt_ne_of_ne_depth {d : Nat} (hd : 1 ≤ d) (b₁ b₂ : Fin (d - 1) → Bool)
    {t₁ t₂ : Fin d} (hne : t₁ ≠ t₂) :
    initNodeAt hd b₁ t₁ ≠ initNodeAt hd b₂ t₂ := by
  intro h
  exact hne ((nodeAt_eq_iff _ _ _ _).mp h).1

/-! ## Section 2: Complete Binary Decision Tree `fullTreeFn` & Exact Fourier Support -/

private theorem child_heap_bounds {t idx : Nat}
    (hidx : 2 ^ t ≤ idx ∧ idx < 2 ^ (t + 1)) (bit : Bool) :
    2 ^ (t + 1) ≤ 2 * idx + (if bit then 1 else 0) ∧
      2 * idx + (if bit then 1 else 0) < 2 ^ (t + 1 + 1) := by
  have hp1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ, mul_comm]
  have hp2 : 2 ^ (t + 1 + 1) = 2 * 2 ^ (t + 1) := by rw [pow_succ, mul_comm]
  split_ifs <;> omega

private def fullTreeDTAux (d t : Nat) (_ht : t ≤ d) (idx : Nat)
    (hidx : 2 ^ t ≤ idx ∧ idx < 2 ^ (t + 1)) (lastBit : Bool) : QueryDT (2 ^ d - 1) Bool :=
  if ht' : t < d then
    let q : Fin (2 ^ d - 1) := ⟨idx - 1, by
      have hpow : 2 ^ (t + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) ht'
      have hpos : 1 ≤ idx := le_trans (Nat.one_le_pow t 2 (by norm_num)) hidx.1
      omega⟩
    .branch q fun bit =>
      fullTreeDTAux d (t + 1) ht' (2 * idx + if bit then 1 else 0)
        (child_heap_bounds hidx bit) bit
  else
    .leaf lastBit
termination_by d - t

private theorem fullTreeDTAux_proof_irrel (d t : Nat) (ht₁ ht₂ : t ≤ d) (idx₁ idx₂ : Nat)
    (hidx₁ : 2 ^ t ≤ idx₁ ∧ idx₁ < 2 ^ (t + 1)) (hidx₂ : 2 ^ t ≤ idx₂ ∧ idx₂ < 2 ^ (t + 1))
    (b₁ b₂ : Bool) (hi : idx₁ = idx₂) (hb : b₁ = b₂) :
    fullTreeDTAux d t ht₁ idx₁ hidx₁ b₁ = fullTreeDTAux d t ht₂ idx₂ hidx₂ b₂ := by
  subst hi; subst hb; rfl

/-- Complete binary decision tree of depth `d` over `2^d - 1` variables (`d ≥ 1`). -/
def fullTreeDT {d : Nat} (_hd : 1 ≤ d) : QueryDT (2 ^ d - 1) Bool :=
  fullTreeDTAux d 0 (Nat.zero_le d) 1 ⟨by norm_num, by norm_num⟩ false

/-- Complete binary decision-tree function `f : Assignment (2^d - 1) → Bool` from `HHLO '24` Sec. 4. -/
def fullTreeFn {d : Nat} (hd : 1 ≤ d) (x : Assignment (2 ^ d - 1)) : Bool :=
  (fullTreeDT hd).eval x

private theorem fullTreeDTAux_depth (d t : Nat) (ht : t ≤ d) (idx : Nat)
    (hidx : 2 ^ t ≤ idx ∧ idx < 2 ^ (t + 1)) (lastBit : Bool) :
    dtDepth (fullTreeDTAux d t ht idx hidx lastBit) ≤ d - t := by
  induction hk : d - t generalizing t idx lastBit with
  | zero =>
      have ht' : ¬ t < d := by omega
      rw [fullTreeDTAux]
      simp only [ht', ↓reduceDIte, dtDepth]
      exact Nat.zero_le _
  | succ k ih =>
      have ht' : t < d := by omega
      rw [fullTreeDTAux]
      simp only [ht', ↓reduceDIte, dtDepth]
      have hF := ih (t + 1) ht' (2 * idx) (by simpa using child_heap_bounds hidx false)
        false (by omega)
      have hT := ih (t + 1) ht' (2 * idx + 1) (by simpa using child_heap_bounds hidx true)
        true (by omega)
      have heqF : ∀ hbd, fullTreeDTAux d (t + 1) ht' (2 * idx + if false then 1 else 0) hbd false =
          fullTreeDTAux d (t + 1) ht' (2 * idx) (by simpa using child_heap_bounds hidx false) false :=
        fun _ => fullTreeDTAux_proof_irrel _ _ _ _ _ _ _ _ _ _ (by simp) rfl
      have heqT : ∀ hbd, fullTreeDTAux d (t + 1) ht' (2 * idx + if True then 1 else 0) hbd true =
          fullTreeDTAux d (t + 1) ht' (2 * idx + 1) (by simpa using child_heap_bounds hidx true) true :=
        fun _ => fullTreeDTAux_proof_irrel _ _ _ _ _ _ _ _ _ _ (by simp) rfl
      rw [heqF _, heqT _]
      omega

/-- Query, parity-DT, and communication upper bounds for `fullTreeFn`:
`DT(f) ≤ d`, `PDT(f) ≤ d`, and `D^{cc}(f ∘ ⊕) ≤ 2d`. -/
theorem fullTreeFn_depth_and_ccCost {d : Nat} (hd : 1 ≤ d) :
    HasDTDepth (fullTreeFn hd) d ∧
    HasPDTDepth (fullTreeFn hd) d ∧
    HasCCCost (xorLift (fullTreeFn hd)) (2 * d) := by
  have hdt : HasDTDepth (fullTreeFn hd) d :=
    ⟨fullTreeDT hd, by simpa [fullTreeDT] using fullTreeDTAux_depth d 0 (Nat.zero_le d) 1 _ false,
      fun _ => rfl⟩
  have hpdt : HasPDTDepth (fullTreeFn hd) d := hasDTDepth_implies_hasPDTDepth hdt
  exact ⟨hdt, hpdt, hasCCCost_xorLift_le_two_mul_pdt hpdt⟩

private noncomputable def pathPrefixSeq {d : Nat} (x : Assignment (2 ^ d - 1)) : Nat → Nat
  | 0 => 1
  | t + 1 =>
      2 * pathPrefixSeq x t +
        if _h : t < d then
          let idx := pathPrefixSeq x t
          let q : Nat := idx - 1
          if hq : q < 2 ^ d - 1 then (if x ⟨q, hq⟩ then 1 else 0) else 0
        else 0

private theorem pathPrefixSeq_bounds {d : Nat} (x : Assignment (2 ^ d - 1)) (t : Nat) :
    2 ^ t ≤ pathPrefixSeq x t ∧ pathPrefixSeq x t < 2 ^ (t + 1) := by
  induction t with
  | zero => dsimp only [pathPrefixSeq]; norm_num
  | succ t ih =>
      dsimp only [pathPrefixSeq]
      have h1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ, mul_comm]
      have h2 : 2 ^ (t + 1 + 1) = 2 * 2 ^ (t + 1) := by rw [pow_succ, mul_comm]
      split_ifs <;> omega

/-- Unique leaf branch `b_x : Fin d → Bool` traversed by `fullTreeDT` on input `x`. -/
noncomputable def leafBits {d : Nat} (x : Assignment (2 ^ d - 1)) (t : Fin d) : Bool :=
  x ⟨pathPrefixSeq x t.1 - 1, by
    have hbd := pathPrefixSeq_bounds x t.1
    have hpow : 2 ^ (t.1 + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) t.isLt
    have hpos : 1 ≤ pathPrefixSeq x t.1 := le_trans (Nat.one_le_pow t.1 2 (by norm_num)) hbd.1
    omega⟩

private theorem heapPrefix_leafBits {d : Nat} (x : Assignment (2 ^ d - 1)) {t : Nat} (ht : t ≤ d) :
    heapPrefix (leafBits x) t = pathPrefixSeq x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      dsimp only [heapPrefix, pathPrefixSeq]
      have ht' : t < d := ht
      have hbd := pathPrefixSeq_bounds x t
      have hpow : 2 ^ (t + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) ht'
      have hpos : 1 ≤ pathPrefixSeq x t := le_trans (Nat.one_le_pow t 2 (by norm_num)) hbd.1
      have hq : pathPrefixSeq x t - 1 < 2 ^ d - 1 := by omega
      simp only [ht', ↓reduceDIte, hq]
      rw [ih (Nat.le_of_lt ht')]
      rfl

private theorem x_nodeAt_leafBits {d : Nat} (x : Assignment (2 ^ d - 1)) (t : Fin d) :
    x (nodeAt (leafBits x) t) = leafBits x t := by
  have hheap := heapPrefix_leafBits x (Nat.le_of_lt t.isLt)
  have hnode : nodeAt (leafBits x) t =
      ⟨pathPrefixSeq x t.1 - 1, by
        have hbd := pathPrefixSeq_bounds x t.1
        have hpow : 2 ^ (t.1 + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) t.isLt
        have hpos : 1 ≤ pathPrefixSeq x t.1 := le_trans (Nat.one_le_pow t.1 2 (by norm_num)) hbd.1
        omega⟩ := by
    apply Fin.ext
    dsimp only [nodeAt]
    rw [hheap]
  rw [hnode]
  rfl

/-- `leafBits x` is the unique path `b : Fin d → Bool` matching `x` at every queried node. -/
theorem leafBits_unique {d : Nat} (x : Assignment (2 ^ d - 1)) (b : Fin d → Bool) :
    (∀ t : Fin d, x (nodeAt b t) = b t) ↔ b = leafBits x := by
  constructor
  · intro hall
    funext t
    rcases t with ⟨k, hk⟩
    induction k using Nat.strong_induction_on with
    | h k ih =>
        have hpre : ∀ r : Fin d, r.1 < k → b r = leafBits x r := fun r hr => ih r.1 hr r.isLt
        have hnode : nodeAt b ⟨k, hk⟩ = nodeAt (leafBits x) ⟨k, hk⟩ := nodeAt_depends_only_lt hpre
        rw [← hall ⟨k, hk⟩, hnode, x_nodeAt_leafBits x ⟨k, hk⟩]
  · rintro rfl t
    exact x_nodeAt_leafBits x t

private theorem fullTreeDTAux_eval_eq {d : Nat} (hd : 1 ≤ d) (x : Assignment (2 ^ d - 1))
    (t : Nat) (ht : t ≤ d) (hidx : 2 ^ t ≤ pathPrefixSeq x t ∧ pathPrefixSeq x t < 2 ^ (t + 1))
    (lastBit : Bool) (hlast : t = d → lastBit = leafBits x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    (fullTreeDTAux d t ht (pathPrefixSeq x t) hidx lastBit).eval x =
      leafBits x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  by_cases ht' : t < d
  · rw [fullTreeDTAux]
    simp only [ht', ↓reduceDIte, PNP.QueryTFNP.QueryDT.eval]
    have hnext_eq :
        pathPrefixSeq x (t + 1) =
          2 * pathPrefixSeq x t +
            if x ⟨pathPrefixSeq x t - 1, by
              have hpow : 2 ^ (t + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) ht'
              have hpos : 1 ≤ pathPrefixSeq x t :=
                le_trans (Nat.one_le_pow t 2 (by norm_num)) hidx.1
              omega⟩ then 1 else 0 := by
      dsimp only [pathPrefixSeq]
      have hpos : 1 ≤ pathPrefixSeq x t := le_trans (Nat.one_le_pow t 2 (by norm_num)) hidx.1
      have hpow : 2 ^ (t + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) ht'
      have hq : pathPrefixSeq x t - 1 < 2 ^ d - 1 := by omega
      simp [ht', hq]
    have hbd' := pathPrefixSeq_bounds x (t + 1)
    have hlast' : t + 1 = d →
        x ⟨pathPrefixSeq x t - 1, by
          have hpow : 2 ^ (t + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) ht'
          have hpos : 1 ≤ pathPrefixSeq x t := le_trans (Nat.one_le_pow t 2 (by norm_num)) hidx.1
          omega⟩ = leafBits x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
      intro heqd
      have hteq : t = d - 1 := by omega
      subst hteq
      rfl
    have ih := fullTreeDTAux_eval_eq hd x (t + 1) ht' hbd' _ hlast'
    rw [fullTreeDTAux_proof_irrel d (t + 1) ht' ht' _ (pathPrefixSeq x (t + 1)) _ hbd' _ _
      hnext_eq.symm rfl]
    exact ih
  · rw [fullTreeDTAux]
    simp only [ht', ↓reduceDIte, PNP.QueryTFNP.QueryDT.eval]
    exact hlast (by omega)
termination_by d - t

/-- `fullTreeFn hd x` equals the final queried branch bit `(leafBits x) (d - 1)`. -/
theorem fullTreeFn_eq_leafBit {d : Nat} (hd : 1 ≤ d) (x : Assignment (2 ^ d - 1)) :
    fullTreeFn hd x = leafBits x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  dsimp only [fullTreeFn, fullTreeDT]
  change (fullTreeDTAux d 0 (Nat.zero_le d) (pathPrefixSeq x 0)
    (pathPrefixSeq_bounds x 0) false).eval x = leafBits x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  exact fullTreeDTAux_eval_eq hd x 0 (Nat.zero_le d) (pathPrefixSeq_bounds x 0) false
    (fun h => False.elim (Nat.not_lt_zero d (by omega)))

/-- Signed indicator product of the inputs leading to leaf branch `b : Fin d → Bool`. -/
def leafFactor {d : Nat} (b : Fin d → Bool) (x : Assignment (2 ^ d - 1)) : ℚ :=
  ∏ t : Fin d, (1 + walshSignF ℚ (b t) * walshSignF ℚ (x (nodeAt b t))) / 2

/-- `leafFactor b x` equals `1` iff `b = leafBits x`, and `0` otherwise. -/
theorem leafFactor_eq_ite {d : Nat} (b : Fin d → Bool) (x : Assignment (2 ^ d - 1)) :
    leafFactor b x = if b = leafBits x then 1 else 0 := by
  by_cases hb : b = leafBits x
  · simp only [hb, ↓reduceIte]
    dsimp only [leafFactor]
    refine Finset.prod_eq_one fun t _ => ?_
    rw [x_nodeAt_leafBits x t, walshSignF_mul_self]
    norm_num
  · simp only [hb, ↓reduceIte]
    have hnot : ¬ ∀ t : Fin d, x (nodeAt b t) = b t := fun h => hb ((leafBits_unique x b).mp h)
    push Not at hnot
    obtain ⟨t₀, ht₀⟩ := hnot
    dsimp only [leafFactor]
    refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
    cases h1 : b t₀ <;> cases h2 : x (nodeAt b t₀)
    · exact False.elim (ht₀ (h2.trans h1.symm))
    · simp [walshSignF]
    · simp [walshSignF]
    · exact False.elim (ht₀ (h2.trans h1.symm))

/-- Vector `γ_{bInit, U}` in `𝔽₂^{2^d - 1}` placing `1` at `leafParent bInit` and `initNodeAt bInit U`. -/
def treeFourierVec {d : Nat} (hd : 1 ≤ d) (bInit : Fin (d - 1) → Bool)
    (U : Finset (Fin (d - 1))) : Assignment (2 ^ d - 1) :=
  fun idx => decide (idx = leafParent hd bInit ∨ ∃ t ∈ U, idx = initNodeAt hd bInit ⟨t.1, by omega⟩)

/-- `treeFourierVec` is injective over all pairs `(bInit, U)`. -/
theorem treeFourierVec_injective {d : Nat} (hd : 1 ≤ d) :
    Function.Injective (fun p : (Fin (d - 1) → Bool) × Finset (Fin (d - 1)) =>
      treeFourierVec hd p.1 p.2) := by
  rintro ⟨b₁, U₁⟩ ⟨b₂, U₂⟩ heq
  dsimp only at heq
  have hleaf : treeFourierVec hd b₁ U₁ (leafParent hd b₁) = true := by
    dsimp only [treeFourierVec]
    rw [decide_eq_true_iff]
    exact Or.inl rfl
  rw [heq] at hleaf
  dsimp only [treeFourierVec] at hleaf
  rw [decide_eq_true_iff] at hleaf
  have hb_eq : b₁ = b₂ := by
    rcases hleaf with hpar | ⟨t, _, hnode⟩
    · exact leafParent_injective hd hpar
    · exact False.elim ((initNodeAt_ne_leafParent hd b₂ b₁ t) hnode.symm)
  subst hb_eq
  refine Prod.ext rfl ?_
  ext t
  have hmem1 : treeFourierVec hd b₁ U₁ (initNodeAt hd b₁ ⟨t.1, by omega⟩) = true ↔ t ∈ U₁ := by
    dsimp only [treeFourierVec]
    rw [decide_eq_true_iff]
    constructor
    · rintro (hpar | ⟨s, hsU, hnode⟩)
      · exact False.elim (initNodeAt_ne_leafParent hd b₁ b₁ t hpar)
      · have hs : s = t := by
          have hidx := ((nodeAt_eq_iff _ _ _ _).mp hnode).1
          exact Fin.ext (by simpa using (congrArg Fin.val hidx).symm)
        subst hs
        exact hsU
    · intro htU
      exact Or.inr ⟨t, htU, rfl⟩
  have hmem2 : treeFourierVec hd b₁ U₂ (initNodeAt hd b₁ ⟨t.1, by omega⟩) = true ↔ t ∈ U₂ := by
    dsimp only [treeFourierVec]
    rw [decide_eq_true_iff]
    constructor
    · rintro (hpar | ⟨s, hsU, hnode⟩)
      · exact False.elim (initNodeAt_ne_leafParent hd b₁ b₁ t hpar)
      · have hs : s = t := by
          have hidx := ((nodeAt_eq_iff _ _ _ _).mp hnode).1
          exact Fin.ext (by simpa using (congrArg Fin.val hidx).symm)
        subst hs
        exact hsU
    · intro htU
      exact Or.inr ⟨t, htU, rfl⟩
  rw [← hmem1, heq, hmem2]

private theorem walshCharF_finset {m : Nat} (A : Finset (Fin m)) (x : Assignment m) :
    walshCharF ℚ (fun p => decide (p ∈ A)) x = ∏ p ∈ A, walshSignF ℚ (x p) := by
  induction A using Finset.induction with
  | empty =>
      simp only [Finset.notMem_empty, decide_false, Finset.prod_empty]
      exact walshCharF_zero_left ℚ x
  | @insert a s ha ih =>
      have hxor : (fun p : Fin m => decide (p ∈ insert a s)) =
          vecXor (vecUnit m a) (fun p => decide (p ∈ s)) := by
        funext p
        dsimp only [vecXor, vecUnit]
        by_cases hpa : p = a
        · subst hpa; simp [ha]
        · simp [hpa]
      rw [hxor, ← walshCharF_mul_left ℚ, Finset.prod_insert ha, ← ih]
      congr 1
      dsimp only [walshCharF]
      rw [f2Dot_unit_left]

private theorem walshCharF_treeFourierVec {d : Nat} (hd : 1 ≤ d) (bInit : Fin (d - 1) → Bool)
    (U : Finset (Fin (d - 1))) (x : Assignment (2 ^ d - 1)) :
    walshCharF ℚ (treeFourierVec hd bInit U) x =
      walshSignF ℚ (x (leafParent hd bInit)) *
        ∏ t ∈ U, walshSignF ℚ (x (initNodeAt hd bInit ⟨t.1, by omega⟩)) := by
  let nodeFn : Fin (d - 1) → Fin (2 ^ d - 1) := fun t => initNodeAt hd bInit ⟨t.1, by omega⟩
  have hnode_inj : Function.Injective nodeFn := by
    intro t₁ t₂ h
    have hidx := ((nodeAt_eq_iff _ _ _ _).mp h).1
    have hv : t₁.1 = t₂.1 := congrArg (Fin.val (n := d)) hidx
    exact Fin.ext hv
  let A : Finset (Fin (2 ^ d - 1)) := insert (leafParent hd bInit) (U.image nodeFn)
  have hvec : treeFourierVec hd bInit U = fun idx => decide (idx ∈ A) := by
    funext idx
    dsimp only [treeFourierVec, A]
    simp [Finset.mem_insert, Finset.mem_image, nodeFn, eq_comm]
  have hnot_mem : leafParent hd bInit ∉ U.image nodeFn := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
    exact initNodeAt_ne_leafParent hd bInit bInit t ht
  rw [hvec, walshCharF_finset A x, Finset.prod_insert hnot_mem]
  congr 1
  exact Finset.prod_image (fun t₁ _ t₂ _ h => hnode_inj h)

/-- Signed Fourier expansion of `boolSign ℚ (fullTreeFn hd)` over `(bInit, U)`. -/
theorem boolSign_fullTreeFn_fourier_expansion {d : Nat} (hd : 1 ≤ d)
    (x : Assignment (2 ^ d - 1)) :
    boolSign ℚ (fullTreeFn hd) x =
      ∑ p : (Fin (d - 1) → Bool) × Finset (Fin (d - 1)),
        ((2 ^ (d - 1) : ℚ)⁻¹ * ∏ t ∈ p.2, walshSignF ℚ (p.1 t)) *
          walshCharF ℚ (treeFourierVec hd p.1 p.2) x := by
  have hleaf_sum : boolSign ℚ (fullTreeFn hd) x =
      ∑ b : Fin d → Bool, walshSignF ℚ (b ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) * leafFactor b x := by
    have h1 : boolSign ℚ (fullTreeFn hd) x =
        walshSignF ℚ (leafBits x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) := by
      dsimp only [boolSign]
      rw [fullTreeFn_eq_leafBit hd x]
    rw [h1, Finset.sum_eq_single (leafBits x)]
    · rw [leafFactor_eq_ite]; simp only [↓reduceIte, mul_one]
    · intro b _ hne
      rw [leafFactor_eq_ite]; simp only [hne, ↓reduceIte, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [hleaf_sum, ← Equiv.sum_comp (initLastEquiv hd), Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun bInit _ => ?_
  have hsum_last :
      (∑ last : Bool,
        walshSignF ℚ ((initLastEquiv hd (bInit, last)) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) *
          leafFactor (initLastEquiv hd (bInit, last)) x) =
      (2 ^ (d - 1) : ℚ)⁻¹ * walshSignF ℚ (x (leafParent hd bInit)) *
        ∏ t : Fin (d - 1),
          (1 + walshSignF ℚ (bInit t) * walshSignF ℚ (x (initNodeAt hd bInit ⟨t.1, by omega⟩))) := by
    let pInit : ℚ := ∏ t : Fin (d - 1),
      (1 + walshSignF ℚ (bInit t) * walshSignF ℚ (x (initNodeAt hd bInit ⟨t.1, by omega⟩))) / 2
    have hfactor_last : ∀ last : Bool,
        leafFactor (initLastEquiv hd (bInit, last)) x =
          pInit * ((1 + walshSignF ℚ last * walshSignF ℚ (x (leafParent hd bInit))) / 2) := by
      intro last
      dsimp only [leafFactor]
      let emb : Fin (d - 1) ↪ Fin d :=
        ⟨fun (t : Fin (d - 1)) => ⟨t.1, by omega⟩, fun t₁ t₂ h => Fin.ext (Fin.mk.inj h)⟩
      have hsplit : (Finset.univ : Finset (Fin d)) =
          insert ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
            ((Finset.univ : Finset (Fin (d - 1))).map emb) := by
        ext r
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff, emb]
        by_cases hlt : r.1 < d - 1
        · right; exact ⟨⟨r.1, hlt⟩, rfl⟩
        · have hrlt : r.1 < d := r.isLt
          have hval : r.1 = d - 1 := by omega
          left; exact Fin.ext hval
      have hnot : (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d) ∉
          ((Finset.univ : Finset (Fin (d - 1))).map emb) := by
        simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, emb]
        intro t h
        have hv : t.1 = d - 1 := congrArg (Fin.val (n := d)) h
        have htlt : t.1 < d - 1 := t.isLt
        omega
      rw [hsplit, Finset.prod_insert hnot, Finset.prod_map]
      dsimp only [initLastEquiv, Equiv.coe_fn_mk]
      have hlast_bit : padLast hd bInit last ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = last := by
        simp [padLast]
      have hlast_node : nodeAt (padLast hd bInit last) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ =
          leafParent hd bInit := nodeAt_padLast hd bInit last _
      have hprod_eq :
          (∏ t : Fin (d - 1),
            (1 + walshSignF ℚ (padLast hd bInit last (emb t)) *
              walshSignF ℚ (x (nodeAt (padLast hd bInit last) (emb t)))) / 2) = pInit := by
        refine Finset.prod_congr rfl fun t _ => ?_
        have hlt : t.1 < d - 1 := t.isLt
        have hemb_t : emb t = ⟨t.1, by omega⟩ := rfl
        have hbt : padLast hd bInit last (emb t) = bInit t := by
          rw [hemb_t]; simp [padLast, hlt]
        have hnt : nodeAt (padLast hd bInit last) (emb t) =
            initNodeAt hd bInit ⟨t.1, by omega⟩ := by
          rw [hemb_t]; exact nodeAt_padLast hd bInit last _
        rw [hbt, hnt]
      rw [hlast_bit, hlast_node, hprod_eq]
      ring
    have heqF : (initLastEquiv hd (bInit, false)) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = false := by
      simp [initLastEquiv, padLast]
    have heqT : (initLastEquiv hd (bInit, true)) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = true := by
      simp [initLastEquiv, padLast]
    rw [Fintype.sum_bool, heqT, heqF, hfactor_last true, hfactor_last false]
    have hpInit_eq : pInit = (2 ^ (d - 1) : ℚ)⁻¹ *
        ∏ t : Fin (d - 1),
          (1 + walshSignF ℚ (bInit t) * walshSignF ℚ (x (initNodeAt hd bInit ⟨t.1, by omega⟩))) := by
      dsimp only [pInit]
      simp_rw [div_eq_mul_inv]
      rw [Finset.prod_mul_distrib]
      have hinv : (∏ _t : Fin (d - 1), (2 : ℚ)⁻¹) = (2 ^ (d - 1) : ℚ)⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
      rw [hinv, mul_comm]
    rw [hpInit_eq]
    have hcancel :
        walshSignF ℚ true * ((1 + walshSignF ℚ true * walshSignF ℚ (x (leafParent hd bInit))) / 2) +
        walshSignF ℚ false * ((1 + walshSignF ℚ false * walshSignF ℚ (x (leafParent hd bInit))) / 2) =
        walshSignF ℚ (x (leafParent hd bInit)) := by
      simp only [walshSignF, ↓reduceIte, Bool.false_eq_true]
      ring
    calc walshSignF ℚ true * (_ * ((1 + walshSignF ℚ true * _) / 2)) +
          walshSignF ℚ false * (_ * ((1 + walshSignF ℚ false * _) / 2))
        = pInit * (walshSignF ℚ true * ((1 + walshSignF ℚ true * walshSignF ℚ (x (leafParent hd bInit))) / 2) +
            walshSignF ℚ false * ((1 + walshSignF ℚ false * walshSignF ℚ (x (leafParent hd bInit))) / 2)) := by
            rw [← hpInit_eq]; ring
      _ = (2 ^ (d - 1) : ℚ)⁻¹ * walshSignF ℚ (x (leafParent hd bInit)) *
            ∏ t : Fin (d - 1),
              (1 + walshSignF ℚ (bInit t) * walshSignF ℚ (x (initNodeAt hd bInit ⟨t.1, by omega⟩))) := by
            rw [hcancel, hpInit_eq]; ring
  rw [hsum_last]
  have hpowset :
      (∏ t : Fin (d - 1),
        (1 + walshSignF ℚ (bInit t) * walshSignF ℚ (x (initNodeAt hd bInit ⟨t.1, by omega⟩)))) =
      ∑ U : Finset (Fin (d - 1)),
        (∏ t ∈ U, walshSignF ℚ (bInit t)) *
          ∏ t ∈ U, walshSignF ℚ (x (initNodeAt hd bInit ⟨t.1, by omega⟩)) := by
    simp_rw [add_comm (1 : ℚ)]
    have hadd := Finset.prod_add
      (fun t => walshSignF ℚ (bInit t) * walshSignF ℚ (x (initNodeAt hd bInit ⟨t.1, by omega⟩)))
      (fun _ : Fin (d - 1) => (1 : ℚ))
      (Finset.univ : Finset (Fin (d - 1)))
    rw [hadd]
    have hsum_pow : (∑ s ∈ (Finset.univ : Finset (Fin (d - 1))).powerset,
        (∏ t ∈ s, walshSignF ℚ (bInit t) * walshSignF ℚ (x (initNodeAt hd bInit ⟨t.1, by omega⟩))) *
          ∏ _t ∈ Finset.univ \ s, (1 : ℚ)) =
        ∑ U : Finset (Fin (d - 1)),
          (∏ t ∈ U, walshSignF ℚ (bInit t)) *
            ∏ t ∈ U, walshSignF ℚ (x (initNodeAt hd bInit ⟨t.1, by omega⟩)) := by
      have huniv : (Finset.univ : Finset (Fin (d - 1))).powerset = Finset.univ := by
        ext s; simp
      rw [huniv]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
    exact hsum_pow
  rw [hpowset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [walshCharF_treeFourierVec hd bInit U x]
  ring

/-- Exact Fourier coefficients of `boolSign ℚ (fullTreeFn hd)`. -/
theorem fourierCoeff_fullTreeFn {d : Nat} (hd : 1 ≤ d) (γ : Assignment (2 ^ d - 1)) :
    fourierCoeff ℚ (boolSign ℚ (fullTreeFn hd)) γ =
      ∑ p : (Fin (d - 1) → Bool) × Finset (Fin (d - 1)),
        if γ = treeFourierVec hd p.1 p.2 then
          (2 ^ (d - 1) : ℚ)⁻¹ * ∏ t ∈ p.2, walshSignF ℚ (p.1 t)
        else 0 := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hfn : boolSign ℚ (fullTreeFn hd) = fun x =>
      ∑ p ∈ (Finset.univ : Finset ((Fin (d - 1) → Bool) × Finset (Fin (d - 1)))),
        ((2 ^ (d - 1) : ℚ)⁻¹ * ∏ t ∈ p.2, walshSignF ℚ (p.1 t)) *
          walshCharF ℚ (treeFourierVec hd p.1 p.2) x := by
    funext x
    exact boolSign_fullTreeFn_fourier_expansion hd x
  have hlin : ∀ (s : Finset ((Fin (d - 1) → Bool) × Finset (Fin (d - 1))))
      (term : ((Fin (d - 1) → Bool) × Finset (Fin (d - 1))) → Assignment (2 ^ d - 1) → ℚ),
      fourierCoeff ℚ (fun x => ∑ p ∈ s, term p x) γ =
        ∑ p ∈ s, fourierCoeff ℚ (term p) γ := by
    intro s term
    induction s using Finset.induction with
    | empty =>
        simp [fourierCoeff_const h2 0]
    | @insert p s hp ih =>
        have hstep : (fun x => ∑ q ∈ insert p s, term q x) =
            fun x => term p x + ∑ q ∈ s, term q x := by
          funext x; exact Finset.sum_insert hp
        rw [hstep, fourierCoeff_add, ih, Finset.sum_insert hp]
  rw [hfn, hlin]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fourierCoeff_smul, fourierCoeff_walshChar h2 (treeFourierVec hd p.1 p.2) γ]
  split_ifs <;> simp

/-- Exact Fourier support `S = { treeFourierVec bInit U }` and sparsity `|S| = 2^{2d-2}`. -/
theorem fourierSupport_fullTreeFn_eq {d : Nat} (hd : 1 ≤ d) :
    fourierSupport ℚ (boolSign ℚ (fullTreeFn hd)) =
      Finset.univ.image (fun p : (Fin (d - 1) → Bool) × Finset (Fin (d - 1)) =>
        treeFourierVec hd p.1 p.2) ∧
    fourierSparsity ℚ (boolSign ℚ (fullTreeFn hd)) = 2 ^ (2 * d - 2) := by
  have hsup : fourierSupport ℚ (boolSign ℚ (fullTreeFn hd)) =
      Finset.univ.image (fun p : (Fin (d - 1) → Bool) × Finset (Fin (d - 1)) =>
        treeFourierVec hd p.1 p.2) := by
    ext γ
    rw [mem_fourierSupport, fourierCoeff_fullTreeFn hd γ]
    constructor
    · intro hnz
      by_contra hnot
      apply hnz
      refine Finset.sum_eq_zero fun p _ => ?_
      have hne : γ ≠ treeFourierVec hd p.1 p.2 := fun heq =>
        hnot (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, heq.symm⟩)
      simp only [hne, ↓reduceIte]
    · intro him
      rcases Finset.mem_image.mp him with ⟨p₀, _, rfl⟩
      rw [Finset.sum_eq_single p₀]
      · simp only [↓reduceIte]
        have h1 : (2 ^ (d - 1) : ℚ)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by norm_num))
        have h2 : (∏ t ∈ p₀.2, walshSignF ℚ (p₀.1 t)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun t _ => ?_
          cases p₀.1 t <;> simp [walshSignF]
        exact mul_ne_zero h1 h2
      · intro p _ hne
        have hne_v : treeFourierVec hd p₀.1 p₀.2 ≠ treeFourierVec hd p.1 p.2 :=
          fun h => hne (treeFourierVec_injective hd h).symm
        simp only [hne_v, ↓reduceIte]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  refine ⟨hsup, ?_⟩
  change (fourierSupport ℚ (boolSign ℚ (fullTreeFn hd))).card = 2 ^ (2 * d - 2)
  rw [hsup, Finset.card_image_of_injective _ (treeFourierVec_injective hd), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_finset, Fintype.card_fin, ← pow_add]
  congr 1
  omega

/-! ## Section 3: Repaired `Claim 3.2 / 4.2` & Unconditional `Theorem 1.6 / 3.1 / 4.1` -/

/-- First coordinate `l < d - 1` (`0 ≤ l ≤ d - 2`) where distinct paths `b₁ ≠ b₂` diverge. -/
def lcaDepth {d : Nat} (_hd : 1 ≤ d) (b₁ b₂ : Fin (d - 1) → Bool) (hne : b₁ ≠ b₂) :
    Fin (d - 1) :=
  (Finset.univ.filter fun r : Fin (d - 1) => b₁ r ≠ b₂ r).min' (by
    by_contra hnot
    apply hne
    funext r
    by_contra hnr
    exact hnot ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnr⟩⟩)

/-- `b₁` and `b₂` disagree at `lcaDepth` and agree strictly above `lcaDepth`. -/
theorem lcaDepth_spec {d : Nat} (hd : 1 ≤ d) (b₁ b₂ : Fin (d - 1) → Bool) (hne : b₁ ≠ b₂) :
    let l := lcaDepth hd b₁ b₂ hne
    b₁ l ≠ b₂ l ∧ ∀ r : Fin (d - 1), r.1 < l.1 → b₁ r = b₂ r := by
  intro l
  have hne_set : (Finset.univ.filter fun r : Fin (d - 1) => b₁ r ≠ b₂ r).Nonempty := by
    by_contra hnot
    apply hne
    funext r
    by_contra hnr
    exact hnot ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnr⟩⟩
  have hmem := Finset.min'_mem (Finset.univ.filter fun r : Fin (d - 1) => b₁ r ≠ b₂ r) hne_set
  refine ⟨(Finset.mem_filter.mp hmem).2, fun r hr => ?_⟩
  by_contra hnr
  have hr_mem : r ∈ Finset.univ.filter fun r : Fin (d - 1) => b₁ r ≠ b₂ r :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnr⟩
  have hle : l ≤ r := Finset.min'_le _ r hr_mem
  exact Nat.not_lt_of_ge hle hr

/-- Paths `b₁ ≠ b₂` diverge cleanly below their lowest common ancestor `lcaDepth`. -/
theorem initNodeAt_below_lca_disjoint {d : Nat} (hd : 1 ≤ d) (b₁ b₂ : Fin (d - 1) → Bool)
    (hne : b₁ ≠ b₂) {r : Fin (d - 1)} (hgt : (lcaDepth hd b₁ b₂ hne).1 < r.1) (s : Fin d) :
    initNodeAt hd b₁ ⟨r.1, by omega⟩ ≠ nodeAt (padLast hd b₂ false) s := by
  intro heq
  have hspec := (nodeAt_eq_iff _ _ _ s).mp heq
  have hl := (lcaDepth_spec hd b₁ b₂ hne).1
  let l := lcaDepth hd b₁ b₂ hne
  have hmatch := hspec.2 ⟨l.1, by omega⟩ hgt
  have hl1 : l.1 < d - 1 := l.isLt
  simp [padLast, hl1] at hmatch
  exact hl hmatch

private theorem shift_inter_eq_inter_xor {m : Nat} (S : Finset (Assignment m))
    (γ₁ γ₂ : Assignment m) :
    ((S.image (vecXor · γ₁)) ∩ (S.image (vecXor · γ₂))).card =
      (S ∩ S.image (vecXor · (vecXor γ₁ γ₂))).card := by
  refine Finset.card_bij (fun z _ => vecXor z γ₁) ?_ ?_ ?_
  · intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
    rcases Finset.mem_image.mp hz1 with ⟨s₁, hs₁, hs1eq⟩
    rcases Finset.mem_image.mp hz2 with ⟨s₂, hs₂, hs2eq⟩
    refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨s₂, hs₂, ?_⟩⟩
    · rw [← hs1eq, vecXor_cancel_right]
      exact hs₁
    · calc vecXor s₂ (vecXor γ₁ γ₂) = vecXor s₂ (vecXor γ₂ γ₁) := by rw [vecXor_comm γ₁ γ₂]
        _ = vecXor (vecXor s₂ γ₂) γ₁ := (vecXor_assoc s₂ γ₂ γ₁).symm
        _ = vecXor (vecXor s₁ γ₁) γ₁ := by rw [hs2eq, ← hs1eq]
        _ = s₁ := vecXor_cancel_right s₁ γ₁
        _ = vecXor z γ₁ := by rw [← hs1eq, vecXor_cancel_right]
  · intro z₁ _ z₂ _ h
    calc z₁ = vecXor (vecXor z₁ γ₁) γ₁ := (vecXor_cancel_right z₁ γ₁).symm
      _ = vecXor (vecXor z₂ γ₁) γ₁ := by rw [h]
      _ = z₂ := vecXor_cancel_right z₂ γ₁
  · intro s hs
    rcases Finset.mem_inter.mp hs with ⟨hsS, hsIm⟩
    rcases Finset.mem_image.mp hsIm with ⟨s₂, hs₂, hs2eq⟩
    refine ⟨vecXor s γ₁, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨s, hsS, rfl⟩,
      Finset.mem_image.mpr ⟨s₂, hs₂, ?_⟩⟩, vecXor_cancel_right s γ₁⟩
    calc vecXor s₂ γ₂ = vecXor s₂ (vecXor (vecXor γ₂ γ₁) γ₁) := by rw [vecXor_cancel_right]
      _ = vecXor s₂ (vecXor (vecXor γ₁ γ₂) γ₁) := by rw [vecXor_comm γ₂ γ₁]
      _ = vecXor (vecXor s₂ (vecXor γ₁ γ₂)) γ₁ := (vecXor_assoc s₂ _ γ₁).symm
      _ = vecXor s γ₁ := by rw [hs2eq]

/-- **`Claim 3.2 / 4.2` (`claim4_2_lca_depth_bound`):**
For any `b₁ ≠ b₂` in `Fin (d - 1) → Bool` with LCA depth `l = (lcaDepth hd b₁ b₂ hne).1`
(`0 ≤ l ≤ d - 2`), we have `|(S + γ₁) ∩ (S + γ₂)| ≤ 2^{l+2}`; equivalently, if
`|(S + γ₁) ∩ (S + γ₂)| ≥ 2^{k+2}`, then `k ≤ l` (`l ≥ k`). -/
theorem claim4_2_lca_depth_bound {d : Nat} (hd : 1 ≤ d)
    (b₁ b₂ : Fin (d - 1) → Bool) (hne : b₁ ≠ b₂) (U₁ U₂ : Finset (Fin (d - 1))) :
    let S := fourierSupport ℚ (boolSign ℚ (fullTreeFn hd))
    let γ₁ := treeFourierVec hd b₁ U₁
    let γ₂ := treeFourierVec hd b₂ U₂
    let l := (lcaDepth hd b₁ b₂ hne).1
    ((S.image (vecXor · γ₁)) ∩ (S.image (vecXor · γ₂))).card ≤ 2 ^ (l + 2) ∧
    (∀ k : Nat, 2 ^ (k + 2) ≤ ((S.image (vecXor · γ₁)) ∩ (S.image (vecXor · γ₂))).card → k ≤ l) := by
  intro S γ₁ γ₂ l
  rw [shift_inter_eq_inter_xor S γ₁ γ₂]
  have hsup := (fourierSupport_fullTreeFn_eq hd).1
  let γ := vecXor γ₁ γ₂
  let Int := S ∩ S.image (vecXor · γ)
  have hγ_par : ∀ b : Fin (d - 1) → Bool,
      γ (leafParent hd b) = true ↔ b = b₁ ∨ b = b₂ := by
    intro b
    have h1 : γ₁ (leafParent hd b) = true ↔ b = b₁ := by
      dsimp only [γ₁, treeFourierVec]
      rw [decide_eq_true_iff]
      constructor
      · rintro (h | ⟨t, _, ht⟩)
        · exact leafParent_injective hd h
        · exact False.elim (initNodeAt_ne_leafParent hd b₁ b t ht.symm)
      · rintro rfl; exact Or.inl rfl
    have h2 : γ₂ (leafParent hd b) = true ↔ b = b₂ := by
      dsimp only [γ₂, treeFourierVec]
      rw [decide_eq_true_iff]
      constructor
      · rintro (h | ⟨t, _, ht⟩)
        · exact leafParent_injective hd h
        · exact False.elim (initNodeAt_ne_leafParent hd b₂ b t ht.symm)
      · rintro rfl; exact Or.inl rfl
    dsimp only [γ, vecXor]
    by_cases hb1 : b = b₁ <;> by_cases hb2 : b = b₂
    · subst hb1; exact False.elim (hne hb2)
    · have h1t : γ₁ (leafParent hd b) = true := h1.mpr hb1
      have h2f : γ₂ (leafParent hd b) = false := Bool.eq_false_iff.mpr fun h => hb2 (h2.mp h)
      rw [h1t, h2f]
      simp [hb1, hb2]
    · have h1f : γ₁ (leafParent hd b) = false := Bool.eq_false_iff.mpr fun h => hb1 (h1.mp h)
      have h2t : γ₂ (leafParent hd b) = true := h2.mpr hb2
      rw [h1f, h2t]
      simp [hb1, hb2]
    · have h1f : γ₁ (leafParent hd b) = false := Bool.eq_false_iff.mpr fun h => hb1 (h1.mp h)
      have h2f : γ₂ (leafParent hd b) = false := Bool.eq_false_iff.mpr fun h => hb2 (h2.mp h)
      rw [h1f, h2f]
      simp [hb1, hb2]
  have hdecomp : ∀ β ∈ Int, ∃ p₁ p₂ : (Fin (d - 1) → Bool) × Finset (Fin (d - 1)),
      β = treeFourierVec hd p₁.1 p₁.2 ∧
      vecXor β γ = treeFourierVec hd p₂.1 p₂.2 ∧
      ((p₁.1 = b₁ ∧ p₂.1 = b₂) ∨ (p₁.1 = b₂ ∧ p₂.1 = b₁)) := by
    intro β hβ
    rcases Finset.mem_inter.mp hβ with ⟨hβS, hβIm⟩
    rcases Finset.mem_image.mp hβIm with ⟨β', hβ'S, hβ'eq⟩
    have hβ'' : β ∈ Finset.univ.image (fun p : (Fin (d - 1) → Bool) × Finset (Fin (d - 1)) =>
        treeFourierVec hd p.1 p.2) := hsup ▸ hβS
    have hβ''' : β' ∈ Finset.univ.image (fun p : (Fin (d - 1) → Bool) × Finset (Fin (d - 1)) =>
        treeFourierVec hd p.1 p.2) := hsup ▸ hβ'S
    rcases Finset.mem_image.mp hβ'' with ⟨p₁, _, hp₁⟩
    rcases Finset.mem_image.mp hβ''' with ⟨p₂, _, hp₂⟩
    have hxor_eq : vecXor β γ = β' := by rw [← hβ'eq, vecXor_cancel_right]
    have hpair_eq : vecXor (treeFourierVec hd p₁.1 p₁.2) (treeFourierVec hd p₂.1 p₂.2) = γ := by
      rw [hp₁, hp₂, ← hxor_eq, vecXor_cancel_left]
    have hp_ne : p₁.1 ≠ p₂.1 := by
      intro heq
      have hfalse1 : treeFourierVec hd p₁.1 p₁.2 (leafParent hd b₁) =
          treeFourierVec hd p₂.1 p₂.2 (leafParent hd b₁) := by
        dsimp only [treeFourierVec]
        simp only [heq]
        have heq_f : (leafParent hd b₁ = leafParent hd p₂.1) ↔ (b₁ = p₂.1) :=
          ⟨fun h => leafParent_injective hd h, fun h => h ▸ rfl⟩
        have hin1 : ¬ ∃ t ∈ p₁.2, leafParent hd b₁ = initNodeAt hd p₂.1 ⟨t.1, by omega⟩ := by
          rintro ⟨t, _, ht⟩
          exact initNodeAt_ne_leafParent hd p₂.1 b₁ t ht.symm
        have hin2 : ¬ ∃ t ∈ p₂.2, leafParent hd b₁ = initNodeAt hd p₂.1 ⟨t.1, by omega⟩ := by
          rintro ⟨t, _, ht⟩
          exact initNodeAt_ne_leafParent hd p₂.1 b₁ t ht.symm
        simp [heq_f, hin1, hin2]
      have hfalse : vecXor (treeFourierVec hd p₁.1 p₁.2) (treeFourierVec hd p₂.1 p₂.2)
          (leafParent hd b₁) = false := by
        dsimp only [vecXor]; rw [hfalse1, Bool.xor_self]
      have htrue : γ (leafParent hd b₁) = true := (hγ_par b₁).mpr (Or.inl rfl)
      rw [hpair_eq, htrue] at hfalse
      cases hfalse
    have hmem_b1 : b₁ = p₁.1 ∨ b₁ = p₂.1 := by
      have ht := (hγ_par b₁).mpr (Or.inl rfl)
      rw [← hpair_eq] at ht
      dsimp only [vecXor] at ht
      by_cases hp1 : b₁ = p₁.1
      · exact Or.inl hp1
      · by_cases hp2 : b₁ = p₂.1
        · exact Or.inr hp2
        · have hf1 : treeFourierVec hd p₁.1 p₁.2 (leafParent hd b₁) = false := by
            dsimp only [treeFourierVec]
            rw [decide_eq_false_iff_not]
            rintro (h | ⟨t, _, ht'⟩)
            · exact hp1 (leafParent_injective hd h)
            · exact initNodeAt_ne_leafParent hd p₁.1 b₁ t ht'.symm
          have hf2 : treeFourierVec hd p₂.1 p₂.2 (leafParent hd b₁) = false := by
            dsimp only [treeFourierVec]
            rw [decide_eq_false_iff_not]
            rintro (h | ⟨t, _, ht'⟩)
            · exact hp2 (leafParent_injective hd h)
            · exact initNodeAt_ne_leafParent hd p₂.1 b₁ t ht'.symm
          rw [hf1, hf2] at ht
          cases ht
    have hmem_b2 : b₂ = p₁.1 ∨ b₂ = p₂.1 := by
      have ht := (hγ_par b₂).mpr (Or.inr rfl)
      rw [← hpair_eq] at ht
      dsimp only [vecXor] at ht
      by_cases hp1 : b₂ = p₁.1
      · exact Or.inl hp1
      · by_cases hp2 : b₂ = p₂.1
        · exact Or.inr hp2
        · have hf1 : treeFourierVec hd p₁.1 p₁.2 (leafParent hd b₂) = false := by
            dsimp only [treeFourierVec]
            rw [decide_eq_false_iff_not]
            rintro (h | ⟨t, _, ht'⟩)
            · exact hp1 (leafParent_injective hd h)
            · exact initNodeAt_ne_leafParent hd p₁.1 b₂ t ht'.symm
          have hf2 : treeFourierVec hd p₂.1 p₂.2 (leafParent hd b₂) = false := by
            dsimp only [treeFourierVec]
            rw [decide_eq_false_iff_not]
            rintro (h | ⟨t, _, ht'⟩)
            · exact hp2 (leafParent_injective hd h)
            · exact initNodeAt_ne_leafParent hd p₂.1 b₂ t ht'.symm
          rw [hf1, hf2] at ht
          cases ht
    refine ⟨p₁, p₂, hp₁.symm, hxor_eq ▸ hp₂.symm, ?_⟩
    rcases hmem_b1 with rfl | rfl <;> rcases hmem_b2 with h21 | h22
    · exact False.elim (hne h21.symm)
    · exact Or.inl ⟨rfl, h22.symm⟩
    · exact Or.inr ⟨h21.symm, rfl⟩
    · exact False.elim (hne h22.symm)
  have hl_lt : l < d - 1 := (lcaDepth hd b₁ b₂ hne).isLt
  let enc (β : Assignment (2 ^ d - 1)) : Bool × (Fin (l + 1) → Bool) :=
    if hβ : β ∈ Int then
      let p₁ := Classical.choose (hdecomp β hβ)
      (decide (p₁.1 = b₁), fun r => decide (⟨r.1, by omega⟩ ∈ p₁.2))
    else
      (false, fun _ => false)
  have henc_inj : Set.InjOn enc Int := by
    intro β₁ hβ₁ β₂ hβ₂ heq
    have hβ₁' : β₁ ∈ Int := hβ₁
    have hβ₂' : β₂ ∈ Int := hβ₂
    dsimp only [enc] at heq
    simp only [hβ₁', ↓reduceDIte, hβ₂'] at heq
    have hsp₁ := Classical.choose_spec (hdecomp β₁ hβ₁)
    have hsp₂ := Classical.choose_spec (hdecomp β₂ hβ₂)
    let p₁ := Classical.choose (hdecomp β₁ hβ₁)
    let p₂ := Classical.choose (hdecomp β₂ hβ₂)
    obtain ⟨q₁, hβ1_eq, hxor1_eq, hp1_branch⟩ := hsp₁
    obtain ⟨q₂, hβ2_eq, hxor2_eq, hp2_branch⟩ := hsp₂
    have hsw : decide (p₁.1 = b₁) = decide (p₂.1 = b₁) := congrArg Prod.fst heq
    have hpre : ∀ r : Fin (l + 1), decide (⟨r.1, by omega⟩ ∈ p₁.2) = decide (⟨r.1, by omega⟩ ∈ p₂.2) :=
      fun r => congrFun (congrArg Prod.snd heq) r
    have hsame_b : p₁.1 = p₂.1 ∧ q₁.1 = q₂.1 ∧ p₁.1 ≠ q₁.1 := by
      rcases hp1_branch with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases hp2_branch with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact ⟨h1a.trans h2a.symm, h1b.trans h2b.symm, fun heq' => hne (h1a.symm.trans (heq'.trans h1b))⟩
      · rw [h1a, h2a, decide_eq_true rfl, decide_eq_false hne.symm] at hsw
        cases hsw
      · rw [h1a, h2a, decide_eq_false hne.symm, decide_eq_true rfl] at hsw
        cases hsw
      · exact ⟨h1a.trans h2a.symm, h1b.trans h2b.symm, fun heq' => hne (h1b.symm.trans (heq'.symm.trans h1a))⟩
    rcases hsame_b with ⟨hb_p, hb_q, hpq_ne⟩
    have hl_same : lcaDepth hd p₁.1 q₁.1 hpq_ne = lcaDepth hd b₁ b₂ hne := by
      have hfilt : (Finset.univ.filter fun r : Fin (d - 1) => p₁.1 r ≠ q₁.1 r) =
          Finset.univ.filter fun r : Fin (d - 1) => b₁ r ≠ b₂ r := by
        ext r
        change p₁.1 = b₁ ∧ q₁.1 = b₂ ∨ p₁.1 = b₂ ∧ q₁.1 = b₁ at hp1_branch
        rcases hp1_branch with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
        · simp [h1a, h1b]
        · simp [h1a, h1b, ne_comm]
      simp only [lcaDepth, hfilt]
    have hU_eq : p₁.2 = p₂.2 := by
      ext t
      by_cases htle : t.1 ≤ l
      · have heq' := hpre ⟨t.1, by omega⟩
        simp only [decide_eq_decide] at heq'
        exact heq'
      · have hgt : (lcaDepth hd p₁.1 q₁.1 hpq_ne).1 < t.1 := by
          rw [hl_same]
          change l < t.1
          omega
        have hq1_false : treeFourierVec hd q₁.1 q₁.2 (initNodeAt hd p₁.1 ⟨t.1, by omega⟩) = false := by
          dsimp only [treeFourierVec]
          rw [decide_eq_false_iff_not]
          rintro (hpar | ⟨s, _, hs⟩)
          · exact initNodeAt_ne_leafParent hd p₁.1 q₁.1 t hpar
          · exact initNodeAt_below_lca_disjoint hd p₁.1 q₁.1 hpq_ne hgt ⟨s.1, by omega⟩ hs
        have hq2_false : treeFourierVec hd q₂.1 q₂.2 (initNodeAt hd p₁.1 ⟨t.1, by omega⟩) = false := by
          rw [← hb_q]
          dsimp only [treeFourierVec]
          rw [decide_eq_false_iff_not]
          rintro (hpar | ⟨s, _, hs⟩)
          · exact initNodeAt_ne_leafParent hd p₁.1 q₁.1 t hpar
          · exact initNodeAt_below_lca_disjoint hd p₁.1 q₁.1 hpq_ne hgt ⟨s.1, by omega⟩ hs
        have hxor_same :
            vecXor (treeFourierVec hd p₁.1 p₁.2) (treeFourierVec hd q₁.1 q₁.2) =
              vecXor (treeFourierVec hd p₂.1 p₂.2) (treeFourierVec hd q₂.1 q₂.2) := by
          rw [← hβ1_eq, ← hxor1_eq, ← hβ2_eq, ← hxor2_eq, vecXor_cancel_left, vecXor_cancel_left]
        have hat := congrFun hxor_same (initNodeAt hd p₁.1 ⟨t.1, by omega⟩)
        dsimp only [vecXor] at hat
        rw [hq1_false, hq2_false, Bool.xor_false, Bool.xor_false] at hat
        have hm1 : treeFourierVec hd p₁.1 p₁.2 (initNodeAt hd p₁.1 ⟨t.1, by omega⟩) = true ↔ t ∈ p₁.2 := by
          dsimp only [treeFourierVec]
          rw [decide_eq_true_iff]
          constructor
          · rintro (hpar | ⟨s, hs, hnd⟩)
            · exact False.elim (initNodeAt_ne_leafParent hd p₁.1 p₁.1 t hpar)
            · have hidx := ((nodeAt_eq_iff _ _ _ _).mp hnd).1
              have hse : s = t := Fin.ext (by simpa using (congrArg Fin.val hidx).symm)
              subst hse; exact hs
          · intro ht; exact Or.inr ⟨t, ht, rfl⟩
        have hm2 : treeFourierVec hd p₂.1 p₂.2 (initNodeAt hd p₁.1 ⟨t.1, by omega⟩) = true ↔ t ∈ p₂.2 := by
          rw [← hb_p]
          dsimp only [treeFourierVec]
          rw [decide_eq_true_iff]
          constructor
          · rintro (hpar | ⟨s, hs, hnd⟩)
            · exact False.elim (initNodeAt_ne_leafParent hd p₁.1 p₁.1 t hpar)
            · have hidx := ((nodeAt_eq_iff _ _ _ _).mp hnd).1
              have hse : s = t := Fin.ext (by simpa using (congrArg Fin.val hidx).symm)
              subst hse; exact hs
          · intro ht; exact Or.inr ⟨t, ht, rfl⟩
        rw [← hm1, hat, hm2]
    rw [hβ1_eq, hβ2_eq, hb_p, hU_eq]
  have hcard : Int.card ≤ 2 ^ (l + 2) := by
    have hle := Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) henc_inj
    have hcard_target : (Finset.univ : Finset (Bool × (Fin (l + 1) → Bool))).card = 2 ^ (l + 2) := by
      simp [pow_succ, mul_comm]
    exact hle.trans hcard_target.le
  refine ⟨hcard, fun k hk => ?_⟩
  by_contra hnot
  have hlt : l + 2 < k + 2 := by omega
  have hpow : 2 ^ (l + 2) < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by norm_num) hlt
  exact Nat.not_le_of_gt (lt_of_le_of_lt hcard hpow) hk

/-- **`Theorem 1.6 / 3.1 / 4.1` (`theorem4_1_folding_tree_counterexample`) — Repaired `[HHLO24-E2]`:**
For EVERY `d ≥ 1` (`n = 2^d - 1`) and `k ≥ 1`, `fullTreeFn hd` satisfies `|S| = 2^{2d-2}` and
unconditional pair-folding tail bound `|(S × S)_bad| · 2^k · 2^{d-1} ≤ (2^{d-1} + 2^k) · |S|^2`,
yielding `Pr_{γ₁,γ₂ ∈ S}[|(S + γ₁) ∩ (S + γ₂)| ≥ 2^{k+2}] ≤ 2^{-k} + 2^{1-d}` in `ℚ` and `ℝ`
without conditional division on `N(γ₁) ≠ N(γ₂)` (avoiding `0 / 0` degeneracy at `d = 1`). -/
theorem theorem4_1_folding_tree_counterexample {d k : Nat} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    let S := fourierSupport ℚ (boolSign ℚ (fullTreeFn hd))
    let bad := (S ×ˢ S).filter fun p : Assignment (2 ^ d - 1) × Assignment (2 ^ d - 1) =>
      2 ^ (k + 2) ≤ ((S.image (vecXor · p.1)) ∩ (S.image (vecXor · p.2))).card
    S.card = 2 ^ (2 * d - 2) ∧
    bad.card * (2 ^ k * 2 ^ (d - 1)) ≤ (2 ^ (d - 1) + 2 ^ k) * S.card ^ 2 ∧
    (bad.card : ℚ) / (S.card : ℚ) ^ 2 ≤ (2 : ℚ)⁻¹ ^ k + (2 : ℚ)⁻¹ ^ (d - 1) ∧
    (bad.card : ℝ) / (S.card : ℝ) ^ 2 ≤ (2 : ℝ)⁻¹ ^ k + (2 : ℝ)⁻¹ ^ (d - 1) := by
  intro S bad
  have hsup := fourierSupport_fullTreeFn_eq hd
  have hScard : S.card = 2 ^ (2 * d - 2) := hsup.2
  let P := (Fin (d - 1) → Bool) × Finset (Fin (d - 1))
  let toP : P → Assignment (2 ^ d - 1) := fun p => treeFourierVec hd p.1 p.2
  let badP := (Finset.univ : Finset (P × P)).filter fun q =>
    2 ^ (k + 2) ≤ ((S.image (vecXor · (toP q.1))) ∩ (S.image (vecXor · (toP q.2)))).card
  have hbad_eq : badP.card = bad.card := by
    refine Finset.card_bij (fun q _ => (toP q.1, toP q.2)) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hq.2⟩
      · dsimp only [S]; rw [hsup.1]; exact Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, rfl⟩
      · dsimp only [S]; rw [hsup.1]; exact Finset.mem_image.mpr ⟨q.2, Finset.mem_univ _, rfl⟩
    · intro q₁ _ q₂ _ h
      have h1 := treeFourierVec_injective hd (congrArg Prod.fst h)
      have h2 := treeFourierVec_injective hd (congrArg Prod.snd h)
      exact Prod.ext h1 h2
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpSS, hpk⟩
      rcases Finset.mem_product.mp hpSS with ⟨hp1, hp2⟩
      dsimp only [S] at hp1 hp2
      rw [hsup.1] at hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨q1, _, hq1⟩
      rcases Finset.mem_image.mp hp2 with ⟨q2, _, hq2⟩
      refine ⟨(q1, q2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hq1 hq2⟩
      rw [← hq1, ← hq2] at hpk
      exact hpk
  let badSame := (Finset.univ : Finset (P × P)).filter fun q => q.1.1 = q.2.1
  let badDiff := (Finset.univ : Finset (P × P)).filter fun q =>
    ∃ hne : q.1.1 ≠ q.2.1, k ≤ (lcaDepth hd q.1.1 q.2.1 hne).1
  have hcover : badP ⊆ badSame ∪ badDiff := by
    intro q hq
    rw [Finset.mem_filter] at hq
    by_cases hsame : q.1.1 = q.2.1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame, ?_⟩
      exact (claim4_2_lca_depth_bound hd q.1.1 q.2.1 hsame q.1.2 q.2.2).2 k hq.2
  have hsame_bound : badSame.card * 2 ^ (d - 1) ≤ S.card ^ 2 := by
    have heq_same : badSame.card = 2 ^ (3 * (d - 1)) := by
      let f : (Fin (d - 1) → Bool) × Finset (Fin (d - 1)) × Finset (Fin (d - 1)) → P × P :=
        fun ⟨b, U₁, U₂⟩ => ((b, U₁), (b, U₂))
      have hbij : badSame = Finset.univ.image f := by
        ext q
        simp only [badSame, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro heq
          exact ⟨(q.1.1, q.1.2, q.2.2), Prod.ext (Prod.ext rfl rfl) (Prod.ext heq rfl)⟩
        · rintro ⟨⟨b, U₁, U₂⟩, rfl⟩
          rfl
      rw [hbij, Finset.card_image_of_injective]
      · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, Fintype.card_finset, ← pow_add]
        congr 1; omega
      · rintro ⟨b₁, U₁, U₂⟩ ⟨b₁', U₁', U₂'⟩ heq
        have h1 := congrArg (fun x => x.1.1) heq
        have h2 := congrArg (fun x => x.1.2) heq
        have h3 := congrArg (fun x => x.2.2) heq
        exact Prod.ext h1 (Prod.ext h2 h3)
    rw [heq_same, hScard]
    rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdiff_bound : badDiff.card * 2 ^ k ≤ S.card ^ 2 := by
    by_cases hk_lt : k < d - 1
    · let f : (Fin (d - 1) → Bool) × (Fin (d - 1 - k) → Bool) ×
          Finset (Fin (d - 1)) × Finset (Fin (d - 1)) → P × P :=
        fun ⟨b₁, tailBits, U₁, U₂⟩ =>
          ((b₁, U₁), (fun r => if hr : r.1 < k then b₁ r else tailBits ⟨r.1 - k, by omega⟩, U₂))
      have hsub : badDiff ⊆ Finset.univ.image f := by
        intro q hq
        rw [Finset.mem_filter] at hq
        rcases hq.2 with ⟨hne, hle⟩
        refine Finset.mem_image.mpr ⟨(q.1.1, fun t => q.2.1 ⟨t.1 + k, by omega⟩, q.1.2, q.2.2),
          Finset.mem_univ _, ?_⟩
        dsimp only [f]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        funext r
        dsimp only
        split_ifs with hr
        · exact (lcaDepth_spec hd q.1.1 q.2.1 hne).2 r (lt_of_lt_of_le hr hle)
        · have hrlt : r.1 < d - 1 := r.isLt
          have hreq : (⟨r.1 - k + k, by omega⟩ : Fin (d - 1)) = r :=
            Fin.ext (by change r.1 - k + k = r.1; omega)
          rw [hreq]
      have hcard_im : (Finset.univ.image f).card ≤ 2 ^ (4 * (d - 1) - k) := by
        refine Finset.card_image_le.trans ?_
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, Fintype.card_finset, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hbad_le : badDiff.card ≤ 2 ^ (4 * (d - 1) - k) := (Finset.card_le_card hsub).trans hcard_im
      calc badDiff.card * 2 ^ k
          ≤ 2 ^ (4 * (d - 1) - k) * 2 ^ k := Nat.mul_le_mul_right _ hbad_le
        _ = 2 ^ (4 * (d - 1)) := by rw [← pow_add]; congr 1; omega
        _ = S.card ^ 2 := by rw [hScard, ← pow_mul]; congr 1; omega
    · have hemp : badDiff = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        rw [Finset.mem_filter] at hq
        rcases hq.2 with ⟨hne, hle⟩
        have hlt := (lcaDepth hd q.1.1 q.2.1 hne).isLt
        omega
      rw [hemp, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
  have hnat_bound : bad.card * (2 ^ k * 2 ^ (d - 1)) ≤ (2 ^ (d - 1) + 2 ^ k) * S.card ^ 2 := by
    have hbad_le : bad.card ≤ badSame.card + badDiff.card := by
      rw [← hbad_eq]
      exact (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    calc bad.card * (2 ^ k * 2 ^ (d - 1))
        ≤ (badSame.card + badDiff.card) * (2 ^ k * 2 ^ (d - 1)) := Nat.mul_le_mul_right _ hbad_le
      _ = badSame.card * 2 ^ (d - 1) * 2 ^ k + badDiff.card * 2 ^ k * 2 ^ (d - 1) := by ring
      _ ≤ S.card ^ 2 * 2 ^ k + S.card ^ 2 * 2 ^ (d - 1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hsame_bound) (Nat.mul_le_mul_right _ hdiff_bound)
      _ = (2 ^ (d - 1) + 2 ^ k) * S.card ^ 2 := by ring
  have hq_bound : (bad.card : ℚ) / (S.card : ℚ) ^ 2 ≤ (2 : ℚ)⁻¹ ^ k + (2 : ℚ)⁻¹ ^ (d - 1) := by
    have hSpos : (0 : ℚ) < (S.card : ℚ) ^ 2 := by
      rw [hScard]; positivity
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ k * (2 : ℚ) ^ (d - 1) := by positivity
    have hnat_q : (bad.card : ℚ) * ((2 : ℚ) ^ k * (2 : ℚ) ^ (d - 1)) ≤
        ((2 : ℚ) ^ (d - 1) + (2 : ℚ) ^ k) * (S.card : ℚ) ^ 2 := by
      exact_mod_cast hnat_bound
    have hdiv1 : (bad.card : ℚ) / (S.card : ℚ) ^ 2 ≤
        ((2 : ℚ) ^ (d - 1) + (2 : ℚ) ^ k) / ((2 : ℚ) ^ k * (2 : ℚ) ^ (d - 1)) := by
      rw [div_le_div_iff₀ hSpos hpow_pos]
      linarith
    have hsplit : ((2 : ℚ) ^ (d - 1) + (2 : ℚ) ^ k) / ((2 : ℚ) ^ k * (2 : ℚ) ^ (d - 1)) =
        (2 : ℚ)⁻¹ ^ k + (2 : ℚ)⁻¹ ^ (d - 1) := by
      have hk_nz : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have hd_nz : (2 : ℚ) ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) (by norm_num)
      rw [inv_pow, inv_pow, add_div]
      field_simp [hk_nz, hd_nz]
    linarith
  have hr_bound : (bad.card : ℝ) / (S.card : ℝ) ^ 2 ≤ (2 : ℝ)⁻¹ ^ k + (2 : ℝ)⁻¹ ^ (d - 1) := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr hq_bound
    push_cast at hcast
    exact hcast
  exact ⟨hScard, hnat_bound, hq_bound, hr_bound⟩

/-! ## Section 4: Greedy Root-Variable Elimination & `BinaryMachine.Program` Compiler -/

/-- Root-variable hyperplane restriction contrast (`HHLO '24` Sec. 5): restricting `fullTreeFn hd`
(`d ≥ 2`) along `γ₀ = e₀` (`x₀ = a₀`) halves (in fact reduces to `1/4`) the Fourier sparsity:
`|supp(f|_{e₀^⊥ + a})| ≤ 2^{2d-4} ≤ 2^{2d-3} = |S| / 2`. -/
theorem fullTreeFn_root_variable_eliminates_half {d : Nat} (hd2 : 2 ≤ d)
    (a : Assignment (2 ^ d - 1)) :
    let hd : 1 ≤ d := le_trans (by norm_num) hd2
    let γ₀ : Assignment (2 ^ d - 1) := vecUnit (2 ^ d - 1) ⟨0, by
      have hp : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd2
      omega⟩
    let V := orthComp (Submodule.span (ZMod 2) {vecZMod γ₀})
    fourierSparsity ℚ (boolSign ℚ (restrictFn (fullTreeFn hd) V a)) ≤ 2 ^ (2 * d - 4) ∧
    2 * fourierSparsity ℚ (boolSign ℚ (restrictFn (fullTreeFn hd) V a)) ≤
      fourierSparsity ℚ (boolSign ℚ (fullTreeFn hd)) := by
  intro hd γ₀ V
  let i₀ : Fin (2 ^ d - 1) := ⟨0, by
    have hp : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd2
    omega⟩
  let z₀ : Fin (d - 1) := ⟨0, by omega⟩
  have hroot_node : ∀ bInit : Fin (d - 1) → Bool,
      initNodeAt hd bInit ⟨0, by omega⟩ = i₀ := by
    intro bInit
    apply Fin.ext
    rfl
  have horthV : orthComp V = Submodule.span (ZMod 2) {vecZMod γ₀} := orthComp_orthComp _
  have hxor_e0 : ∀ (b : Fin (d - 1) → Bool) (U : Finset (Fin (d - 1))),
      z₀ ∈ U → vecXor (treeFourierVec hd b (U.erase z₀)) (treeFourierVec hd b U) = γ₀ := by
    intro b U hzU
    funext idx
    dsimp only [vecXor, treeFourierVec, γ₀, vecUnit]
    by_cases hidx : idx = i₀
    · subst hidx
      have hnot_par : i₀ ≠ leafParent hd b :=
        (hroot_node b) ▸ initNodeAt_ne_leafParent hd b b z₀
      have hi_erase : ¬ ∃ t ∈ U.erase z₀, i₀ = initNodeAt hd b ⟨t.1, by omega⟩ := by
        rintro ⟨t, ht, hteq⟩
        have hteq' : nodeAt (padLast hd b false) ⟨0, by omega⟩ =
            nodeAt (padLast hd b false) ⟨t.1, by omega⟩ := (hroot_node b).symm.trans hteq
        have hzero : t = z₀ := by
          have hnode := ((nodeAt_eq_iff _ _ _ _).mp hteq').1
          exact Fin.ext (by simpa [z₀] using (congrArg Fin.val hnode).symm)
        subst hzero
        exact Finset.notMem_erase z₀ U ht
      have hi_in : ∃ t ∈ U, i₀ = initNodeAt hd b ⟨t.1, by omega⟩ :=
        ⟨z₀, hzU, (hroot_node b).symm⟩
      have hL : decide (i₀ = leafParent hd b ∨ ∃ t ∈ U.erase z₀, i₀ = initNodeAt hd b ⟨t.1, by omega⟩) =
          false :=
        decide_eq_false (by rintro (h | h) <;> [exact hnot_par h; exact hi_erase h])
      have hR : decide (i₀ = leafParent hd b ∨ ∃ t ∈ U, i₀ = initNodeAt hd b ⟨t.1, by omega⟩) =
          true :=
        decide_eq_true (Or.inr hi_in)
      rw [hL, hR]
      rfl
    · have hsame : (idx = leafParent hd b ∨ ∃ t ∈ U.erase z₀, idx = initNodeAt hd b ⟨t.1, by omega⟩) ↔
          (idx = leafParent hd b ∨ ∃ t ∈ U, idx = initNodeAt hd b ⟨t.1, by omega⟩) := by
        constructor
        · rintro (h | ⟨t, ht, hnd⟩)
          · exact Or.inl h
          · exact Or.inr ⟨t, (Finset.mem_erase.mp ht).2, hnd⟩
        · rintro (h | ⟨t, ht, hnd⟩)
          · exact Or.inl h
          · by_cases htz : t = z₀
            · subst htz; exact False.elim (hidx (hnd.trans (hroot_node b)))
            · exact Or.inr ⟨t, Finset.mem_erase.mpr ⟨htz, ht⟩, hnd⟩
      rw [decide_eq_false hidx, decide_eq_decide.mpr hsame, Bool.xor_self]
  have hproj_erase : ∀ (b : Fin (d - 1) → Bool) (U : Finset (Fin (d - 1))),
      z₀ ∈ U → adjointProj V (treeFourierVec hd b (U.erase z₀)) =
        adjointProj V (treeFourierVec hd b U) := by
    intro b U hzU
    have hproj : adjointProj V (vecXor (treeFourierVec hd b (U.erase z₀))
        (treeFourierVec hd b U)) = vecZero (subspaceDim V) := by
      rw [hxor_e0 b U hzU, adjointProj_eq_zero_iff, horthV]
      exact Submodule.subset_span rfl
    rw [PNP.HHLAffineSubspaceFourierCore.adjointProj_xor] at hproj
    exact (vecXor_eq_zero_iff _ _).mp hproj
  have hcoeff_val : ∀ (b : Fin (d - 1) → Bool) (U : Finset (Fin (d - 1))),
      fourierCoeff ℚ (boolSign ℚ (fullTreeFn hd)) (treeFourierVec hd b U) =
        (2 ^ (d - 1) : ℚ)⁻¹ * ∏ t ∈ U, walshSignF ℚ (b t) := by
    intro b U
    rw [fourierCoeff_fullTreeFn hd]
    rw [Finset.sum_eq_single (b, U)]
    · simp
    · intro q _ hne
      have hne_v : treeFourierVec hd b U ≠ treeFourierVec hd q.1 q.2 :=
        fun h => hne (treeFourierVec_injective hd h).symm
      simp only [hne_v, ↓reduceIte]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hsub : fourierSupport ℚ (boolSign ℚ (restrictFn (fullTreeFn hd) V a)) ⊆
      ((Finset.univ.filter fun bInit : Fin (d - 1) → Bool => bInit z₀ = a i₀) ×ˢ
        (Finset.univ.filter fun U : Finset (Fin (d - 1)) => z₀ ∉ U)).image
        (fun q => adjointProj V (treeFourierVec hd q.1 q.2)) := by
    intro β hβ
    rw [mem_fourierSupport] at hβ
    have hres : boolSign ℚ (restrictFn (fullTreeFn hd) V a) =
        restrictFn (boolSign ℚ (fullTreeFn hd)) V a := rfl
    rw [hres, fourierCoeff_restrictFn (by norm_num : (2 : ℚ) ≠ 0) _ V a β] at hβ
    by_contra hnot
    apply hβ
    let F := Finset.univ.filter fun s' : Assignment (2 ^ d - 1) => adjointProj V s' = β
    let S := fourierSupport ℚ (boolSign ℚ (fullTreeFn hd))
    have hsplit_F : ∑ s' ∈ F, walshCharF ℚ s' a * fourierCoeff ℚ (boolSign ℚ (fullTreeFn hd)) s' =
        ∑ s' ∈ F ∩ S, walshCharF ℚ s' a * fourierCoeff ℚ (boolSign ℚ (fullTreeFn hd)) s' := by
      rw [← Finset.sum_subset (Finset.inter_subset_left)]
      intro s' hsF hsFS
      have hns : s' ∉ S := fun h => hsFS (Finset.mem_inter.mpr ⟨hsF, h⟩)
      have hc0 : fourierCoeff ℚ (boolSign ℚ (fullTreeFn hd)) s' = 0 := by
        by_contra hnz; exact hns ((mem_fourierSupport _ _).mpr hnz)
      rw [hc0, mul_zero]
    rw [hsplit_F]
    let P_base := ((Finset.univ.filter fun b : Fin (d - 1) → Bool => b z₀ ≠ a i₀) ×ˢ
        (Finset.univ.filter fun U : Finset (Fin (d - 1)) => z₀ ∉ U)).filter fun q =>
      adjointProj V (treeFourierVec hd q.1 q.2) = β
    let pairMap : ((Fin (d - 1) → Bool) × Finset (Fin (d - 1))) × Bool → Assignment (2 ^ d - 1) :=
      fun ⟨q, flag⟩ => treeFourierVec hd q.1 (if flag then insert z₀ q.2 else q.2)
    have hbij_FS :
        ∑ s' ∈ F ∩ S, walshCharF ℚ s' a * fourierCoeff ℚ (boolSign ℚ (fullTreeFn hd)) s' =
        ∑ q ∈ P_base,
          (walshCharF ℚ (treeFourierVec hd q.1 q.2) a *
            fourierCoeff ℚ (boolSign ℚ (fullTreeFn hd)) (treeFourierVec hd q.1 q.2) +
          walshCharF ℚ (treeFourierVec hd q.1 (insert z₀ q.2)) a *
            fourierCoeff ℚ (boolSign ℚ (fullTreeFn hd)) (treeFourierVec hd q.1 (insert z₀ q.2))) := by
      have hsum_pair :
          ∑ p ∈ P_base ×ˢ (Finset.univ : Finset Bool),
            walshCharF ℚ (pairMap p) a * fourierCoeff ℚ (boolSign ℚ (fullTreeFn hd)) (pairMap p) =
          ∑ q ∈ P_base,
            (walshCharF ℚ (treeFourierVec hd q.1 q.2) a *
              fourierCoeff ℚ (boolSign ℚ (fullTreeFn hd)) (treeFourierVec hd q.1 q.2) +
            walshCharF ℚ (treeFourierVec hd q.1 (insert z₀ q.2)) a *
              fourierCoeff ℚ (boolSign ℚ (fullTreeFn hd)) (treeFourierVec hd q.1 (insert z₀ q.2))) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Fintype.sum_bool, add_comm]
        rfl
      rw [← hsum_pair]
      symm
      have hsup := (fourierSupport_fullTreeFn_eq hd).1
      refine Finset.sum_bij (fun p _ => pairMap p) ?_ ?_ ?_ ?_
      · intro ⟨⟨b, U⟩, flag⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hpB, _⟩
        rcases Finset.mem_filter.mp hpB with ⟨hpBU, hpproj⟩
        refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · cases flag
          · exact hpproj
          · simp only [pairMap, ↓reduceIte]
            have hzins : z₀ ∈ insert z₀ U := Finset.mem_insert_self z₀ U
            have her : (insert z₀ U).erase z₀ = U :=
              Finset.erase_insert (Finset.mem_filter.mp (Finset.mem_product.mp hpBU).2).2
            rw [← hproj_erase b (insert z₀ U) hzins, her]
            exact hpproj
        · change pairMap ((b, U), flag) ∈ S
          dsimp only [S]
          rw [hsup]
          exact Finset.mem_image.mpr ⟨(b, if flag then insert z₀ U else U), Finset.mem_univ _, rfl⟩
      · rintro ⟨⟨b₁, U₁⟩, fl₁⟩ hp₁ ⟨⟨b₂, U₂⟩, fl₂⟩ hp₂ heq
        have hz1 : z₀ ∉ U₁ :=
          (Finset.mem_filter.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).1).2).2
        have hz2 : z₀ ∉ U₂ :=
          (Finset.mem_filter.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).1).2).2
        dsimp only [pairMap] at heq
        have hinj := @treeFourierVec_injective d hd (b₁, if fl₁ then insert z₀ U₁ else U₁)
          (b₂, if fl₂ then insert z₀ U₂ else U₂) heq
        have hb : b₁ = b₂ := congrArg Prod.fst hinj
        have hU : (if fl₁ then insert z₀ U₁ else U₁) = (if fl₂ then insert z₀ U₂ else U₂) :=
          congrArg Prod.snd hinj
        cases fl₁ <;> cases fl₂
        · simp only [Bool.false_eq_true, ↓reduceIte] at hU
          exact Prod.ext (Prod.ext hb hU) rfl
        · simp only [Bool.false_eq_true, ↓reduceIte] at hU
          exfalso
          have : z₀ ∈ U₁ := by rw [hU]; exact Finset.mem_insert_self z₀ U₂
          exact hz1 this
        · simp only [Bool.false_eq_true, ↓reduceIte] at hU
          exfalso
          have : z₀ ∈ U₂ := by rw [← hU]; exact Finset.mem_insert_self z₀ U₁
          exact hz2 this
        · simp only [↓reduceIte] at hU
          have hU' : U₁ = U₂ := by
            have := congrArg (fun s => Finset.erase s z₀) hU
            simpa [Finset.erase_insert hz1, Finset.erase_insert hz2] using this
          exact Prod.ext (Prod.ext hb hU') rfl
      · intro s' hs'
        rcases Finset.mem_inter.mp hs' with ⟨hsF, hsS⟩
        have hs'_proj : adjointProj V s' = β := (Finset.mem_filter.mp hsF).2
        have hsup := (fourierSupport_fullTreeFn_eq hd).1
        rw [show S = fourierSupport ℚ (boolSign ℚ (fullTreeFn hd)) from rfl, hsup] at hsS
        rcases Finset.mem_image.mp hsS with ⟨⟨b, U⟩, _, rfl⟩
        have hba : b z₀ ≠ a i₀ := by
          intro hba_eq
          apply hnot
          by_cases hzU : z₀ ∈ U
          · refine Finset.mem_image.mpr ⟨(b, U.erase z₀), Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba_eq⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩⟩, ?_⟩
            rw [hproj_erase b U hzU, hs'_proj]
          · refine Finset.mem_image.mpr ⟨(b, U), Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba_eq⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzU⟩⟩, hs'_proj⟩
        by_cases hzU : z₀ ∈ U
        · refine ⟨((b, U.erase z₀), true), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩⟩, ?_⟩,
            Finset.mem_univ _⟩, ?_⟩
          · rw [hproj_erase b U hzU, hs'_proj]
          · dsimp only [pairMap]; simp [Finset.insert_erase hzU]
        · refine ⟨((b, U), false), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzU⟩⟩, hs'_proj⟩,
            Finset.mem_univ _⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij_FS]
    refine Finset.sum_eq_zero fun q hq => ?_
    rcases q with ⟨b, U⟩
    rcases Finset.mem_filter.mp hq with ⟨hqBU, _⟩
    have hba : b z₀ ≠ a i₀ := (Finset.mem_filter.mp (Finset.mem_product.mp hqBU).1).2
    have hzU : z₀ ∉ U := (Finset.mem_filter.mp (Finset.mem_product.mp hqBU).2).2
    have her : (insert z₀ U).erase z₀ = U := Finset.erase_insert hzU
    have hxor_pair : treeFourierVec hd b (insert z₀ U) = vecXor (treeFourierVec hd b U) γ₀ := by
      have hx := hxor_e0 b (insert z₀ U) (Finset.mem_insert_self z₀ U)
      rw [her] at hx
      calc treeFourierVec hd b (insert z₀ U)
          = vecXor (treeFourierVec hd b U) (vecXor (treeFourierVec hd b U)
              (treeFourierVec hd b (insert z₀ U))) := (vecXor_cancel_left _ _).symm
        _ = vecXor (treeFourierVec hd b U) γ₀ := by rw [hx]
    dsimp only
    rw [hcoeff_val b U, hcoeff_val b (insert z₀ U), hxor_pair, ← walshCharF_mul_left ℚ,
      Finset.prod_insert hzU]
    have hwalsh_e0 : walshCharF ℚ γ₀ a = walshSignF ℚ (a i₀) := by
      dsimp only [walshCharF, γ₀]; rw [f2Dot_unit_left]
    have hcancel_sign : 1 + walshSignF ℚ (a i₀) * walshSignF ℚ (b z₀) = 0 := by
      cases h1 : a i₀ <;> cases h2 : b z₀ <;> simp_all [walshSignF]
    rw [hwalsh_e0]
    calc walshCharF ℚ (treeFourierVec hd b U) a * ((2 ^ (d - 1) : ℚ)⁻¹ * ∏ t ∈ U, walshSignF ℚ (b t)) +
          walshCharF ℚ (treeFourierVec hd b U) a * walshSignF ℚ (a i₀) *
            ((2 ^ (d - 1) : ℚ)⁻¹ * (walshSignF ℚ (b z₀) * ∏ t ∈ U, walshSignF ℚ (b t)))
        = walshCharF ℚ (treeFourierVec hd b U) a * ((2 ^ (d - 1) : ℚ)⁻¹ * ∏ t ∈ U, walshSignF ℚ (b t)) *
            (1 + walshSignF ℚ (a i₀) * walshSignF ℚ (b z₀)) := by ring
      _ = 0 := by rw [hcancel_sign, mul_zero]
  have hsp_le : fourierSparsity ℚ (boolSign ℚ (restrictFn (fullTreeFn hd) V a)) ≤ 2 ^ (2 * d - 4) := by
    have hdr : 1 ≤ d - 1 := by omega
    have hcard_b : (Finset.univ.filter fun bInit : Fin (d - 1) → Bool => bInit z₀ = a i₀).card =
        2 ^ (d - 2) := by
      let restEquiv : (Fin (d - 2) → Bool) ≃
          { bInit : Fin (d - 1) → Bool // bInit z₀ = a i₀ } :=
        { toFun := fun g => ⟨fun r => if hr : r.1 = 0 then a i₀ else g ⟨r.1 - 1, by
            have hrlt : r.1 < d - 1 := r.isLt; omega⟩, by dsimp only [z₀]; simp⟩
          invFun := fun b => fun j => b.1 ⟨j.1 + 1, by omega⟩
          left_inv := fun g => by funext j; simp
          right_inv := fun ⟨b, hb⟩ => by
            apply Subtype.ext
            funext r
            by_cases hr : r.1 = 0
            · have hr0 : r = z₀ := Fin.ext hr
              subst hr0; simpa [z₀] using hb.symm
            · have hrlt : r.1 < d - 1 := r.isLt
              simp only [hr, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp only; omega) }
      have hbij : (Finset.univ.filter fun bInit : Fin (d - 1) → Bool => bInit z₀ = a i₀).card =
          Fintype.card (Fin (d - 2) → Bool) := by
        refine Finset.card_bij (fun b hb => restEquiv.symm ⟨b, (Finset.mem_filter.mp hb).2⟩)
          ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro b₁ hb₁ b₂ hb₂ h
          exact Subtype.ext_iff.mp (restEquiv.symm.injective h)
        · intro g _
          exact ⟨(restEquiv g).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (restEquiv g).2⟩,
            by simp⟩
      rw [hbij]
      simp [Fintype.card_fun, Fintype.card_bool]
    have hcard_U : (Finset.univ.filter fun U : Finset (Fin (d - 1)) => z₀ ∉ U).card =
        2 ^ (d - 2) := by
      let emb1 : Fin (d - 2) ↪ Fin (d - 1) :=
        ⟨fun j => ⟨j.1 + 1, by omega⟩,
          fun j₁ j₂ h => Fin.ext (by
            have hv : j₁.1 + 1 = j₂.1 + 1 := congrArg (Fin.val (n := d - 1)) h
            omega)⟩
      let restPow : Finset (Fin (d - 2)) ≃ { U : Finset (Fin (d - 1)) // z₀ ∉ U } :=
        { toFun := fun T => ⟨T.map emb1, by
            simp only [Finset.mem_map, not_exists, not_and]
            intro j _ h
            have hv : j.1 + 1 = z₀.1 := congrArg (Fin.val (n := d - 1)) h
            have hz0 : z₀.1 = 0 := rfl
            omega⟩
          invFun := fun U => Finset.univ.filter fun j => emb1 j ∈ U.1
          left_inv := fun T => by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · rintro ⟨j', hj', hjeq⟩
              have hv : j'.1 + 1 = j.1 + 1 := congrArg (Fin.val (n := d - 1)) hjeq
              have hj_eq : j' = j := Fin.ext (by omega)
              subst hj_eq; exact hj'
            · intro hj; exact ⟨j, hj, rfl⟩
          right_inv := fun ⟨U, hU⟩ => by
            apply Subtype.ext
            ext r
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro hrU
              have hrlt : r.1 < d - 1 := r.isLt
              have hr_pos : 0 < r.1 := by
                by_contra h0
                have hr0 : r = z₀ := Fin.ext (by dsimp only [z₀]; omega)
                exact hU (hr0 ▸ hrU)
              have hemb : emb1 ⟨r.1 - 1, by omega⟩ = r := Fin.ext (by change (r.1 - 1) + 1 = r.1; omega)
              refine ⟨⟨r.1 - 1, by omega⟩, ?_, hemb⟩
              rw [hemb]
              exact hrU }
      have hbij : (Finset.univ.filter fun U : Finset (Fin (d - 1)) => z₀ ∉ U).card =
          Fintype.card (Finset (Fin (d - 2))) := by
        refine Finset.card_bij (fun U hU => restPow.symm ⟨U, (Finset.mem_filter.mp hU).2⟩)
          ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro U₁ hU₁ U₂ hU₂ h
          exact Subtype.ext_iff.mp (restPow.symm.injective h)
        · intro T _
          exact ⟨(restPow T).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (restPow T).2⟩,
            by simp⟩
      rw [hbij]
      simp [Fintype.card_finset]
    change (fourierSupport ℚ (boolSign ℚ (restrictFn (fullTreeFn hd) V a))).card ≤ 2 ^ (2 * d - 4)
    calc (fourierSupport ℚ (boolSign ℚ (restrictFn (fullTreeFn hd) V a))).card
        ≤ (((Finset.univ.filter fun bInit : Fin (d - 1) → Bool => bInit z₀ = a i₀) ×ˢ
            (Finset.univ.filter fun U : Finset (Fin (d - 1)) => z₀ ∉ U)).image
            (fun q => adjointProj V (treeFourierVec hd q.1 q.2))).card :=
            Finset.card_le_card hsub
      _ ≤ ((Finset.univ.filter fun bInit : Fin (d - 1) → Bool => bInit z₀ = a i₀) ×ˢ
            (Finset.univ.filter fun U : Finset (Fin (d - 1)) => z₀ ∉ U)).card :=
            Finset.card_image_le
      _ = 2 ^ (d - 2) * 2 ^ (d - 2) := by rw [Finset.card_product, hcard_b, hcard_U]
      _ = 2 ^ (2 * d - 4) := by rw [← pow_add]; congr 1; omega
  refine ⟨hsp_le, ?_⟩
  rw [(fourierSupport_fullTreeFn_eq hd).2]
  have hmul : 2 * 2 ^ (2 * d - 4) ≤ 2 ^ (2 * d - 2) := by
    have hpow1 : 2 * 2 ^ (2 * d - 4) = 2 ^ (2 * d - 4 + 1) := by rw [pow_succ, mul_comm]
    rw [hpow1]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ## Section 5: `QueryDT` to `BinaryMachine.Program` Compiler & Barrier Synthesis -/

/-- Shift every non-halting state target in a `BinaryMachine.Program` row by `+ offset`. -/
def shiftInstr (offset : Nat) (ins : BinaryMachine.Instruction) : BinaryMachine.Instruction :=
  if ins.2 = 0 then (0, 0) else (ins.1 + offset, ins.2)

/-- Shift an entire `BinaryMachine.Program` block to start at control index `offset`. -/
def shiftProgram (offset : Nat) (p : BinaryMachine.Program) : BinaryMachine.Program :=
  p.map (List.map (shiftInstr offset))

/-- `count` tape-head move states stepping sequentially along `baseState, ..., baseState + count - 1`. -/
def constActionRows (op baseState count : Nat) : BinaryMachine.Program :=
  (List.range count).map fun k => [(baseState + k + 1, op), (baseState + k + 1, op), (baseState + k + 1, op)]

/-- Compile any query decision tree `T : QueryDT n Bool` (at current tape head `pos`)
into an explicit `PNP.BinaryMachine.Program`. -/
def compileQueryDT {n : Nat} (pos : Nat) : QueryDT n Bool → BinaryMachine.Program
  | .leaf b =>
      [[(1, if b then 5 else 4), (1, if b then 5 else 4), (1, if b then 5 else 4)],
       [(0, 0), (0, 0), (0, 0)]]
  | .branch i k =>
      let m := if pos ≤ i.1 then i.1 - pos else pos - i.1
      let op := if pos ≤ i.1 then 2 else 1
      let pF := compileQueryDT i.1 (k false)
      let pT := compileQueryDT i.1 (k true)
      let offF := m + 1
      let offT := m + 1 + pF.length
      let dispatchRow : List BinaryMachine.Instruction := [(0, 0), (offF, 4), (offT, 5)]
      constActionRows op 0 m ++ [dispatchRow] ++ shiftProgram offF pF ++ shiftProgram offT pT

/-- Fuel bound sufficient for `BinaryMachine.evaluate (compileQueryDT 0 T)` on `n`-bit inputs. -/
def queryDTFuel (n : Nat) : QueryDT n Bool → Nat
  | .leaf _ => 1
  | .branch _ k => n + 1 + max (queryDTFuel n (k false)) (queryDTFuel n (k true))

/-- Linear fuel upper bound `queryDTFuel n T ≤ dtDepth T * (n + 1) + 1`. -/
theorem queryDTFuel_le (n : Nat) (T : QueryDT n Bool) :
    queryDTFuel n T ≤ dtDepth T * (n + 1) + 1 := by
  induction T with
  | leaf b => simp [queryDTFuel, dtDepth]
  | branch i k ih =>
      dsimp only [queryDTFuel, dtDepth]
      have hF := ih false
      have hT := ih true
      have hm : max (queryDTFuel n (k false)) (queryDTFuel n (k true)) ≤
          max (dtDepth (k false)) (dtDepth (k true)) * (n + 1) + 1 := by
        rcases le_total (dtDepth (k false)) (dtDepth (k true)) with hle | hle
        · rw [max_eq_right hle]
          exact max_le (hF.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) 1)) hT
        · rw [max_eq_left hle]
          exact max_le hF (hT.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) 1))
      calc n + 1 + max (queryDTFuel n (k false)) (queryDTFuel n (k true))
          ≤ n + 1 + (max (dtDepth (k false)) (dtDepth (k true)) * (n + 1) + 1) :=
              Nat.add_le_add_left hm _
        _ = (max (dtDepth (k false)) (dtDepth (k true)) + 1) * (n + 1) + 1 := by ring

private def tapeWord {n : Nat} (x : Assignment n) : List BinaryMachine.Symbol :=
  (List.ofFn x).map some

private theorem tapeWord_length {n : Nat} (x : Assignment n) : (tapeWord x).length = n := by
  simp [tapeWord]

/-- Finite tape configuration holding `List.ofFn x` with head positioned at index `pos`. -/
def tapeOfAt {n : Nat} (x : Assignment n) (pos : Nat) : BinaryMachine.TapeData :=
  let w := tapeWord x
  ((w.take pos).reverse, (w[pos]?).getD none, w.drop (pos + 1))

private theorem tapeOfAt_zero {n : Nat} (x : Assignment n) :
    tapeOfAt x 0 = (BinaryMachine.initial (List.ofFn x)).2 := by
  dsimp only [tapeOfAt, tapeWord, BinaryMachine.initial]
  cases (List.ofFn x).map some <;> rfl

private theorem tapeOfAt_right {n : Nat} (x : Assignment n) {pos : Nat} (hpos : pos + 1 < n) :
    BinaryMachine.right (tapeOfAt x pos) = tapeOfAt x (pos + 1) := by
  let w := tapeWord x
  have hw_len : w.length = n := tapeWord_length x
  have hp1 : pos < w.length := by omega
  have hp2 : pos + 1 < w.length := by omega
  have hdrop : w.drop (pos + 1) = w[pos + 1] :: w.drop (pos + 2) :=
    List.drop_eq_getElem_cons hp2
  have htake : w.take (pos + 1) = w.take pos ++ [w[pos]] :=
    List.take_succ_eq_append_getElem hp1
  change BinaryMachine.right ((w.take pos).reverse, (w[pos]?).getD none, w.drop (pos + 1)) =
    ((w.take (pos + 1)).reverse, (w[pos + 1]?).getD none, w.drop (pos + 1 + 1))
  dsimp only [BinaryMachine.right]
  rw [hdrop, htake, List.reverse_append, List.reverse_singleton, List.singleton_append]
  simp only [List.head?_cons, Option.getD_some, List.tail_cons]
  rw [List.getElem?_eq_getElem hp1, List.getElem?_eq_getElem hp2]
  rfl

private theorem tapeOfAt_left {n : Nat} (x : Assignment n) {pos : Nat}
    (hpos0 : 0 < pos) (hpos : pos < n) :
    BinaryMachine.left (tapeOfAt x pos) = tapeOfAt x (pos - 1) := by
  let w := tapeWord x
  have hw_len : w.length = n := tapeWord_length x
  have hp_prev : pos - 1 < w.length := by omega
  have hp_curr : pos < w.length := by omega
  have htake : w.take pos = w.take (pos - 1) ++ [w[pos - 1]] := by
    have hsucc : pos = (pos - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact List.take_succ_eq_append_getElem hp_prev
  have hdrop : w.drop (pos - 1 + 1) = w[pos] :: w.drop (pos + 1) := by
    have hsucc : pos - 1 + 1 = pos := by omega
    rw [hsucc]
    exact List.drop_eq_getElem_cons hp_curr
  change BinaryMachine.left ((w.take pos).reverse, (w[pos]?).getD none, w.drop (pos + 1)) =
    ((w.take (pos - 1)).reverse, (w[pos - 1]?).getD none, w.drop (pos - 1 + 1))
  dsimp only [BinaryMachine.left]
  rw [htake, hdrop, List.reverse_append, List.reverse_singleton, List.singleton_append]
  simp only [List.tail_cons, List.head?_cons, Option.getD_some]
  rw [List.getElem?_eq_getElem hp_prev, List.getElem?_eq_getElem hp_curr]
  rfl

private theorem tapeOfAt_write_same {n : Nat} (x : Assignment n) {pos : Fin n} :
    BinaryMachine.write (some (x pos)) (tapeOfAt x pos.1) = tapeOfAt x pos.1 := by
  let w := tapeWord x
  have hp : pos.1 < w.length := by rw [tapeWord_length]; exact pos.isLt
  have hget : (w[pos.1]?).getD none = some (x pos) := by
    rw [List.getElem?_eq_getElem hp]
    simp [w, tapeWord]
  change BinaryMachine.write (some (x pos)) ((w.take pos.1).reverse, (w[pos.1]?).getD none, w.drop (pos.1 + 1)) =
    ((w.take pos.1).reverse, (w[pos.1]?).getD none, w.drop (pos.1 + 1))
  dsimp only [BinaryMachine.write]
  exact Prod.ext rfl (Prod.ext hget.symm rfl)

private theorem executes_trans {C : Type} {st : ClockedSearch.Step C} {c₁ c₂ c₃ : C}
    {t₁ t₂ : Nat} (h1 : ClockedSearch.Executes st c₁ t₁ c₂)
    (h2 : ClockedSearch.Executes st c₂ t₂ c₃) :
    ClockedSearch.Executes st c₁ (t₁ + t₂) c₃ := by
  induction h1 with
  | refl _ => simpa using h2
  | next hs _ ih =>
      have : ClockedSearch.Executes st _ _ c₃ := ClockedSearch.Executes.next hs (ih h2)
      rwa [← Nat.add_right_comm] at this

private theorem encode_symbol_val (a : BinaryMachine.Symbol) :
    Encodable.encode a = match a with | none => 0 | some false => 1 | some true => 2 := by
  rcases a with _ | (_ | _) <;> decide

private theorem step_shift {prog sub : BinaryMachine.Program} {offset : Nat}
    (hlen : offset + sub.length ≤ prog.length)
    (hagree : ∀ q < sub.length, prog[offset + q]? = (sub[q]?).map (List.map (shiftInstr offset)))
    {c c' : BinaryMachine.Config} (hc : c.1 < sub.length)
    (hstep : BinaryMachine.step sub c = some c') :
    BinaryMachine.step prog (offset + c.1, c.2) = some (offset + c'.1, c'.2) ∧ c'.1 < sub.length := by
  rcases c with ⟨q, t⟩
  dsimp only at hc
  dsimp only [BinaryMachine.step, BinaryMachine.lookup] at hstep ⊢
  cases hrow : sub[q]? with
  | none => simp [hrow] at hstep
  | some row =>
      rw [hrow, Option.bind_some] at hstep
      have hprow : prog[offset + q]? = some (row.map (shiftInstr offset)) := by
        rw [hagree q hc, hrow]; rfl
      rw [hprow, Option.bind_some]
      cases hins : row[Encodable.encode t.2.1]? with
      | none => simp [hins] at hstep
      | some ins =>
          rw [hins, Option.bind_some] at hstep
          have hlt_sub : ins.1 < sub.length := by
            by_contra hnot
            simp [hnot] at hstep
          have hact_some : (BinaryMachine.action ins.2 t).isSome := by
            cases ha : BinaryMachine.action ins.2 t
            · simp [hlt_sub, ha] at hstep
            · rfl
          have hins_nz : ins.2 ≠ 0 := by
            intro hz
            rw [hz] at hact_some
            simp [BinaryMachine.action] at hact_some
          rw [List.getElem?_map, hins, Option.map_some, Option.bind_some]
          have hshift_eq : shiftInstr offset ins = (ins.1 + offset, ins.2) := by
            dsimp only [shiftInstr]; simp [hins_nz]
          rw [hshift_eq]
          have hlt_prog : ins.1 + offset < prog.length := by omega
          simp only [hlt_sub, ↓reduceIte] at hstep
          simp only [hlt_prog, ↓reduceIte]
          cases ha : BinaryMachine.action ins.2 t with
          | none => simp [ha] at hstep
          | some t' =>
              simp only [ha, Option.map_some, Option.some.injEq] at hstep ⊢
              subst hstep
              exact ⟨Prod.ext (by ring) rfl, hlt_sub⟩

private theorem haltOutput_shift {prog sub : BinaryMachine.Program} {offset : Nat}
    (hagree : ∀ q < sub.length, prog[offset + q]? = (sub[q]?).map (List.map (shiftInstr offset)))
    {c : BinaryMachine.Config} (hc : c.1 < sub.length) {out : Bool}
    (hhalt : BinaryMachine.haltOutput sub c = some out) :
    BinaryMachine.haltOutput prog (offset + c.1, c.2) = some out := by
  rcases c with ⟨q, t⟩
  dsimp only at hc
  dsimp only [BinaryMachine.haltOutput, BinaryMachine.lookup] at hhalt ⊢
  cases hrow : sub[q]? with
  | none => simp [hrow] at hhalt
  | some row =>
      rw [hrow, Option.bind_some] at hhalt
      have hprow : prog[offset + q]? = some (row.map (shiftInstr offset)) := by
        rw [hagree q hc, hrow]; rfl
      rw [hprow, Option.bind_some]
      cases hins : row[Encodable.encode t.2.1]? with
      | none => simp [hins] at hhalt
      | some ins =>
          rw [hins, Option.bind_some] at hhalt
          have hins0 : ins.2 = 0 := by
            by_contra hne; simp [hne] at hhalt
          rw [List.getElem?_map, hins, Option.map_some, Option.bind_some]
          dsimp only [shiftInstr]
          simp only [hins0, ↓reduceIte] at hhalt ⊢
          exact hhalt

private theorem executes_shift {prog sub : BinaryMachine.Program} {offset : Nat}
    (hlen : offset + sub.length ≤ prog.length)
    (hagree : ∀ q < sub.length, prog[offset + q]? = (sub[q]?).map (List.map (shiftInstr offset)))
    {c final : BinaryMachine.Config} {t : Nat} (hc : c.1 < sub.length)
    (hexec : ClockedSearch.Executes (BinaryMachine.step sub) c t final)
    {out : Bool} (hhalt : BinaryMachine.haltOutput sub final = some out) :
    ClockedSearch.Executes (BinaryMachine.step prog) (offset + c.1, c.2) t (offset + final.1, final.2) ∧
    BinaryMachine.haltOutput prog (offset + final.1, final.2) = some out := by
  induction hexec with
  | refl c =>
      exact ⟨ClockedSearch.Executes.refl _, haltOutput_shift hagree hc hhalt⟩
  | next hst _ ih =>
      obtain ⟨hst', hlt'⟩ := step_shift hlen hagree hc hst
      obtain ⟨hexec', hhalt'⟩ := ih hlt' hhalt
      exact ⟨ClockedSearch.Executes.next hst' hexec', hhalt'⟩

private theorem executes_constActionRows_right {prog : BinaryMachine.Program} {n : Nat}
    (x : Assignment n) (pos m k : Nat) (hkm : k ≤ m) (hbd : pos + m < n)
    (hlen : m < prog.length)
    (hrows : ∀ j < m, prog[j]? = some [(j + 1, 2), (j + 1, 2), (j + 1, 2)]) :
    ClockedSearch.Executes (BinaryMachine.step prog) (0, tapeOfAt x pos) k (k, tapeOfAt x (pos + k)) := by
  induction k with
  | zero => exact ClockedSearch.Executes.refl _
  | succ k ih =>
      have hk_le : k ≤ m := Nat.le_of_lt hkm
      have ih' := ih hk_le
      have hstep : BinaryMachine.step prog (k, tapeOfAt x (pos + k)) =
          some (k + 1, tapeOfAt x (pos + k + 1)) := by
        dsimp only [BinaryMachine.step, BinaryMachine.lookup]
        rw [hrows k hkm, Option.bind_some]
        let row : List BinaryMachine.Instruction := [(k + 1, 2), (k + 1, 2), (k + 1, 2)]
        have hins : row[Encodable.encode (tapeOfAt x (pos + k)).2.1]? = some (k + 1, 2) := by
          rw [encode_symbol_val]
          cases (tapeOfAt x (pos + k)).2.1 with
          | none => rfl
          | some b => cases b <;> rfl
        rw [show ([(k + 1, 2), (k + 1, 2), (k + 1, 2)] : List BinaryMachine.Instruction) = row from rfl,
          hins, Option.bind_some]
        have hk1 : k + 1 < prog.length := by omega
        have hr := tapeOfAt_right x (by omega : pos + k + 1 < n)
        have hact : BinaryMachine.action 2 (tapeOfAt x (pos + k)) =
            some (tapeOfAt x (pos + k + 1)) := by
          dsimp only [BinaryMachine.action]
          simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          rw [hr, add_assoc]
        simp only [hk1, ↓reduceIte]
        rw [hact]
        rfl
      exact executes_trans ih'
        (ClockedSearch.Executes.next hstep (ClockedSearch.Executes.refl _))

private theorem executes_constActionRows_left {prog : BinaryMachine.Program} {n : Nat}
    (x : Assignment n) (pos m k : Nat) (hkm : k ≤ m) (hmpos : m ≤ pos) (hbd : pos < n)
    (hlen : m < prog.length)
    (hrows : ∀ j < m, prog[j]? = some [(j + 1, 1), (j + 1, 1), (j + 1, 1)]) :
    ClockedSearch.Executes (BinaryMachine.step prog) (0, tapeOfAt x pos) k (k, tapeOfAt x (pos - k)) := by
  induction k with
  | zero => exact ClockedSearch.Executes.refl _
  | succ k ih =>
      have hk_le : k ≤ m := Nat.le_of_lt hkm
      have ih' := ih hk_le
      have hstep : BinaryMachine.step prog (k, tapeOfAt x (pos - k)) =
          some (k + 1, tapeOfAt x (pos - (k + 1))) := by
        dsimp only [BinaryMachine.step, BinaryMachine.lookup]
        rw [hrows k hkm, Option.bind_some]
        let row : List BinaryMachine.Instruction := [(k + 1, 1), (k + 1, 1), (k + 1, 1)]
        have hins : row[Encodable.encode (tapeOfAt x (pos - k)).2.1]? = some (k + 1, 1) := by
          rw [encode_symbol_val]
          cases (tapeOfAt x (pos - k)).2.1 with
          | none => rfl
          | some b => cases b <;> rfl
        rw [show ([(k + 1, 1), (k + 1, 1), (k + 1, 1)] : List BinaryMachine.Instruction) = row from rfl,
          hins, Option.bind_some]
        have hk1 : k + 1 < prog.length := by omega
        have hpos0 : 0 < pos - k := by omega
        have hl := tapeOfAt_left x hpos0 (by omega : pos - k < n)
        have hsub : pos - k - 1 = pos - (k + 1) := by omega
        have hact : BinaryMachine.action 1 (tapeOfAt x (pos - k)) =
            some (tapeOfAt x (pos - (k + 1))) := by
          dsimp only [BinaryMachine.action]
          simp only [↓reduceIte]
          rw [hl, hsub]
        simp only [hk1, ↓reduceIte]
        rw [hact]
        rfl
      exact executes_trans ih'
        (ClockedSearch.Executes.next hstep (ClockedSearch.Executes.refl _))

private theorem constActionRows_length (op baseState count : Nat) :
    (constActionRows op baseState count).length = count := by
  simp [constActionRows]

private theorem constActionRows_getElem (op count j : Nat) (hj : j < count) :
    GetElem?.getElem? (constActionRows op 0 count) j = some [(j + 1, op), (j + 1, op), (j + 1, op)] := by
  simp [constActionRows, hj]

private theorem compileQueryDT_length_pos {n : Nat} (pos : Nat) (T : QueryDT n Bool) :
    2 ≤ (compileQueryDT pos T).length := by
  cases T with
  | leaf _ => simp [compileQueryDT]
  | branch i k =>
      dsimp only [compileQueryDT]
      simp only [List.length_append, List.length_singleton, constActionRows_length, shiftProgram, List.length_map]
      have hT := compileQueryDT_length_pos i.1 (k true)
      omega

private theorem compileQueryDT_executes {n : Nat} (T : QueryDT n Bool) (x : Assignment n)
    (pos : Nat) (hpos : pos = 0 ∨ pos < n) :
    ∃ t ≤ queryDTFuel n T, ∃ final : BinaryMachine.Config,
      ClockedSearch.Executes (BinaryMachine.step (compileQueryDT pos T)) (0, tapeOfAt x pos) t final ∧
      BinaryMachine.haltOutput (compileQueryDT pos T) final = some (T.eval x) := by
  induction T generalizing pos with
  | leaf b =>
      dsimp only [compileQueryDT, queryDTFuel, PNP.QueryTFNP.QueryDT.eval]
      refine ⟨1, le_rfl, (1, BinaryMachine.write (some b) (tapeOfAt x pos)), ?_, ?_⟩
      · have hstep : BinaryMachine.step
            [[(1, if b then 5 else 4), (1, if b then 5 else 4), (1, if b then 5 else 4)],
             [(0, 0), (0, 0), (0, 0)]]
            (0, tapeOfAt x pos) =
            some (1, BinaryMachine.write (some b) (tapeOfAt x pos)) := by
          dsimp only [BinaryMachine.step, BinaryMachine.lookup]
          let row0 : List BinaryMachine.Instruction :=
            [(1, if b then 5 else 4), (1, if b then 5 else 4), (1, if b then 5 else 4)]
          let row1 : List BinaryMachine.Instruction := [(0, 0), (0, 0), (0, 0)]
          let p0 : BinaryMachine.Program := [row0, row1]
          have hrow0 : p0[0]? = some row0 := rfl
          rw [show ([[(1, if b then 5 else 4), (1, if b then 5 else 4), (1, if b then 5 else 4)],
            [(0, 0), (0, 0), (0, 0)]] : BinaryMachine.Program) = p0 from rfl, hrow0, Option.bind_some]
          have hins : row0[Encodable.encode (tapeOfAt x pos).2.1]? = some (1, if b then 5 else 4) := by
            rw [encode_symbol_val]
            cases (tapeOfAt x pos).2.1 with
            | none => rfl
            | some v => cases v <;> rfl
          rw [hins, Option.bind_some]
          have hlt : 1 < p0.length := by simp [p0]
          simp only [hlt, ↓reduceIte]
          cases b <;> simp [BinaryMachine.action]
        exact ClockedSearch.Executes.next hstep (ClockedSearch.Executes.refl _)
      · dsimp only [BinaryMachine.haltOutput, BinaryMachine.lookup]
        let row0 : List BinaryMachine.Instruction :=
          [(1, if b then 5 else 4), (1, if b then 5 else 4), (1, if b then 5 else 4)]
        let row1 : List BinaryMachine.Instruction := [(0, 0), (0, 0), (0, 0)]
        let p0 : BinaryMachine.Program := [row0, row1]
        have hrow1 : p0[1]? = some row1 := rfl
        rw [show ([[(1, if b then 5 else 4), (1, if b then 5 else 4), (1, if b then 5 else 4)],
          [(0, 0), (0, 0), (0, 0)]] : BinaryMachine.Program) = p0 from rfl, hrow1, Option.bind_some]
        have hhead : (BinaryMachine.write (some b) (tapeOfAt x pos)).2.1 = some b := rfl
        have hins : row1[Encodable.encode (BinaryMachine.write (some b) (tapeOfAt x pos)).2.1]? =
            some (0, 0) := by
          rw [hhead, encode_symbol_val]
          cases b <;> rfl
        rw [hins, Option.bind_some]
        simp [hhead]
  | branch i k ih =>
      have hi_lt : i.1 < n := i.isLt
      have hpos_lt : pos < n := by
        rcases hpos with rfl | h
        · exact Nat.lt_of_le_of_lt (Nat.zero_le _) hi_lt
        · exact h
      dsimp only [compileQueryDT, queryDTFuel, PNP.QueryTFNP.QueryDT.eval]
      set m := if pos ≤ i.1 then i.1 - pos else pos - i.1
      set op := if pos ≤ i.1 then 2 else 1
      set pF := compileQueryDT i.1 (k false)
      set pT := compileQueryDT i.1 (k true)
      set offF := m + 1
      set offT := m + 1 + pF.length
      set dispatchRow : List BinaryMachine.Instruction := [(0, 0), (offF, 4), (offT, 5)]
      set prog : BinaryMachine.Program :=
        constActionRows op 0 m ++ [dispatchRow] ++ shiftProgram offF pF ++ shiftProgram offT pT
      have hm_le : m ≤ n := by
        dsimp only [m]; split_ifs <;> omega
      have hlen_prog : prog.length = m + 1 + pF.length + pT.length := by
        dsimp only [prog, shiftProgram]
        simp only [List.length_append, List.length_cons, List.length_nil,
          constActionRows_length, List.length_map]
      have hF_pos : 2 ≤ pF.length := compileQueryDT_length_pos i.1 (k false)
      have hT_pos : 2 ≤ pT.length := compileQueryDT_length_pos i.1 (k true)
      have hmove : ClockedSearch.Executes (BinaryMachine.step prog) (0, tapeOfAt x pos) m (m, tapeOfAt x i.1) := by
        have hrows : ∀ j < m, prog[j]? = some [(j + 1, op), (j + 1, op), (j + 1, op)] := by
          intro j hj
          dsimp only [prog]
          rw [List.append_assoc, List.append_assoc,
            List.getElem?_append_left (by simp [constActionRows_length, hj])]
          exact constActionRows_getElem op m j hj
        by_cases hle : pos ≤ i.1
        · have hm_eq : m = i.1 - pos := by simp [m, hle]
          have hop_eq : op = 2 := by simp [op, hle]
          rw [hop_eq] at hrows
          have hex := executes_constActionRows_right x pos m m le_rfl (by omega)
            (by rw [hlen_prog]; omega) hrows
          have hadd : pos + m = i.1 := by omega
          simpa [hadd] using hex
        · have hm_eq : m = pos - i.1 := by simp [m, hle]
          have hop_eq : op = 1 := by simp [op, hle]
          rw [hop_eq] at hrows
          have hex := executes_constActionRows_left x pos m m le_rfl (by omega) hpos_lt
            (by rw [hlen_prog]; omega) hrows
          have hsub : pos - m = i.1 := by omega
          simpa [hsub] using hex
      have hdisp_row : prog[m]? = some dispatchRow := by
        dsimp only [prog]
        rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_right (by simp [constActionRows_length])]
        simp [constActionRows_length]
      have hhead : (tapeOfAt x i.1).2.1 = some (x i) := by
        dsimp only [tapeOfAt]
        have hp : i.1 < (tapeWord x).length := by rw [tapeWord_length]; exact hi_lt
        rw [List.getElem?_eq_getElem hp]
        simp [tapeWord]
      obtain ⟨t_sub, ht_sub, final, hexec_sub, hhalt_sub⟩ :=
        ih (x i) i.1 (Or.inr hi_lt)
      cases hxval : x i with
      | false =>
          rw [hxval] at hexec_sub hhalt_sub ht_sub
          have hdisp_step : BinaryMachine.step prog (m, tapeOfAt x i.1) =
              some (offF, tapeOfAt x i.1) := by
            dsimp only [BinaryMachine.step, BinaryMachine.lookup]
            rw [hdisp_row, Option.bind_some]
            have hins : dispatchRow[Encodable.encode (tapeOfAt x i.1).2.1]? = some (offF, 4) := by
              rw [hhead, hxval, encode_symbol_val]; rfl
            rw [hins, Option.bind_some]
            have hoff_lt : offF < prog.length := by rw [hlen_prog]; dsimp only [offF]; omega
            have hw : BinaryMachine.write (some false) (tapeOfAt x i.1) = tapeOfAt x i.1 := by
              rw [← hxval]; exact tapeOfAt_write_same x
            have hact : BinaryMachine.action 4 (tapeOfAt x i.1) = some (tapeOfAt x i.1) := by
              simp [BinaryMachine.action, hw]
            simp only [hoff_lt, ↓reduceIte]
            rw [hact]
            rfl
          have hagreeF : ∀ q < pF.length,
              prog[offF + q]? = (pF[q]?).map (List.map (shiftInstr offF)) := by
            intro q hq
            dsimp only [prog, offF]
            have h1 : m + 1 + q ≥ (constActionRows op 0 m ++ [dispatchRow]).length := by
              simp [constActionRows_length]
            rw [List.append_assoc (constActionRows op 0 m ++ [dispatchRow]),
              List.getElem?_append_right h1]
            have hsub_idx : m + 1 + q - (constActionRows op 0 m ++ [dispatchRow]).length = q := by
              simp [constActionRows_length]
            rw [hsub_idx, List.getElem?_append_left (by simp [shiftProgram, hq])]
            dsimp only [shiftProgram]
            rw [List.getElem?_map]
          have hsh := executes_shift (by rw [hlen_prog]; dsimp only [offF]; omega) hagreeF
            (Nat.lt_of_lt_of_le (by norm_num : (0 : Nat) < 2) hF_pos) hexec_sub hhalt_sub
          refine ⟨m + 1 + t_sub, ?_, (offF + final.1, final.2), ?_, hsh.2⟩
          · have hmax : t_sub ≤ max (queryDTFuel n (k false)) (queryDTFuel n (k true)) :=
              ht_sub.trans (le_max_left _ _)
            omega
          · have hsh1 : ClockedSearch.Executes (BinaryMachine.step prog) (offF, tapeOfAt x i.1)
                t_sub (offF + final.1, final.2) := by
              simpa [add_zero] using hsh.1
            simpa [add_assoc, Nat.add_comm] using
              executes_trans hmove (ClockedSearch.Executes.next hdisp_step hsh1)
      | true =>
          rw [hxval] at hexec_sub hhalt_sub ht_sub
          have hdisp_step : BinaryMachine.step prog (m, tapeOfAt x i.1) =
              some (offT, tapeOfAt x i.1) := by
            dsimp only [BinaryMachine.step, BinaryMachine.lookup]
            rw [hdisp_row, Option.bind_some]
            have hins : dispatchRow[Encodable.encode (tapeOfAt x i.1).2.1]? = some (offT, 5) := by
              rw [hhead, hxval, encode_symbol_val]; rfl
            rw [hins, Option.bind_some]
            have hoff_lt : offT < prog.length := by rw [hlen_prog]; dsimp only [offT]; omega
            have hw : BinaryMachine.write (some true) (tapeOfAt x i.1) = tapeOfAt x i.1 := by
              rw [← hxval]; exact tapeOfAt_write_same x
            have hact : BinaryMachine.action 5 (tapeOfAt x i.1) = some (tapeOfAt x i.1) := by
              simp [BinaryMachine.action, hw]
            simp only [hoff_lt, ↓reduceIte]
            rw [hact]
            rfl
          have hagreeT : ∀ q < pT.length,
              prog[offT + q]? = (pT[q]?).map (List.map (shiftInstr offT)) := by
            intro q hq
            dsimp only [prog, offT]
            have h1 : m + 1 + pF.length + q ≥
                (constActionRows op 0 m ++ [dispatchRow] ++ shiftProgram offF pF).length := by
              simp only [List.length_append, List.length_cons, List.length_nil,
                constActionRows_length, shiftProgram, List.length_map]
              omega
            rw [List.getElem?_append_right h1]
            have hsub_idx : m + 1 + pF.length + q -
                (constActionRows op 0 m ++ [dispatchRow] ++ shiftProgram offF pF).length = q := by
              simp only [List.length_append, List.length_cons, List.length_nil,
                constActionRows_length, shiftProgram, List.length_map]
              omega
            rw [hsub_idx]
            dsimp only [shiftProgram]
            rw [List.getElem?_map]
          have hsh := executes_shift (by rw [hlen_prog]) hagreeT
            (Nat.lt_of_lt_of_le (by norm_num : (0 : Nat) < 2) hT_pos) hexec_sub hhalt_sub
          refine ⟨m + 1 + t_sub, ?_, (offT + final.1, final.2), ?_, hsh.2⟩
          · have hmax : t_sub ≤ max (queryDTFuel n (k false)) (queryDTFuel n (k true)) :=
              ht_sub.trans (le_max_right _ _)
            omega
          · have hsh1 : ClockedSearch.Executes (BinaryMachine.step prog) (offT, tapeOfAt x i.1)
                t_sub (offT + final.1, final.2) := by
              simpa [add_zero] using hsh.1
            simpa [add_assoc, Nat.add_comm] using
              executes_trans hmove (ClockedSearch.Executes.next hdisp_step hsh1)

/-- End-to-end `BinaryMachine.Program` compiler soundness for every `QueryDT n Bool`,
producing both `BinaryMachine.evaluate` and an explicit `Turing.TM0.step` transition trace. -/
theorem compileQueryDT_evaluate {n : Nat} (T : QueryDT n Bool) (x : Assignment n) :
    BinaryMachine.evaluate (compileQueryDT 0 T) (List.ofFn x) (dtDepth T * (n + 1) + 1) =
      some (T.eval x) ∧
    ∃ t ≤ dtDepth T * (n + 1) + 1, ∃ final,
      ClockedSearch.Executes (Turing.TM0.step (BinaryMachine.machine (compileQueryDT 0 T)))
        (Turing.TM0.init ((List.ofFn x).map some)) t final ∧
      Turing.TM0.step (BinaryMachine.machine (compileQueryDT 0 T)) final = none ∧
      final.Tape.head = some (T.eval x) := by
  obtain ⟨t, ht, final, hexec, hhalt⟩ := compileQueryDT_executes T x 0 (Or.inl rfl)
  have ht_le : t ≤ dtDepth T * (n + 1) + 1 := ht.trans (queryDTFuel_le n T)
  have hexec_init : ClockedSearch.Executes (BinaryMachine.step (compileQueryDT 0 T))
      (BinaryMachine.initial (List.ofFn x)) t final := by
    rwa [show BinaryMachine.initial (List.ofFn x) = (0, tapeOfAt x 0) from
      Prod.ext rfl (tapeOfAt_zero x).symm]
  have heval : BinaryMachine.evaluate (compileQueryDT 0 T) (List.ofFn x)
      (dtDepth T * (n + 1) + 1) = some (T.eval x) :=
    (BinaryMachine.evaluate_spec _ _ _ _).mpr ⟨t, ht_le, final, hexec_init, hhalt⟩
  exact ⟨heval, BinaryMachine.evaluate_actual_transitions _ _ _ heval⟩

/-- Concrete `BinaryMachine.Program` realizations for both `HHLO '24` counterexample families:
1. `fullTreeFn hd` (`n = 2^d - 1`) in `≤ d * 2^d + 1` machine steps;
2. `subspaceAddrFn ω` (`n = 7k + 2^k`, `k ≥ 3`) in `≤ (7k + 1) * (7k + 2^k + 1) + 1` steps. -/
theorem hhlo24_binaryMachine_realizations {d k : Nat} (hd : 1 ≤ d) (hk : 3 ≤ k) :
    (∃ p : BinaryMachine.Program,
      ∀ x : Assignment (2 ^ d - 1),
        BinaryMachine.evaluate p (List.ofFn x) (d * 2 ^ d + 1) = some (fullTreeFn hd x)) ∧
    (∃ ω : SubspaceTuple k, GoodSubspaceTuple ω ∧
      ∃ p : BinaryMachine.Program,
        ∀ z : Assignment (7 * k + 2 ^ k),
          BinaryMachine.evaluate p (List.ofFn z) ((7 * k + 1) * (7 * k + 2 ^ k + 1) + 1) =
            some (subspaceAddrFn ω z)) := by
  refine ⟨⟨compileQueryDT 0 (fullTreeDT hd), fun x => ?_⟩, ?_⟩
  · have hcomp := compileQueryDT_evaluate (fullTreeDT hd) x
    have hdp : dtDepth (fullTreeDT hd) ≤ d := by
      simpa [fullTreeDT] using fullTreeDTAux_depth d 0 (Nat.zero_le d) 1 _ false
    have hfuel : dtDepth (fullTreeDT hd) * (2 ^ d - 1 + 1) + 1 ≤ d * 2 ^ d + 1 := by
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      have hsub : 2 ^ d - 1 + 1 = 2 ^ d := by omega
      rw [hsub]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hdp) 1
    obtain ⟨t, ht, final, hex, hh⟩ := (BinaryMachine.evaluate_spec _ _ _ _).mp hcomp.1
    exact (BinaryMachine.evaluate_spec _ _ _ _).mpr ⟨t, ht.trans hfuel, final, hex, hh⟩
  · obtain ⟨ω, hω⟩ := lemma2_3_exists_goodSubspaceTuple hk
    obtain ⟨T, hTd, hTeval⟩ := (subspaceAddrFn_hasDT_and_PDT_depth hω).1
    refine ⟨ω, hω, compileQueryDT 0 T, fun z => ?_⟩
    have hcomp := compileQueryDT_evaluate T z
    have hfuel : dtDepth T * (7 * k + 2 ^ k + 1) + 1 ≤ (7 * k + 1) * (7 * k + 2 ^ k + 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hTd) 1
    obtain ⟨t, ht, final, hex, hh⟩ := (BinaryMachine.evaluate_spec _ _ _ _).mp hcomp.1
    rw [← hTeval z]
    exact (BinaryMachine.evaluate_spec _ _ _ _).mpr ⟨t, ht.trans hfuel, final, hex, hh⟩

/-- **Peano-Free `HHLO '24` & Four-Tier Classical Barrier Synthesis
(`tr23203_classical_and_bounded_arith_barriers`):**
Unites the repaired `Theorem 2.1 / 3.1` greedy-folding refutation (`k ≥ 3`), the repaired
unconditional `Theorem 4.1` folding-tree tail bound (`∀ d ≥ 1, k ≥ 1`), concrete
`BinaryMachine.Program` realizations, the unconditional `PDT(f) ≤ O(D^{cc}(f ∘ ⊕)⁶)` bridge,
the three-barrier classical separation/natural-proofs/algebrization synthesis, and Pich's
unconditional `V⁰ ⊊ VTC⁰ ⊆ VNC¹` bounded-arithmetic contrast, without assuming `Peano` consistency. -/
theorem tr23203_classical_and_bounded_arith_barriers :
    (∀ {k : Nat}, 3 ≤ k →
      ∃ f : Assignment (7 * k + 2 ^ k) → Bool,
        2 ^ (6 * k) ≤ fourierSparsity ℚ (boolSign ℚ f) ∧
        2 ^ (6 * k) ≤ (xorMatrix (boolSign ℚ f)).rank ∧
        (∀ γ₁ γ₂ : Assignment (7 * k + 2 ^ k), γ₁ ≠ γ₂ →
          (((fourierSupport ℚ (boolSign ℚ f)).image (vecXor · γ₁)) ∩
           ((fourierSupport ℚ (boolSign ℚ f)).image (vecXor · γ₂))).card ≤ 2 ^ (5 * k + 4))) ∧
    (∀ {d k : Nat} (hd : 1 ≤ d), 1 ≤ k →
      let S := fourierSupport ℚ (boolSign ℚ (fullTreeFn hd))
      let bad := (S ×ˢ S).filter fun p : Assignment (2 ^ d - 1) × Assignment (2 ^ d - 1) =>
        2 ^ (k + 2) ≤ ((S.image (vecXor · p.1)) ∩ (S.image (vecXor · p.2))).card
      S.card = 2 ^ (2 * d - 2) ∧
      (bad.card : ℝ) / (S.card : ℝ) ^ 2 ≤ (2 : ℝ)⁻¹ ^ k + (2 : ℝ)⁻¹ ^ (d - 1)) ∧
    (∀ {n c : Nat} {f : Assignment n → Bool},
      HasCCCost (xorLift f) c →
        HasPDTDepth f ((PNP.HHLMonochromaticSubspaceDischarge.hhlMonoConst + 1) * (c + 1) ^ 6)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (L : List Bool → Bool),
      PNP.OracleComplexityClasses.InNPA (PNP.AlgebrizationBarrier.algExtOracle
        PNP.AlgebrizationBarrier.algFixOracle) L →
      PNP.OracleComplexityClasses.InPA (PNP.AlgebrizationBarrier.algExtOracle
        PNP.AlgebrizationBarrier.algFixOracle) L) ∧
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm)
        (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 +
          PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
          (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) := by
  have hhhl := hhl18_unconditional_bridge
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hbv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨fun hk => theorem2_1_greedy_folding_refutation hk,
    fun hd hk => ⟨(theorem4_1_folding_tree_counterexample hd hk).1,
      (theorem4_1_folding_tree_counterexample hd hk).2.2.2⟩,
    hhhl.2.1,
    PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    h3.2.2.2.2.1,
    ⟨hbv.1.2.2.2.1, hbv.1.2.2.2.2.2⟩,
    hbv.2.1⟩

/-- **Isolated-Peano Grand-Barrier Capstone (`tr23203_peano_incompleteness_capstone`):**
Combines `tr23203_classical_and_bounded_arith_barriers` with the `GrandBarrierSynthesis`
and `UnconditionalXORToPDTAtlas` formal-independence capstones; `[Entailment.Consistent Peano]`
is isolated exclusively to this declaration. -/
theorem tr23203_peano_incompleteness_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {k : Nat}, 3 ≤ k →
      ∃ f : Assignment (7 * k + 2 ^ k) → Bool,
        2 ^ (6 * k) ≤ fourierSparsity ℚ (boolSign ℚ f) ∧
        (∀ γ₁ γ₂ : Assignment (7 * k + 2 ^ k), γ₁ ≠ γ₂ →
          (((fourierSupport ℚ (boolSign ℚ f)).image (vecXor · γ₁)) ∩
           ((fourierSupport ℚ (boolSign ℚ f)).image (vecXor · γ₂))).card ≤ 2 ^ (5 * k + 4))) ∧
    (∀ {d k : Nat} (hd : 1 ≤ d), 1 ≤ k →
      let S := fourierSupport ℚ (boolSign ℚ (fullTreeFn hd))
      let bad := (S ×ˢ S).filter fun p : Assignment (2 ^ d - 1) × Assignment (2 ^ d - 1) =>
        2 ^ (k + 2) ≤ ((S.image (vecXor · p.1)) ∩ (S.image (vecXor · p.2))).card
      (bad.card : ℝ) / (S.card : ℝ) ^ 2 ≤ (2 : ℝ)⁻¹ ^ k + (2 : ℝ)⁻¹ ^ (d - 1)) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) := by
  have hbase := tr23203_classical_and_bounded_arith_barriers
  have hgrand := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨fun hk => by
      obtain ⟨f, hsp, _, hfold⟩ := hbase.1 hk
      exact ⟨f, hsp, hfold⟩,
    fun hd hk => (hbase.2.1 hd hk).2,
    hgrand.1.1.2.2.2.2.2.2,
    hgrand.2.2.1.2.2⟩

end

end PNP.TR23203FoldingTreeCounterexamples

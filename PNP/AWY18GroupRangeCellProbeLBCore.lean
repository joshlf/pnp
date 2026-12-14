/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AWY18OnlineCommProtocolCore
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Group Range Cell-Probe Lower Bound (`AWY18`, Section 5 & Theorem 1.2)

Self-contained Lean 4 formalization of the cell-probe lower bound framework and the
exponential-decay Group Range lower bound from Josh Alman, Joshua R. Wang, and Huacheng Yu,
*Cell-Probe Lower Bounds from Online Communication Complexity* (*STOC 2018*, pp. 1003-1012;
ECCC `TR17-066`).

## Contents
1. **Standalone Dynamic Cell-Probe Model & Information-Transfer Tree (`Section 1`):**
   Adaptive cell-probe decision trees (`CellProbeOpTree`), dynamic data structures
   (`CellProbeDS`, `RandCellProbeDS`), binary information-transfer tree over `n = 2 ^ d`
   blocks, and the exact inclusion-exclusion charging bound
   `sum_{j, m} |PA(j, m) cap PB(j, m)| <= totalProbes`.
2. **Fractional Hypercube Averaging (`[AWY18-E2]`), Convexity (`Lemma 5.3`), & Level
   Reduction (`Theorem 5.1`, `[AWY18-E3]`) (`Section 2`):**
   - Exact Cauchy-Schwarz proof of fractional hypercube averaging for arbitrary
     `f : (Fin L -> Bool) -> [0, 1]` with sharp loss `1 / sqrt L <= 3 / sqrt L`, repairing
     the `{0, 1}`-only gap (`[AWY18-E2]`).
   - Exact bivariate convexity of `g(x, y) = (max 0 (x - beta * sqrt y - beta * sqrt eps))^2`
     over `Real x [0, infty)` (`Lemma 5.3`).
   - Repaired `Theorem 5.1` level reduction with explicit factor-of-2 accounting
     (`avg_v eps_v = 2 * eps_j`, `Q / 2` exponent, `[AWY18-E3]`) over product distributions.
3. **Bit-Reversal Group Range Distribution & DS-to-Online Simulation (`Lemma 5.4`,
   `Section 3`):**
   Involution and exact arithmetic-progression spacing of `bitRev d`, dynamic Group Range
   data structure problem, and `Lemma 5.4` one-way online simulation with explicit
   `(2 * w + 1) * |PA cap PB| + k` delimiter bit budget.
4. **Discrete Entropy, Binary Pinsker, Hoeffding, & Pruned Azuma (`[AWY18-E4]`,
   `Section 4`):**
   Self-contained finite Shannon entropy (zero `MeasureTheory`), binary Pinsker inequality,
   Hoeffding's Lemma, `Pr[W_c] = 0` counterexample, and `2 ^ (-2 * k)` prefix-pruned
   Hoeffding-Azuma bound (`Lemma 5.5`, `Lemma 5.2`, and `Theorem 1.2` are completed in
   `PNP.AWY18MatrixProductAndMonoidSep`).
-/

open scoped BigOperators
open Finset

namespace PNP.AWY18GroupRangeCellProbeLBCore

open PNP.AWY18OnlineCommProtocolCore

/-! ## Section 1: Standalone Cell-Probe Model & Binary Information-Transfer Tree -/

section CellProbeAndInfoTransfer

/-- Adaptive deterministic cell-probe decision tree for a single operation over address type
`Addr`, word type `Word`, and output type `Out`. -/
inductive CellProbeOpTree (Addr Word Out : Type) : Type where
  | done (out : Out) : CellProbeOpTree Addr Word Out
  | read (a : Addr) (next : Word → CellProbeOpTree Addr Word Out) :
      CellProbeOpTree Addr Word Out
  | write (a : Addr) (v : Word) (next : CellProbeOpTree Addr Word Out) :
      CellProbeOpTree Addr Word Out

/-- Final memory state after executing `t : CellProbeOpTree Addr Word Out` from `m`. -/
def CellProbeOpTree.runMem {Addr Word Out : Type} [DecidableEq Addr] :
    CellProbeOpTree Addr Word Out → (Addr → Word) → (Addr → Word)
  | .done _, m => m
  | .read a next, m => (next (m a)).runMem m
  | .write a v next, m => (next).runMem (Function.update m a v)
/-- Output produced by executing `t : CellProbeOpTree Addr Word Out` from `m`. -/
def CellProbeOpTree.runOut {Addr Word Out : Type} [DecidableEq Addr] :
    CellProbeOpTree Addr Word Out → (Addr → Word) → Out
  | .done out, _ => out
  | .read a next, m => (next (m a)).runOut m
  | .write a v next, m => next.runOut (Function.update m a v)
/-- Set of memory addresses probed (read or written) while executing `t` from `m`. -/
def CellProbeOpTree.runProbes {Addr Word Out : Type} [DecidableEq Addr] :
    CellProbeOpTree Addr Word Out → (Addr → Word) → Finset Addr
  | .done _, _ => ∅
  | .read a next, m => insert a ((next (m a)).runProbes m)
  | .write a v next, m => insert a (next.runProbes (Function.update m a v))
/-- Total number of cell probes (reads + writes, with multiplicity) while executing `t`. -/
def CellProbeOpTree.runProbeCount {Addr Word Out : Type} [DecidableEq Addr] :
    CellProbeOpTree Addr Word Out → (Addr → Word) → ℕ
  | .done _, _ => 0
  | .read a next, m => 1 + (next (m a)).runProbeCount m
  | .write a v next, m => 1 + next.runProbeCount (Function.update m a v)
/-- Distinct probed cells are at most the total probe count `runProbeCount`. -/
theorem CellProbeOpTree.card_runProbes_le {Addr Word Out : Type} [DecidableEq Addr] :
    ∀ (t : CellProbeOpTree Addr Word Out) (m : Addr → Word),
      (t.runProbes m).card ≤ t.runProbeCount m
  | .done _, _ => by simp [CellProbeOpTree.runProbes, CellProbeOpTree.runProbeCount]
  | .read a next, m => by
    simp only [CellProbeOpTree.runProbes, CellProbeOpTree.runProbeCount]
    exact le_trans (Finset.card_insert_le _ _) (by have := (next (m a)).card_runProbes_le m; omega)
  | .write a v next, m => by
    simp only [CellProbeOpTree.runProbes, CellProbeOpTree.runProbeCount]
    exact le_trans (Finset.card_insert_le _ _)
      (by have := next.card_runProbes_le (Function.update m a v); omega)
/-- Any address not in `t.runProbes m` retains its original value in `t.runMem m`. -/
theorem CellProbeOpTree.runMem_eq_of_not_mem {Addr Word Out : Type} [DecidableEq Addr] :
    ∀ (t : CellProbeOpTree Addr Word Out) (m : Addr → Word) {a : Addr},
      a ∉ t.runProbes m → t.runMem m a = m a
  | .done _, _, _, _ => rfl
  | .read b next, m, a, hnot => by
    simp only [CellProbeOpTree.runProbes, Finset.mem_insert, not_or] at hnot
    exact (next (m b)).runMem_eq_of_not_mem m hnot.2
  | .write b v next, m, a, hnot => by
    simp only [CellProbeOpTree.runProbes, Finset.mem_insert, not_or] at hnot
    rw [CellProbeOpTree.runMem, next.runMem_eq_of_not_mem (Function.update m b v) hnot.2,
      Function.update_of_ne hnot.1]

/-- **Memory-Agreement Simulation Lemma:** If `m1` and `m2` agree on all addresses outside a
set `U` (`forall a not in U, m1 a = m2 a`) and `t.runProbes m1` is disjoint from `U`, then
executing `t` on `m2` produces the same output, probes, probe count, and post-memory outside `U`. -/
theorem CellProbeOpTree.agree_of_disjoint {Addr Word Out : Type} [DecidableEq Addr] :
    ∀ (t : CellProbeOpTree Addr Word Out) (m₁ m₂ : Addr → Word) (U : Finset Addr),
      (∀ a, a ∉ U → m₁ a = m₂ a) → Disjoint (t.runProbes m₁) U →
      t.runOut m₁ = t.runOut m₂ ∧ t.runProbes m₁ = t.runProbes m₂ ∧
      (∀ a, a ∉ U → t.runMem m₁ a = t.runMem m₂ a)
  | .done _, _, _, _, hag, _ => ⟨rfl, rfl, hag⟩
  | .read b next, m₁, m₂, U, hag, hdisj => by
    simp only [CellProbeOpTree.runProbes, Finset.disjoint_insert_left] at hdisj
    have hmb : m₁ b = m₂ b := hag b hdisj.1
    have ih := (next (m₁ b)).agree_of_disjoint m₁ m₂ U hag hdisj.2
    simp only [CellProbeOpTree.runOut, CellProbeOpTree.runProbes, CellProbeOpTree.runMem, ← hmb]
    exact ⟨ih.1, congrArg (insert b) ih.2.1, ih.2.2⟩
  | .write b v next, m₁, m₂, U, hag, hdisj => by
    simp only [CellProbeOpTree.runProbes, Finset.disjoint_insert_left] at hdisj
    have hag' : ∀ a, a ∉ U → Function.update m₁ b v a = Function.update m₂ b v a := fun a ha => by
      by_cases hab : a = b
      · subst hab; simp
      · simp [Function.update_of_ne hab, hag a ha]
    have ih := next.agree_of_disjoint (Function.update m₁ b v) (Function.update m₂ b v) U hag' hdisj.2
    simp only [CellProbeOpTree.runOut, CellProbeOpTree.runProbes, CellProbeOpTree.runMem]
    exact ⟨ih.1, congrArg (insert b) ih.2.1, ih.2.2⟩

/-- Deterministic dynamic cell-probe data structure over operation type `Op`. -/
structure CellProbeDS (Op Addr Word Out : Type) where
  -- Initial memory image before any operations execute.
  initMem : Addr → Word
  -- Adaptive probe tree executed for each operation `op : Op`.
  step : Op → CellProbeOpTree Addr Word Out
/-- Randomized dynamic cell-probe data structure indexed by a finite random seed `R`. -/
abbrev RandCellProbeDS (R Op Addr Word Out : Type) := R → CellProbeDS Op Addr Word Out
/-- Memory state after executing the list of operations `ops` from starting memory `m0`. -/
def CellProbeDS.runListMem {Op Addr Word Out : Type} [DecidableEq Addr]
    (D : CellProbeDS Op Addr Word Out) : List Op → (Addr → Word) → (Addr → Word)
  | [], m => m
  | op :: rest, m => D.runListMem rest ((D.step op).runMem m)
/-- Set of all addresses probed during execution of operation list `ops` from `m0`. -/
def CellProbeDS.runListProbes {Op Addr Word Out : Type} [DecidableEq Addr]
    (D : CellProbeDS Op Addr Word Out) : List Op → (Addr → Word) → Finset Addr
  | [], _ => ∅
  | op :: rest, m => (D.step op).runProbes m ∪ D.runListProbes rest ((D.step op).runMem m)
/-- Total number of cell probes during execution of `ops` from `m0`. -/
def CellProbeDS.runListProbeCount {Op Addr Word Out : Type} [DecidableEq Addr]
    (D : CellProbeDS Op Addr Word Out) : List Op → (Addr → Word) → ℕ
  | [], _ => 0
  | op :: rest, m => (D.step op).runProbeCount m + D.runListProbeCount rest ((D.step op).runMem m)
/-- Memory state after executing the first `t` blocks of `blocks : Fin n -> List Op`. -/
def CellProbeDS.memAfterBlocks {Op Addr Word Out : Type} [DecidableEq Addr]
    (D : CellProbeDS Op Addr Word Out) {n : ℕ} (blocks : Fin n → List Op) :
    (t : ℕ) → t ≤ n → (Addr → Word)
  | 0, _ => D.initMem
  | t + 1, ht => D.runListMem (blocks ⟨t, by omega⟩) (D.memAfterBlocks blocks t (by omega))
/-- Set of cells probed while processing block `b : Fin n`. -/
def CellProbeDS.blockProbes {Op Addr Word Out : Type} [DecidableEq Addr]
    (D : CellProbeDS Op Addr Word Out) {n : ℕ} (blocks : Fin n → List Op) (b : Fin n) : Finset Addr :=
  D.runListProbes (blocks b) (D.memAfterBlocks blocks b.1 (Nat.le_of_lt b.isLt))
/-- Number of cell probes spent while processing block `b : Fin n`. -/
def CellProbeDS.blockProbeCount {Op Addr Word Out : Type} [DecidableEq Addr]
    (D : CellProbeDS Op Addr Word Out) {n : ℕ} (blocks : Fin n → List Op) (b : Fin n) : ℕ :=
  D.runListProbeCount (blocks b) (D.memAfterBlocks blocks b.1 (Nat.le_of_lt b.isLt))
/-- Distinct probed cells in any list of operations is at most `runListProbeCount`. -/
theorem CellProbeDS.card_runListProbes_le {Op Addr Word Out : Type} [DecidableEq Addr]
    (D : CellProbeDS Op Addr Word Out) :
    ∀ (ops : List Op) (m : Addr → Word), (D.runListProbes ops m).card ≤ D.runListProbeCount ops m
  | [], _ => by simp [CellProbeDS.runListProbes, CellProbeDS.runListProbeCount]
  | op :: rest, m => by
    simp only [CellProbeDS.runListProbes, CellProbeDS.runListProbeCount]
    exact le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add ((D.step op).card_runProbes_le m) (D.card_runListProbes_le rest _))
/-- Distinct probed cells in block `b` is at most `blockProbeCount`. -/
theorem CellProbeDS.card_blockProbes_le {Op Addr Word Out : Type} [DecidableEq Addr]
    (D : CellProbeDS Op Addr Word Out) {n : ℕ} (blocks : Fin n → List Op) (b : Fin n) :
    (D.blockProbes blocks b).card ≤ D.blockProbeCount blocks b := D.card_runListProbes_le _ _
/-- Addresses not probed during `ops` remain unchanged by `runListMem`. -/
theorem CellProbeDS.runListMem_eq_of_not_mem {Op Addr Word Out : Type} [DecidableEq Addr]
    (D : CellProbeDS Op Addr Word Out) :
    ∀ (ops : List Op) (m : Addr → Word) {a : Addr},
      a ∉ D.runListProbes ops m → D.runListMem ops m a = m a
  | [], _, _, _ => rfl
  | op :: rest, m, a, hnot => by
    simp only [CellProbeDS.runListProbes, Finset.mem_union, not_or] at hnot
    rw [CellProbeDS.runListMem, D.runListMem_eq_of_not_mem rest _ hnot.2,
      (D.step op).runMem_eq_of_not_mem m hnot.1]
/-- Left subproblem interval `IA(j, m)` at level `j : Fin d` and node `m : Fin (2 ^ j)` in the
binary information-transfer tree over `2 ^ d` blocks. -/
def infoTreeIA (d : ℕ) (j : Fin d) (m : Fin (2 ^ j.1)) : Finset (Fin (2 ^ d)) :=
  let h := 2 ^ (d - 1 - j.1)
  Finset.univ.filter fun b : Fin (2 ^ d) => 2 * m.1 * h ≤ b.1 ∧ b.1 < (2 * m.1 + 1) * h
/-- Right subproblem interval `IB(j, m)` at level `j : Fin d` and node `m : Fin (2 ^ j)` in
the binary information-transfer tree over `2 ^ d` blocks. -/
def infoTreeIB (d : ℕ) (j : Fin d) (m : Fin (2 ^ j.1)) : Finset (Fin (2 ^ d)) :=
  let h := 2 ^ (d - 1 - j.1)
  Finset.univ.filter fun b : Fin (2 ^ d) => (2 * m.1 + 1) * h ≤ b.1 ∧ b.1 < (2 * m.1 + 2) * h
/-- Cardinality of `IA(j, m)` is `2 ^ (d - 1 - j)`. -/
theorem card_infoTreeIA (d : ℕ) (j : Fin d) (m : Fin (2 ^ j.1)) :
    (infoTreeIA d j m).card = 2 ^ (d - 1 - j.1) := by
  set h := 2 ^ (d - 1 - j.1)
  have hmul : 2 ^ j.1 * (2 * h) = 2 ^ d := by
    have h1 : 2 ^ j.1 * (2 * h) = 2 * (2 ^ j.1 * 2 ^ (d - 1 - j.1)) := by dsimp only [h]; ring
    rw [h1, ← pow_add, ← pow_succ']; congr 1; have := j.isLt; omega
  have hstep : (2 * m.1 + 1) * h = 2 * m.1 * h + h := by ring
  have hlt_top : (2 * m.1 + 1) * h ≤ 2 ^ d := by
    have : 2 * m.1 + 1 ≤ 2 * 2 ^ j.1 := by have := m.isLt; omega
    calc (2 * m.1 + 1) * h ≤ (2 * 2 ^ j.1) * h := Nat.mul_le_mul_right h this
      _ = 2 ^ j.1 * (2 * h) := by ring
      _ = 2 ^ d := hmul
  rw [← Fintype.card_fin h]
  refine Finset.card_bij (fun b hb => ⟨b.1 - 2 * m.1 * h, by
      simp only [infoTreeIA, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      change 2 * m.1 * h ≤ b.1 ∧ b.1 < (2 * m.1 + 1) * h at hb
      omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun b₁ h1 b₂ h2 heq => by
      simp only [infoTreeIA, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      change 2 * m.1 * h ≤ b₁.1 ∧ b₁.1 < (2 * m.1 + 1) * h at h1
      change 2 * m.1 * h ≤ b₂.1 ∧ b₂.1 < (2 * m.1 + 1) * h at h2
      have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
    (fun t _ => ⟨⟨2 * m.1 * h + t.1, by have := t.isLt; omega⟩,
      by simp only [infoTreeIA, Finset.mem_filter, Finset.mem_univ, true_and]
         change 2 * m.1 * h ≤ 2 * m.1 * h + t.1 ∧ 2 * m.1 * h + t.1 < (2 * m.1 + 1) * h
         have := t.isLt; omega,
      Fin.ext (by simp)⟩)

/-- Cardinality of `IB(j, m)` is `2 ^ (d - 1 - j)`. -/
theorem card_infoTreeIB (d : ℕ) (j : Fin d) (m : Fin (2 ^ j.1)) :
    (infoTreeIB d j m).card = 2 ^ (d - 1 - j.1) := by
  set h := 2 ^ (d - 1 - j.1)
  have hmul : 2 ^ j.1 * (2 * h) = 2 ^ d := by
    have h1 : 2 ^ j.1 * (2 * h) = 2 * (2 ^ j.1 * 2 ^ (d - 1 - j.1)) := by dsimp only [h]; ring
    rw [h1, ← pow_add, ← pow_succ']; congr 1; have := j.isLt; omega
  have hstep : (2 * m.1 + 2) * h = (2 * m.1 + 1) * h + h := by ring
  have hlt_top : (2 * m.1 + 2) * h ≤ 2 ^ d := by
    have : 2 * m.1 + 2 ≤ 2 * 2 ^ j.1 := by have := m.isLt; omega
    calc (2 * m.1 + 2) * h ≤ (2 * 2 ^ j.1) * h := Nat.mul_le_mul_right h this
      _ = 2 ^ j.1 * (2 * h) := by ring
      _ = 2 ^ d := hmul
  rw [← Fintype.card_fin h]
  refine Finset.card_bij (fun b hb => ⟨b.1 - (2 * m.1 + 1) * h, by
      simp only [infoTreeIB, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      change (2 * m.1 + 1) * h ≤ b.1 ∧ b.1 < (2 * m.1 + 2) * h at hb
      omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun b₁ h1 b₂ h2 heq => by
      simp only [infoTreeIB, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      change (2 * m.1 + 1) * h ≤ b₁.1 ∧ b₁.1 < (2 * m.1 + 2) * h at h1
      change (2 * m.1 + 1) * h ≤ b₂.1 ∧ b₂.1 < (2 * m.1 + 2) * h at h2
      have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
    (fun t _ => ⟨⟨(2 * m.1 + 1) * h + t.1, by have := t.isLt; omega⟩,
      by simp only [infoTreeIB, Finset.mem_filter, Finset.mem_univ, true_and]
         change (2 * m.1 + 1) * h ≤ (2 * m.1 + 1) * h + t.1 ∧
           (2 * m.1 + 1) * h + t.1 < (2 * m.1 + 2) * h
         have := t.isLt; omega,
      Fin.ext (by simp)⟩)

/-- At level `j`, the right intervals `IB(j, m)` are pairwise disjoint and cover precisely
those blocks `b` whose `(d - 1 - j)`-th binary bit is `1`. -/
theorem mem_biUnion_infoTreeIB_iff (d : ℕ) (j : Fin d) (b : Fin (2 ^ d)) :
    b ∈ Finset.univ.biUnion (fun m : Fin (2 ^ j.1) => infoTreeIB d j m) ↔
      (b.1 / 2 ^ (d - 1 - j.1)) % 2 = 1 := by
  set h := 2 ^ (d - 1 - j.1)
  have hh_pos : 0 < h := by positivity
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, infoTreeIB, Finset.mem_filter]
  constructor
  · rintro ⟨m, hlo, hhi⟩
    change (2 * m.1 + 1) * h ≤ b.1 at hlo
    change b.1 < (2 * m.1 + 2) * h at hhi
    have hq : b.1 / h = 2 * m.1 + 1 := by
      refine le_antisymm ?_ ((Nat.le_div_iff_mul_le hh_pos).mpr hlo)
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hh_pos).mpr
        (by simpa [show (2 * m.1 + 1).succ = 2 * m.1 + 2 from rfl] using hhi))
    rw [hq]; omega
  · intro hbit
    have hmul : 2 ^ j.1 * (2 * h) = 2 ^ d := by
      have h1 : 2 ^ j.1 * (2 * h) = 2 * (2 ^ j.1 * 2 ^ (d - 1 - j.1)) := by dsimp only [h]; ring
      rw [h1, ← pow_add, ← pow_succ']; congr 1; have := j.isLt; omega
    have hq_lt : b.1 / h < 2 * 2 ^ j.1 :=
      (Nat.div_lt_iff_lt_mul hh_pos).mpr (by have := b.isLt; nlinarith)
    refine ⟨⟨(b.1 / h) / 2, by omega⟩, ?_, ?_⟩
    · change (2 * (b.1 / h / 2) + 1) * h ≤ b.1
      have hdiv : 2 * ((b.1 / h) / 2) + 1 = b.1 / h := by omega
      rw [hdiv]; exact Nat.div_mul_le_self b.1 h
    · change b.1 < (2 * (b.1 / h / 2) + 2) * h
      have hdiv : 2 * ((b.1 / h) / 2) + 2 = b.1 / h + 1 := by omega
      rw [hdiv, add_mul, one_mul]
      have hmod := Nat.div_add_mod b.1 h
      have hmlt := Nat.mod_lt b.1 hh_pos
      nlinarith

/-- Pairwise disjointness of `infoTreeIB d j m` across `m : Fin (2 ^ j)`. -/
theorem pairwiseDisjoint_infoTreeIB (d : ℕ) (j : Fin d) :
    Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (2 ^ j.1))) : Set (Fin (2 ^ j.1)))
      (fun m => infoTreeIB d j m) := by
  intro m₁ _ m₂ _ hne
  refine Finset.disjoint_left.mpr fun b h1 h2 => hne (Fin.ext ?_)
  simp only [infoTreeIB, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have hh_pos : 0 < 2 ^ (d - 1 - j.1) := by positivity
  nlinarith

/-- Cells probed during `IA(j, m)` and `IB(j, m)` respectively, given per-block probe sets `P`. -/
def infoTreePA {Addr : Type} [DecidableEq Addr] (d : ℕ) (P : Fin (2 ^ d) → Finset Addr)
    (j : Fin d) (m : Fin (2 ^ j.1)) : Finset Addr :=
  (infoTreeIA d j m).biUnion P

/-- Cells probed during `IB(j, m)` given per-block probe sets `P`. -/
def infoTreePB {Addr : Type} [DecidableEq Addr] (d : ℕ) (P : Fin (2 ^ d) → Finset Addr)
    (j : Fin d) (m : Fin (2 ^ j.1)) : Finset Addr :=
  (infoTreeIB d j m).biUnion P

/-- **Inclusion-Exclusion Information-Transfer Charging Identity:**
For every `d : Nat` and family `P : Fin (2 ^ d) -> Finset Addr`,
`|bigcup_b P b| + sum_{j, m} |PA(j, m) cap PB(j, m)| <= sum_b |P b|`. -/
theorem card_biUnion_add_sum_infoTransfer_le {Addr : Type} [DecidableEq Addr] :
    ∀ (d : ℕ) (P : Fin (2 ^ d) → Finset Addr),
      (Finset.univ.biUnion P).card +
        ∑ j : Fin d, ∑ m : Fin (2 ^ j.1), (infoTreePA d P j m ∩ infoTreePB d P j m).card ≤
      ∑ b : Fin (2 ^ d), (P b).card
  | 0, P => by
    have h0 : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, by decide⟩} := by
      ext x; simp [Fin.ext_iff]
    rw [h0, Finset.singleton_biUnion, Finset.sum_singleton, Fin.sum_univ_zero, add_zero]
  | d + 1, P => by
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ, mul_two]
    let P_L : Fin (2 ^ d) → Finset Addr := fun b => P ⟨b.1, by have := b.isLt; omega⟩
    let P_R : Fin (2 ^ d) → Finset Addr := fun b =>
      P ⟨2 ^ d + b.1, by have := b.isLt; omega⟩
    have ihL := card_biUnion_add_sum_infoTransfer_le d P_L
    have ihR := card_biUnion_add_sum_infoTransfer_le d P_R
    have hPA0 : infoTreePA (d + 1) P ⟨0, Nat.succ_pos d⟩ ⟨0, by simp⟩ = Finset.univ.biUnion P_L := by
      ext a; simp only [infoTreePA, infoTreeIA, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, P_L, Nat.succ_sub_one, Nat.sub_zero]
      constructor
      · rintro ⟨b, ⟨_, hhi⟩, ha⟩; exact ⟨⟨b.1, by simpa using hhi⟩, ha⟩
      · rintro ⟨b, ha⟩; exact ⟨⟨b.1, by have := b.isLt; omega⟩,
          ⟨by simp, by simp [b.isLt]⟩, ha⟩
    have hPB0 : infoTreePB (d + 1) P ⟨0, Nat.succ_pos d⟩ ⟨0, by simp⟩ = Finset.univ.biUnion P_R := by
      ext a; simp only [infoTreePB, infoTreeIB, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, P_R, Nat.succ_sub_one, Nat.sub_zero]
      constructor
      · rintro ⟨b, ⟨hlo, hhi⟩, ha⟩
        have hlo' : 2 ^ d ≤ b.1 := by simpa using hlo
        have hhi' : b.1 < 2 * 2 ^ d := by simpa [two_mul] using hhi
        exact ⟨⟨b.1 - 2 ^ d, by omega⟩, by convert ha using 2; exact Fin.ext (by simp; omega)⟩
      · rintro ⟨b, ha⟩
        exact ⟨⟨2 ^ d + b.1, by have := b.isLt; omega⟩,
          ⟨by simp, by have := b.isLt; ring_nf; omega⟩, ha⟩
    have hunion : Finset.univ.biUnion P = Finset.univ.biUnion P_L ∪ Finset.univ.biUnion P_R := by
      ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, P_L, P_R]
      constructor
      · rintro ⟨b, ha⟩
        by_cases hb : b.1 < 2 ^ d
        · exact Or.inl ⟨⟨b.1, hb⟩, ha⟩
        · exact Or.inr ⟨⟨b.1 - 2 ^ d, by have := b.isLt; omega⟩,
            by convert ha using 2; exact Fin.ext (by simp; omega)⟩
      · rintro (⟨b, ha⟩ | ⟨b, ha⟩)
        · exact ⟨⟨b.1, by have := b.isLt; omega⟩, ha⟩
        · exact ⟨⟨2 ^ d + b.1, by have := b.isLt; omega⟩, ha⟩
    have hsum_blocks : ∑ b : Fin (2 ^ (d + 1)), (P b).card =
        (∑ b : Fin (2 ^ d), (P_L b).card) + (∑ b : Fin (2 ^ d), (P_R b).card) := by
      have hcast : ∑ b : Fin (2 ^ (d + 1)), (P b).card =
          ∑ b : Fin (2 ^ d + 2 ^ d), (P ⟨b.1, by have := b.isLt; omega⟩).card :=
        Finset.sum_bij (fun b _ => ⟨b.1, by have := b.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun b _ => ⟨⟨b.1, by have := b.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hcast, Fin.sum_univ_add]; rfl
    have hsum_levels :
        ∑ j : Fin (d + 1), ∑ m : Fin (2 ^ j.1), (infoTreePA (d + 1) P j m ∩ infoTreePB (d + 1) P j m).card =
        (infoTreePA (d + 1) P ⟨0, Nat.succ_pos d⟩ ⟨0, by simp⟩ ∩
          infoTreePB (d + 1) P ⟨0, Nat.succ_pos d⟩ ⟨0, by simp⟩).card +
        (∑ j : Fin d, ∑ m : Fin (2 ^ j.1), (infoTreePA d P_L j m ∩ infoTreePB d P_L j m).card) +
        (∑ j : Fin d, ∑ m : Fin (2 ^ j.1), (infoTreePA d P_R j m ∩ infoTreePB d P_R j m).card) := by
      rw [Fin.sum_univ_succ]
      have hhead : ∑ m : Fin (2 ^ (0 : Fin (d + 1)).1),
          (infoTreePA (d + 1) P 0 m ∩ infoTreePB (d + 1) P 0 m).card =
          (infoTreePA (d + 1) P ⟨0, Nat.succ_pos d⟩ ⟨0, by simp⟩ ∩
            infoTreePB (d + 1) P ⟨0, Nat.succ_pos d⟩ ⟨0, by simp⟩).card := by
        have h0 : (Finset.univ : Finset (Fin (2 ^ (0 : Fin (d + 1)).1))) = {⟨0, by simp⟩} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          have hlt : x.1 < 1 := by simpa using x.isLt
          exact Fin.ext (by dsimp only; omega)
        rw [h0, Finset.sum_singleton]; rfl
      rw [hhead, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpowj : 2 ^ (j.succ).1 = 2 ^ j.1 + 2 ^ j.1 := by simp [pow_succ, mul_two]
      have hsplit_m :
          ∑ m : Fin (2 ^ (j.succ).1), (infoTreePA (d + 1) P j.succ m ∩ infoTreePB (d + 1) P j.succ m).card =
          ∑ m : Fin (2 ^ j.1 + 2 ^ j.1),
            (infoTreePA (d + 1) P j.succ ⟨m.1, by have := m.isLt; omega⟩ ∩
              infoTreePB (d + 1) P j.succ ⟨m.1, by have := m.isLt; omega⟩).card :=
        Finset.sum_bij (fun m _ => ⟨m.1, by have := m.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun m _ => ⟨⟨m.1, by have := m.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hsplit_m, Fin.sum_univ_add]
      have heq_sub : d + 1 - 1 - (j.1 + 1) = d - 1 - j.1 := by omega
      have hmul_pow : 2 * 2 ^ j.1 * 2 ^ (d - 1 - j.1) = 2 ^ d := by
        rw [mul_assoc, ← pow_add, show j.1 + (d - 1 - j.1) = d - 1 by have := j.isLt; omega, ← pow_succ']
        congr 1; have := j.isLt; omega
      congr 1
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hL_A : infoTreePA (d + 1) P j.succ ⟨m.1, by have := m.isLt; omega⟩ =
            infoTreePA d P_L j m := by
          ext a; simp only [infoTreePA, infoTreeIA, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and, P_L, Fin.val_succ, heq_sub]
          constructor
          · rintro ⟨b, ⟨hlo, hhi⟩, ha⟩
            have hb_lt : b.1 < 2 ^ d := by
              have : 2 * m.1 + 1 ≤ 2 * 2 ^ j.1 := by have := m.isLt; omega
              calc b.1 < (2 * m.1 + 1) * 2 ^ (d - 1 - j.1) := hhi
                _ ≤ (2 * 2 ^ j.1) * 2 ^ (d - 1 - j.1) := Nat.mul_le_mul_right _ this
                _ = 2 ^ d := hmul_pow
            exact ⟨⟨b.1, hb_lt⟩, ⟨hlo, hhi⟩, ha⟩
          · rintro ⟨b, ⟨hlo, hhi⟩, ha⟩
            exact ⟨⟨b.1, by have := b.isLt; omega⟩, ⟨hlo, hhi⟩, ha⟩
        have hL_B : infoTreePB (d + 1) P j.succ ⟨m.1, by have := m.isLt; omega⟩ =
            infoTreePB d P_L j m := by
          ext a; simp only [infoTreePB, infoTreeIB, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and, P_L, Fin.val_succ, heq_sub]
          constructor
          · rintro ⟨b, ⟨hlo, hhi⟩, ha⟩
            have hb_lt : b.1 < 2 ^ d := by
              have : 2 * m.1 + 2 ≤ 2 * 2 ^ j.1 := by have := m.isLt; omega
              calc b.1 < (2 * m.1 + 2) * 2 ^ (d - 1 - j.1) := hhi
                _ ≤ (2 * 2 ^ j.1) * 2 ^ (d - 1 - j.1) := Nat.mul_le_mul_right _ this
                _ = 2 ^ d := hmul_pow
            exact ⟨⟨b.1, hb_lt⟩, ⟨hlo, hhi⟩, ha⟩
          · rintro ⟨b, ⟨hlo, hhi⟩, ha⟩
            exact ⟨⟨b.1, by have := b.isLt; omega⟩, ⟨hlo, hhi⟩, ha⟩
        simp only [Fin.val_castAdd]; rw [hL_A, hL_B]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hR_A : infoTreePA (d + 1) P j.succ ⟨2 ^ j.1 + m.1, by have := m.isLt; omega⟩ =
            infoTreePA d P_R j m := by
          ext a; simp only [infoTreePA, infoTreeIA, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and, P_R, Fin.val_succ, heq_sub]
          have hshift1 : 2 * (2 ^ j.1 + m.1) * 2 ^ (d - 1 - j.1) = 2 ^ d + 2 * m.1 * 2 ^ (d - 1 - j.1) := by
            linarith [hmul_pow]
          have hshift2 : (2 * (2 ^ j.1 + m.1) + 1) * 2 ^ (d - 1 - j.1) =
              2 ^ d + (2 * m.1 + 1) * 2 ^ (d - 1 - j.1) := by linarith [hmul_pow]
          rw [hshift1, hshift2]
          constructor
          · rintro ⟨b, ⟨hlo, hhi⟩, ha⟩
            have hb_lt : b.1 - 2 ^ d < 2 ^ d := by have := b.isLt; omega
            exact ⟨⟨b.1 - 2 ^ d, hb_lt⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩,
              by convert ha using 2; exact Fin.ext (by simp; omega)⟩
          · rintro ⟨b, ⟨hlo, hhi⟩, ha⟩
            exact ⟨⟨2 ^ d + b.1, by have := b.isLt; omega⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, ha⟩
        have hR_B : infoTreePB (d + 1) P j.succ ⟨2 ^ j.1 + m.1, by have := m.isLt; omega⟩ =
            infoTreePB d P_R j m := by
          ext a; simp only [infoTreePB, infoTreeIB, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and, P_R, Fin.val_succ, heq_sub]
          have hshift1 : (2 * (2 ^ j.1 + m.1) + 1) * 2 ^ (d - 1 - j.1) =
              2 ^ d + (2 * m.1 + 1) * 2 ^ (d - 1 - j.1) := by linarith [hmul_pow]
          have hshift2 : (2 * (2 ^ j.1 + m.1) + 2) * 2 ^ (d - 1 - j.1) =
              2 ^ d + (2 * m.1 + 2) * 2 ^ (d - 1 - j.1) := by linarith [hmul_pow]
          rw [hshift1, hshift2]
          constructor
          · rintro ⟨b, ⟨hlo, hhi⟩, ha⟩
            have hb_lt : b.1 - 2 ^ d < 2 ^ d := by have := b.isLt; omega
            exact ⟨⟨b.1 - 2 ^ d, hb_lt⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩,
              by convert ha using 2; exact Fin.ext (by simp; omega)⟩
          · rintro ⟨b, ⟨hlo, hhi⟩, ha⟩
            exact ⟨⟨2 ^ d + b.1, by have := b.isLt; omega⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, ha⟩
        simp only [Fin.val_natAdd]; rw [hR_A, hR_B]
    have hie := Finset.card_union_add_card_inter (Finset.univ.biUnion P_L) (Finset.univ.biUnion P_R)
    rw [hunion, hsum_levels, hPA0, hPB0, hsum_blocks]
    omega

/-- Corollary: total information-transfer intersections across all levels and internal nodes
is at most the total number of cell probes across all `2 ^ d` blocks. -/
theorem sum_infoTransfer_le_totalProbes {Op Addr Word Out : Type} [DecidableEq Addr]
    (D : CellProbeDS Op Addr Word Out) (d : ℕ) (blocks : Fin (2 ^ d) → List Op) :
    ∑ j : Fin d, ∑ m : Fin (2 ^ j.1),
      (infoTreePA d (D.blockProbes blocks) j m ∩ infoTreePB d (D.blockProbes blocks) j m).card ≤
      ∑ b : Fin (2 ^ d), D.blockProbeCount blocks b := by
  have h1 := card_biUnion_add_sum_infoTransfer_le d (D.blockProbes blocks)
  have h2 : ∑ b : Fin (2 ^ d), (D.blockProbes blocks b).card ≤
      ∑ b : Fin (2 ^ d), D.blockProbeCount blocks b :=
    Finset.sum_le_sum fun b _ => D.card_blockProbes_le blocks b
  omega

end CellProbeAndInfoTransfer

/-! ## Section 2: Fractional Hypercube Averaging (`[AWY18-E2]`), `Lemma 5.3`, & `Theorem 5.1` (`[AWY18-E3]`) -/

section HypercubeAndLevelReduction

/-- **`[AWY18-E2]` Fractional Hypercube Averaging Lemma (Sharp `1 / sqrt L` Bound):**
For ANY fractional accuracy function `f : (Fin L -> Bool) -> [0, 1]` on the `L`-dimensional
hypercube (`1 <= L`), the average over coordinates `j : Fin L` of the subcube average on
`{x | x j = true}` drops below the global average by at most `1 / sqrt L` (which is strictly
stronger than the paper's `3 / sqrt L` bound and repairs the `{0, 1}`-only gap). -/
theorem fractional_hypercube_avg_lb {L : ℕ} (hL : 1 ≤ L) (f : (Fin L → Bool) → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    unifExpect f - (1 / Real.sqrt (L : ℝ)) ≤
      (∑ j : Fin L, unifExpect (fun x : Fin L → Bool => if x j then 2 * f x else 0)) / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < L := by positivity
  set s : (Fin L → Bool) → Fin L → ℝ := fun x j => if x j then (-1 : ℝ) else 1
  set Z : (Fin L → Bool) → ℝ := fun x => (∑ j : Fin L, s x j) / (L : ℝ)
  have hdiff : unifExpect f -
      (∑ j : Fin L, unifExpect (fun x : Fin L → Bool => if x j then 2 * f x else 0)) / (L : ℝ) =
      unifExpect (fun x => f x * Z x) := by
    have hpt : ∀ x : Fin L → Bool,
        f x * Z x = (∑ j : Fin L, (f x - if x j then 2 * f x else 0)) / (L : ℝ) := fun x => by
      dsimp only [Z, s]; rw [← mul_div_assoc, Finset.mul_sum]
      refine congrArg (· / (L : ℝ)) (Finset.sum_congr rfl fun j _ => ?_)
      cases x j
      · simp
      · simp; ring
    have hdiv : ∀ g : (Fin L → Bool) → ℝ,
        unifExpect (fun x => g x / (L : ℝ)) = unifExpect g / (L : ℝ) := fun g => by
      have := unifExpect_const_mul (1 / (L : ℝ)) g
      simp only [one_div_mul_eq_div] at this; exact this
    simp_rw [hpt]; rw [hdiv, unifExpect_sum]
    have hsub : ∀ j : Fin L, unifExpect (fun x => f x - if x j then 2 * f x else 0) =
        unifExpect f - unifExpect (fun x => if x j then 2 * f x else 0) := fun j => by
      have h1 := unifExpect_add (fun x => f x - if x j then 2 * f x else 0)
        (fun x => if x j then 2 * f x else 0)
      simp only [sub_add_cancel] at h1; linarith
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hL_pos.ne']
  have hEZ2 : unifExpect (fun x => (Z x) ^ 2) = 1 / (L : ℝ) := by
    have hsq : ∀ x : Fin L → Bool,
        (Z x) ^ 2 = (1 / ((L : ℝ) ^ 2)) * ∑ j : Fin L, ∑ j' : Fin L, s x j * s x j' := fun x => by
      dsimp only [Z]; rw [div_pow, sq, Finset.sum_mul_sum]; ring
    simp_rw [hsq]; rw [unifExpect_const_mul, unifExpect_sum]
    have hinner : ∀ j : Fin L,
        unifExpect (fun x => ∑ j' : Fin L, s x j * s x j') = 1 := fun j => by
      rw [unifExpect_sum]
      have hterm : ∀ j' : Fin L, unifExpect (fun x => s x j * s x j') = if j' = j then 1 else 0 :=
        fun j' => by
          by_cases hjj : j' = j
          · subst hjj
            have h1 : (fun x : Fin L → Bool => s x j' * s x j') = fun _ => 1 :=
              funext fun x => by dsimp only [s]; cases x j' <;> norm_num
            rw [h1, unifExpect_const]; simp
          · simp only [hjj, ↓reduceIte]
            let flip : (Fin L → Bool) ≃ (Fin L → Bool) :=
              { toFun := fun x i => if i = j then !(x i) else x i
                invFun := fun x i => if i = j then !(x i) else x i
                left_inv := fun x => funext fun i => by by_cases hi : i = j <;> simp [hi]
                right_inv := fun x => funext fun i => by by_cases hi : i = j <;> simp [hi] }
            have hneg : ∀ x, s (flip x) j * s (flip x) j' = -(s x j * s x j') := fun x => by
              simp only [s, flip, Equiv.coe_fn_mk, ↓reduceIte, hjj]
              cases x j <;> cases x j' <;> norm_num
            have hbij : unifExpect (fun x => s (flip x) j * s (flip x) j') =
                unifExpect (fun x => s x j * s x j') := by
              unfold unifExpect; exact congrArg (· / _) (Fintype.sum_equiv flip _ _ fun _ => rfl)
            have hnegE : unifExpect (fun x => -(s x j * s x j')) =
                -unifExpect (fun x => s x j * s x j') := by
              simpa [neg_one_mul] using unifExpect_const_mul (-1 : ℝ) (fun x => s x j * s x j')
            simp_rw [hneg] at hbij; rw [hnegE] at hbij; linarith
      simp_rw [hterm]; simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  have hle_abs : unifExpect (fun x => f x * Z x) ≤ unifExpect (fun x => |Z x|) :=
    unifExpect_le_of_le fun x => by
      calc f x * Z x
          ≤ f x * |Z x| := mul_le_mul_of_nonneg_left (le_abs_self _) (hf0 x)
        _ ≤ 1 * |Z x| := mul_le_mul_of_nonneg_right (hf1 x) (abs_nonneg _)
        _ = |Z x| := one_mul _
  -- Cauchy-Schwarz: `(unifExpect |Z|)^2 <= unifExpect (Z^2) = 1 / L`
  have hcs : (unifExpect (fun x => |Z x|)) ^ 2 ≤ unifExpect (fun x => (Z x) ^ 2) := by
    set μ := unifExpect (fun x => |Z x|)
    have hnn : 0 ≤ unifExpect (fun x => (|Z x| - μ) ^ 2) := by
      unfold unifExpect; exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hexp : unifExpect (fun x => (|Z x| - μ) ^ 2) =
        unifExpect (fun x => (Z x) ^ 2) - μ ^ 2 := by
      have hpt : (fun x => (|Z x| - μ) ^ 2) = fun x => (Z x) ^ 2 + ((-2 * μ) * |Z x| + μ ^ 2) :=
        funext fun x => by rw [sub_sq, sq_abs]; ring
      rw [hpt, unifExpect_add, unifExpect_add, unifExpect_const_mul, unifExpect_const]; dsimp only [μ]; ring
    linarith
  have hsqrt : unifExpect (fun x => |Z x|) ≤ 1 / Real.sqrt (L : ℝ) := by
    rw [hEZ2] at hcs
    have hnn_abs : 0 ≤ unifExpect (fun x => |Z x|) := by
      unfold unifExpect; exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have h1 := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq hnn_abs, Real.sqrt_div zero_le_one, Real.sqrt_one] at h1
    exact h1
  linarith

/-- Top-`L` level averaging corollary (`1 <= L <= d`) for any fractional block-accuracy function
`f : Fin (2 ^ d) -> [0, 1]`: averaging the right-half accuracy `mu_j` over the top `L` levels
loses at most `1 / sqrt L` (`<= 3 / sqrt L`) relative to the global accuracy `unifExpect f`. -/
theorem top_levels_hypercube_avg_lb {d L : ℕ} (hL1 : 1 ≤ L) (hLd : L ≤ d)
    (f : Fin (2 ^ d) → ℝ) (hf0 : ∀ b, 0 ≤ f b) (hf1 : ∀ b, f b ≤ 1) :
    unifExpect f - 1 / Real.sqrt (L : ℝ) ≤
      (∑ j : Fin L, unifExpect (fun b : Fin (2 ^ d) =>
        if b ∈ Finset.univ.biUnion (fun m : Fin (2 ^ j.1) =>
          infoTreeIB d ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m) then 2 * f b else 0)) / (L : ℝ) := by
  have h2pow : 2 ^ L * 2 ^ (d - L) = 2 ^ d := by rw [← pow_add, Nat.add_sub_of_le hLd]
  -- Bijection `Fin (2 ^ d) <-> (Fin L -> Bool) x Fin (2 ^ (d - L))` splitting top `L` & low `d - L` bits
  let topBits : Fin (2 ^ d) → (Fin L → Bool) := fun b j =>
    decide ((b.1 / 2 ^ (d - 1 - j.1)) % 2 = 1)
  let lowPart : Fin (2 ^ d) → Fin (2 ^ (d - L)) := fun b =>
    ⟨b.1 % 2 ^ (d - L), Nat.mod_lt _ (by positivity)⟩
  let toNatL : (Fin L → Bool) → ℕ := fun x =>
    ∑ j : Fin L, (if x j then 1 else 0) * 2 ^ (L - 1 - j.1)
  have htoNatL_lt : ∀ x : Fin L → Bool, toNatL x < 2 ^ L := by
    intro x; dsimp only [toNatL]
    have hle : ∑ j : Fin L, (if x j then 1 else 0) * 2 ^ (L - 1 - j.1) ≤
        ∑ j : Fin L, 2 ^ (L - 1 - j.1) :=
      Finset.sum_le_sum fun j _ => by cases x j <;> simp
    have hsum : ∑ j : Fin L, 2 ^ (L - 1 - j.1) = 2 ^ L - 1 := by
      have hbij : ∑ j : Fin L, 2 ^ (L - 1 - j.1) = ∑ i ∈ Finset.range L, 2 ^ i := by
        refine Finset.sum_bij (fun j _ => L - 1 - j.1)
          (fun j _ => Finset.mem_range.mpr (by have := j.isLt; omega))
          (fun j₁ _ j₂ _ heq => Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega))
          (fun i hi => ⟨⟨L - 1 - i, by have := Finset.mem_range.mp hi; omega⟩,
            Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hi; omega⟩)
          (fun _ _ => rfl)
      have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range m, 2 ^ i = 2 ^ m - 1 := by
        intro m; induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
          omega
      rw [hbij, hgeom L]
    have : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
    omega
  have hbit_toNatL : ∀ (x : Fin L → Bool) (j : Fin L),
      (toNatL x / 2 ^ (L - 1 - j.1)) % 2 = if x j then 1 else 0 := by
    intro x j; dsimp only [toNatL]
    set p := L - 1 - j.1
    have hsplit : ∑ i : Fin L, (if x i then 1 else 0) * 2 ^ (L - 1 - i.1) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin L => i.1 < j.1),
          (if x i then 1 else 0) * 2 ^ (L - 1 - i.1)) +
        (if x j then 1 else 0) * 2 ^ p +
        (∑ i ∈ Finset.univ.filter (fun i : Fin L => j.1 < i.1),
          (if x i then 1 else 0) * 2 ^ (L - 1 - i.1)) := by
      have hpart : (Finset.univ : Finset (Fin L)) =
          (Finset.univ.filter fun i : Fin L => i.1 < j.1) ∪ {j} ∪
          (Finset.univ.filter fun i : Fin L => j.1 < i.1) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          Fin.ext_iff, true_and, true_iff]; omega
      have hd1 : Disjoint (Finset.univ.filter fun i : Fin L => i.1 < j.1) {j} := by
        simp [Finset.disjoint_singleton_right]
      have hd2 : Disjoint ((Finset.univ.filter fun i : Fin L => i.1 < j.1) ∪ {j})
          (Finset.univ.filter fun i : Fin L => j.1 < i.1) := by
        refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff,
          Finset.mem_univ, true_and] at hi1 hi2; omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hhigh : 2 * 2 ^ p ∣ ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.1 < j.1),
        (if x i then 1 else 0) * 2 ^ (L - 1 - i.1) := by
      refine Finset.dvd_sum fun i hi => ?_
      have hij : i.1 < j.1 := (Finset.mem_filter.mp hi).2
      have hpow : 2 * 2 ^ p ∣ 2 ^ (L - 1 - i.1) := by
        rw [← pow_succ']; exact Nat.pow_dvd_pow 2 (by omega)
      exact dvd_mul_of_dvd_right hpow _
    have hlow : (∑ i ∈ Finset.univ.filter (fun i : Fin L => j.1 < i.1),
        (if x i then 1 else 0) * 2 ^ (L - 1 - i.1)) < 2 ^ p := by
      have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin L => j.1 < i.1),
          (if x i then 1 else 0) * 2 ^ (L - 1 - i.1) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin L => j.1 < i.1), 2 ^ (L - 1 - i.1) :=
        Finset.sum_le_sum fun i _ => by cases x i <;> simp
      have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin L => j.1 < i.1), 2 ^ (L - 1 - i.1) =
          ∑ t ∈ Finset.range p, 2 ^ t := by
        refine Finset.sum_bij (fun i _ => L - 1 - i.1)
          (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
          (fun i₁ _ i₂ _ heq => Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega))
          (fun t ht => ⟨⟨L - 1 - t, by have := Finset.mem_range.mp ht; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp ht; omega⟩,
            by dsimp only; have := Finset.mem_range.mp ht; omega⟩)
          (fun _ _ => rfl)
      have hgeom : ∑ t ∈ Finset.range p, 2 ^ t = 2 ^ p - 1 := by
        induction p with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
          omega
      have : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
      omega
    rcases hhigh with ⟨q, hq⟩
    rw [hsplit, hq]
    set low := ∑ i ∈ Finset.univ.filter (fun i : Fin L => j.1 < i.1),
      (if x i then 1 else 0) * 2 ^ (L - 1 - i.1)
    have hre : 2 * 2 ^ p * q + (if x j then 1 else 0) * 2 ^ p + low =
        low + 2 ^ p * (2 * q + if x j then 1 else 0) := by ring
    rw [hre, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ p), Nat.div_eq_of_lt hlow, zero_add]
    cases x j <;> simp
  let e : Fin (2 ^ d) ≃ (Fin L → Bool) × Fin (2 ^ (d - L)) :=
    { toFun := fun b => (topBits b, lowPart b)
      invFun := fun p => ⟨toNatL p.1 * 2 ^ (d - L) + p.2.1, by
        have h1 := htoNatL_lt p.1; have h2 := p.2.isLt
        have : (toNatL p.1 + 1) * 2 ^ (d - L) ≤ 2 ^ d := by
          rw [← h2pow]; exact Nat.mul_le_mul_right _ h1
        nlinarith⟩
      left_inv := fun b => Fin.ext (by
        dsimp only [topBits, lowPart]
        have hq_eq : toNatL (fun j : Fin L => decide ((b.1 / 2 ^ (d - 1 - j.1)) % 2 = 1)) =
            b.1 / 2 ^ (d - L) := by
          have hlt1 := htoNatL_lt (fun j : Fin L => decide ((b.1 / 2 ^ (d - 1 - j.1)) % 2 = 1))
          have hlt2 : b.1 / 2 ^ (d - L) < 2 ^ L :=
            (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [h2pow]; exact b.isLt)
          have heq_bits : ∀ k < L,
              (toNatL (fun j : Fin L => decide ((b.1 / 2 ^ (d - 1 - j.1)) % 2 = 1)) / 2 ^ k) % 2 =
              ((b.1 / 2 ^ (d - L)) / 2 ^ k) % 2 := fun k hk => by
            have h1 := hbit_toNatL (fun j : Fin L => decide ((b.1 / 2 ^ (d - 1 - j.1)) % 2 = 1))
              ⟨L - 1 - k, by omega⟩
            have hidx1 : L - 1 - (L - 1 - k) = k := by omega
            have hidx2 : d - 1 - (L - 1 - k) = (d - L) + k := by omega
            rw [hidx1] at h1; rw [h1, Nat.div_div_eq_div_mul, ← pow_add, ← hidx2]
            rcases Nat.mod_two_eq_zero_or_one (b.1 / 2 ^ (d - 1 - (L - 1 - k))) with h0 | h1'
            · simp [h0]
            · simp [h1']
          -- Two numbers `< 2 ^ L` with identical binary bits are equal
          have hnat_eq : ∀ m a c : ℕ, a < 2 ^ m → c < 2 ^ m →
              (∀ k < m, (a / 2 ^ k) % 2 = (c / 2 ^ k) % 2) → a = c := by
            intro m; induction m with
            | zero => intro a c ha hc _; omega
            | succ m ih =>
              intro a c ha hc hbits
              have hdiv : a / 2 = c / 2 := ih (a / 2) (c / 2)
                ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [← pow_succ]; exact ha))
                ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [← pow_succ]; exact hc))
                fun k hk => by
                  have := hbits (k + 1) (by omega)
                  simpa [Nat.div_div_eq_div_mul, pow_succ'] using this
              have hmod : a % 2 = c % 2 := by simpa using hbits 0 (Nat.succ_pos m)
              omega
          exact hnat_eq L _ _ hlt1 hlt2 heq_bits
        rw [hq_eq, mul_comm, Nat.div_add_mod])
      right_inv := fun p => Prod.ext (funext fun j => by
        dsimp only [topBits]
        have hpow : d - 1 - j.1 = (d - L) + (L - 1 - j.1) := by have := j.isLt; omega
        rw [hpow, pow_add, ← Nat.div_div_eq_div_mul,
          mul_comm (toNatL p.1), Nat.mul_add_div (by positivity : 0 < 2 ^ (d - L)),
          Nat.div_eq_of_lt p.2.isLt, add_zero, hbit_toNatL p.1 j]
        cases p.1 j <;> simp)
        (Fin.ext (by dsimp only [lowPart]; rw [Nat.mul_add_mod_of_lt p.2.isLt])) }
  let fbar : (Fin L → Bool) → ℝ := fun x => unifExpect (fun y : Fin (2 ^ (d - L)) => f (e.symm (x, y)))
  have hfbar0 : ∀ x, 0 ≤ fbar x := fun x => by
    unfold fbar unifExpect; exact div_nonneg (Finset.sum_nonneg fun y _ => hf0 _) (by positivity)
  have hfbar1 : ∀ x, fbar x ≤ 1 := fun x => by
    unfold fbar
    calc unifExpect (fun y => f (e.symm (x, y))) ≤ unifExpect (fun _ : Fin (2 ^ (d - L)) => (1 : ℝ)) :=
          unifExpect_le_of_le fun y => hf1 _
      _ = 1 := unifExpect_const 1
  have havg_eq : unifExpect fbar = unifExpect f := by
    rw [← unifExpect_prod (f := fun x y => f (e.symm (x, y)))]
    unfold unifExpect; rw [Fintype.card_congr e.symm]
    exact congrArg (· / _) (Fintype.sum_equiv e.symm _ _ fun _ => rfl)
  have hlevel_eq : ∀ j : Fin L,
      unifExpect (fun x : Fin L → Bool => if x j then 2 * fbar x else 0) =
      unifExpect (fun b : Fin (2 ^ d) =>
        if b ∈ Finset.univ.biUnion (fun m : Fin (2 ^ j.1) =>
          infoTreeIB d ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m) then 2 * f b else 0) := fun j => by
    have hpt : ∀ x : Fin L → Bool,
        (if x j then 2 * fbar x else 0) =
        unifExpect (fun y : Fin (2 ^ (d - L)) => if x j then 2 * f (e.symm (x, y)) else 0) := fun x => by
      by_cases hx : x j = true
      · simp only [hx, ↓reduceIte]; exact (unifExpect_const_mul 2 _).symm
      · simp only [hx]; exact (unifExpect_const 0).symm
    simp_rw [hpt]; rw [← unifExpect_prod]
    unfold unifExpect; rw [Fintype.card_congr e.symm]
    refine congrArg (· / _) (Fintype.sum_equiv e.symm _ _ fun p => ?_)
    have hbit : (e.symm p ∈ Finset.univ.biUnion (fun m : Fin (2 ^ j.1) =>
        infoTreeIB d ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m)) ↔ p.1 j = true := by
      have hm := mem_biUnion_infoTreeIB_iff d ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ (e.symm p)
      dsimp only at hm; rw [hm]
      have htop : topBits (e.symm p) = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
      have hj := congrFun htop j; dsimp only [topBits] at hj
      rw [← hj, decide_eq_true_eq]
    by_cases hp : p.1 j = true
    · simp only [hp, hbit.mpr hp, ↓reduceIte]
    · have hp' : p.1 j = false := Bool.eq_false_iff.mpr hp
      simp only [hp', mt hbit.mp hp, Bool.false_eq_true, ↓reduceIte]
  have hmain := fractional_hypercube_avg_lb hL1 fbar hfbar0 hfbar1
  rw [havg_eq] at hmain
  simpa only [hlevel_eq] using hmain

/-- **`Lemma 5.3` (Bivariate Convexity over `Real x [0, infty)`):**
For any `beta > 0` and `eps >= 0`, the function
`g(x, y) = (max 0 (x - beta * sqrt y - beta * sqrt eps)) ^ 2` is non-decreasing in `x`,
non-increasing in `y`, and jointly convex over `(x, y) in Real x [0, infty)`. -/
noncomputable def awy18ErrorFn (β ε x y : ℝ) : ℝ :=
  (max 0 (x - β * Real.sqrt y - β * Real.sqrt ε)) ^ 2

/-- Non-negativity of `awy18ErrorFn`. -/
theorem awy18ErrorFn_nonneg (β ε x y : ℝ) : 0 ≤ awy18ErrorFn β ε x y := sq_nonneg _

/-- Monotonicity of `awy18ErrorFn` (non-decreasing in `x`, non-increasing in `y >= 0`). -/
theorem awy18ErrorFn_mono {β ε x₁ x₂ y₁ y₂ : ℝ} (hβ : 0 ≤ β)
    (hx : x₁ ≤ x₂) (hy : y₂ ≤ y₁) :
    awy18ErrorFn β ε x₁ y₁ ≤ awy18ErrorFn β ε x₂ y₂ := by
  unfold awy18ErrorFn
  have hsq : Real.sqrt y₂ ≤ Real.sqrt y₁ := Real.sqrt_le_sqrt hy
  have hm : max 0 (x₁ - β * Real.sqrt y₁ - β * Real.sqrt ε) ≤
      max 0 (x₂ - β * Real.sqrt y₂ - β * Real.sqrt ε) :=
    max_le_max le_rfl (by nlinarith)
  exact pow_le_pow_left₀ (le_max_left _ _) hm 2

/-- **Concavity of `Real.sqrt` on `[0, infty)` (elementary AM-GM proof, zero calculus):**
For `y1, y2 >= 0` and `a, b >= 0` with `a + b = 1`, `a * sqrt y1 + b * sqrt y2 <= sqrt (a * y1 + b * y2)`. -/
theorem sqrt_concave_comb {a b y₁ y₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    a * Real.sqrt y₁ + b * Real.sqrt y₂ ≤ Real.sqrt (a * y₁ + b * y₂) := by
  have hnn : 0 ≤ a * Real.sqrt y₁ + b * Real.sqrt y₂ := by positivity
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hdiff : (a * y₁ + b * y₂) - (a * Real.sqrt y₁ + b * Real.sqrt y₂) ^ 2 =
      a * b * (Real.sqrt y₁ - Real.sqrt y₂) ^ 2 := by
    have h1 : Real.sqrt y₁ ^ 2 = y₁ := Real.sq_sqrt hy₁
    have h2 : Real.sqrt y₂ ^ 2 = y₂ := Real.sq_sqrt hy₂
    have ha' : a - a ^ 2 = a * b := by nlinarith
    have hb' : b - b ^ 2 = a * b := by nlinarith
    nlinarith
  have hnn2 : 0 ≤ a * b * (Real.sqrt y₁ - Real.sqrt y₂) ^ 2 := by positivity
  linarith

/-- **Finite Jensen Inequality for `awy18ErrorFn` (`Lemma 5.3`):**
For any nonempty `s : Finset iota`, `beta >= 0`, `eps >= 0`, `x : iota -> Real`, and `y : iota -> [0, infty)`,
`awy18ErrorFn beta eps (avg x) (avg y) <= avg (awy18ErrorFn beta eps (x i) (y i))`. -/
theorem awy18ErrorFn_jensen_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {β ε : ℝ} (hβ : 0 ≤ β) (x y : ι → ℝ) (hy : ∀ i ∈ s, 0 ≤ y i) :
    awy18ErrorFn β ε ((∑ i ∈ s, x i) / (s.card : ℝ)) ((∑ i ∈ s, y i) / (s.card : ℝ)) ≤
      (∑ i ∈ s, awy18ErrorFn β ε (x i) (y i)) / (s.card : ℝ) := by
  have hc_pos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  -- Step 1: finite concavity of `sqrt`: `avg (sqrt (y i)) <= sqrt (avg y)` via Cauchy-Schwarz
  have hsqrt_avg : (∑ i ∈ s, Real.sqrt (y i)) / (s.card : ℝ) ≤
      Real.sqrt ((∑ i ∈ s, y i) / (s.card : ℝ)) := by
    set μ := (∑ i ∈ s, Real.sqrt (y i)) / (s.card : ℝ)
    have hμ_nn : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _) hc_pos.le
    rw [← Real.sqrt_sq hμ_nn]
    refine Real.sqrt_le_sqrt ?_
    have hvar : 0 ≤ ∑ i ∈ s, (Real.sqrt (y i) - μ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i ∈ s, (Real.sqrt (y i) - μ) ^ 2 =
        (∑ i ∈ s, y i) - (s.card : ℝ) * μ ^ 2 := by
      have hpt : ∀ i ∈ s, (Real.sqrt (y i) - μ) ^ 2 = y i - 2 * μ * Real.sqrt (y i) + μ ^ 2 :=
        fun i hi => by rw [sub_sq, Real.sq_sqrt (hy i hi)]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hS : ∑ i ∈ s, Real.sqrt (y i) = (s.card : ℝ) * μ := by
        dsimp only [μ]; field_simp
      rw [hS]; ring
    rw [le_div_iff₀ hc_pos]; nlinarith
  -- Step 2: `g2(avg x, avg y) <= avg (g2(x i, y i))`
  let g₂ : ι → ℝ := fun i => max 0 (x i - β * Real.sqrt (y i) - β * Real.sqrt ε)
  have hg₂_nn : ∀ i, 0 ≤ g₂ i := fun _ => le_max_left _ _
  have hg₂_le : max 0 ((∑ i ∈ s, x i) / (s.card : ℝ) -
      β * Real.sqrt ((∑ i ∈ s, y i) / (s.card : ℝ)) - β * Real.sqrt ε) ≤
      (∑ i ∈ s, g₂ i) / (s.card : ℝ) := by
    refine max_le (div_nonneg (Finset.sum_nonneg fun i _ => hg₂_nn i) hc_pos.le) ?_
    have hsum_le : (∑ i ∈ s, (x i - β * Real.sqrt (y i) - β * Real.sqrt ε)) ≤ ∑ i ∈ s, g₂ i :=
      Finset.sum_le_sum fun i _ => le_max_right _ _
    have havg_lin : (∑ i ∈ s, (x i - β * Real.sqrt (y i) - β * Real.sqrt ε)) / (s.card : ℝ) =
        (∑ i ∈ s, x i) / (s.card : ℝ) - β * ((∑ i ∈ s, Real.sqrt (y i)) / (s.card : ℝ)) -
          β * Real.sqrt ε := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, sub_div, sub_div, mul_div_assoc', mul_div_cancel_left₀ _ hc_pos.ne']
    have hdiv_le := div_le_div_of_nonneg_right hsum_le hc_pos.le
    rw [havg_lin] at hdiv_le
    nlinarith
  -- Step 3: `avg (g2 i)^2 >= (avg g2)^2` via variance `sum (g2 i - avg g2)^2 >= 0`
  have hsq_avg : ((∑ i ∈ s, g₂ i) / (s.card : ℝ)) ^ 2 ≤ (∑ i ∈ s, (g₂ i) ^ 2) / (s.card : ℝ) := by
    set μ := (∑ i ∈ s, g₂ i) / (s.card : ℝ)
    have hvar : 0 ≤ ∑ i ∈ s, (g₂ i - μ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i ∈ s, (g₂ i - μ) ^ 2 = (∑ i ∈ s, (g₂ i) ^ 2) - (s.card : ℝ) * μ ^ 2 := by
      have hpt : ∀ i ∈ s, (g₂ i - μ) ^ 2 = (g₂ i) ^ 2 - 2 * μ * g₂ i + μ ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hS : ∑ i ∈ s, g₂ i = (s.card : ℝ) * μ := by dsimp only [μ]; field_simp
      rw [hS]; ring
    rw [le_div_iff₀ hc_pos]; nlinarith
  unfold awy18ErrorFn
  exact le_trans (pow_le_pow_left₀ (le_max_left _ _) hg₂_le 2) hsq_avg

/-- Pairwise conditional-probability chain rule on a finite product `Fin M -> Block`:
if `E_0, ..., E_{M-1}` satisfy that `E_m` depends only on coordinates `<= m` and has
conditional probability `<= p_m` given every fixed prefix on coordinates `< m`, then
`unifProb (forall m, E m) <= prod_m p_m`. -/
theorem product_chain_prob_le {Block : Type} [Fintype Block] [Nonempty Block] :
    ∀ (M : ℕ) (E : Fin M → (Fin M → Block) → Prop) [∀ m, DecidablePred (E m)]
      (p : Fin M → ℝ), (∀ m, 0 ≤ p m) →
      (∀ (m : Fin M) (ω₁ ω₂ : Fin M → Block),
        (∀ i : Fin M, i.1 ≤ m.1 → ω₁ i = ω₂ i) → (E m ω₁ ↔ E m ω₂)) →
      (∀ (m : Fin M) (pre : Fin m.1 → Block),
        unifProb (fun b : Block =>
          E m (fun i => if hi : i.1 < m.1 then pre ⟨i.1, hi⟩ else b)) ≤ p m) →
      unifProb (fun ω : Fin M → Block => ∀ m : Fin M, E m ω) ≤ ∏ m : Fin M, p m
  | 0, _, _, _, _, _, _ => by
    rw [Fin.prod_univ_zero]; exact (unifProb_bounds _).2
  | M + 1, E, _, p, hp, hdep, hcond => by
    let e : (Fin (M + 1) → Block) ≃ (Fin M → Block) × Block :=
      { toFun := fun ω => (fun i => ω ⟨i.1, by omega⟩, ω ⟨M, Nat.lt_succ_self M⟩)
        invFun := fun q i => if hi : i.1 < M then q.1 ⟨i.1, hi⟩ else q.2
        left_inv := fun ω => funext fun i => by
          by_cases hi : i.1 < M
          · simp [hi]
          · have heq : i = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
            subst heq; simp
        right_inv := fun q => Prod.ext (funext fun i => by simp [i.isLt]) (by simp) }
    let Epre : Fin M → (Fin M → Block) → Prop := fun m pre =>
      E ⟨m.1, by omega⟩ (e.symm (pre, Classical.arbitrary Block))
    have hEpre_iff : ∀ (m : Fin M) (ω : Fin (M + 1) → Block),
        E ⟨m.1, by omega⟩ ω ↔ Epre m (e ω).1 := fun m ω => by
      refine hdep ⟨m.1, by omega⟩ ω (e.symm ((e ω).1, Classical.arbitrary Block)) fun i hi => ?_
      have hiM : i.1 < M := by dsimp only at hi; have := m.isLt; omega
      simp [e, hiM]
    have hprob_split :
        unifProb (fun ω : Fin (M + 1) → Block => ∀ m : Fin (M + 1), E m ω) ≤
          unifProb (fun pre : Fin M → Block => ∀ m : Fin M, Epre m pre) *
            p ⟨M, Nat.lt_succ_self M⟩ := by
      have heq1 : unifProb (fun ω : Fin (M + 1) → Block => ∀ m : Fin (M + 1), E m ω) =
          unifExpect (fun pre : Fin M → Block =>
            unifProb (fun b : Block =>
              (∀ m : Fin M, Epre m pre) ∧ E ⟨M, Nat.lt_succ_self M⟩ (e.symm (pre, b)))) := by
        unfold unifProb unifExpect
        rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
          mul_comm (Fintype.card Block : ℝ)]
        congr 1
        rw [Finset.card_filter, Nat.cast_sum]
        have hsum_e : (∑ ω : Fin (M + 1) → Block,
            ((if ∀ m : Fin (M + 1), E m ω then 1 else 0 : ℕ) : ℝ)) =
            ∑ q : (Fin M → Block) × Block,
              ((if ∀ m : Fin (M + 1), E m (e.symm q) then 1 else 0 : ℕ) : ℝ) :=
          Fintype.sum_equiv e _ _ fun ω => by simp [e.symm_apply_apply]
        rw [hsum_e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun pre _ => ?_
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hiff : (∀ m : Fin (M + 1), E m (e.symm (pre, b))) ↔
            ((∀ m : Fin M, Epre m pre) ∧ E ⟨M, Nat.lt_succ_self M⟩ (e.symm (pre, b))) := by
          constructor
          · intro hall
            refine ⟨fun m => ?_, hall ⟨M, Nat.lt_succ_self M⟩⟩
            have := (hEpre_iff m (e.symm (pre, b))).mp (hall ⟨m.1, by omega⟩)
            simpa [e] using this
          · rintro ⟨h1, h2⟩ m
            by_cases hm : m.1 < M
            · have := (hEpre_iff ⟨m.1, hm⟩ (e.symm (pre, b))).mpr (by simpa [e] using h1 ⟨m.1, hm⟩)
              exact this
            · have heq : m = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by dsimp only; have := m.isLt; omega)
              subst heq; exact h2
        exact congrArg (Nat.cast (R := ℝ)) (if_congr hiff rfl rfl)
      rw [heq1]
      have hpw : ∀ pre : Fin M → Block,
          unifProb (fun b : Block =>
            (∀ m : Fin M, Epre m pre) ∧ E ⟨M, Nat.lt_succ_self M⟩ (e.symm (pre, b))) ≤
          if (∀ m : Fin M, Epre m pre) then p ⟨M, Nat.lt_succ_self M⟩ else 0 := fun pre => by
        split_ifs with hpre
        · refine le_trans (le_of_eq ?_) (hcond ⟨M, Nat.lt_succ_self M⟩ pre)
          unfold unifProb; congr 3; ext b
          simp [Finset.mem_filter, hpre, e]
        · unfold unifProb; simp [hpre]
      calc unifExpect (fun pre : Fin M → Block =>
              unifProb (fun b : Block =>
                (∀ m : Fin M, Epre m pre) ∧ E ⟨M, Nat.lt_succ_self M⟩ (e.symm (pre, b))))
          ≤ unifExpect (fun pre : Fin M → Block =>
              if (∀ m : Fin M, Epre m pre) then p ⟨M, Nat.lt_succ_self M⟩ else 0) :=
            unifExpect_le_of_le hpw
        _ = p ⟨M, Nat.lt_succ_self M⟩ *
              unifProb (fun pre : Fin M → Block => ∀ m : Fin M, Epre m pre) :=
            unifExpect_ite_prob (fun pre : Fin M → Block => ∀ m : Fin M, Epre m pre) _
        _ = unifProb (fun pre : Fin M → Block => ∀ m : Fin M, Epre m pre) *
              p ⟨M, Nat.lt_succ_self M⟩ := mul_comm _ _
    have ih := product_chain_prob_le M Epre (fun m => p ⟨m.1, by omega⟩) (fun m => hp ⟨m.1, by omega⟩)
      (fun m pre₁ pre₂ hag => by
        refine hdep ⟨m.1, by omega⟩ _ _ fun i hi => ?_
        have hiM : i.1 < M := by dsimp only at hi; have := m.isLt; omega
        simp [e, hiM, hag ⟨i.1, hiM⟩ hi])
      (fun m pre => by
        have hc := hcond ⟨m.1, by omega⟩ pre
        refine le_trans (le_of_eq ?_) hc
        unfold unifProb; congr 3; ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine hdep ⟨m.1, by omega⟩ _ _ fun i hi => ?_
        have hiM : i.1 < M := by dsimp only at hi; have := m.isLt; omega
        simp only [e, Equiv.coe_fn_symm_mk, hiM, ↓reduceDIte])
    rw [Fin.prod_univ_castSucc]
    exact le_trans hprob_split (mul_le_mul_of_nonneg_right ih (hp _))

/-- **Level-Reduction Theorem (`Theorem 5.1`, repaired `[AWY18-E2]` & `[AWY18-E3]`):**
Over `n = 2 ^ d` independent uniformly sampled blocks (`1 <= L <= d`, `1 <= qb` queries per
block, `Q = 2 ^ d * qb` total queries), suppose `g : Real -> Real -> Real` is nonnegative,
non-decreasing in `x`, non-increasing in `y >= 0`, and satisfies finite average Jensen over
`Real x [0, infty)`. If every subproblem `(j, m)` at every level `j < L` (so `k_j = 2 ^ (d - 1 - j)`
blocks per half) satisfies the conditional exponential bound `exp (-g(delta_v, eps_v) * k_j * qb)`
for every fixed prefix before `IA(j, m)`, then the global event
`totalProbes <= eps * Q * d /\ totalCorrect >= (1 / 2 + delta) * Q` has probability at most
`L * ((Q + 1) * (floor(eps * Q * d) + 1)) ^ (2 ^ (L - 1)) * exp (-g(delta - 1 / sqrt L, 2 * eps * d / L) * (Q / 2))`.
This records and repairs `[AWY18-E3]` (explicit factor-of-2 in `2 * eps * d / L` and `Q / 2`
exponent arising from `|l(j)| * k_j = n / 2`). -/
theorem awy18_thm51_level_reduction
    {Block Addr : Type} [Fintype Block] [Nonempty Block] [DecidableEq Block] [DecidableEq Addr]
    {d L qb : ℕ} (hL1 : 1 ≤ L) (hLd : L ≤ d) (hqb : 1 ≤ qb)
    (blockProbes : (Fin (2 ^ d) → Block) → Fin (2 ^ d) → Finset Addr)
    (blockCorr : (Fin (2 ^ d) → Block) → Fin (2 ^ d) → ℕ)
    (hcorr_le : ∀ ω b, blockCorr ω b ≤ qb)
    -- Causality: block `b`'s probes and correctness depend only on blocks `<= b`.
    (hdep_probes : ∀ (b : Fin (2 ^ d)) (ω₁ ω₂ : Fin (2 ^ d) → Block),
      (∀ i : Fin (2 ^ d), i.1 ≤ b.1 → ω₁ i = ω₂ i) → blockProbes ω₁ b = blockProbes ω₂ b)
    (hdep_corr : ∀ (b : Fin (2 ^ d)) (ω₁ ω₂ : Fin (2 ^ d) → Block),
      (∀ i : Fin (2 ^ d), i.1 ≤ b.1 → ω₁ i = ω₂ i) → blockCorr ω₁ b = blockCorr ω₂ b)
    (g : ℝ → ℝ → ℝ)
    (hg_mono : ∀ {x₁ x₂ y₁ y₂ : ℝ}, x₁ ≤ x₂ → y₂ ≤ y₁ → 0 ≤ y₂ → g x₁ y₁ ≤ g x₂ y₂)
    (hg_jensen : ∀ {ι : Type} (s : Finset ι), s.Nonempty → ∀ (x y : ι → ℝ), (∀ i ∈ s, 0 ≤ y i) →
      g ((∑ i ∈ s, x i) / (s.card : ℝ)) ((∑ i ∈ s, y i) / (s.card : ℝ)) ≤
        (∑ i ∈ s, g (x i) (y i)) / (s.card : ℝ))
    {δ ε : ℝ} (hε : 0 ≤ ε)
    -- Per-subproblem conditional bound at levels `j < L`:
    (hsub : ∀ (j : Fin L) (m : Fin (2 ^ j.1)) (c_v p_v : ℕ),
      let j' : Fin d := ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩
      let k_j : ℕ := 2 ^ (d - 1 - j.1)
      let startA : ℕ := 2 * m.1 * k_j
      let endB : ℕ := (2 * m.1 + 2) * k_j
      let δ_v : ℝ := (c_v : ℝ) / ((k_j * qb : ℕ) : ℝ) - 1 / 2
      let ε_v : ℝ := (p_v : ℝ) / ((k_j * qb : ℕ) : ℝ)
      ∀ (pre : Fin startA → Block),
        unifProb (fun seg : Fin (2 * k_j) → Block =>
          let ω : Fin (2 ^ d) → Block := fun i =>
            if hi : i.1 < startA then pre ⟨i.1, hi⟩
            else if hseg : i.1 < endB then
              seg ⟨i.1 - startA, by
                have hstep : (2 * m.1 + 2) * k_j = 2 * m.1 * k_j + 2 * k_j := by ring
                dsimp only [startA, endB] at hi hseg ⊢; omega⟩
            else Classical.arbitrary Block
          (infoTreePA d (blockProbes ω) j' m ∩ infoTreePB d (blockProbes ω) j' m).card ≤ p_v ∧
          c_v ≤ ∑ b ∈ infoTreeIB d j' m, blockCorr ω b) ≤
        Real.exp (-g δ_v ε_v * ((k_j * qb : ℕ) : ℝ))) :
    let Q : ℕ := 2 ^ d * qb
    let B : ℕ := ⌊ε * (Q : ℝ) * (d : ℝ)⌋₊
    unifProb (fun ω : Fin (2 ^ d) → Block =>
      ((∑ b : Fin (2 ^ d), (blockProbes ω b).card : ℕ) : ℝ) ≤ ε * (Q : ℝ) * (d : ℝ) ∧
      (1 / 2 + δ) * (Q : ℝ) ≤ ((∑ b : Fin (2 ^ d), blockCorr ω b : ℕ) : ℝ)) ≤
    (L : ℝ) * (((Q + 1) * (B + 1) : ℕ) : ℝ) ^ (2 ^ (L - 1)) *
      Real.exp (-g (δ - 1 / Real.sqrt (L : ℝ)) (2 * ε * (d : ℝ) / (L : ℝ)) * ((Q : ℝ) / 2)) := by
  dsimp only
  set Q : ℕ := 2 ^ d * qb
  set B : ℕ := ⌊ε * (Q : ℝ) * (d : ℝ)⌋₊
  set G_thr : ℝ := g (δ - 1 / Real.sqrt (L : ℝ)) (2 * ε * (d : ℝ) / (L : ℝ))
  have hQ_pos : (0 : ℝ) < Q := by dsimp only [Q]; positivity
  have hL_pos : (0 : ℝ) < L := by positivity
  -- Global success event implies some level `j : Fin L` has realized `(c_v, p_v)` with large `sum g`
  let levelGood (j : Fin L) (ω : Fin (2 ^ d) → Block) : Prop :=
    let j' : Fin d := ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩
    let k_j : ℕ := 2 ^ (d - 1 - j.1)
    (∀ m : Fin (2 ^ j.1),
      (infoTreePA d (blockProbes ω) j' m ∩ infoTreePB d (blockProbes ω) j' m).card ≤ B) ∧
    G_thr * ((Q : ℝ) / 2) ≤
      ∑ m : Fin (2 ^ j.1),
        g (((∑ b ∈ infoTreeIB d j' m, blockCorr ω b : ℕ) : ℝ) / ((k_j * qb : ℕ) : ℝ) - 1 / 2)
          (((infoTreePA d (blockProbes ω) j' m ∩ infoTreePB d (blockProbes ω) j' m).card : ℝ) /
            ((k_j * qb : ℕ) : ℝ)) * ((k_j * qb : ℕ) : ℝ)
  have hglobal_sub :
      Finset.univ.filter (fun ω : Fin (2 ^ d) → Block =>
        ((∑ b : Fin (2 ^ d), (blockProbes ω b).card : ℕ) : ℝ) ≤ ε * (Q : ℝ) * (d : ℝ) ∧
        (1 / 2 + δ) * (Q : ℝ) ≤ ((∑ b : Fin (2 ^ d), blockCorr ω b : ℕ) : ℝ)) ⊆
      Finset.univ.biUnion (fun j : Fin L => Finset.univ.filter (levelGood j)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rw [Finset.mem_biUnion]
    rcases hω with ⟨hpr_ub, hco_lb⟩
    -- 1. Efficiency average across top `L` levels: `avg_{j < L} (2 * eps_j) <= 2 * eps * d / L`
    let epsJ : Fin L → ℝ := fun j =>
      let j' : Fin d := ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩
      ((∑ m : Fin (2 ^ j.1),
        (infoTreePA d (blockProbes ω) j' m ∩ infoTreePB d (blockProbes ω) j' m).card : ℕ) : ℝ) /
        ((Q : ℝ) / 2)
    have hepsJ_nn : ∀ j : Fin L, 0 ≤ epsJ j := fun _ =>
      div_nonneg (Nat.cast_nonneg _) (by linarith [hQ_pos])
    have hsum_epsJ : (∑ j : Fin L, epsJ j) / (L : ℝ) ≤ 2 * ε * (d : ℝ) / (L : ℝ) := by
      have htot_it := card_biUnion_add_sum_infoTransfer_le d (blockProbes ω)
      have htop_le : ∑ j : Fin L, ∑ m : Fin (2 ^ j.1),
          (infoTreePA d (blockProbes ω) ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m ∩
            infoTreePB d (blockProbes ω) ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m).card ≤
          ∑ b : Fin (2 ^ d), (blockProbes ω b).card := by
        have hsub_lev : ∑ j : Fin L, ∑ m : Fin (2 ^ j.1),
            (infoTreePA d (blockProbes ω) ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m ∩
              infoTreePB d (blockProbes ω) ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m).card ≤
            ∑ j : Fin d, ∑ m : Fin (2 ^ j.1),
              (infoTreePA d (blockProbes ω) j m ∩ infoTreePB d (blockProbes ω) j m).card := by
          have hinj : (Finset.univ.image (fun j : Fin L =>
              (⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ : Fin d))) ⊆ Finset.univ := Finset.subset_univ _
          calc _ = ∑ j' ∈ Finset.univ.image (fun j : Fin L =>
                  (⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ : Fin d)),
                  ∑ m : Fin (2 ^ j'.1),
                    (infoTreePA d (blockProbes ω) j' m ∩ infoTreePB d (blockProbes ω) j' m).card := by
                rw [Finset.sum_image (fun j₁ _ j₂ _ heq => Fin.ext (Fin.mk.inj heq))]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ => Nat.zero_le _
        omega
      have htopR : ((∑ j : Fin L, ∑ m : Fin (2 ^ j.1),
          (infoTreePA d (blockProbes ω) ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m ∩
            infoTreePB d (blockProbes ω) ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m).card : ℕ) : ℝ) ≤
          ε * (Q : ℝ) * (d : ℝ) := le_trans (by exact_mod_cast htop_le) hpr_ub
      have hsum_eq : ∑ j : Fin L, epsJ j =
          ((∑ j : Fin L, ∑ m : Fin (2 ^ j.1),
            (infoTreePA d (blockProbes ω) ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m ∩
              infoTreePB d (blockProbes ω) ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m).card : ℕ) : ℝ) /
            ((Q : ℝ) / 2) := by
        dsimp only [epsJ]; rw [← Finset.sum_div, Nat.cast_sum]
      rw [hsum_eq]
      calc _ ≤ (ε * (Q : ℝ) * (d : ℝ)) / ((Q : ℝ) / 2) / (L : ℝ) :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right htopR (by positivity)) hL_pos.le
        _ = 2 * ε * (d : ℝ) / (L : ℝ) := by field_simp
    -- 2. Accuracy average across top `L` levels via `top_levels_hypercube_avg_lb`
    let fBlk : Fin (2 ^ d) → ℝ := fun b => (blockCorr ω b : ℝ) / (qb : ℝ)
    have hf0 : ∀ b, 0 ≤ fBlk b := fun _ => by dsimp only [fBlk]; positivity
    have hf1 : ∀ b, fBlk b ≤ 1 := fun b => (div_le_one (by positivity : (0 : ℝ) < qb)).mpr
      (by exact_mod_cast hcorr_le ω b)
    have hhyp := top_levels_hypercube_avg_lb hL1 hLd fBlk hf0 hf1
    have hglobal_acc : 1 / 2 + δ ≤ unifExpect fBlk := by
      unfold unifExpect; dsimp only [fBlk]; rw [← Finset.sum_div, div_div, Fintype.card_fin]
      rw [show ((qb : ℝ) * ((2 ^ d : ℕ) : ℝ)) = (Q : ℝ) by dsimp only [Q]; push_cast; ring]
      rw [le_div_iff₀ hQ_pos]; simpa [Nat.cast_sum] using hco_lb
    let delJ : Fin L → ℝ := fun j =>
      let j' : Fin d := ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩
      ((∑ m : Fin (2 ^ j.1), ∑ b ∈ infoTreeIB d j' m, blockCorr ω b : ℕ) : ℝ) / ((Q : ℝ) / 2) - 1 / 2
    have hdelJ_eq : ∀ j : Fin L, 1 / 2 + delJ j =
        unifExpect (fun b : Fin (2 ^ d) =>
          if b ∈ Finset.univ.biUnion (fun m : Fin (2 ^ j.1) =>
            infoTreeIB d ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m) then 2 * fBlk b else 0) := fun j => by
      dsimp only [delJ, fBlk]; unfold unifExpect
      rw [Fintype.card_fin, ← Finset.sum_filter (p := fun b => b ∈ Finset.univ.biUnion _),
        show Finset.univ.filter (fun b : Fin (2 ^ d) => b ∈ Finset.univ.biUnion (fun m : Fin (2 ^ j.1) =>
          infoTreeIB d ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m)) =
          Finset.univ.biUnion (fun m : Fin (2 ^ j.1) => infoTreeIB d ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m)
          by ext b; simp,
        Finset.sum_biUnion (fun m₁ hm₁ m₂ hm₂ hne =>
          pairwiseDisjoint_infoTreeIB d ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ hm₁ hm₂ hne)]
      have hfactor : ∑ m : Fin (2 ^ j.1), ∑ b ∈ infoTreeIB d ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m,
          2 * ((blockCorr ω b : ℝ) / (qb : ℝ)) =
          (2 / (qb : ℝ)) * ((∑ m : Fin (2 ^ j.1), ∑ b ∈ infoTreeIB d ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩ m,
            blockCorr ω b : ℕ) : ℝ) := by
        simp only [Nat.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ =>
          Finset.sum_congr rfl fun b _ => by ring
      rw [hfactor]
      have hQeq : (Q : ℝ) = ((2 ^ d : ℕ) : ℝ) * (qb : ℝ) := by dsimp only [Q]; push_cast; ring
      have hqb_pos : (0 : ℝ) < qb := by positivity
      have h2d_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
      rw [hQeq]; field_simp; ring
    have havg_delJ : δ - 1 / Real.sqrt (L : ℝ) ≤ (∑ j : Fin L, delJ j) / (L : ℝ) := by
      have hsum_half : (∑ j : Fin L, (1 / 2 + delJ j)) / (L : ℝ) =
          1 / 2 + (∑ j : Fin L, delJ j) / (L : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hL_pos.ne']
      simp_rw [← hdelJ_eq] at hhyp; linarith
    -- 3. Bivariate Jensen across `j : Fin L` yields a level `j0 : Fin L` with `g(delJ j0, epsJ j0) >= G_thr`
    have hjenL := hg_jensen Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL1⟩⟩) delJ epsJ
      (fun j _ => hepsJ_nn j)
    rw [Finset.card_univ, Fintype.card_fin] at hjenL
    have hG_le_avg : G_thr ≤ (∑ j : Fin L, g (delJ j) (epsJ j)) / (L : ℝ) :=
      le_trans (hg_mono havg_delJ hsum_epsJ
        (div_nonneg (Finset.sum_nonneg fun j _ => hepsJ_nn j) hL_pos.le)) hjenL
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin L, G_thr ≤ g (delJ j₀) (epsJ j₀) := by
      by_contra hno; push Not at hno
      have hlt : ∑ j : Fin L, g (delJ j) (epsJ j) < ∑ _j : Fin L, G_thr :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL1⟩⟩) fun j _ => hno j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      rw [le_div_iff₀ hL_pos] at hG_le_avg; linarith
    refine ⟨j₀, Finset.mem_univ j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ?_, ?_⟩⟩
    · intro m
      have h1 := card_biUnion_add_sum_infoTransfer_le d (blockProbes ω)
      have h2 : (infoTreePA d (blockProbes ω) ⟨j₀.1, lt_of_lt_of_le j₀.isLt hLd⟩ m ∩
          infoTreePB d (blockProbes ω) ⟨j₀.1, lt_of_lt_of_le j₀.isLt hLd⟩ m).card ≤
          ∑ b : Fin (2 ^ d), (blockProbes ω b).card := by
        have hm_le := Finset.single_le_sum (f := fun m' : Fin (2 ^ j₀.1) =>
          (infoTreePA d (blockProbes ω) ⟨j₀.1, lt_of_lt_of_le j₀.isLt hLd⟩ m' ∩
            infoTreePB d (blockProbes ω) ⟨j₀.1, lt_of_lt_of_le j₀.isLt hLd⟩ m').card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
        have hj_le := Finset.single_le_sum (f := fun j' : Fin d =>
          ∑ m' : Fin (2 ^ j'.1),
            (infoTreePA d (blockProbes ω) j' m' ∩ infoTreePB d (blockProbes ω) j' m').card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨j₀.1, lt_of_lt_of_le j₀.isLt hLd⟩)
        dsimp only at hj_le
        omega
      exact (Nat.le_floor_iff (by positivity)).mpr (le_trans (by exact_mod_cast h2) hpr_ub)
    · -- Bivariate Jensen across nodes `m : Fin (2 ^ j0)` at level `j0`
      set j' : Fin d := ⟨j₀.1, lt_of_lt_of_le j₀.isLt hLd⟩
      set k_j : ℕ := 2 ^ (d - 1 - j₀.1)
      have hQhalf : ((2 ^ j₀.1 : ℕ) : ℝ) * ((k_j * qb : ℕ) : ℝ) = (Q : ℝ) / 2 := by
        have hpow : 2 ^ j₀.1 * k_j * 2 = 2 ^ d := by
          dsimp only [k_j]; rw [← pow_add, mul_comm _ 2, ← pow_succ']
          congr 1; have := j₀.isLt; omega
        have hnat : 2 * (2 ^ j₀.1 * (k_j * qb)) = Q := by
          dsimp only [Q]
          calc 2 * (2 ^ j₀.1 * (k_j * qb)) = (2 ^ j₀.1 * k_j * 2) * qb := by ring
            _ = 2 ^ d * qb := by rw [hpow]
        have hR : 2 * (((2 ^ j₀.1 : ℕ) : ℝ) * ((k_j * qb : ℕ) : ℝ)) = (Q : ℝ) := by exact_mod_cast hnat
        linarith
      let xV : Fin (2 ^ j₀.1) → ℝ := fun m =>
        ((∑ b ∈ infoTreeIB d j' m, blockCorr ω b : ℕ) : ℝ) / ((k_j * qb : ℕ) : ℝ) - 1 / 2
      let yV : Fin (2 ^ j₀.1) → ℝ := fun m =>
        ((infoTreePA d (blockProbes ω) j' m ∩ infoTreePB d (blockProbes ω) j' m).card : ℝ) /
          ((k_j * qb : ℕ) : ℝ)
      have havg_x : (∑ m : Fin (2 ^ j₀.1), xV m) / ((2 ^ j₀.1 : ℕ) : ℝ) = delJ j₀ := by
        dsimp only [xV, delJ]
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, sub_div, div_div, mul_comm ((k_j * qb : ℕ) : ℝ),
          hQhalf, mul_div_cancel_left₀ _ (by positivity), Nat.cast_sum]
      have havg_y : (∑ m : Fin (2 ^ j₀.1), yV m) / ((2 ^ j₀.1 : ℕ) : ℝ) = epsJ j₀ := by
        dsimp only [yV, epsJ]
        rw [← Finset.sum_div, div_div, mul_comm ((k_j * qb : ℕ) : ℝ), hQhalf, Nat.cast_sum]
      have hjenM := hg_jensen Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, by positivity⟩⟩)
        xV yV (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [Finset.card_univ, Fintype.card_fin, havg_x, havg_y] at hjenM
      have hsum_mul : ∑ m : Fin (2 ^ j₀.1), g (xV m) (yV m) * ((k_j * qb : ℕ) : ℝ) =
          ((∑ m : Fin (2 ^ j₀.1), g (xV m) (yV m)) / ((2 ^ j₀.1 : ℕ) : ℝ)) * ((Q : ℝ) / 2) := by
        rw [← Finset.sum_mul, div_mul_eq_mul_div, ← hQhalf]
        have hpos2 : ((2 ^ j₀.1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hsum_mul]
      exact mul_le_mul_of_nonneg_right (le_trans hj₀ hjenM) (by positivity)
  -- Bound each level `j : Fin L` by union bound over tuples `(c_v, p_v) : Fin (2 ^ j) -> Fin (Q + 1) x Fin (B + 1)`
  have hlevel_prob : ∀ j : Fin L,
      unifProb (levelGood j) ≤
        (((Q + 1) * (B + 1) : ℕ) : ℝ) ^ (2 ^ (L - 1)) * Real.exp (-G_thr * ((Q : ℝ) / 2)) := by
    intro j
    set j' : Fin d := ⟨j.1, lt_of_lt_of_le j.isLt hLd⟩
    set k_j : ℕ := 2 ^ (d - 1 - j.1)
    set M := 2 ^ j.1
    let GoodTup := Finset.univ.filter fun tup : Fin M → Fin (Q + 1) × Fin (B + 1) =>
      G_thr * ((Q : ℝ) / 2) ≤
        ∑ m : Fin M,
          g (((tup m).1.1 : ℝ) / ((k_j * qb : ℕ) : ℝ) - 1 / 2)
            (((tup m).2.1 : ℝ) / ((k_j * qb : ℕ) : ℝ)) * ((k_j * qb : ℕ) : ℝ)
    have hcov : Finset.univ.filter (levelGood j) ⊆
        GoodTup.biUnion fun tup => Finset.univ.filter fun ω : Fin (2 ^ d) → Block =>
          ∀ m : Fin M,
            (infoTreePA d (blockProbes ω) j' m ∩ infoTreePB d (blockProbes ω) j' m).card ≤ (tup m).2.1 ∧
            (tup m).1.1 ≤ ∑ b ∈ infoTreeIB d j' m, blockCorr ω b := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, GoodTup] at hω ⊢
      have hcle : ∀ m : Fin M, (∑ b ∈ infoTreeIB d j' m, blockCorr ω b) < Q + 1 := fun m => by
        have h1 : ∑ b ∈ infoTreeIB d j' m, blockCorr ω b ≤ ∑ _b ∈ infoTreeIB d j' m, qb :=
          Finset.sum_le_sum fun b _ => hcorr_le ω b
        rw [Finset.sum_const, smul_eq_mul, card_infoTreeIB] at h1
        have hpow : 2 ^ (d - 1 - j.1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
        have hleQ : 2 ^ (d - 1 - j.1) * qb ≤ Q := Nat.mul_le_mul_right qb hpow
        exact Nat.lt_succ_of_le (le_trans h1 hleQ)
      refine ⟨fun m => (⟨∑ b ∈ infoTreeIB d j' m, blockCorr ω b, hcle m⟩,
          ⟨(infoTreePA d (blockProbes ω) j' m ∩ infoTreePB d (blockProbes ω) j' m).card,
            Nat.lt_succ_of_le (hω.1 m)⟩), hω.2, fun m => ⟨le_rfl, le_rfl⟩⟩
    -- Each `tup in GoodTup` has probability `<= exp(-G_thr * (Q / 2))` via `product_chain_prob_le`
    have htup_prob : ∀ tup ∈ GoodTup,
        unifProb (fun ω : Fin (2 ^ d) → Block => ∀ m : Fin M,
          (infoTreePA d (blockProbes ω) j' m ∩ infoTreePB d (blockProbes ω) j' m).card ≤ (tup m).2.1 ∧
          (tup m).1.1 ≤ ∑ b ∈ infoTreeIB d j' m, blockCorr ω b) ≤
        Real.exp (-G_thr * ((Q : ℝ) / 2)) := by
      intro tup htup
      have hsum_ge : G_thr * ((Q : ℝ) / 2) ≤ ∑ m : Fin M,
          g (((tup m).1.1 : ℝ) / ((k_j * qb : ℕ) : ℝ) - 1 / 2)
            (((tup m).2.1 : ℝ) / ((k_j * qb : ℕ) : ℝ)) * ((k_j * qb : ℕ) : ℝ) :=
        (Finset.mem_filter.mp htup).2
      have hmul_tot : M * (2 * k_j) = 2 ^ d := by
        have h1 : M * (2 * k_j) = 2 * (2 ^ j.1 * 2 ^ (d - 1 - j.1)) := by dsimp only [M, k_j]; ring
        rw [h1, ← pow_add, ← pow_succ']; congr 1; have := j.isLt; omega
      let Seg := Fin (2 * k_j) → Block
      let eSeg : (Fin (2 ^ d) → Block) ≃ (Fin M → Seg) :=
        { toFun := fun ω m t => ω ⟨m.1 * (2 * k_j) + t.1, by
            have hm := m.isLt; have ht := t.isLt
            calc m.1 * (2 * k_j) + t.1 < (m.1 + 1) * (2 * k_j) := by nlinarith
              _ ≤ M * (2 * k_j) := Nat.mul_le_mul_right _ hm
              _ = 2 ^ d := hmul_tot⟩
          invFun := fun f i => f ⟨i.1 / (2 * k_j), (Nat.div_lt_iff_lt_mul (by positivity)).mpr
              (by rw [hmul_tot]; exact i.isLt)⟩
            ⟨i.1 % (2 * k_j), Nat.mod_lt _ (by positivity)⟩
          left_inv := fun ω => funext fun i => congrArg ω (Fin.ext (by
            dsimp only; rw [mul_comm, Nat.div_add_mod]))
          right_inv := fun f => funext fun m => funext fun t => by
            dsimp only
            have hq : (m.1 * (2 * k_j) + t.1) / (2 * k_j) = m.1 := by
              rw [mul_comm m.1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt t.isLt, add_zero]
            have hr : (m.1 * (2 * k_j) + t.1) % (2 * k_j) = t.1 := by
              rw [Nat.mul_add_mod_of_lt t.isLt]
            congr 1 <;> exact Fin.ext (by assumption) }
      let Eseg : Fin M → (Fin M → Seg) → Prop := fun m f =>
        let ω := eSeg.symm f
        (infoTreePA d (blockProbes ω) j' m ∩ infoTreePB d (blockProbes ω) j' m).card ≤ (tup m).2.1 ∧
        (tup m).1.1 ≤ ∑ b ∈ infoTreeIB d j' m, blockCorr ω b
      have hprob_eq :
          unifProb (fun ω : Fin (2 ^ d) → Block => ∀ m : Fin M,
            (infoTreePA d (blockProbes ω) j' m ∩ infoTreePB d (blockProbes ω) j' m).card ≤ (tup m).2.1 ∧
            (tup m).1.1 ≤ ∑ b ∈ infoTreeIB d j' m, blockCorr ω b) =
          unifProb (fun f : Fin M → Seg => ∀ m : Fin M, Eseg m f) := by
        unfold unifProb; rw [Fintype.card_congr eSeg]
        congr 1; exact_mod_cast Finset.card_bij (fun ω _ => eSeg ω)
          (fun ω hω => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Eseg] at hω ⊢
            simpa [eSeg.symm_apply_apply] using hω)
          (fun _ _ _ _ h => eSeg.injective h)
          (fun f hf => ⟨eSeg.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hf).2⟩, eSeg.apply_symm_apply f⟩)
      rw [hprob_eq]
      have hdep_seg : ∀ (m : Fin M) (f₁ f₂ : Fin M → Seg),
          (∀ i : Fin M, i.1 ≤ m.1 → f₁ i = f₂ i) → (Eseg m f₁ ↔ Eseg m f₂) := by
        intro m f₁ f₂ hag
        have hpre_eq : ∀ b : Fin (2 ^ d), b.1 < (2 * m.1 + 2) * k_j →
            eSeg.symm f₁ b = eSeg.symm f₂ b := fun b hb => by
          have hq : b.1 / (2 * k_j) ≤ m.1 := by
            have hlt : b.1 / (2 * k_j) < m.1 + 1 :=
              (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by nlinarith)
            omega
          simp only [eSeg, Equiv.coe_fn_symm_mk]
          rw [hag ⟨b.1 / (2 * k_j), _⟩ hq]
        have hPA_eq : infoTreePA d (blockProbes (eSeg.symm f₁)) j' m =
            infoTreePA d (blockProbes (eSeg.symm f₂)) j' m := by
          refine Finset.biUnion_congr rfl fun b hb => hdep_probes b _ _ fun i hi => hpre_eq i ?_
          have hb_lt := (Finset.mem_filter.mp hb).2.2; dsimp only [j', k_j] at *; nlinarith
        have hPB_eq : infoTreePB d (blockProbes (eSeg.symm f₁)) j' m =
            infoTreePB d (blockProbes (eSeg.symm f₂)) j' m := by
          refine Finset.biUnion_congr rfl fun b hb => hdep_probes b _ _ fun i hi => hpre_eq i ?_
          have hb_lt := (Finset.mem_filter.mp hb).2.2; dsimp only [j', k_j] at *; nlinarith
        have hcorr_eq : ∑ b ∈ infoTreeIB d j' m, blockCorr (eSeg.symm f₁) b =
            ∑ b ∈ infoTreeIB d j' m, blockCorr (eSeg.symm f₂) b :=
          Finset.sum_congr rfl fun b hb => hdep_corr b _ _ fun i hi => hpre_eq i (by
            have hb_lt := (Finset.mem_filter.mp hb).2.2; dsimp only [j', k_j] at *; nlinarith)
        dsimp only [Eseg]; rw [hPA_eq, hPB_eq, hcorr_eq]
      have hcond_seg : ∀ (m : Fin M) (pre : Fin m.1 → Seg),
          unifProb (fun seg : Seg =>
            Eseg m (fun i => if hi : i.1 < m.1 then pre ⟨i.1, hi⟩ else seg)) ≤
          Real.exp (-g (((tup m).1.1 : ℝ) / ((k_j * qb : ℕ) : ℝ) - 1 / 2)
            (((tup m).2.1 : ℝ) / ((k_j * qb : ℕ) : ℝ)) * ((k_j * qb : ℕ) : ℝ)) := by
        intro m pre
        let preFlat : Fin (2 * m.1 * k_j) → Block := fun i =>
          pre ⟨i.1 / (2 * k_j), (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by have := i.isLt; nlinarith)⟩
            ⟨i.1 % (2 * k_j), Nat.mod_lt _ (by positivity)⟩
        have hs := hsub j m (tup m).1.1 (tup m).2.1 preFlat
        refine le_trans (le_of_eq ?_) hs
        unfold unifProb; congr 3; ext seg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Eseg]
        have hagree : ∀ b : Fin (2 ^ d), b.1 < (2 * m.1 + 2) * k_j →
            eSeg.symm (fun i => if hi : i.1 < m.1 then pre ⟨i.1, hi⟩ else seg) b =
            (if hi : b.1 < 2 * m.1 * k_j then preFlat ⟨b.1, hi⟩
              else if hseg : b.1 < (2 * m.1 + 2) * k_j then
                seg ⟨b.1 - 2 * m.1 * k_j, by
                  have hstep : (2 * m.1 + 2) * k_j = 2 * m.1 * k_j + 2 * k_j := by ring
                  omega⟩
              else Classical.arbitrary Block) := fun b hb => by
          simp only [eSeg, Equiv.coe_fn_symm_mk, preFlat]
          by_cases hlt : b.1 < 2 * m.1 * k_j
          · have hq : b.1 / (2 * k_j) < m.1 :=
              (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by nlinarith)
            simp [hlt, hq]
          · have hq : ¬ (b.1 / (2 * k_j) < m.1) := by
              rw [not_lt]; exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
            have hmod : b.1 % (2 * k_j) = b.1 - 2 * m.1 * k_j := by
              have hdiv_eq : b.1 / (2 * k_j) = m.1 := by
                have hlt1 : b.1 / (2 * k_j) < m.1 + 1 :=
                  (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by nlinarith)
                omega
              have hdm := Nat.div_add_mod b.1 (2 * k_j)
              rw [hdiv_eq] at hdm
              have hcomm : 2 * k_j * m.1 = 2 * m.1 * k_j := by ring
              rw [hcomm] at hdm; omega
            simp only [hlt, hb, hq, ↓reduceDIte]
            exact congrArg seg (Fin.ext hmod)
        have hPA_eq : infoTreePA d (blockProbes (eSeg.symm _)) j' m =
            infoTreePA d (blockProbes _) j' m :=
          Finset.biUnion_congr rfl fun b hb => hdep_probes b _ _ fun i hi => hagree i (by
            have hb_lt := (Finset.mem_filter.mp hb).2.2; dsimp only [j', k_j] at *; nlinarith)
        have hPB_eq : infoTreePB d (blockProbes (eSeg.symm _)) j' m =
            infoTreePB d (blockProbes _) j' m :=
          Finset.biUnion_congr rfl fun b hb => hdep_probes b _ _ fun i hi => hagree i (by
            have hb_lt := (Finset.mem_filter.mp hb).2.2; dsimp only [j', k_j] at *; nlinarith)
        have hcorr_eq : ∑ b ∈ infoTreeIB d j' m, blockCorr (eSeg.symm _) b =
            ∑ b ∈ infoTreeIB d j' m, blockCorr _ b :=
          Finset.sum_congr rfl fun b hb => hdep_corr b _ _ fun i hi => hagree i (by
            have hb_lt := (Finset.mem_filter.mp hb).2.2; dsimp only [j', k_j] at *; nlinarith)
        rw [hPA_eq, hPB_eq, hcorr_eq]
      have hchain := product_chain_prob_le M Eseg
        (fun m => Real.exp (-g (((tup m).1.1 : ℝ) / ((k_j * qb : ℕ) : ℝ) - 1 / 2)
          (((tup m).2.1 : ℝ) / ((k_j * qb : ℕ) : ℝ)) * ((k_j * qb : ℕ) : ℝ)))
        (fun _ => (Real.exp_pos _).le) hdep_seg hcond_seg
      refine le_trans hchain ?_
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hneg : ∑ m : Fin M, -g (((tup m).1.1 : ℝ) / ((k_j * qb : ℕ) : ℝ) - 1 / 2)
            (((tup m).2.1 : ℝ) / ((k_j * qb : ℕ) : ℝ)) * ((k_j * qb : ℕ) : ℝ) =
          -(∑ m : Fin M, g (((tup m).1.1 : ℝ) / ((k_j * qb : ℕ) : ℝ) - 1 / 2)
            (((tup m).2.1 : ℝ) / ((k_j * qb : ℕ) : ℝ)) * ((k_j * qb : ℕ) : ℝ)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
    -- Union bound over `tup in GoodTup`
    have hcard_ub : ((Finset.univ.filter (levelGood j)).card : ℝ) ≤
        ∑ tup ∈ GoodTup, ((Finset.univ.filter fun ω : Fin (2 ^ d) → Block => ∀ m : Fin M,
          (infoTreePA d (blockProbes ω) j' m ∩ infoTreePB d (blockProbes ω) j' m).card ≤ (tup m).2.1 ∧
          (tup m).1.1 ≤ ∑ b ∈ infoTreeIB d j' m, blockCorr ω b).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    have hprob_sum : unifProb (levelGood j) ≤
        ∑ tup ∈ GoodTup, unifProb (fun ω : Fin (2 ^ d) → Block => ∀ m : Fin M,
          (infoTreePA d (blockProbes ω) j' m ∩ infoTreePB d (blockProbes ω) j' m).card ≤ (tup m).2.1 ∧
          (tup m).1.1 ≤ ∑ b ∈ infoTreeIB d j' m, blockCorr ω b) := by
      unfold unifProb; rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hcard_ub (by positivity)
    have hcard_GoodTup : (GoodTup.card : ℝ) ≤ (((Q + 1) * (B + 1) : ℕ) : ℝ) ^ (2 ^ (L - 1)) := by
      have h1 : GoodTup.card ≤ Fintype.card (Fin M → Fin (Q + 1) × Fin (B + 1)) :=
        Finset.card_le_univ _
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin] at h1
      have hMle : M ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by have := j.isLt; omega)
      have hpow_le : ((Q + 1) * (B + 1)) ^ M ≤ ((Q + 1) * (B + 1)) ^ (2 ^ (L - 1)) :=
        Nat.pow_le_pow_right (by positivity) hMle
      exact_mod_cast le_trans h1 hpow_le
    calc unifProb (levelGood j)
        ≤ ∑ _tup ∈ GoodTup, Real.exp (-G_thr * ((Q : ℝ) / 2)) :=
          le_trans hprob_sum (Finset.sum_le_sum htup_prob)
      _ = (GoodTup.card : ℝ) * Real.exp (-G_thr * ((Q : ℝ) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((Q + 1) * (B + 1) : ℕ) : ℝ) ^ (2 ^ (L - 1)) * Real.exp (-G_thr * ((Q : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hcard_GoodTup (Real.exp_pos _).le
  -- Final union bound across levels `j : Fin L`
  have hcard_glob : ((Finset.univ.filter (fun ω : Fin (2 ^ d) → Block =>
      ((∑ b : Fin (2 ^ d), (blockProbes ω b).card : ℕ) : ℝ) ≤ ε * (Q : ℝ) * (d : ℝ) ∧
      (1 / 2 + δ) * (Q : ℝ) ≤ ((∑ b : Fin (2 ^ d), blockCorr ω b : ℕ) : ℝ))).card : ℝ) ≤
      ∑ j : Fin L, ((Finset.univ.filter (levelGood j)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hglobal_sub) Finset.card_biUnion_le
  calc unifProb (fun ω : Fin (2 ^ d) → Block =>
          ((∑ b : Fin (2 ^ d), (blockProbes ω b).card : ℕ) : ℝ) ≤ ε * (Q : ℝ) * (d : ℝ) ∧
          (1 / 2 + δ) * (Q : ℝ) ≤ ((∑ b : Fin (2 ^ d), blockCorr ω b : ℕ) : ℝ))
      ≤ ∑ j : Fin L, unifProb (levelGood j) := by
        unfold unifProb; rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right hcard_glob (by positivity)
    _ ≤ ∑ _j : Fin L, (((Q + 1) * (B + 1) : ℕ) : ℝ) ^ (2 ^ (L - 1)) *
          Real.exp (-G_thr * ((Q : ℝ) / 2)) := Finset.sum_le_sum fun j _ => hlevel_prob j
    _ = (L : ℝ) * (((Q + 1) * (B + 1) : ℕ) : ℝ) ^ (2 ^ (L - 1)) *
          Real.exp (-G_thr * ((Q : ℝ) / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end HypercubeAndLevelReduction

/-! ## Section 3: Bit-Reversal Group Range Distribution & DS-to-Online Simulation (`Lemma 5.4`) -/

section BitReversalAndSimulation

/-- Reversal of the lowest `d` binary bits of `x : Nat`. -/
def bitRevNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, x => (x % 2) * 2 ^ d + bitRevNat d (x / 2)

/-- `bitRevNat d x` is strictly below `2 ^ d`. -/
theorem bitRevNat_lt : ∀ (d x : ℕ), bitRevNat d x < 2 ^ d
  | 0, _ => by simp [bitRevNat]
  | d + 1, x => by
    simp only [bitRevNat]
    have ih := bitRevNat_lt d (x / 2)
    have hmod : x % 2 ≤ 1 := by omega
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ, mul_two]
    nlinarith

/-- Block-splitting identity for `bitRevNat`: for `r <= d` and `t < 2 ^ r`,
`bitRevNat d (m * 2 ^ r + t) = bitRevNat r t * 2 ^ (d - r) + bitRevNat (d - r) m`. -/
theorem bitRevNat_split : ∀ (r d m t : ℕ), r ≤ d → t < 2 ^ r →
    bitRevNat d (m * 2 ^ r + t) = bitRevNat r t * 2 ^ (d - r) + bitRevNat (d - r) m
  | 0, d, m, t, _, ht => by
    have ht0 : t = 0 := by simpa using ht
    subst ht0; simp [bitRevNat]
  | r + 1, d, m, t, hr, ht => by
    cases d with
    | zero => omega
    | succ d' =>
      have hr' : r ≤ d' := by omega
      have ht' : t / 2 < 2 ^ r := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [← pow_succ]; exact ht)
      have harg : m * 2 ^ (r + 1) + t = (m * 2 ^ r) * 2 + t := by rw [pow_succ]; ring
      have hmod : (m * 2 ^ (r + 1) + t) % 2 = t % 2 := by
        rw [harg, mul_comm (m * 2 ^ r) 2, Nat.mul_add_mod]
      have hdiv : (m * 2 ^ (r + 1) + t) / 2 = m * 2 ^ r + t / 2 := by
        rw [harg, mul_comm (m * 2 ^ r) 2, Nat.mul_add_div (by decide)]
      have ih := bitRevNat_split r d' m (t / 2) hr' ht'
      have hsub : d' + 1 - (r + 1) = d' - r := by omega
      have hpow : 2 ^ d' = 2 ^ r * 2 ^ (d' - r) := by rw [← pow_add, Nat.add_sub_of_le hr']
      simp only [bitRevNat, hmod, hdiv, hsub, ih, hpow]
      ring

/-- Involution property: `bitRevNat d (bitRevNat d x) = x` for every `x < 2 ^ d`. -/
theorem bitRevNat_invol : ∀ (d x : ℕ), x < 2 ^ d → bitRevNat d (bitRevNat d x) = x
  | 0, x, hx => by simp [bitRevNat]; omega
  | d + 1, x, hx => by
    conv_lhs => arg 2; rw [bitRevNat]
    have hsp := bitRevNat_split d (d + 1) (x % 2) (bitRevNat d (x / 2)) (Nat.le_succ d)
      (bitRevNat_lt d (x / 2))
    rw [hsp, show d + 1 - d = 1 by omega]
    have hx' : x / 2 < 2 ^ d := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [← pow_succ]; exact hx)
    rw [bitRevNat_invol d (x / 2) hx']
    simp only [bitRevNat, pow_one, pow_zero, mul_one, add_zero]
    have hmod2 : (x % 2) % 2 = x % 2 := Nat.mod_mod _ _
    rw [hmod2]; omega

/-- Bit-reversal involution `Fin (2 ^ d) <-> Fin (2 ^ d)`. -/
def bitRev (d : ℕ) : Fin (2 ^ d) ≃ Fin (2 ^ d) where
  toFun x := ⟨bitRevNat d x.1, bitRevNat_lt d x.1⟩
  invFun x := ⟨bitRevNat d x.1, bitRevNat_lt d x.1⟩
  left_inv x := Fin.ext (bitRevNat_invol d x.1 x.isLt)
  right_inv x := Fin.ext (bitRevNat_invol d x.1 x.isLt)
/-- **Even-Spacing Identity for `IA(j, m)`:** Under `bitRev d`, block `2 * m * 2^r + t` of
`IA(j, m)` (with `r = d - 1 - j`, `stride = 2^(j + 1)`, `offset = bitRevNat (j + 1) (2 * m)`)
maps to `bitRevNat r t * stride + offset`. -/
theorem bitRev_ia_val (d : ℕ) (j : Fin d) (m : Fin (2 ^ j.1)) (t : Fin (2 ^ (d - 1 - j.1)))
    (hlt : 2 * m.1 * 2 ^ (d - 1 - j.1) + t.1 < 2 ^ d) :
    (bitRev d ⟨2 * m.1 * 2 ^ (d - 1 - j.1) + t.1, hlt⟩).1 =
      bitRevNat (d - 1 - j.1) t.1 * 2 ^ (j.1 + 1) + bitRevNat (j.1 + 1) (2 * m.1) := by
  dsimp only [bitRev, Equiv.coe_fn_mk]
  have hle : d - 1 - j.1 ≤ d := by omega
  have hsub : d - (d - 1 - j.1) = j.1 + 1 := by have := j.isLt; omega
  have hsp := bitRevNat_split (d - 1 - j.1) d (2 * m.1) t.1 hle t.isLt
  rw [hsub] at hsp; exact hsp
/-- Dynamic Group Range operation on an array of length `n` over group `G` with `s`-bit encoding. -/
inductive GroupRangeOp (G : Type) (n s : ℕ) : Type where
  | update (idx : Fin n) (val : G) : GroupRangeOp G n s
  | query (r : Fin n) (bit : Fin s) : GroupRangeOp G n s
  deriving DecidableEq
/-- Effect of a single `GroupRangeOp` on the underlying group array. -/
def applyGroupOp {G : Type} {n s : ℕ} (arr : Fin n → G) : GroupRangeOp G n s → (Fin n → G)
  | .update idx val => Function.update arr idx val
  | .query _ _ => arr
/-- Effect of a list of `GroupRangeOp`s on the underlying group array. -/
def applyGroupOps {G : Type} {n s : ℕ} (arr : Fin n → G) : List (GroupRangeOp G n s) → (Fin n → G)
  | [] => arr
  | op :: rest => applyGroupOps (applyGroupOp arr op) rest
/-- Prefix product `arr[0] * ... * arr[k - 1]` in a monoid `G`. -/
def prefixProd {G : Type} [Monoid G] {n : ℕ} (arr : Fin n → G) : (k : ℕ) → k ≤ n → G
  | 0, _ => 1
  | k + 1, hk => prefixProd arr k (by omega) * arr ⟨k, hk⟩
/-- Segment product `arr[a] * ... * arr[a + len - 1]` in a monoid `G`. -/
def segProd {G : Type} [Monoid G] {n : ℕ} (arr : Fin n → G) (a : ℕ) : (len : ℕ) → a + len ≤ n → G
  | 0, _ => 1
  | len + 1, h => segProd arr a len (by omega) * arr ⟨a + len, by omega⟩
/-- Prefix-segment decomposition: `prefixProd arr (a + len) = prefixProd arr a * segProd arr a len`. -/
theorem prefixProd_add {G : Type} [Monoid G] {n : ℕ} (arr : Fin n → G) (a : ℕ) :
    ∀ (len : ℕ) (h : a + len ≤ n),
      prefixProd arr (a + len) h = prefixProd arr a (by omega) * segProd arr a len h
  | 0, _ => by simp [segProd]
  | len + 1, h => by
    have ih := prefixProd_add arr a len (by omega)
    change prefixProd arr (a + len) (by omega) * arr ⟨a + len, by omega⟩ =
      prefixProd arr a (by omega) * (segProd arr a len (by omega) * arr ⟨a + len, by omega⟩)
    rw [ih, mul_assoc]
/-- `segProd` depends only on array entries in `[a, a + len)`. -/
theorem segProd_congr {G : Type} [Monoid G] {n : ℕ} (arr₁ arr₂ : Fin n → G) (a : ℕ) :
    ∀ (len : ℕ) (h : a + len ≤ n),
      (∀ i : Fin n, a ≤ i.1 → i.1 < a + len → arr₁ i = arr₂ i) →
      segProd arr₁ a len h = segProd arr₂ a len h
  | 0, _, _ => rfl
  | len + 1, h, hag => by
    simp only [segProd]
    rw [segProd_congr arr₁ arr₂ a len (by omega) (fun i h1 h2 => hag i h1 (by omega)),
      hag ⟨a + len, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
/-- Splitting `segProd` at an interior point `p in [a, a + len)`. -/
theorem segProd_split {G : Type} [Monoid G] {n : ℕ} (arr : Fin n → G) (a p : ℕ) :
    ∀ (len : ℕ) (h : a + len ≤ n) (hap : a ≤ p) (hpl : p < a + len),
      segProd arr a len h =
        segProd arr a (p - a) (by omega) * arr ⟨p, by omega⟩ *
          segProd arr (p + 1) (a + len - (p + 1)) (by omega)
  | 0, _, _, hpl => by omega
  | len + 1, h, hap, hpl => by
    by_cases heq : p = a + len
    · subst heq
      have hsub1 : a + len - a = len := by omega
      have hsub2 : a + (len + 1) - (a + len + 1) = 0 := by omega
      simp only [segProd, hsub1, hsub2, mul_one]
    · have hlt : p < a + len := by omega
      have ih := segProd_split arr a p len (by omega) hap hlt
      have hsub : a + (len + 1) - (p + 1) = (a + len - (p + 1)) + 1 := by omega
      have hidx : p + 1 + (a + len - (p + 1)) = a + len := by omega
      simp only [segProd, hsub, ih, mul_assoc]
      congr 2; congr 1; exact congrArg arr (Fin.ext hidx.symm)

/-- **Unique-Difference Cancellation Lemma:** If `arr1` and `arr2` agree at every index in
`[a, a + len)` except possibly at `p in [a, a + len)`, and their segment products over `[a, a + len)`
are equal, then `arr1 p = arr2 p`. -/
theorem segProd_unique_diff_cancel {G : Type} [Group G] {n : ℕ} (arr₁ arr₂ : Fin n → G)
    {a p len : ℕ} (h : a + len ≤ n) (hap : a ≤ p) (hpl : p < a + len)
    (hag : ∀ i : Fin n, a ≤ i.1 → i.1 < a + len → i.1 ≠ p → arr₁ i = arr₂ i)
    (heq : segProd arr₁ a len h = segProd arr₂ a len h) :
    arr₁ ⟨p, by omega⟩ = arr₂ ⟨p, by omega⟩ := by
  rw [segProd_split arr₁ a p len h hap hpl, segProd_split arr₂ a p len h hap hpl] at heq
  have hL : segProd arr₁ a (p - a) (by omega) = segProd arr₂ a (p - a) (by omega) :=
    segProd_congr arr₁ arr₂ a (p - a) (by omega) fun i h1 h2 => hag i h1 (by omega) (by omega)
  have hR : segProd arr₁ (p + 1) (a + len - (p + 1)) (by omega) =
      segProd arr₂ (p + 1) (a + len - (p + 1)) (by omega) :=
    segProd_congr arr₁ arr₂ (p + 1) (a + len - (p + 1)) (by omega) fun i h1 h2 =>
      hag i (by omega) (by omega) (by omega)
  rw [hL, hR] at heq
  exact mul_left_cancel (mul_right_cancel heq)

/-- Patch a background group array `bg : Fin (k * stride) -> G` at the `k` evenly-spaced positions
`q * stride + offset` (`offset < stride`) with `X : Fin k -> G`. -/
def patchSpaced {G : Type} {k stride : ℕ} (offset : ℕ) (bg : Fin (k * stride) → G)
    (X : Fin k → G) : Fin (k * stride) → G := fun idx =>
  if idx.1 % stride = offset then
    X ⟨idx.1 / stride, (Nat.div_lt_iff_lt_mul (by
        by_cases hs : stride = 0
        · subst hs; exact (Fin.elim0 (idx.cast (by simp)))
        · omega)).mpr idx.isLt⟩
  else bg idx

/-- Prefix products at the `k` evenly-spaced query points `q * stride + o` for fixed `o : Fin stride`. -/
def spacedPrefixProds {G : Type} [Monoid G] {k stride : ℕ} (offset : ℕ)
    (bg : Fin (k * stride) → G) (X : Fin k → G) (o : Fin stride) : Fin k → G := fun q =>
  prefixProd (patchSpaced offset bg X) (q.1 * stride + o.1 + 1) (by
    have hq := q.isLt; have ho := o.isLt
    calc q.1 * stride + o.1 + 1 ≤ q.1 * stride + stride := by omega
      _ = (q.1 + 1) * stride := by ring
      _ ≤ k * stride := Nat.mul_le_mul_right stride hq)

/-- **Algebraic Recovery Injectivity (`Lemma 5.5` eq. `(8)` Core):**
For any `1 <= k`, `offset < stride`, background array `bg`, and offset `o : Fin stride`,
the `k` evenly-spaced prefix products `spacedPrefixProds offset bg X o` together with the single
last coordinate `X (k - 1)` uniquely determine ALL `k` coordinates of `X : Fin k -> G`. -/
theorem patchSpaced_recover_injective {G : Type} [Group G] {k stride offset : ℕ}
    (hk : 1 ≤ k) (hoff : offset < stride) (bg : Fin (k * stride) → G) (o : Fin stride)
    {X₁ X₂ : Fin k → G}
    (hpref : spacedPrefixProds offset bg X₁ o = spacedPrefixProds offset bg X₂ o)
    (hlast : X₁ ⟨k - 1, by omega⟩ = X₂ ⟨k - 1, by omega⟩) :
    X₁ = X₂ := by
  have hs_pos : 0 < stride := by omega
  have hmod_uniq : ∀ (a i₁ i₂ : ℕ), a ≤ i₁ → i₁ < a + stride → a ≤ i₂ → i₂ < a + stride →
      i₁ % stride = offset → i₂ % stride = offset → i₁ = i₂ := by
    intro a i₁ i₂ h1l h1u h2l h2u hm1 hm2
    have hd1 := Nat.div_add_mod i₁ stride
    have hd2 := Nat.div_add_mod i₂ stride
    rw [hm1] at hd1; rw [hm2] at hd2
    have hq : i₁ / stride = i₂ / stride := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : stride * (i₁ / stride + 1) ≤ stride * (i₂ / stride) := Nat.mul_le_mul_left stride hlt
        nlinarith
      · have : stride * (i₂ / stride + 1) ≤ stride * (i₁ / stride) := Nat.mul_le_mul_left stride hgt
        nlinarith
    rw [hq] at hd1; linarith
  have hpatch_at : ∀ (X : Fin k → G) (q : Fin k) (hlt : q.1 * stride + offset < k * stride),
      patchSpaced offset bg X ⟨q.1 * stride + offset, hlt⟩ = X q := fun X q hlt => by
    dsimp only [patchSpaced]
    have hm : (q.1 * stride + offset) % stride = offset := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
    have hd : (q.1 * stride + offset) / stride = q.1 := by
      rw [mul_comm, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt hoff, add_zero]
    simp only [hm, ↓reduceIte]; congr 1; exact Fin.ext hd
  have hseg_eq : ∀ (q : Fin k) (hq1 : q.1 + 1 < k),
      segProd (patchSpaced offset bg X₁) (q.1 * stride + o.1 + 1) stride (by
        have ho := o.isLt
        calc q.1 * stride + o.1 + 1 + stride ≤ q.1 * stride + stride + stride := by omega
          _ = (q.1 + 2) * stride := by ring
          _ ≤ k * stride := Nat.mul_le_mul_right stride hq1) =
      segProd (patchSpaced offset bg X₂) (q.1 * stride + o.1 + 1) stride (by
        have ho := o.isLt
        calc q.1 * stride + o.1 + 1 + stride ≤ q.1 * stride + stride + stride := by omega
          _ = (q.1 + 2) * stride := by ring
          _ ≤ k * stride := Nat.mul_le_mul_right stride hq1) := by
    intro q hq1
    have hp0 := congrFun hpref q
    have hp1 := congrFun hpref ⟨q.1 + 1, hq1⟩
    dsimp only [spacedPrefixProds] at hp0 hp1
    have hidx : (q.1 + 1) * stride + o.1 + 1 = (q.1 * stride + o.1 + 1) + stride := by ring
    have h1 : prefixProd (patchSpaced offset bg X₁) ((q.1 * stride + o.1 + 1) + stride) (by
        have ho := o.isLt; nlinarith) =
      prefixProd (patchSpaced offset bg X₂) ((q.1 * stride + o.1 + 1) + stride) (by
        have ho := o.isLt; nlinarith) := by
      convert hp1 using 1 <;> (congr 1; exact hidx.symm)
    rw [prefixProd_add (patchSpaced offset bg X₁) (q.1 * stride + o.1 + 1) stride,
      prefixProd_add (patchSpaced offset bg X₂) (q.1 * stride + o.1 + 1) stride, hp0] at h1
    exact mul_left_cancel h1
  funext q
  by_cases hcase : offset ≤ o.1
  · by_cases hq0 : q.1 = 0
    · have hqeq : q = ⟨0, hk⟩ := Fin.ext hq0; subst hqeq
      have hp0 := congrFun hpref ⟨0, hk⟩
      dsimp only [spacedPrefixProds] at hp0
      have hp0' : prefixProd (patchSpaced offset bg X₁) (o.1 + 1) (by have ho := o.isLt; nlinarith) =
          prefixProd (patchSpaced offset bg X₂) (o.1 + 1) (by have ho := o.isLt; nlinarith) := by
        simpa only [zero_mul, zero_add] using hp0
      have hseg0 : segProd (patchSpaced offset bg X₁) 0 (o.1 + 1) (by
          have ho := o.isLt; nlinarith) =
        segProd (patchSpaced offset bg X₂) 0 (o.1 + 1) (by
          have ho := o.isLt; nlinarith) := by
        have h1 := prefixProd_add (patchSpaced offset bg X₁) 0 (o.1 + 1) (by
          have ho := o.isLt; nlinarith)
        have h2 := prefixProd_add (patchSpaced offset bg X₂) 0 (o.1 + 1) (by
          have ho := o.isLt; nlinarith)
        simp only [prefixProd, one_mul] at h1 h2
        calc segProd (patchSpaced offset bg X₁) 0 (o.1 + 1) _
            = prefixProd (patchSpaced offset bg X₁) (0 + (o.1 + 1)) _ := h1.symm
          _ = prefixProd (patchSpaced offset bg X₂) (0 + (o.1 + 1)) _ := by
              simpa only [zero_add] using hp0'
          _ = segProd (patchSpaced offset bg X₂) 0 (o.1 + 1) _ := h2
      have hcan := segProd_unique_diff_cancel (patchSpaced offset bg X₁)
        (patchSpaced offset bg X₂) (a := 0) (p := offset) (len := o.1 + 1)
        (by have ho := o.isLt; nlinarith) (Nat.zero_le _) (by omega)
        (fun i _ hi2 hne => by
          dsimp only [patchSpaced]
          have hm : i.1 % stride ≠ offset := by
            rw [Nat.mod_eq_of_lt (by have := o.isLt; omega)]; exact hne
          simp only [hm, ↓reduceIte])
        hseg0
      have hlt0 : 0 * stride + offset < k * stride := by nlinarith
      have h1 := hpatch_at X₁ ⟨0, hk⟩ hlt0
      have h2 := hpatch_at X₂ ⟨0, hk⟩ hlt0
      have h1' : patchSpaced offset bg X₁ ⟨offset, by nlinarith⟩ = X₁ ⟨0, hk⟩ := by
        simpa only [zero_mul, zero_add] using h1
      have h2' : patchSpaced offset bg X₂ ⟨offset, by nlinarith⟩ = X₂ ⟨0, hk⟩ := by
        simpa only [zero_mul, zero_add] using h2
      exact h1'.symm.trans (hcan.trans h2')
    · let q' : Fin k := ⟨q.1 - 1, by have := q.isLt; omega⟩
      have hq'1 : q'.1 + 1 < k := by dsimp only [q']; have := q.isLt; omega
      have hp_eq := hseg_eq q' hq'1
      have hlo : q'.1 * stride + o.1 + 1 ≤ q.1 * stride + offset := by
        have : q.1 = q'.1 + 1 := by dsimp only [q']; omega
        have := o.isLt; nlinarith
      have hhi : q.1 * stride + offset < q'.1 * stride + o.1 + 1 + stride := by
        have : q.1 = q'.1 + 1 := by dsimp only [q']; omega
        nlinarith
      have hcan := segProd_unique_diff_cancel (patchSpaced offset bg X₁)
        (patchSpaced offset bg X₂) (a := q'.1 * stride + o.1 + 1) (p := q.1 * stride + offset)
        (len := stride) (by have ho := o.isLt; nlinarith) hlo hhi
        (fun i hi1 hi2 hne => by
          dsimp only [patchSpaced]
          have hm : i.1 % stride ≠ offset := fun hmod => hne
            (hmod_uniq (q'.1 * stride + o.1 + 1) i.1 (q.1 * stride + offset) hi1 hi2 hlo hhi hmod
              (by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]))
          simp only [hm, ↓reduceIte])
        hp_eq
      have hltq : q.1 * stride + offset < k * stride := by have := q.isLt; nlinarith
      exact (hpatch_at X₁ q hltq).symm.trans (hcan.trans (hpatch_at X₂ q hltq))
  · by_cases hqlast : q.1 = k - 1
    · have hqeq : q = ⟨k - 1, by omega⟩ := Fin.ext hqlast; rw [hqeq]; exact hlast
    · have hq1 : q.1 + 1 < k := by have := q.isLt; omega
      have hp_eq := hseg_eq q hq1
      have hlo : q.1 * stride + o.1 + 1 ≤ q.1 * stride + offset := by omega
      have hhi : q.1 * stride + offset < q.1 * stride + o.1 + 1 + stride := by omega
      have hcan := segProd_unique_diff_cancel (patchSpaced offset bg X₁)
        (patchSpaced offset bg X₂) (a := q.1 * stride + o.1 + 1) (p := q.1 * stride + offset)
        (len := stride) (by have ho := o.isLt; nlinarith) hlo hhi
        (fun i hi1 hi2 hne => by
          dsimp only [patchSpaced]
          have hm : i.1 % stride ≠ offset := fun hmod => hne
            (hmod_uniq (q.1 * stride + o.1 + 1) i.1 (q.1 * stride + offset) hi1 hi2 hlo hhi hmod
              (by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]))
          simp only [hm, ↓reduceIte])
        hp_eq
      have hltq : q.1 * stride + offset < k * stride := by have := q.isLt; nlinarith
      exact (hpatch_at X₁ q hltq).symm.trans (hcan.trans (hpatch_at X₂ q hltq))

/-- **One-Way Online Communication Protocol (`k` stages, Bob sends `0` bits):**
At each stage `i : Fin k`, Alice sends a cumulative transcript `trans i x yPre : List Bool` of
length at most `budget` (depending only on `x` and past queries `yPre : Fin i -> Y`), and Bob
produces a Boolean prediction `bobOut i yPre (trans i x yPre) y_i` from `yPre`, Alice's
transcript up to stage `i`, and the current query `y_i`. -/
structure OneWayOnlineProto (k : ℕ) (X Y : Type) (budget : ℕ) where
  trans : (i : Fin k) → X → (Fin i.1 → Y) → List Bool
  trans_len_le : ∀ (i : Fin k) (x : X) (yPre : Fin i.1 → Y), (trans i x yPre).length ≤ budget
  bobOut : (i : Fin k) → (Fin i.1 → Y) → List Bool → Y → Bool

/-- Prefix-free encoding of a list of `(Addr x Word)` cell-value pairs using `w`-bit fixed-width
encoders `encAddr`, `encWord`, terminated by a `false` delimiter bit (`(2 * w + 1) * pairs.length + 1`
bits total). -/
def encodeCellPairs {Addr Word : Type} {w : ℕ}
    (encAddr : Addr → (Fin w → Bool)) (encWord : Word → (Fin w → Bool)) :
    List (Addr × Word) → List Bool
  | [] => [false]
  | (a, v) :: rest =>
    true :: (List.ofFn (encAddr a) ++ List.ofFn (encWord v) ++ encodeCellPairs encAddr encWord rest)

/-- Exact bit length of `encodeCellPairs`. -/
theorem length_encodeCellPairs {Addr Word : Type} {w : ℕ}
    (encAddr : Addr → (Fin w → Bool)) (encWord : Word → (Fin w → Bool)) :
    ∀ pairs : List (Addr × Word),
      (encodeCellPairs encAddr encWord pairs).length = (2 * w + 1) * pairs.length + 1
  | [] => by simp [encodeCellPairs]
  | (a, v) :: rest => by
    simp only [encodeCellPairs, List.length_cons, List.length_append, List.length_ofFn,
      length_encodeCellPairs encAddr encWord rest]
    ring

/-- Extract a length-`w` bit-vector from the prefix of a `List Bool`. -/
def listToFinBool (w : ℕ) (L : List Bool) : Fin w → Bool := fun i => L.getD i.1 false

/-- `listToFinBool` recovers `f : Fin w -> Bool` from `List.ofFn f ++ rest`. -/
theorem listToFinBool_ofFn_append {w : ℕ} (f : Fin w → Bool) (rest : List Bool) :
    listToFinBool w (List.ofFn f ++ rest) = f := by
  funext i
  have hlt : i.1 < (List.ofFn f).length := by simp [i.isLt]
  dsimp only [listToFinBool]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
    List.getElem_ofFn]; rfl

/-- Prefix-free decoder matching `encodeCellPairs`, returning `(decodedPairs, remainingBits)`. -/
def decodeCellPairs {Addr Word : Type} {w : ℕ}
    (decAddr : (Fin w → Bool) → Addr) (decWord : (Fin w → Bool) → Word) :
    List Bool → List (Addr × Word) × List Bool
  | [] => ([], [])
  | false :: rest => ([], rest)
  | true :: rest =>
    let a := decAddr (listToFinBool w rest)
    let v := decWord (listToFinBool w (rest.drop w))
    let (ps, rem) := decodeCellPairs decAddr decWord (rest.drop (2 * w))
    ((a, v) :: ps, rem)
termination_by L => L.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Exact round-trip decoding of `encodeCellPairs encAddr encWord pairs ++ suffix`. -/
theorem decodeCellPairs_encodeCellPairs {Addr Word : Type} {w : ℕ}
    (encAddr : Addr → (Fin w → Bool)) (decAddr : (Fin w → Bool) → Addr)
    (hAddr : ∀ a, decAddr (encAddr a) = a)
    (encWord : Word → (Fin w → Bool)) (decWord : (Fin w → Bool) → Word)
    (hWord : ∀ v, decWord (encWord v) = v) :
    ∀ (pairs : List (Addr × Word)) (suffix : List Bool),
      decodeCellPairs decAddr decWord (encodeCellPairs encAddr encWord pairs ++ suffix) =
        (pairs, suffix)
  | [], suffix => by simp [encodeCellPairs, decodeCellPairs]
  | (a, v) :: rest, suffix => by
    simp only [encodeCellPairs, List.cons_append, List.append_assoc, decodeCellPairs]
    have h1 : listToFinBool w (List.ofFn (encAddr a) ++ (List.ofFn (encWord v) ++
        (encodeCellPairs encAddr encWord rest ++ suffix))) = encAddr a :=
      listToFinBool_ofFn_append (encAddr a) _
    have hd1 : (List.ofFn (encAddr a) ++ (List.ofFn (encWord v) ++
        (encodeCellPairs encAddr encWord rest ++ suffix))).drop w =
        List.ofFn (encWord v) ++ (encodeCellPairs encAddr encWord rest ++ suffix) := by
      simpa only [List.length_ofFn] using
        List.drop_left (l₁ := List.ofFn (encAddr a))
          (l₂ := List.ofFn (encWord v) ++ (encodeCellPairs encAddr encWord rest ++ suffix))
    have h2 : listToFinBool w (List.ofFn (encWord v) ++
        (encodeCellPairs encAddr encWord rest ++ suffix)) = encWord v :=
      listToFinBool_ofFn_append (encWord v) _
    have hd2 : (List.ofFn (encAddr a) ++ (List.ofFn (encWord v) ++
        (encodeCellPairs encAddr encWord rest ++ suffix))).drop (2 * w) =
        encodeCellPairs encAddr encWord rest ++ suffix := by
      rw [← List.append_assoc (List.ofFn (encAddr a))]
      have hlen : (List.ofFn (encAddr a) ++ List.ofFn (encWord v)).length = 2 * w := by
        simp; ring
      simpa only [hlen] using
        List.drop_left (l₁ := List.ofFn (encAddr a) ++ List.ofFn (encWord v))
          (l₂ := encodeCellPairs encAddr encWord rest ++ suffix)
    rw [h1, hAddr, hd1, h2, hWord, hd2,
      decodeCellPairs_encodeCellPairs encAddr decAddr hAddr encWord decWord hWord rest suffix]

/-- Apply a list of `(Addr, Word)` memory patches to `m`. -/
def patchMem {Addr Word : Type} [DecidableEq Addr] (m : Addr → Word) :
    List (Addr × Word) → (Addr → Word)
  | [] => m
  | (a, v) :: rest => patchMem (Function.update m a v) rest

/-- Patching `m1` with pairs matching `m2` preserves agreement outside `S \ patchedAddrs`. -/
theorem patchMem_agree {Addr Word : Type} [DecidableEq Addr] :
    ∀ (ps : List (Addr × Word)) (m₁ m₂ : Addr → Word) (S : Finset Addr),
      (∀ p ∈ ps, p.2 = m₂ p.1) → (∀ a, a ∉ S → m₁ a = m₂ a) →
      ∀ a, a ∉ S \ (ps.map Prod.fst).toFinset → patchMem m₁ ps a = m₂ a
  | [], _, _, _, _, hag, a, ha => hag a (by simpa using ha)
  | p :: rest, m₁, m₂, S, hval, hag, a, ha => by
    have hpv : p.2 = m₂ p.1 := hval p (by simp)
    have hupd : ∀ b, b ∉ S \ {p.1} → Function.update m₁ p.1 p.2 b = m₂ b := fun b hb => by
      by_cases hbp : b = p.1
      · subst hbp; simp [hpv]
      · simp only [Function.update_of_ne hbp]
        exact hag b fun hbS => hb (Finset.mem_sdiff.mpr ⟨hbS, by simp [hbp]⟩)
    have hmem : a ∉ (S \ {p.1}) \ (rest.map Prod.fst).toFinset := by
      intro h; apply ha
      simp only [Finset.mem_sdiff, List.map_cons, List.toFinset_cons, Finset.mem_insert,
        Finset.mem_singleton, not_or] at h ⊢
      exact ⟨h.1.1, h.1.2, h.2⟩
    exact patchMem_agree rest (Function.update m₁ p.1 p.2) m₂ (S \ {p.1})
      (fun q hq => hval q (by simp [hq])) hupd a hmem

/-- Memory agreement lemma for `CellProbeDS.runListMem` across operation lists. -/
theorem CellProbeDS.runList_agree_of_disjoint {Op Addr Word Out : Type} [DecidableEq Addr]
    (D : CellProbeDS Op Addr Word Out) :
    ∀ (ops : List Op) (m₁ m₂ : Addr → Word) (U : Finset Addr),
      (∀ a, a ∉ U → m₁ a = m₂ a) → Disjoint (D.runListProbes ops m₁) U →
      D.runListProbes ops m₁ = D.runListProbes ops m₂ ∧
      (∀ a, a ∉ U → D.runListMem ops m₁ a = D.runListMem ops m₂ a)
  | [], _, _, _, hag, _ => ⟨rfl, hag⟩
  | op :: rest, m₁, m₂, U, hag, hdisj => by
    simp only [CellProbeDS.runListProbes, Finset.disjoint_union_left] at hdisj ⊢
    have hstep := (D.step op).agree_of_disjoint m₁ m₂ U hag hdisj.1
    have ih := D.runList_agree_of_disjoint rest ((D.step op).runMem m₁) ((D.step op).runMem m₂) U
      hstep.2.2 hdisj.2
    exact ⟨by rw [hstep.2.1, ih.1], ih.2⟩

/-- **`Lemma 5.4` (Data-Structure-to-One-Way-Online Simulation with Delimiter Accounting):**
Fix a deterministic cell-probe data structure `D` with `w`-bit addresses and words, initial memory
`m0` right before `IA`, Alice's `IA` operation sequence `opsA : X -> List Op`, and `k` stages in
`IB` where stage `i : Fin k` runs update `uB i : Op` followed by query `qOp (y i) : Op`.
For any threshold `p_v : Nat`, there exists a `k`-stage one-way online protocol `P` with total
Alice-to-Bob bit budget `budget = (2 * w + 1) * p_v + k` (Bob sends `0` bits) such that for EVERY
`(x, y)` with `|PA(x) cap PB(x, y)| <= p_v`, `P`'s outputs disagree with `D`'s outputs on at most
`|PA(x) cap PB(x, y)| <= p_v` of the `k` queries in `IB`! -/
theorem awy18_lem54_ds_to_oneway_online
    {Op Addr Word X Y : Type} [DecidableEq Addr]
    {k w : ℕ} (D : CellProbeDS Op Addr Word Bool)
    (encAddr : Addr → (Fin w → Bool)) (decAddr : (Fin w → Bool) → Addr)
    (hAddr : ∀ a, decAddr (encAddr a) = a)
    (encWord : Word → (Fin w → Bool)) (decWord : (Fin w → Bool) → Word)
    (hWord : ∀ v, decWord (encWord v) = v)
    (m0 : Addr → Word) (opsA : X → List Op) (uB : Fin k → Op) (qOp : Y → Op) (p_v : ℕ) :
    ∃ P : OneWayOnlineProto k X Y ((2 * w + 1) * p_v + k),
      ∀ (x : X) (y : Fin k → Y),
        let PA := D.runListProbes (opsA x) m0
        let mA := D.runListMem (opsA x) m0
        let opsB : List Op := (List.finRange k).flatMap fun i => [uB i, qOp (y i)]
        let PB := D.runListProbes opsB mA
        (PA ∩ PB).card ≤ p_v →
        let memBeforeQ : (i : Fin k) → (Addr → Word) := fun i =>
          let preOps := ((List.finRange k).take i.1).flatMap fun t => [uB t, qOp (y t)]
          (D.step (uB i)).runMem (D.runListMem preOps mA)
        (Finset.univ.filter fun i : Fin k =>
          P.bobOut i (fun t => y ⟨t.1, by omega⟩) (P.trans i x (fun t => y ⟨t.1, by omega⟩)) (y i) ≠
            (D.step (qOp (y i))).runOut (memBeforeQ i)).card ≤ (PA ∩ PB).card := by
  classical
  set budget : ℕ := (2 * w + 1) * p_v + k
  -- Helper: Alice's recursive simulation state `(memBeforeQ, knownInPA, stagePairsList)` at stage `t`
  let aliceStep : (t : ℕ) → (ht : t < k) → X → (Fin t → Y) →
      (Addr → Word) × Finset Addr × List (List (Addr × Word)) :=
    Nat.rec
      (fun ht x _ =>
        let PA := D.runListProbes (opsA x) m0
        let mA := D.runListMem (opsA x) m0
        let stepProbes := (D.step (uB ⟨0, ht⟩)).runProbes mA
        let newSet := stepProbes ∩ PA
        let pairs := newSet.toList.map fun a => (a, mA a)
        ((D.step (uB ⟨0, ht⟩)).runMem mA, newSet, [pairs]))
      (fun t ih ht x yPre =>
        let PA := D.runListProbes (opsA x) m0
        let mA := D.runListMem (opsA x) m0
        let yPre' : Fin t → Y := fun j => yPre ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩
        let (mPrev, knownPrev, pairsList) := ih (Nat.lt_of_succ_lt ht) x yPre'
        let prevQ := qOp (yPre ⟨t, Nat.lt_succ_self t⟩)
        let curU := uB ⟨t + 1, ht⟩
        let stepProbes := (D.step prevQ).runProbes mPrev ∪
          (D.step curU).runProbes ((D.step prevQ).runMem mPrev)
        let newSet := (stepProbes ∩ PA) \ knownPrev
        let pairs := newSet.toList.map fun a => (a, mA a)
        let mCur := (D.step curU).runMem ((D.step prevQ).runMem mPrev)
        (mCur, knownPrev ∪ (stepProbes ∩ PA), pairsList ++ [pairs]))
  -- Helper: Bob's recursive replay of `(pairsList)` from `m0` up to stage `t`
  let bobReplay : (t : ℕ) → (ht : t < k) → (Fin t → Y) → List Bool → (Addr → Word) × List Bool :=
    Nat.rec
      (fun ht _ bits =>
        let (pairs, rem) := decodeCellPairs decAddr decWord bits
        let mPatched := patchMem m0 pairs
        ((D.step (uB ⟨0, ht⟩)).runMem mPatched, rem))
      (fun t ih ht yPre bits =>
        let yPre' : Fin t → Y := fun j => yPre ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩
        let (mPrev, rem1) := ih (Nat.lt_of_succ_lt ht) yPre' bits
        let (pairs, rem2) := decodeCellPairs decAddr decWord rem1
        let mPatched := patchMem mPrev pairs
        let prevQ := qOp (yPre ⟨t, Nat.lt_succ_self t⟩)
        let curU := uB ⟨t + 1, ht⟩
        ((D.step curU).runMem ((D.step prevQ).runMem mPatched), rem2))
  let encodeStages (ps : List (List (Addr × Word))) : List Bool :=
    (ps.map (encodeCellPairs encAddr encWord)).flatten
  let P : OneWayOnlineProto k X Y budget :=
    { trans := fun i x yPre => (encodeStages (aliceStep i.1 i.isLt x yPre).2.2).take budget
      trans_len_le := fun _ _ _ => List.length_take_le _ _
      bobOut := fun i yPre bits yi =>
        let mB := (bobReplay i.1 i.isLt yPre bits).1
        (D.step (qOp yi)).runOut mB }
  refine ⟨P, fun x y hle => ?_⟩
  set PA := D.runListProbes (opsA x) m0
  set mA := D.runListMem (opsA x) m0
  set opsB : List Op := (List.finRange k).flatMap fun i => [uB i, qOp (y i)]
  set PB := D.runListProbes opsB mA
  -- Step 1: exact structural invariants of `aliceStep t` for every `t < k`
  let preOps (t : ℕ) : List Op := ((List.finRange k).take t).flatMap fun i => [uB i, qOp (y i)]
  let preOpsU (t : ℕ) (ht : t < k) : List Op := preOps t ++ [uB ⟨t, ht⟩]
  have hrun_append : ∀ (l₁ l₂ : List Op) (m : Addr → Word),
      D.runListMem (l₁ ++ l₂) m = D.runListMem l₂ (D.runListMem l₁ m) ∧
      D.runListProbes (l₁ ++ l₂) m = D.runListProbes l₁ m ∪ D.runListProbes l₂ (D.runListMem l₁ m) := by
    intro l₁ l₂; induction l₁ with
    | nil => intro m; simp [CellProbeDS.runListMem, CellProbeDS.runListProbes]
    | cons op rest ih =>
      intro m
      simp only [List.cons_append, CellProbeDS.runListMem, CellProbeDS.runListProbes]
      rcases ih ((D.step op).runMem m) with ⟨hm, hp⟩
      exact ⟨hm, by rw [hp, Finset.union_assoc]⟩
  have htake_finRange : ∀ (t : ℕ) (ht : t < k),
      (List.finRange k).take (t + 1) = (List.finRange k).take t ++ [⟨t, ht⟩] := by
    intro t ht
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [ht]), List.getElem_finRange]
    simp
  have hpreOps_succ : ∀ (t : ℕ) (ht : t < k),
      preOps (t + 1) = preOps t ++ [uB ⟨t, ht⟩, qOp (y ⟨t, ht⟩)] := by
    intro t ht; dsimp only [preOps]; rw [htake_finRange t ht, List.flatMap_append]; simp
  have hpreOpsU_prefix : ∀ (t : ℕ) (ht : t < k),
      ∃ tail : List Op, opsB = preOpsU t ht ++ tail := by
    intro t ht
    have hsplit : List.finRange k = (List.finRange k).take t ++
        (⟨t, ht⟩ :: (List.finRange k).drop (t + 1)) := by
      have h1 := (List.take_append_drop t (List.finRange k)).symm
      have h2 : (List.finRange k).drop t = ⟨t, ht⟩ :: (List.finRange k).drop (t + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [ht]), List.getElem_finRange]; rfl
      rw [← h2]; exact h1
    refine ⟨[qOp (y ⟨t, ht⟩)] ++ ((List.finRange k).drop (t + 1)).flatMap fun i => [uB i, qOp (y i)], ?_⟩
    dsimp only [opsB, preOpsU, preOps]
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append, List.append_assoc]
  -- Track Alice's memory, known set, and bit length across `t < k`
  have halice_inv : ∀ (t : ℕ) (ht : t < k),
      let st := aliceStep t ht x (fun j => y ⟨j.1, by omega⟩)
      st.1 = (D.step (uB ⟨t, ht⟩)).runMem (D.runListMem (preOps t) mA) ∧
      st.2.1 = D.runListProbes (preOpsU t ht) mA ∩ PA ∧
      st.2.1 ⊆ PA ∩ PB ∧
      (encodeStages st.2.2).length = (2 * w + 1) * st.2.1.card + (t + 1) ∧
      (∀ bits : List Bool,
        bobReplay t ht (fun j => y ⟨j.1, by omega⟩) (encodeStages st.2.2 ++ bits) =
          ((bobReplay t ht (fun j => y ⟨j.1, by omega⟩) (encodeStages st.2.2)).1, bits)) ∧
      (∀ a, a ∉ PA \ st.2.1 →
        (bobReplay t ht (fun j => y ⟨j.1, by omega⟩) (encodeStages st.2.2)).1 a = st.1 a) := by
    intro t; induction t with
    | zero =>
      intro ht
      set pairs0 := ((D.step (uB ⟨0, ht⟩)).runProbes mA ∩ PA).toList.map fun a => (a, mA a)
      have henc0 : encodeStages (aliceStep 0 ht x (fun j => y ⟨j.1, by omega⟩)).2.2 =
          encodeCellPairs encAddr encWord pairs0 := by
        simp [aliceStep, encodeStages, pairs0, PA, mA]
      have hprU0 : D.runListProbes (preOpsU 0 ht) mA = (D.step (uB ⟨0, ht⟩)).runProbes mA := by
        simp [preOpsU, preOps, CellProbeDS.runListProbes]
      have hsubPB : (D.step (uB ⟨0, ht⟩)).runProbes mA ∩ PA ⊆ PA ∩ PB := by
        rcases hpreOpsU_prefix 0 ht with ⟨tail, htail⟩
        intro a ha
        simp only [Finset.mem_inter] at ha ⊢
        refine ⟨ha.2, ?_⟩
        dsimp only [PB]; rw [htail, (hrun_append _ _ _).2, hprU0]
        exact Finset.mem_union_left _ ha.1
      have hlen : (encodeStages (aliceStep 0 ht x (fun j => y ⟨j.1, by omega⟩)).2.2).length =
          (2 * w + 1) * ((D.step (uB ⟨0, ht⟩)).runProbes mA ∩ PA).card + 1 := by
        rw [henc0, length_encodeCellPairs, List.length_map, Finset.length_toList]
      have hdec0 : ∀ bits : List Bool,
          bobReplay 0 ht (fun j => y ⟨j.1, by omega⟩)
            (encodeCellPairs encAddr encWord pairs0 ++ bits) =
            ((D.step (uB ⟨0, ht⟩)).runMem (patchMem m0 pairs0), bits) := by
        intro bits
        change ((D.step (uB ⟨0, ht⟩)).runMem
            (patchMem m0 (decodeCellPairs decAddr decWord
              (encodeCellPairs encAddr encWord pairs0 ++ bits)).1),
          (decodeCellPairs decAddr decWord
            (encodeCellPairs encAddr encWord pairs0 ++ bits)).2) = _
        rw [decodeCellPairs_encodeCellPairs encAddr decAddr hAddr encWord decWord hWord]
      refine ⟨rfl, by rw [hprU0]; rfl, hsubPB, hlen, ?_, ?_⟩
      · intro bits
        have h1 := hdec0 bits
        have h2 := hdec0 []
        simp only [List.append_nil] at h2
        rw [henc0, h1, h2]
      · have h2 := hdec0 []
        simp only [List.append_nil] at h2
        rw [henc0, h2]
        have hmem_fst : (pairs0.map Prod.fst).toFinset = (D.step (uB ⟨0, ht⟩)).runProbes mA ∩ PA := by
          ext a; simp [pairs0]
        have hbase_ag : ∀ a, a ∉ PA → m0 a = mA a := fun a ha =>
          (D.runListMem_eq_of_not_mem (opsA x) m0 ha).symm
        have hpat := patchMem_agree pairs0 m0 mA PA
          (fun p hp => by
            simp only [pairs0, List.mem_map] at hp
            rcases hp with ⟨a, _, rfl⟩; rfl)
          hbase_ag
        rw [hmem_fst] at hpat
        have hdisj : Disjoint ((D.step (uB ⟨0, ht⟩)).runProbes mA)
            (PA \ ((D.step (uB ⟨0, ht⟩)).runProbes mA ∩ PA)) :=
          Finset.disjoint_left.mpr fun a ha1 ha2 => by
            simp only [Finset.mem_sdiff, Finset.mem_inter] at ha2; exact ha2.2 ⟨ha1, ha2.1⟩
        have hag_step := (D.step (uB ⟨0, ht⟩)).agree_of_disjoint mA (patchMem m0 pairs0)
          (PA \ ((D.step (uB ⟨0, ht⟩)).runProbes mA ∩ PA))
          (fun a ha => (hpat a ha).symm) hdisj
        exact fun a ha => (hag_step.2.2 a ha).symm
    | succ t ih =>
      intro ht
      have hih := ih (Nat.lt_of_succ_lt ht)
      set stPrev := aliceStep t (Nat.lt_of_succ_lt ht) x (fun j => y ⟨j.1, by omega⟩)
      rcases hih with ⟨hmPrev, hknPrev, hsubPrev, hlenPrev, hdecPrev, hagPrev⟩
      change stPrev.1 = _ at hmPrev
      change stPrev.2.1 = _ at hknPrev
      set prevQ := qOp (y ⟨t, Nat.lt_of_succ_lt ht⟩)
      set curU := uB ⟨t + 1, ht⟩
      set stepProbes := (D.step prevQ).runProbes stPrev.1 ∪
        (D.step curU).runProbes ((D.step prevQ).runMem stPrev.1)
      set newSet := (stepProbes ∩ PA) \ stPrev.2.1
      set pairs := newSet.toList.map fun a => (a, mA a)
      have hpreU_succ : preOpsU (t + 1) ht = preOpsU t (Nat.lt_of_succ_lt ht) ++ [prevQ, curU] := by
        dsimp only [preOpsU, prevQ, curU]
        rw [hpreOps_succ t (Nat.lt_of_succ_lt ht)]; simp [List.append_assoc]
      have hm_eq : (D.step curU).runMem ((D.step prevQ).runMem stPrev.1) =
          (D.step curU).runMem (D.runListMem (preOps (t + 1)) mA) := by
        rw [hpreOps_succ t (Nat.lt_of_succ_lt ht), (hrun_append _ _ _).1]
        simp only [CellProbeDS.runListMem, hmPrev, prevQ, curU]
      have hprU_eq : D.runListProbes (preOpsU (t + 1) ht) mA =
          D.runListProbes (preOpsU t (Nat.lt_of_succ_lt ht)) mA ∪ stepProbes := by
        rw [hpreU_succ, (hrun_append _ _ _).2]
        have hmU : D.runListMem (preOpsU t (Nat.lt_of_succ_lt ht)) mA = stPrev.1 := by
          dsimp only [preOpsU]; rw [(hrun_append _ _ _).1, hmPrev]
          simp [CellProbeDS.runListMem]
        rw [hmU]; simp [CellProbeDS.runListProbes, stepProbes]
      have hkn_eq : stPrev.2.1 ∪ (stepProbes ∩ PA) = D.runListProbes (preOpsU (t + 1) ht) mA ∩ PA := by
        rw [hprU_eq, hknPrev]; ext a; simp only [Finset.mem_union, Finset.mem_inter]; tauto
      have hsub_cur : stPrev.2.1 ∪ (stepProbes ∩ PA) ⊆ PA ∩ PB := by
        rw [hkn_eq]
        rcases hpreOpsU_prefix (t + 1) ht with ⟨tail, htail⟩
        intro a ha
        simp only [Finset.mem_inter] at ha ⊢
        refine ⟨ha.2, ?_⟩
        dsimp only [PB]; rw [htail, (hrun_append _ _ _).2]
        exact Finset.mem_union_left _ ha.1
      have hdisj_new : Disjoint stPrev.2.1 newSet := Finset.disjoint_sdiff
      have hunion_new : stPrev.2.1 ∪ newSet = stPrev.2.1 ∪ (stepProbes ∩ PA) :=
        Finset.union_sdiff_self_eq_union
      have hcard_add : (stPrev.2.1 ∪ (stepProbes ∩ PA)).card = stPrev.2.1.card + newSet.card := by
        rw [← hunion_new, Finset.card_union_of_disjoint hdisj_new]
      have henc_app : encodeStages (stPrev.2.2 ++ [pairs]) =
          encodeStages stPrev.2.2 ++ encodeCellPairs encAddr encWord pairs := by
        dsimp only [encodeStages]; simp
      have hlen_cur : (encodeStages (stPrev.2.2 ++ [pairs])).length =
          (2 * w + 1) * (stPrev.2.1 ∪ (stepProbes ∩ PA)).card + (t + 1 + 1) := by
        rw [henc_app, List.length_append, hlenPrev, length_encodeCellPairs,
          List.length_map, Finset.length_toList, hcard_add]
        ring
      have hdec_cur : ∀ bits : List Bool,
          bobReplay (t + 1) ht (fun j => y ⟨j.1, by omega⟩)
            (encodeStages (stPrev.2.2 ++ [pairs]) ++ bits) =
            ((D.step curU).runMem ((D.step prevQ).runMem (patchMem
              (bobReplay t (Nat.lt_of_succ_lt ht) (fun j => y ⟨j.1, by omega⟩)
                (encodeStages stPrev.2.2)).1 pairs)), bits) := by
        intro bits
        change ((D.step curU).runMem ((D.step prevQ).runMem
            (patchMem (bobReplay t (Nat.lt_of_succ_lt ht) (fun j => y ⟨j.1, by omega⟩)
              (encodeStages (stPrev.2.2 ++ [pairs]) ++ bits)).1
              (decodeCellPairs decAddr decWord
                (bobReplay t (Nat.lt_of_succ_lt ht) (fun j => y ⟨j.1, by omega⟩)
                  (encodeStages (stPrev.2.2 ++ [pairs]) ++ bits)).2).1)),
          (decodeCellPairs decAddr decWord
            (bobReplay t (Nat.lt_of_succ_lt ht) (fun j => y ⟨j.1, by omega⟩)
              (encodeStages (stPrev.2.2 ++ [pairs]) ++ bits)).2).2) = _
        rw [henc_app, List.append_assoc, hdecPrev]
        simp only [decodeCellPairs_encodeCellPairs encAddr decAddr hAddr encWord decWord hWord]
      -- Memory value on `newSet` still matches `mA` since `newSet` is disjoint from `preOpsU t`!
      have hval_new : ∀ a ∈ newSet, mA a = stPrev.1 a := by
        intro a ha
        have ha_pa : a ∈ PA := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).2
        have ha_notkn : a ∉ stPrev.2.1 := (Finset.mem_sdiff.mp ha).2
        have ha_notpr : a ∉ D.runListProbes (preOpsU t (Nat.lt_of_succ_lt ht)) mA := fun hpr =>
          ha_notkn (hknPrev ▸ Finset.mem_inter.mpr ⟨hpr, ha_pa⟩)
        have hmU : D.runListMem (preOpsU t (Nat.lt_of_succ_lt ht)) mA = stPrev.1 := by
          dsimp only [preOpsU]; rw [(hrun_append _ _ _).1, hmPrev]
          simp [CellProbeDS.runListMem]
        rw [← hmU, D.runListMem_eq_of_not_mem _ mA ha_notpr]
      refine ⟨hm_eq, hkn_eq, hsub_cur, hlen_cur, ?_, ?_⟩
      · intro bits
        have h1 := hdec_cur bits
        have h2 := hdec_cur []
        simp only [List.append_nil] at h2
        change bobReplay (t + 1) ht (fun j => y ⟨j.1, by omega⟩)
          (encodeStages (stPrev.2.2 ++ [pairs]) ++ bits) = _
        rw [h1, h2]
      · have h2 := hdec_cur []
        simp only [List.append_nil] at h2
        change ∀ a, a ∉ PA \ (stPrev.2.1 ∪ (stepProbes ∩ PA)) →
          (bobReplay (t + 1) ht (fun j => y ⟨j.1, by omega⟩)
            (encodeStages (stPrev.2.2 ++ [pairs]))).1 a =
          (D.step curU).runMem ((D.step prevQ).runMem stPrev.1) a
        rw [h2]
        set mBPrev := (bobReplay t (Nat.lt_of_succ_lt ht) (fun j => y ⟨j.1, by omega⟩)
          (encodeStages stPrev.2.2)).1
        have hmem_fst : (pairs.map Prod.fst).toFinset = newSet := by ext a; simp [pairs]
        have hpat := patchMem_agree pairs mBPrev stPrev.1 (PA \ stPrev.2.1)
          (fun p hp => by
            simp only [pairs, List.mem_map] at hp
            rcases hp with ⟨a, ha, rfl⟩
            exact hval_new a (Finset.mem_toList.mp ha))
          hagPrev
        rw [hmem_fst] at hpat
        have hsdiff_eq : (PA \ stPrev.2.1) \ newSet = PA \ (stPrev.2.1 ∪ (stepProbes ∩ PA)) := by
          ext a; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, newSet]
          tauto
        rw [hsdiff_eq] at hpat
        have hdisj_step : Disjoint (D.runListProbes [prevQ, curU] stPrev.1)
            (PA \ (stPrev.2.1 ∪ (stepProbes ∩ PA))) := by
          refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
          have ha_sp : a ∈ stepProbes := by
            simpa [CellProbeDS.runListProbes, stepProbes] using ha1
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at ha2
          exact ha2.2 (Or.inr ⟨ha_sp, ha2.1⟩)
        have hag_list := D.runList_agree_of_disjoint [prevQ, curU] stPrev.1 (patchMem mBPrev pairs)
          (PA \ (stPrev.2.1 ∪ (stepProbes ∩ PA))) (fun a ha => (hpat a ha).symm) hdisj_step
        intro a ha
        have hres := (hag_list.2 a ha).symm
        simpa [CellProbeDS.runListMem] using hres
  -- Step 2: every disagreement stage `i` probes a brand-new witness cell in `(PA cap PB) \ known_i`
  let badWitness (i : Fin k) : Finset Addr :=
    let st := aliceStep i.1 i.isLt x (fun j => y ⟨j.1, by omega⟩)
    (D.step (qOp (y i))).runProbes st.1 ∩ (PA \ st.2.1)
  have hbad_sub : ∀ i : Fin k, badWitness i ⊆ PA ∩ PB := by
    intro i a ha
    simp only [badWitness, Finset.mem_inter, Finset.mem_sdiff] at ha
    refine Finset.mem_inter.mpr ⟨ha.2.1, ?_⟩
    rcases halice_inv i.1 i.isLt with ⟨hm_i, _, _, _, _, _⟩
    have hpref_split : ∃ tail : List Op, opsB = preOps (i.1 + 1) ++ tail := by
      refine ⟨((List.finRange k).drop (i.1 + 1)).flatMap fun t => [uB t, qOp (y t)], ?_⟩
      dsimp only [opsB, preOps]
      rw [← List.flatMap_append, List.take_append_drop]
    rcases hpref_split with ⟨tail, htail⟩
    dsimp only [PB]; rw [htail, (hrun_append _ _ _).2]
    refine Finset.mem_union_left _ ?_
    rw [hpreOps_succ i.1 i.isLt, (hrun_append _ _ _).2]
    refine Finset.mem_union_right _ ?_
    simp only [CellProbeDS.runListProbes]
    rw [← hm_i]
    exact Finset.mem_union_right _ (Finset.mem_union_left _ ha.1)
  have hbad_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k)) badWitness := by
    intro i₁ hi₁ i₂ hi₂ hne
    wlog hlt : i₁.1 < i₂.1 generalizing i₁ i₂
    · exact (this hi₂ hi₁ hne.symm (by have := Fin.ext_iff.not.mp hne; omega)).symm
    refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
    simp only [badWitness, Finset.mem_inter, Finset.mem_sdiff] at ha1 ha2
    -- `a` was probed by `qOp (y i1)` in `preOps (i1 + 1) <= preOpsU i2`, so `a in known_{i2}`!
    rcases halice_inv i₁.1 i₁.isLt with ⟨hm1, _, _, _, _, _⟩
    rcases halice_inv i₂.1 i₂.isLt with ⟨_, hkn2, _, _, _, _⟩
    have hin_kn2 : a ∈ (aliceStep i₂.1 i₂.isLt x (fun j => y ⟨j.1, by omega⟩)).2.1 := by
      rw [hkn2]; refine Finset.mem_inter.mpr ⟨?_, ha1.2.1⟩
      have hsplit : preOps i₂.1 = preOps (i₁.1 + 1) ++
          (((List.finRange k).take i₂.1).drop (i₁.1 + 1)).flatMap fun t => [uB t, qOp (y t)] := by
        dsimp only [preOps]
        rw [← List.flatMap_append]
        congr 1
        conv_lhs => rw [← List.take_append_drop (i₁.1 + 1) ((List.finRange k).take i₂.1)]
        rw [List.take_take, Nat.min_eq_left (by omega)]
      dsimp only [preOpsU]
      rw [hsplit, List.append_assoc, (hrun_append _ _ _).2]
      refine Finset.mem_union_left _ ?_
      rw [hpreOps_succ i₁.1 i₁.isLt, (hrun_append _ _ _).2]
      refine Finset.mem_union_right _ ?_
      simp only [CellProbeDS.runListProbes]; rw [← hm1]
      exact Finset.mem_union_right _ (Finset.mem_union_left _ ha1.1)
    exact ha2.2.2 hin_kn2
  have hbad_nonempty : ∀ i : Fin k,
      P.bobOut i (fun t => y ⟨t.1, by omega⟩) (P.trans i x (fun t => y ⟨t.1, by omega⟩)) (y i) ≠
        (D.step (qOp (y i))).runOut
          ((D.step (uB i)).runMem (D.runListMem (preOps i.1) mA)) →
      (badWitness i).Nonempty := by
    intro i hneq
    rcases halice_inv i.1 i.isLt with ⟨hm_i, _, hsub_i, hlen_i, _, hag_i⟩
    have hnotrunc : (encodeStages (aliceStep i.1 i.isLt x (fun j => y ⟨j.1, by omega⟩)).2.2).length ≤
        budget := by
      rw [hlen_i]
      have hc : (aliceStep i.1 i.isLt x (fun j => y ⟨j.1, by omega⟩)).2.1.card ≤ p_v :=
        le_trans (Finset.card_le_card hsub_i) hle
      have hi_le : i.1 + 1 ≤ k := i.isLt
      dsimp only [budget]; nlinarith
    have htrans_eq : P.trans i x (fun j => y ⟨j.1, by omega⟩) =
        encodeStages (aliceStep i.1 i.isLt x (fun j => y ⟨j.1, by omega⟩)).2.2 :=
      List.take_of_length_le hnotrunc
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint ((D.step (qOp (y i))).runProbes
        (aliceStep i.1 i.isLt x (fun j => y ⟨j.1, by omega⟩)).1)
        (PA \ (aliceStep i.1 i.isLt x (fun j => y ⟨j.1, by omega⟩)).2.1) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hag_q := (D.step (qOp (y i))).agree_of_disjoint
      (aliceStep i.1 i.isLt x (fun j => y ⟨j.1, by omega⟩)).1
      (bobReplay i.1 i.isLt (fun j => y ⟨j.1, by omega⟩)
        (encodeStages (aliceStep i.1 i.isLt x (fun j => y ⟨j.1, by omega⟩)).2.2)).1
      (PA \ (aliceStep i.1 i.isLt x (fun j => y ⟨j.1, by omega⟩)).2.1)
      (fun a ha => (hag_i a ha).symm) hdisj
    apply hneq
    rw [htrans_eq, ← hm_i]
    exact hag_q.1.symm
  -- Step 3: count disagreements `<= sum_i |badWitness i| = |biUnion badWitness| <= |PA cap PB|`
  set Bad := Finset.univ.filter fun i : Fin k =>
    P.bobOut i (fun t => y ⟨t.1, by omega⟩) (P.trans i x (fun t => y ⟨t.1, by omega⟩)) (y i) ≠
      (D.step (qOp (y i))).runOut
        ((D.step (uB i)).runMem (D.runListMem (preOps i.1) mA))
  calc Bad.card
      = ∑ _i ∈ Bad, 1 := by simp
    _ ≤ ∑ i ∈ Bad, (badWitness i).card :=
        Finset.sum_le_sum fun i hi => (hbad_nonempty i (Finset.mem_filter.mp hi).2).card_pos
    _ = (Bad.biUnion badWitness).card :=
        (Finset.card_biUnion (fun i₁ _ i₂ _ hne =>
          hbad_disj (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne)).symm
    _ ≤ (PA ∩ PB).card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => hbad_sub i)

end BitReversalAndSimulation

/-! ## Section 4: Discrete Shannon Entropy, Pruned Azuma (`[AWY18-E4]`), `Lemma 5.5`, `Lemma 5.2`, & `Theorem 1.2` -/

section EntropyAndPrunedAzuma

/-- Base-2 entropy summand `xlog2x p = -p * log_2 p` for `p > 0` and `0` for `p <= 0`. -/
noncomputable def xlog2x (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else -(p * Real.log p / Real.log 2)

/-- `xlog2x p >= 0` for all `p <= 1`. -/
theorem xlog2x_nonneg {p : ℝ} (hp1 : p ≤ 1) : 0 ≤ xlog2x p := by
  unfold xlog2x; split_ifs with h
  · exact le_rfl
  · push Not at h
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogp : Real.log p ≤ 0 := Real.log_nonpos h.le hp1
    have hmul : p * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.le hlogp
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hmul hlog2.le)

/-- Empirical probability `Pr[P | E] = |E.filter P| / |E|` on a finite sample set `E`. -/
noncomputable def empProb {Ω : Type*} (E : Finset Ω) (P : Ω → Prop) [DecidablePred P] : ℝ :=
  ((E.filter P).card : ℝ) / (E.card : ℝ)
/-- Empirical probability is nonnegative. -/
theorem empProb_nonneg {Ω : Type*} (E : Finset Ω) (P : Ω → Prop) [DecidablePred P] :
    0 ≤ empProb E P := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Empirical probability is at most `1`. -/
theorem empProb_le_one {Ω : Type*} (E : Finset Ω) (P : Ω → Prop) [DecidablePred P] :
    empProb E P ≤ 1 := by
  unfold empProb; by_cases hE : E.card = 0
  · simp [hE]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hE)).mpr
      (by exact_mod_cast Finset.card_filter_le E P)
/-- Partition identity: empirical probabilities of fibers `X = a` sum to `1` on nonempty `E`. -/
theorem sum_empProb_eq_one {Ω α : Type*} [DecidableEq Ω] [Fintype α] [DecidableEq α]
    (E : Finset Ω) (hE : E.Nonempty) (X : Ω → α) :
    ∑ a : α, empProb E (fun ω => X ω = a) = 1 := by
  unfold empProb; rw [← Finset.sum_div]
  have hpart : ∑ a : α, (E.filter fun ω => X ω = a).card = E.card := by
    rw [← Finset.card_biUnion (fun a₁ _ a₂ _ hne => Finset.disjoint_left.mpr fun ω h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    congr 1; ext ω; simp
  have hpos : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  rw [← Nat.cast_sum, hpart, div_self hpos.ne']
/-- Discrete Shannon entropy `H(X | E)` in bits over finite sample set `E`. -/
noncomputable def discEntropy {Ω α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset Ω) (X : Ω → α) : ℝ := ∑ a : α, xlog2x (empProb E fun ω => X ω = a)
/-- Discrete conditional Shannon entropy `H(X | Z, E)` in bits over finite sample set `E`. -/
noncomputable def condEntropy {Ω α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] (E : Finset Ω) (X : Ω → α) (Z : Ω → γ) : ℝ :=
  ∑ z : γ, empProb E (fun ω => Z ω = z) * discEntropy (E.filter fun ω => Z ω = z) X
/-- Discrete Shannon entropy is nonnegative. -/
theorem discEntropy_nonneg {Ω α : Type*} [Fintype α] [DecidableEq α] (E : Finset Ω) (X : Ω → α) :
    0 ≤ discEntropy E X := Finset.sum_nonneg fun _ _ => xlog2x_nonneg (empProb_le_one E _)
/-- Discrete conditional Shannon entropy is nonnegative. -/
theorem condEntropy_nonneg {Ω α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] (E : Finset Ω) (X : Ω → α) (Z : Ω → γ) :
    0 ≤ condEntropy E X Z := Finset.sum_nonneg fun _ _ => mul_nonneg (empProb_nonneg E _) (discEntropy_nonneg _ _)
/-- **Maximum Entropy Bound:** `H(X | E) <= log_2 |alpha|` for any nonempty `E` and `Nonempty alpha`. -/
theorem discEntropy_le_log2_card {Ω α : Type*} [DecidableEq Ω] [Fintype α] [Nonempty α] [DecidableEq α]
    (E : Finset Ω) (hE : E.Nonempty) (X : Ω → α) :
    discEntropy E X ≤ Real.log (Fintype.card α : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard_pos : (0 : ℝ) < Fintype.card α := by positivity
  let p : α → ℝ := fun a => empProb E (fun ω => X ω = a)
  let q : α → ℝ := fun _ => (1 : ℝ) / (Fintype.card α : ℝ)
  have hp_sum : ∑ a : α, p a = 1 := sum_empProb_eq_one E hE X
  have hq_sum : ∑ a : α, q a = 1 := by
    simp [q, Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']
  have hkl : ∑ a : α, (if p a ≤ 0 then 0 else p a * Real.log (q a / p a)) ≤ 0 := by
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) (by
      rw [Finset.sum_sub_distrib, hp_sum, hq_sum]; linarith :
      (∑ a : α, (q a - p a)) ≤ 0)
    split_ifs with h
    · have hp0 : p a = 0 := le_antisymm h (empProb_nonneg E _)
      have hq0 : 0 ≤ q a := by dsimp only [q]; positivity
      linarith
    · push Not at h
      have hqpos : 0 < q a := by dsimp only [q]; positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos h)
      have hmul := mul_le_mul_of_nonneg_left hlog h.le
      have hcancel : p a * (q a / p a - 1) = q a - p a := by field_simp [h.ne']
      linarith
  have hrewrite : ∑ a : α, (if p a ≤ 0 then 0 else p a * Real.log (q a / p a)) =
      (discEntropy E X) * Real.log 2 - Real.log (Fintype.card α : ℝ) := by
    have h1 : discEntropy E X * Real.log 2 =
        ∑ a : α, (if p a ≤ 0 then 0 else -(p a * Real.log (p a))) := by
      unfold discEntropy xlog2x; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (if p a ≤ 0 then 0 else -(p a * Real.log (p a) / Real.log 2)) * Real.log 2 = _
      split_ifs with h
      · simp
      · field_simp [hlog2.ne']
    rw [h1, ← mul_one (Real.log (Fintype.card α : ℝ)), ← hp_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · have hp0 : p a = 0 := le_antisymm h (empProb_nonneg E _)
      simp [hp0]
    · push Not at h
      dsimp only [q]
      rw [Real.log_div (by positivity) h.ne', Real.log_div one_ne_zero hcard_pos.ne', Real.log_one]
      ring
  rw [hrewrite] at hkl
  rw [le_div_iff₀ hlog2]; linarith

/-- Conditional entropy is bounded above by `log_2 |alpha|`. -/
theorem condEntropy_le_log2_card {Ω α γ : Type*} [DecidableEq Ω] [Fintype α] [Nonempty α]
    [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (E : Finset Ω) (hE : E.Nonempty) (X : Ω → α) (Z : Ω → γ) :
    condEntropy E X Z ≤ Real.log (Fintype.card α : ℝ) / Real.log 2 := by
  have hle : ∑ z : γ, empProb E (fun ω => Z ω = z) * discEntropy (E.filter fun ω => Z ω = z) X ≤
      ∑ z : γ, empProb E (fun ω => Z ω = z) * (Real.log (Fintype.card α : ℝ) / Real.log 2) := by
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hne : (E.filter fun ω => Z ω = z).Nonempty
    · exact mul_le_mul_of_nonneg_left (discEntropy_le_log2_card _ hne X) (empProb_nonneg E _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hp0 : empProb E (fun ω => Z ω = z) = 0 := by unfold empProb; simp [hne]
      simp [hp0]
  refine le_trans hle ?_
  rw [← Finset.sum_mul, sum_empProb_eq_one E hE Z, one_mul]

/-- **Chain Rule for Discrete Entropy:** `H(X, Z | E) = H(Z | E) + H(X | Z, E)`. -/
theorem discEntropy_chain_rule {Ω α γ : Type*} [DecidableEq Ω] [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] (E : Finset Ω) (X : Ω → α) (Z : Ω → γ) :
    discEntropy E (fun ω => (X ω, Z ω)) = discEntropy E Z + condEntropy E X Z := by
  unfold discEntropy condEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  set Ez := E.filter fun ω => Z ω = z
  set pz := empProb E (fun ω => Z ω = z)
  have hfib_prob : ∀ a : α,
      empProb E (fun ω => (X ω, Z ω) = (a, z)) = pz * empProb Ez (fun ω => X ω = a) := fun a => by
    dsimp only [pz, Ez]; unfold empProb
    have hfilt : E.filter (fun ω => (X ω, Z ω) = (a, z)) =
        (E.filter fun ω => Z ω = z).filter (fun ω => X ω = a) := by
      ext ω; simp only [Finset.mem_filter, Prod.mk.injEq]; tauto
    rw [hfilt]
    by_cases hEz : (E.filter fun ω => Z ω = z).card = 0
    · have hsub : ((E.filter fun ω => Z ω = z).filter fun ω => X ω = a).card = 0 :=
        Nat.eq_zero_of_le_zero (hEz ▸ Finset.card_filter_le _ _)
      simp [hEz, hsub]
    · have hEzR : ((E.filter fun ω => Z ω = z).card : ℝ) ≠ 0 := by exact_mod_cast hEz
      field_simp [hEzR]
  by_cases hEz0 : Ez.card = 0
  · have hpz0 : pz = 0 := by unfold pz empProb; simp [Ez, hEz0]
    have hall0 : ∀ a : α, empProb E (fun ω => (X ω, Z ω) = (a, z)) = 0 := fun a => by
      rw [hfib_prob a, hpz0, zero_mul]
    simp only [hall0, hpz0, xlog2x, le_rfl, ↓reduceIte, Finset.sum_const_zero, zero_mul, add_zero]
  · have hEz_ne : Ez.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hEz0)
    have hE_ne : E.Nonempty := hEz_ne.mono (Finset.filter_subset _ _)
    have hpz_pos : 0 < pz := div_pos (by exact_mod_cast hEz_ne.card_pos) (by exact_mod_cast hE_ne.card_pos)
    have hsum_pa : ∑ a : α, empProb Ez (fun ω => X ω = a) = 1 := sum_empProb_eq_one Ez hEz_ne X
    have hterm : ∀ a : α, xlog2x (empProb E fun ω => (X ω, Z ω) = (a, z)) =
        empProb Ez (fun ω => X ω = a) * xlog2x pz +
          pz * xlog2x (empProb Ez fun ω => X ω = a) := fun a => by
      rw [hfib_prob a]; set pa := empProb Ez (fun ω => X ω = a)
      by_cases hpa : pa ≤ 0
      · have hpa0 : pa = 0 := le_antisymm hpa (empProb_nonneg Ez _)
        simp [hpa0, xlog2x]
      · push Not at hpa
        have hmul_pos : 0 < pz * pa := mul_pos hpz_pos hpa
        have hnot1 : ¬ (pz * pa ≤ 0) := not_le.mpr hmul_pos
        have hnot2 : ¬ (pz ≤ 0) := not_le.mpr hpz_pos
        have hnot3 : ¬ (pa ≤ 0) := not_le.mpr hpa
        simp only [xlog2x, hnot1, hnot2, hnot3, ↓reduceIte, Real.log_mul hpz_pos.ne' hpa.ne']
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_pa, one_mul, ← Finset.mul_sum]; rfl

/-- **Subadditivity of Discrete Entropy:** `H(X, Z | E) <= H(X | E) + H(Z | E)`. -/
theorem discEntropy_pair_le {Ω α γ : Type*} [DecidableEq Ω] [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] (E : Finset Ω) (X : Ω → α) (Z : Ω → γ) :
    discEntropy E (fun ω => (X ω, Z ω)) ≤ discEntropy E X + discEntropy E Z := by
  by_cases hE : E.Nonempty
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let p : α × γ → ℝ := fun az => empProb E (fun ω => (X ω, Z ω) = az)
    let q : α × γ → ℝ := fun az => empProb E (fun ω => X ω = az.1) * empProb E (fun ω => Z ω = az.2)
    have hp_sum : ∑ az : α × γ, p az = 1 := sum_empProb_eq_one E hE (fun ω => (X ω, Z ω))
    have hq_sum : ∑ az : α × γ, q az = 1 := by
      dsimp only [q]; rw [Fintype.sum_prod_type]
      have hinner : ∀ a : α, ∑ z : γ, empProb E (fun ω => X ω = a) * empProb E (fun ω => Z ω = z) =
          empProb E (fun ω => X ω = a) := fun a => by
        rw [← Finset.mul_sum, sum_empProb_eq_one E hE Z, mul_one]
      simp_rw [hinner]; exact sum_empProb_eq_one E hE X
    have hmargX : ∀ a : α, ∑ z : γ, p (a, z) = empProb E (fun ω => X ω = a) := fun a => by
      dsimp only [p]; unfold empProb; rw [← Finset.sum_div, ← Nat.cast_sum]
      congr 2
      rw [← Finset.card_biUnion (fun z₁ _ z₂ _ hne => Finset.disjoint_left.mpr fun ω h1 h2 => by
        have e1 := (Prod.mk.inj (Finset.mem_filter.mp h1).2).2
        have e2 := (Prod.mk.inj (Finset.mem_filter.mp h2).2).2
        exact hne (e1.symm.trans e2))]
      congr 1; ext ω; simp [Prod.mk.injEq]
    have hmargZ : ∀ z : γ, ∑ a : α, p (a, z) = empProb E (fun ω => Z ω = z) := fun z => by
      dsimp only [p]; unfold empProb; rw [← Finset.sum_div, ← Nat.cast_sum]
      congr 2
      rw [← Finset.card_biUnion (fun a₁ _ a₂ _ hne => Finset.disjoint_left.mpr fun ω h1 h2 => by
        have e1 := (Prod.mk.inj (Finset.mem_filter.mp h1).2).1
        have e2 := (Prod.mk.inj (Finset.mem_filter.mp h2).2).1
        exact hne (e1.symm.trans e2))]
      congr 1; ext ω; simp [Prod.mk.injEq]
    have hpos_marg : ∀ az : α × γ, 0 < p az →
        0 < empProb E (fun ω => X ω = az.1) ∧ 0 < empProb E (fun ω => Z ω = az.2) := fun az h => by
      have hcard_pos : 0 < (E.filter fun ω => (X ω, Z ω) = az).card := by
        by_contra hc; push Not at hc
        have h0 : p az = 0 := by unfold p empProb; simp [Nat.eq_zero_of_le_zero hc]
        linarith
      rcases Finset.card_pos.mp hcard_pos with ⟨ω₀, hω₀⟩
      have hω₀' := Finset.mem_filter.mp hω₀
      have hcx : 0 < (E.filter fun ω => X ω = az.1).card :=
        Finset.card_pos.mpr ⟨ω₀, Finset.mem_filter.mpr ⟨hω₀'.1, (Prod.mk.inj hω₀'.2).1⟩⟩
      have hcz : 0 < (E.filter fun ω => Z ω = az.2).card :=
        Finset.card_pos.mpr ⟨ω₀, Finset.mem_filter.mpr ⟨hω₀'.1, (Prod.mk.inj hω₀'.2).2⟩⟩
      exact ⟨div_pos (by exact_mod_cast hcx) (by exact_mod_cast hE.card_pos),
        div_pos (by exact_mod_cast hcz) (by exact_mod_cast hE.card_pos)⟩
    have hkl : ∑ az : α × γ, (if p az ≤ 0 then 0 else p az * Real.log (q az / p az)) ≤ 0 := by
      refine le_trans (Finset.sum_le_sum fun az _ => ?_) (by
        rw [Finset.sum_sub_distrib, hp_sum, hq_sum]; linarith :
        (∑ az : α × γ, (q az - p az)) ≤ 0)
      split_ifs with h
      · have hp0 : p az = 0 := le_antisymm h (empProb_nonneg E _)
        have hq0 : 0 ≤ q az := mul_nonneg (empProb_nonneg E _) (empProb_nonneg E _)
        linarith
      · push Not at h
        rcases hpos_marg az h with ⟨hpx, hpz⟩
        have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hpx hpz) h)
        have hmul := mul_le_mul_of_nonneg_left hlog h.le
        have hcancel : p az * (q az / p az - 1) = q az - p az := by field_simp [h.ne']
        linarith
    have hrew : ∑ az : α × γ, (if p az ≤ 0 then 0 else p az * Real.log (q az / p az)) =
        (discEntropy E (fun ω => (X ω, Z ω)) - discEntropy E X - discEntropy E Z) * Real.log 2 := by
      have hL : (discEntropy E (fun ω => (X ω, Z ω))) * Real.log 2 =
          ∑ az : α × γ, (if p az ≤ 0 then 0 else -(p az * Real.log (p az))) := by
        unfold discEntropy xlog2x; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun az _ => ?_
        change (if p az ≤ 0 then 0 else -(p az * Real.log (p az) / Real.log 2)) * Real.log 2 = _
        split_ifs with h
        · simp
        · field_simp [hlog2.ne']
      have hX : discEntropy E X * Real.log 2 =
          ∑ az : α × γ, (if p az ≤ 0 then 0 else -(p az * Real.log (empProb E fun ω => X ω = az.1))) := by
        rw [Fintype.sum_prod_type]; unfold discEntropy xlog2x; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hpx : empProb E (fun ω => X ω = a) ≤ 0
        · have hpx0 : empProb E (fun ω => X ω = a) = 0 := le_antisymm hpx (empProb_nonneg E _)
          have hp0 : ∀ z : γ, p (a, z) = 0 := fun z => by
            have hle := Finset.single_le_sum (f := fun z' : γ => p (a, z'))
              (fun _ _ => empProb_nonneg E _) (Finset.mem_univ z)
            rw [hmargX a, hpx0] at hle; exact le_antisymm hle (empProb_nonneg E _)
          simp [hpx, hp0]
        · have hterms : ∀ z : γ,
              (if p (a, z) ≤ 0 then 0 else -(p (a, z) * Real.log (empProb E fun ω => X ω = a))) =
              -(p (a, z) * Real.log (empProb E fun ω => X ω = a)) := fun z => by
            split_ifs with h
            · have hp0 : p (a, z) = 0 := le_antisymm h (empProb_nonneg E _)
              simp [hp0]
            · rfl
          simp_rw [hterms, Finset.sum_neg_distrib, ← Finset.sum_mul, hmargX a]
          simp only [hpx, ↓reduceIte]; field_simp [hlog2.ne']
      have hZ : discEntropy E Z * Real.log 2 =
          ∑ az : α × γ, (if p az ≤ 0 then 0 else -(p az * Real.log (empProb E fun ω => Z ω = az.2))) := by
        rw [Fintype.sum_prod_type_right]; unfold discEntropy xlog2x; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hpz : empProb E (fun ω => Z ω = z) ≤ 0
        · have hpz0 : empProb E (fun ω => Z ω = z) = 0 := le_antisymm hpz (empProb_nonneg E _)
          have hp0 : ∀ a : α, p (a, z) = 0 := fun a => by
            have hle := Finset.single_le_sum (f := fun a' : α => p (a', z))
              (fun _ _ => empProb_nonneg E _) (Finset.mem_univ a)
            rw [hmargZ z, hpz0] at hle; exact le_antisymm hle (empProb_nonneg E _)
          simp [hpz, hp0]
        · have hterms : ∀ a : α,
              (if p (a, z) ≤ 0 then 0 else -(p (a, z) * Real.log (empProb E fun ω => Z ω = z))) =
              -(p (a, z) * Real.log (empProb E fun ω => Z ω = z)) := fun a => by
            split_ifs with h
            · have hp0 : p (a, z) = 0 := le_antisymm h (empProb_nonneg E _)
              simp [hp0]
            · rfl
          simp_rw [hterms, Finset.sum_neg_distrib, ← Finset.sum_mul, hmargZ z]
          simp only [hpz, ↓reduceIte]; field_simp [hlog2.ne']
      rw [sub_mul, sub_mul, hL, hX, hZ, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun az _ => ?_
      split_ifs with h
      · simp
      · push Not at h
        rcases hpos_marg az h with ⟨hpx, hpz⟩
        dsimp only [q]
        rw [Real.log_div (mul_pos hpx hpz).ne' h.ne', Real.log_mul hpx.ne' hpz.ne']
        ring
    rw [hrew] at hkl
    have : discEntropy E (fun ω => (X ω, Z ω)) - discEntropy E X - discEntropy E Z ≤ 0 :=
      nonpos_of_mul_nonpos_left hkl hlog2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    simp [hE, discEntropy, empProb, xlog2x]

/-- Conditional subadditivity: `H(X, Y | W, E) <= H(X | W, E) + H(Y | W, E)`. -/
theorem condEntropy_pair_le {Ω α β γ : Type*} [DecidableEq Ω] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (E : Finset Ω) (X : Ω → α) (Y : Ω → β) (W : Ω → γ) :
    condEntropy E (fun ω => (X ω, Y ω)) W ≤ condEntropy E X W + condEntropy E Y W := by
  unfold condEntropy; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (discEntropy_pair_le _ X Y) (empProb_nonneg E _)

/-- Monotonicity under deterministic functions: if `Y w1 = Y w2 -> X w1 = X w2` on `E`,
then `H(X | E) <= H(Y | E)`. -/
theorem discEntropy_le_of_det {Ω α β : Type*} [DecidableEq Ω] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (E : Finset Ω) (X : Ω → α) (Y : Ω → β)
    (hdet : ∀ ω₁ ∈ E, ∀ ω₂ ∈ E, Y ω₁ = Y ω₂ → X ω₁ = X ω₂) :
    discEntropy E X ≤ discEntropy E Y := by
  have h1 := discEntropy_chain_rule E X Y
  have h2 := discEntropy_chain_rule E Y X
  have hswap : discEntropy E (fun ω => (X ω, Y ω)) = discEntropy E (fun ω => (Y ω, X ω)) := by
    unfold discEntropy
    refine Fintype.sum_equiv (Equiv.prodComm α β) _ _ fun p => ?_
    congr 1; unfold empProb; congr 3; ext ω
    simp only [Finset.mem_filter, Equiv.prodComm_apply, Prod.ext_iff, Prod.fst_swap, Prod.snd_swap]
    tauto
  have hcond0 : condEntropy E X Y = 0 := by
    unfold condEntropy
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hne : (E.filter fun ω => Y ω = y).Nonempty
    · rcases hne with ⟨ω₀, hω₀⟩
      have hω₀' := Finset.mem_filter.mp hω₀
      have hH0 : discEntropy (E.filter fun ω => Y ω = y) X = 0 := by
        unfold discEntropy
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : a = X ω₀
        · subst ha
          have hfilt : (E.filter fun ω => Y ω = y).filter (fun ω => X ω = X ω₀) =
              E.filter fun ω => Y ω = y := by
            ext ω; simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hω; exact hdet ω hω.1 ω₀ hω₀'.1 (hω.2.trans hω₀'.2.symm)
          have hp1 : empProb (E.filter fun ω => Y ω = y) (fun ω => X ω = X ω₀) = 1 := by
            unfold empProb; rw [hfilt, div_self (by exact_mod_cast (Finset.card_pos.mpr ⟨ω₀, hω₀⟩).ne')]
          rw [hp1]; unfold xlog2x; simp
        · have hemp : (E.filter fun ω => Y ω = y).filter (fun ω => X ω = a) = ∅ := by
            ext ω; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hω hxa; exact ha (hxa.symm.trans (hdet ω hω.1 ω₀ hω₀'.1 (hω.2.trans hω₀'.2.symm)))
          have hp0 : empProb (E.filter fun ω => Y ω = y) (fun ω => X ω = a) = 0 := by
            unfold empProb; simp [hemp]
          rw [hp0]; unfold xlog2x; simp
      rw [hH0, mul_zero]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hp0 : empProb E (fun ω => Y ω = y) = 0 := by unfold empProb; simp [hne]
      rw [hp0, zero_mul]
  have hnn := condEntropy_nonneg E Y X
  linarith

/-- Conditional monotonicity under deterministic functions. -/
theorem condEntropy_le_of_det {Ω α β γ : Type*} [DecidableEq Ω] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (E : Finset Ω) (X : Ω → α) (Y : Ω → β) (W : Ω → γ)
    (hdet : ∀ ω₁ ∈ E, ∀ ω₂ ∈ E, W ω₁ = W ω₂ → Y ω₁ = Y ω₂ → X ω₁ = X ω₂) :
    condEntropy E X W ≤ condEntropy E Y W := by
  unfold condEntropy
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
    (discEntropy_le_of_det _ X Y fun ω₁ h1 ω₂ h2 hy =>
      hdet ω₁ (Finset.mem_filter.mp h1).1 ω₂ (Finset.mem_filter.mp h2).1
        ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hy)
    (empProb_nonneg E _)

/-- Conditional subadditivity for finite `Fin m`-tuples of random variables (`eqs. (6)-(7)`). -/
theorem condEntropy_fin_tuple_le {Ω α γ : Type*} [DecidableEq Ω] [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] (E : Finset Ω) (W : Ω → γ) :
    ∀ (m : ℕ) (f : Fin m → Ω → α),
      condEntropy E (fun ω i => f i ω) W ≤ ∑ i : Fin m, condEntropy E (f i) W
  | 0, f => by
    have h0 : condEntropy E (fun ω (i : Fin 0) => f i ω) W = 0 := by
      unfold condEntropy
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hne : (E.filter fun ω => W ω = w).Nonempty
      · have hH : discEntropy (E.filter fun ω => W ω = w) (fun ω (i : Fin 0) => f i ω) = 0 := by
          unfold discEntropy
          have hu : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
            ext g; simp [funext_iff]
          rw [hu, Finset.sum_singleton]
          have hfeq : ∀ ω, (fun i : Fin 0 => f i ω) = Fin.elim0 := fun _ => funext fun i => Fin.elim0 i
          have hp1 : empProb (E.filter fun ω => W ω = w)
              (fun ω => (fun i : Fin 0 => f i ω) = Fin.elim0) = 1 := by
            unfold empProb
            simp [hfeq, (by exact_mod_cast hne.card_pos.ne' : ((E.filter fun ω => W ω = w).card : ℝ) ≠ 0)]
          rw [hp1]; unfold xlog2x; simp
        rw [hH, mul_zero]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hp0 : empProb E (fun ω => W ω = w) = 0 := by unfold empProb; simp [hne]
        rw [hp0, zero_mul]
    rw [h0, Fin.sum_univ_zero]
  | m + 1, f => by
    have hdet : condEntropy E (fun ω (i : Fin (m + 1)) => f i ω) W ≤
        condEntropy E (fun ω => (f 0 ω, fun j : Fin m => f (Fin.succ j) ω)) W :=
      condEntropy_le_of_det E _ _ W fun ω₁ _ ω₂ _ _ heq => funext fun i => by
        refine Fin.cases ?_ ?_ i
        · exact (Prod.mk.inj heq).1
        · intro j; exact congrFun (Prod.mk.inj heq).2 j
    have hpair := condEntropy_pair_le E (f 0) (fun ω (j : Fin m) => f (Fin.succ j) ω) W
    have ih := condEntropy_fin_tuple_le E W m (fun (j : Fin m) => f (Fin.succ j))
    rw [Fin.sum_univ_succ]
    linarith

/-- **Conditional Entropy Subtraction (`Lemma 5.5` eq. `(10)`):**
`H(X | W, E) - H(M | W, E) <= H(X | (W, M), E)`. -/
theorem condEntropy_chain_sub {Ω α β γ : Type*} [DecidableEq Ω] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (E : Finset Ω) (X : Ω → α) (M : Ω → β) (W : Ω → γ) :
    condEntropy E X W - condEntropy E M W ≤ condEntropy E X (fun ω => (W ω, M ω)) := by
  have h1 : condEntropy E (fun ω => (X ω, M ω)) W =
      condEntropy E M W + condEntropy E X (fun ω => (W ω, M ω)) := by
    unfold condEntropy
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    set Ew := E.filter fun ω => W ω = w
    rw [discEntropy_chain_rule Ew X M, mul_add]
    congr 1; unfold condEntropy; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc]
    have hfilt : E.filter (fun ω => (W ω, M ω) = (w, m)) = Ew.filter (fun ω => M ω = m) := by
      ext ω; simp only [Ew, Finset.mem_filter, Prod.mk.injEq]; tauto
    have hmul : empProb E (fun ω => W ω = w) * empProb Ew (fun ω => M ω = m) =
        empProb E (fun ω => (W ω, M ω) = (w, m)) := by
      unfold empProb; rw [hfilt]; dsimp only [Ew]
      by_cases hEw : (E.filter fun ω => W ω = w).card = 0
      · have hsub : ((E.filter fun ω => W ω = w).filter fun ω => M ω = m).card = 0 :=
          Nat.eq_zero_of_le_zero (hEw ▸ Finset.card_filter_le _ _)
        simp [hEw, hsub]
      · have hEwR : ((E.filter fun ω => W ω = w).card : ℝ) ≠ 0 := by exact_mod_cast hEw
        field_simp [hEwR]
    rw [hmul, hfilt]
  have h2 : condEntropy E X W ≤ condEntropy E (fun ω => (X ω, M ω)) W :=
    condEntropy_le_of_det E X (fun ω => (X ω, M ω)) W fun _ _ _ _ _ heq => (Prod.mk.inj heq).1
  linarith

/-- **Uniform Product Conditioning Inequality (`Lemma 5.5` eq. `(12)`):**
For any nonempty event `E subset Omega1 x Omega2`,
`log_2 (|E| / |Omega2|) <= condEntropy E Prod.fst Prod.snd`. -/
theorem condEntropy_unif_event_ge {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [DecidableEq Ω₁]
    [Fintype Ω₂] [DecidableEq Ω₂] [Nonempty Ω₂] (E : Finset (Ω₁ × Ω₂)) (hE : E.Nonempty) :
    Real.log ((E.card : ℝ) / (Fintype.card Ω₂ : ℝ)) / Real.log 2 ≤
      condEntropy E Prod.fst Prod.snd := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE_pos : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have h2_pos : (0 : ℝ) < Fintype.card Ω₂ := by positivity
  -- On each nonempty fiber `Ez`, `Prod.fst` is injective so `discEntropy Ez Prod.fst = log_2 |Ez|`
  have hfib_ent : ∀ z : Ω₂, (E.filter fun ω => ω.2 = z).Nonempty →
      discEntropy (E.filter fun ω => ω.2 = z) Prod.fst =
        Real.log ((E.filter fun ω => ω.2 = z).card : ℝ) / Real.log 2 := fun z hz => by
    set Ez := E.filter fun ω => ω.2 = z
    have hc_pos : (0 : ℝ) < Ez.card := by exact_mod_cast hz.card_pos
    unfold discEntropy
    have hterm : ∀ x : Ω₁, xlog2x (empProb Ez fun ω => ω.1 = x) =
        if (x, z) ∈ E then (1 / (Ez.card : ℝ)) * (Real.log (Ez.card : ℝ) / Real.log 2) else 0 := fun x => by
      by_cases hmem : (x, z) ∈ E
      · have hfilt : Ez.filter (fun ω => ω.1 = x) = {(x, z)} := by
          ext ⟨x', z'⟩; simp only [Ez, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨_, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨⟨hmem, rfl⟩, rfl⟩
        have hp : empProb Ez (fun ω => ω.1 = x) = 1 / (Ez.card : ℝ) := by
          unfold empProb; rw [hfilt, Finset.card_singleton, Nat.cast_one]
        have hpos : ¬ (1 / (Ez.card : ℝ) ≤ 0) := not_le.mpr (by positivity)
        simp only [hmem, ↓reduceIte, hp, xlog2x, hpos, Real.log_div one_ne_zero hc_pos.ne', Real.log_one]
        ring
      · have hemp : Ez.filter (fun ω => ω.1 = x) = ∅ := by
          ext ⟨x', z'⟩; simp only [Ez, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨hE', rfl⟩ rfl; exact hmem hE'
        have hp : empProb Ez (fun ω => ω.1 = x) = 0 := by unfold empProb; simp [hemp]
        simp only [hmem, ↓reduceIte, hp, xlog2x, le_rfl]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : (Finset.univ.filter fun x : Ω₁ => (x, z) ∈ E).card = Ez.card :=
      Finset.card_bij (fun x _ => (x, z))
        (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
        (fun _ _ _ _ h => (Prod.mk.inj h).1)
        (fun ⟨x', z'⟩ h => ⟨x', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp h).2 ▸ (Finset.mem_filter.mp h).1⟩,
          Prod.ext rfl (Finset.mem_filter.mp h).2.symm⟩)
    rw [hcard_eq]; field_simp [hc_pos.ne']
  -- Combine via `log t <= t - 1`
  have hsum_Ez : ∑ z : Ω₂, ((E.filter fun ω => ω.2 = z).card : ℝ) = (E.card : ℝ) := by
    have h1 := sum_empProb_eq_one E hE Prod.snd
    unfold empProb at h1; rw [← Finset.sum_div, div_eq_one_iff_eq hE_pos.ne'] at h1; exact h1
  have hdiff_le : Real.log ((E.card : ℝ) / (Fintype.card Ω₂ : ℝ)) -
      condEntropy E Prod.fst Prod.snd * Real.log 2 ≤ 0 := by
    have hR : condEntropy E Prod.fst Prod.snd * Real.log 2 =
        ∑ z : Ω₂, (if (E.filter fun ω => ω.2 = z).card = 0 then 0
          else ((E.filter fun ω => ω.2 = z).card : ℝ) / (E.card : ℝ) *
            Real.log ((E.filter fun ω => ω.2 = z).card : ℝ)) := by
      unfold condEntropy; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hc : (E.filter fun ω => ω.2 = z).card = 0
      · simp [hc, empProb]
      · simp only [hc, ↓reduceIte]
        rw [hfib_ent z (Finset.card_pos.mp (Nat.pos_of_ne_zero hc))]
        unfold empProb; field_simp [hlog2.ne']
    have hL : Real.log ((E.card : ℝ) / (Fintype.card Ω₂ : ℝ)) =
        ∑ z : Ω₂, (if (E.filter fun ω => ω.2 = z).card = 0 then 0
          else ((E.filter fun ω => ω.2 = z).card : ℝ) / (E.card : ℝ) *
            Real.log ((E.card : ℝ) / (Fintype.card Ω₂ : ℝ))) := by
      have hite : ∀ z : Ω₂,
          (if (E.filter fun ω => ω.2 = z).card = 0 then 0
            else ((E.filter fun ω => ω.2 = z).card : ℝ) / (E.card : ℝ) *
              Real.log ((E.card : ℝ) / (Fintype.card Ω₂ : ℝ))) =
          ((E.filter fun ω => ω.2 = z).card : ℝ) / (E.card : ℝ) *
            Real.log ((E.card : ℝ) / (Fintype.card Ω₂ : ℝ)) := fun z => by
        split_ifs with hc
        · simp [hc]
        · rfl
      simp_rw [hite, ← Finset.sum_mul, ← Finset.sum_div, hsum_Ez, div_self hE_pos.ne', one_mul]
    rw [hL, hR, ← Finset.sum_sub_distrib]
    calc ∑ z : Ω₂, ((if (E.filter fun ω => ω.2 = z).card = 0 then 0
            else ((E.filter fun ω => ω.2 = z).card : ℝ) / (E.card : ℝ) *
              Real.log ((E.card : ℝ) / (Fintype.card Ω₂ : ℝ))) -
            (if (E.filter fun ω => ω.2 = z).card = 0 then 0
            else ((E.filter fun ω => ω.2 = z).card : ℝ) / (E.card : ℝ) *
              Real.log ((E.filter fun ω => ω.2 = z).card : ℝ)))
        ≤ ∑ z : Ω₂, ((1 : ℝ) / (Fintype.card Ω₂ : ℝ) -
            ((E.filter fun ω => ω.2 = z).card : ℝ) / (E.card : ℝ)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          split_ifs with hc
          · rw [hc]; simp only [Nat.cast_zero, zero_div, sub_zero]; positivity
          · set cz : ℝ := ((E.filter fun ω => ω.2 = z).card : ℝ)
            have hcz_pos : 0 < cz := by dsimp only [cz]; exact_mod_cast Nat.pos_of_ne_zero hc
            have harg : 0 < ((E.card : ℝ) / (Fintype.card Ω₂ : ℝ)) / cz :=
              div_pos (div_pos hE_pos h2_pos) hcz_pos
            have hlog := Real.log_le_sub_one_of_pos harg
            rw [Real.log_div (div_pos hE_pos h2_pos).ne' hcz_pos.ne'] at hlog
            have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hcz_pos.le hE_pos.le)
            have hsimp : cz / (E.card : ℝ) * (((E.card : ℝ) / (Fintype.card Ω₂ : ℝ)) / cz - 1) =
                1 / (Fintype.card Ω₂ : ℝ) - cz / (E.card : ℝ) := by
              have hE' := hE_pos.ne'; have hcz' := hcz_pos.ne'; have h2' := h2_pos.ne'
              clear harg hlog hmul hfib_ent hsum_Ez hR hL
              generalize (E.card : ℝ) = e at hE' ⊢
              generalize (Fintype.card Ω₂ : ℝ) = n2 at h2' ⊢
              generalize cz = c at hcz' ⊢
              field_simp [hE', hcz', h2']
            linarith
      _ = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.sum_div, hsum_Ez, div_self hE_pos.ne']
          field_simp [h2_pos.ne']; ring
  rw [div_le_iff₀ hlog2]; linarith

/-- Binary Shannon entropy `h_2(p) = xlog2x p + xlog2x (1 - p)` in bits. -/
noncomputable def binEntropy (p : ℝ) : ℝ := xlog2x p + xlog2x (1 - p)

/-- Elementary zero-`MeasureTheory` derivative `d/dx exp(x) = exp(x)` from `1 + t <= exp t`. -/
private theorem real_hasDerivAt_exp (x : ℝ) : HasDerivAt Real.exp (Real.exp x) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε; have hex : 0 < Real.exp x := Real.exp_pos x
  refine ⟨min (1 / 2) (ε / (4 * Real.exp x)), lt_min (by norm_num) (by positivity), fun t ht htd => ?_⟩
  have ht0 : t ≠ 0 := ht; rw [Real.dist_eq, sub_zero] at htd; rw [Real.dist_eq, smul_eq_mul]
  have ht_h : |t| < 1 / 2 := lt_of_lt_of_le htd (min_le_left _ _)
  have ht_e : |t| < ε / (4 * Real.exp x) := lt_of_lt_of_le htd (min_le_right _ _)
  have h1mt : 1 / 2 < 1 - t := by linarith [(abs_lt.mp ht_h).2]
  have hprod : (1 - t) * Real.exp t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-t)] : 1 - t ≤ Real.exp (-t))
      (Real.exp_pos t).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hnn : 0 ≤ Real.exp t - 1 - t := by linarith [Real.add_one_le_exp t]
  have hub : Real.exp t - 1 - t ≤ 2 * t ^ 2 := by nlinarith
  have heq : t⁻¹ * (Real.exp (x + t) - Real.exp x) - Real.exp x = Real.exp x * ((Real.exp t - 1 - t) / t) := by
    rw [Real.exp_add]; field_simp [ht0]
  rw [heq, abs_mul, abs_div, abs_of_pos hex, abs_of_nonneg hnn]
  have hq : (Real.exp t - 1 - t) / |t| ≤ 2 * |t| := by
    rw [div_le_iff₀ (abs_pos.mpr ht0), mul_assoc, ← sq, sq_abs]; exact hub
  have he4 : |t| * (4 * Real.exp x) < ε := (lt_div_iff₀ (by positivity)).mp ht_e
  nlinarith
/-- Elementary zero-`MeasureTheory` derivative `d/dx (x^-1) = -x^-2` on `(0, infty)`. -/
private theorem real_hasDerivAt_inv {y : ℝ} (hy : 0 < y) : HasDerivAt (fun z : ℝ => z⁻¹) (-(y ^ 2)⁻¹) y := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε; refine ⟨min (y / 2) (ε * y ^ 3 / 2), lt_min (by positivity) (by positivity), fun t ht htd => ?_⟩
  have ht0 : t ≠ 0 := ht; rw [Real.dist_eq, sub_zero] at htd; rw [Real.dist_eq, smul_eq_mul]
  have ht_h : |t| < y / 2 := lt_of_lt_of_le htd (min_le_left _ _)
  have ht_e : |t| < ε * y ^ 3 / 2 := lt_of_lt_of_le htd (min_le_right _ _)
  have hyt : y / 2 < y + t := by linarith [(abs_lt.mp ht_h).1]
  have hyt_pos : 0 < y + t := by linarith
  have heq : t⁻¹ * ((y + t)⁻¹ - y⁻¹) - -(y ^ 2)⁻¹ = t / (y ^ 2 * (y + t)) := by
    field_simp [ht0, hy.ne', hyt_pos.ne']; ring
  rw [heq, abs_div, abs_of_pos (by positivity : 0 < y ^ 2 * (y + t)), div_lt_iff₀ (by positivity)]
  have h3 : y ^ 3 / 2 < y ^ 2 * (y + t) := by nlinarith [sq_pos_of_pos hy]
  nlinarith
/-- Elementary zero-`MeasureTheory` derivative `d/dx log(x) = x^-1` on `(0, infty)`. -/
private theorem real_hasDerivAt_log {x : ℝ} (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (x / 2) (ε * x ^ 2 / 4), lt_min (by positivity) (by positivity), fun t ht htd => ?_⟩
  have ht0 : t ≠ 0 := ht; rw [Real.dist_eq, sub_zero] at htd; rw [Real.dist_eq, smul_eq_mul]
  have ht_h : |t| < x / 2 := lt_of_lt_of_le htd (min_le_left _ _)
  have ht_e : |t| < ε * x ^ 2 / 4 := lt_of_lt_of_le htd (min_le_right _ _)
  let u := t / x
  have h1u_gt : 1 / 2 < 1 + u := by
    have : -(x / 2) < t := by linarith [(abs_lt.mp ht_h).1]
    have hlt : -(1 / 2 : ℝ) < u := (lt_div_iff₀ hx).mpr (by linarith)
    linarith
  have h1u_pos : 0 < 1 + u := by linarith
  have hxt : x + t = x * (1 + u) := by dsimp only [u]; field_simp [hx.ne']
  have hlog_eq : Real.log (x + t) - Real.log x = Real.log (1 + u) := by
    rw [hxt, Real.log_mul hx.ne' h1u_pos.ne']; ring
  have hub_l : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u_pos]
  have hlb_l : u / (1 + u) ≤ Real.log (1 + u) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos); rw [Real.log_inv] at h1
    have h2 : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp [h1u_pos.ne']; ring
    linarith
  have hnn : 0 ≤ u - Real.log (1 + u) := by linarith
  have hub : u - Real.log (1 + u) ≤ 2 * u ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith : u - Real.log (1 + u) ≤ u - u / (1 + u)) h1u_pos.le
    have hsimp : (1 + u) * (u - u / (1 + u)) = u ^ 2 := by field_simp [h1u_pos.ne']; ring
    rw [hsimp] at hmul; nlinarith
  have heq : t⁻¹ * (Real.log (x + t) - Real.log x) - x⁻¹ = -((u - Real.log (1 + u)) / t) := by
    rw [hlog_eq]; dsimp only [u]; field_simp [ht0, hx.ne']; ring
  rw [heq, abs_neg, abs_div, abs_of_nonneg hnn]
  have hq : (u - Real.log (1 + u)) / |t| ≤ 2 * |t| / x ^ 2 := by
    rw [div_le_iff₀ (abs_pos.mpr ht0)]
    have hu2 : 2 * u ^ 2 = 2 * |t| / x ^ 2 * |t| := by
      dsimp only [u]; rw [div_pow, ← sq_abs t]; field_simp [hx.ne']
    linarith
  have he4 : 2 * |t| / x ^ 2 < ε := by
    rw [div_lt_iff₀ (sq_pos_of_pos hx)]
    have : 0 < ε * x ^ 2 := by positivity
    linarith
  linarith
/-- **Binary Pinsker Inequality (`Lemma 5.5` eq. `(4)`):**
For all `p in [0, 1]`, `(2 / Real.log 2) * (p - 1 / 2) ^ 2 <= 1 - binEntropy p`. -/
theorem binEntropy_one_sub_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (2 / Real.log 2) * (p - 1 / 2) ^ 2 ≤ 1 - binEntropy p := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lb : (2 / 3 : ℝ) < Real.log 2 := log_two_bounds.1
  -- Reduce to `p in [1 / 2, 1]` by symmetry `binEntropy (1 - p) = binEntropy p`
  suffices hhalf : ∀ q : ℝ, 1 / 2 ≤ q → q ≤ 1 → 2 * (q - 1 / 2) ^ 2 ≤ (1 - binEntropy q) * Real.log 2 by
    have hmain : 2 * (p - 1 / 2) ^ 2 ≤ (1 - binEntropy p) * Real.log 2 := by
      by_cases hp : 1 / 2 ≤ p
      · exact hhalf p hp hp1
      · have hsym := hhalf (1 - p) (by linarith) (by linarith)
        have hbe : binEntropy (1 - p) = binEntropy p := by unfold binEntropy; rw [sub_sub_cancel, add_comm]
        rw [hbe] at hsym; have hsq : (1 - p - 1 / 2) ^ 2 = (p - 1 / 2) ^ 2 := by ring
        rwa [hsq] at hsym
    rw [div_mul_eq_mul_div, div_le_iff₀ hlog2]; exact hmain
  intro q hq1 hq2
  by_cases hqeq : q = 1
  · subst hqeq; unfold binEntropy xlog2x; simp only [sub_self, le_rfl, ↓reduceIte, add_zero]
    have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [h1, ↓reduceIte, Real.log_one, mul_zero, zero_div, neg_zero, sub_zero, one_mul]; linarith
  have hqlt : q < 1 := lt_of_le_of_ne hq2 hqeq
  let F : ℝ → ℝ := fun x => Real.log 2 + x * Real.log x + (1 - x) * Real.log (1 - x) - 2 * (x - 1 / 2) ^ 2
  let dF : ℝ → ℝ := fun x => Real.log x - Real.log (1 - x) - 4 * (x - 1 / 2)
  have hF_deriv : ∀ x ∈ Set.Ico (1 / 2 : ℝ) 1, HasDerivAt F (dF x) x := fun x hx => by
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (real_hasDerivAt_log hx0)
    have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x :=
      h2.mul ((real_hasDerivAt_log hx1).comp x h2)
    have h4 : HasDerivAt (fun t : ℝ => 2 * (t - 1 / 2) ^ 2) (2 * (2 * (x - 1 / 2) ^ 1 * 1)) x :=
      (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).pow 2).const_mul 2
    exact ((((hasDerivAt_const x (Real.log 2)).add h1).add h3).sub h4).congr_deriv
      (by dsimp only [dF]; field_simp [hx0.ne', hx1.ne']; ring)
  have hdF_deriv : ∀ x ∈ Set.Ico (1 / 2 : ℝ) 1, HasDerivAt dF (1 / x + 1 / (1 - x) - 4) x := fun x hx => by
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    exact (((real_hasDerivAt_log hx0).sub ((real_hasDerivAt_log hx1).comp x h1)).sub
      (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul 4)).congr_deriv
      (by field_simp [hx0.ne', hx1.ne']; ring)
  have hdF_mono : MonotoneOn dF (Set.Ico (1 / 2 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico (1 / 2 : ℝ) 1)
      (fun x hx => (hdF_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hdF_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    have hxI := interior_subset hx; rw [(hdF_deriv x hxI).deriv]
    have hxp : 0 < x := by linarith [hxI.1]
    have hx1p : 0 < 1 - x := by linarith [hxI.2]
    rw [show 1 / x + 1 / (1 - x) - 4 = (1 - 2 * x) ^ 2 / (x * (1 - x)) by field_simp [hxp.ne', hx1p.ne']; ring]
    positivity
  have hF_mono : MonotoneOn F (Set.Ico (1 / 2 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico (1 / 2 : ℝ) 1)
      (fun x hx => (hF_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hF_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    have hxI := interior_subset hx; rw [(hF_deriv x hxI).deriv]
    have hd0 : dF (1 / 2 : ℝ) = 0 := by dsimp only [dF]; norm_num
    rw [← hd0]; exact hdF_mono (by norm_num) hxI hxI.1
  have hF0 : F (1 / 2 : ℝ) = 0 := by
    dsimp only [F]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.log_div one_ne_zero (by norm_num),
      Real.log_one]; ring
  have hFq_nn : 0 ≤ F q := hF0 ▸ hF_mono (by norm_num) ⟨hq1, hqlt⟩ hq1
  have hFq_eq : F q = (1 - binEntropy q) * Real.log 2 - 2 * (q - 1 / 2) ^ 2 := by
    have hqp : ¬ (q ≤ 0) := by linarith
    have hq1p : ¬ (1 - q ≤ 0) := by linarith
    dsimp only [F]; unfold binEntropy xlog2x; simp only [hqp, hq1p, ↓reduceIte]; field_simp [hlog2.ne']; ring
  linarith
/-- **Hoeffding's Lemma for Bernoulli Variables:** For every `p in [0, 1]` and `t >= 0`,
`p * exp (t * (1 - p)) + (1 - p) * exp (-t * p) <= exp (t ^ 2 / 8)`. -/
theorem hoeffding_bernoulli_mgf_le {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-(t * p)) ≤ Real.exp (t ^ 2 / 8) := by
  have hden_pos : ∀ x : ℝ, 0 < 1 - p + p * Real.exp x := fun x => by
    by_cases hp : p = 0
    · simp [hp]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp); have := Real.exp_pos x; nlinarith
  let G : ℝ → ℝ := fun x => x ^ 2 / 8 + x * p - Real.log (1 - p + p * Real.exp x)
  let dG : ℝ → ℝ := fun x => x / 4 + p - (p * Real.exp x) / (1 - p + p * Real.exp x)
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (dG x) x := fun x => by
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 8) (2 * x ^ 1 / 8) x := (hasDerivAt_pow 2 x).div_const 8
    have h2 : HasDerivAt (fun u : ℝ => u * p) (1 * p) x := (hasDerivAt_id x).mul_const p
    have h3 : HasDerivAt (fun u : ℝ => 1 - p + p * Real.exp u) (p * Real.exp x) x :=
      ((hasDerivAt_const x (1 - p)).add ((real_hasDerivAt_exp x).const_mul p)).congr_deriv (by ring)
    refine ((h1.add h2).sub ((real_hasDerivAt_log (hden_pos x)).comp x h3)).congr_deriv ?_
    dsimp only [dG]; field_simp [(hden_pos x).ne']; ring
  have hdG_deriv : ∀ x : ℝ, HasDerivAt dG
      (1 / 4 - ((p * Real.exp x) / (1 - p + p * Real.exp x)) *
        (1 - (p * Real.exp x) / (1 - p + p * Real.exp x))) x := fun x => by
    have h1 : HasDerivAt (fun u : ℝ => u / 4 + p) (1 / 4) x :=
      (((hasDerivAt_id x).div_const 4).add (hasDerivAt_const x p)).congr_deriv (by ring)
    have hnum : HasDerivAt (fun u : ℝ => p * Real.exp u) (p * Real.exp x) x :=
      (real_hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun u : ℝ => 1 - p + p * Real.exp u) (p * Real.exp x) x :=
      ((hasDerivAt_const x (1 - p)).add hnum).congr_deriv (by ring)
    have hinv := (real_hasDerivAt_inv (hden_pos x)).comp x hden
    have hq := (hnum.mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => div_eq_mul_inv (p * Real.exp u) (1 - p + p * Real.exp u))
    refine (h1.sub hq).congr_deriv ?_
    dsimp only [Function.comp_apply]; field_simp [(hden_pos x).ne']; ring
  have hdG_mono : MonotoneOn dG (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun x _ => (hdG_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hdG_deriv x).differentiableAt.differentiableWithinAt) (fun x _ => ?_)
    rw [(hdG_deriv x).deriv]; set u := (p * Real.exp x) / (1 - p + p * Real.exp x)
    nlinarith [sq_nonneg (u - 1 / 2)]
  have hG_mono : MonotoneOn G (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun x _ => (hG_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hG_deriv x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    have hxI : (0 : ℝ) ≤ x := interior_subset hx; rw [(hG_deriv x).deriv]
    have hd0 : dG 0 = 0 := by dsimp only [dG]; simp
    rw [← hd0]; exact hdG_mono (Set.mem_Ici.mpr le_rfl) hxI hxI
  have hGt : 0 ≤ G t := (by dsimp only [G]; simp : G 0 = 0) ▸ hG_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hexp := Real.exp_le_exp.mpr (by dsimp only [G] at hGt; linarith :
    -(t * p) + Real.log (1 - p + p * Real.exp t) ≤ t ^ 2 / 8)
  rw [Real.exp_add, Real.exp_log (hden_pos t)] at hexp
  have hrew : Real.exp (-(t * p)) * (1 - p + p * Real.exp t) =
      p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-(t * p)) := by
    rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-(t * p))) p, mul_assoc, ← Real.exp_add,
      show -(t * p) + t = t * (1 - p) by ring]; ring
  linarith

/-- **`[AWY18-E4]` Zero-Probability Prefix Counterexample (`Lemma 5.5`):**
Any deterministic protocol that computes stage `0` with probability `1` (e.g., when Alice reveals
the single target bit) has `Pr[C_0 = false] = 0`, refuting the unqualified claim
`Pr[W_c] >= 2 ^ (-O(i)) > 0` for all `c in {0, 1} ^ (i - 1)`. -/
theorem awy18_lem55_zero_prob_prefix_counterexample (c : ℝ) :
    ∃ (P : OneWayOnlineProto 2 Bool Bool 1) (f : Fin 2 → Bool → Bool → Bool),
      unifProb (fun ω : Bool × (Fin 2 → Bool) =>
        (P.bobOut 0 (fun t => ω.2 ⟨t.1, by omega⟩)
          (P.trans 0 ω.1 (fun t => ω.2 ⟨t.1, by omega⟩)) (ω.2 0) == f 0 ω.1 (ω.2 0)) = false) = 0 ∧
      (0 : ℝ) < (2 : ℝ) ^ (-c) := by
  let P : OneWayOnlineProto 2 Bool Bool 1 :=
    { trans := fun _ x _ => [x]
      trans_len_le := fun _ _ _ => by simp
      bobOut := fun _ _ bits y => bits.getD 0 false ^^ y }
  refine ⟨P, fun _ x y => x ^^ y, ?_, Real.rpow_pos_of_pos (by norm_num) _⟩
  unfold unifProb
  have hemp : (Finset.univ.filter fun ω : Bool × (Fin 2 → Bool) =>
      (P.bobOut 0 (fun t => ω.2 ⟨t.1, by omega⟩)
        (P.trans 0 ω.1 (fun t => ω.2 ⟨t.1, by omega⟩)) (ω.2 0) == (ω.1 ^^ ω.2 0)) = false) = ∅ := by
    ext ω; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    simp
  rw [hemp]; simp

/-- **`[AWY18-E4]` Prefix-Pruned Azuma-Hoeffding Inequality:**
Let `C : Fin k -> Omega -> Bool` be Boolean indicators on a finite uniform space `Omega`, `mu in [0, 1]`,
`eta > 0`. Suppose that for every stage `i : Fin k` and every prefix `c : Fin i -> Bool` with
`unifProb (W_c) >= eta`, the conditional success probability satisfies
`unifProb (W_c and C i = true) <= mu * unifProb (W_c)`.
Then for every `t >= 0`,
`unifProb (sum_i C_i >= (mu + t) * k) <= 2 ^ k * eta + exp (-2 * t ^ 2 * k)`. -/
theorem prefix_pruned_azuma_ub {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {k : ℕ} (C : Fin k → Ω → Bool) {μ η t : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hη : 0 < η) (ht : 0 ≤ t)
    (hstep : ∀ (i : Fin k) (c : Fin i.1 → Bool),
      let W : Ω → Prop := fun ω => ∀ j : Fin i.1, C ⟨j.1, by omega⟩ ω = c j
      η ≤ unifProb W →
      unifProb (fun ω => W ω ∧ C i ω = true) ≤ μ * unifProb W) :
    unifProb (fun ω : Ω => (μ + t) * (k : ℝ) ≤
        ((Finset.univ.filter fun i : Fin k => C i ω = true).card : ℝ)) ≤
      ((2 ^ k : ℕ) : ℝ) * η + Real.exp (-(2 * t ^ 2 * (k : ℝ))) := by
  classical
  let prefOf (m : ℕ) (hm : m ≤ k) (ω : Ω) : Fin m → Bool := fun j => C ⟨j.1, by omega⟩ ω
  let isHeavy (i : Fin k) (c : Fin i.1 → Bool) : Prop :=
    η ≤ unifProb (fun ω => prefOf i.1 (Nat.le_of_lt i.isLt) ω = c)
  let C' (i : Fin k) (ω : Ω) : Bool :=
    C i ω && decide (isHeavy i (prefOf i.1 (Nat.le_of_lt i.isLt) ω))
  let Rare (ω : Ω) : Prop := ∃ i : Fin k, ¬ isHeavy i (prefOf i.1 (Nat.le_of_lt i.isLt) ω)
  -- 1. Union bound on rare prefixes: `unifProb Rare <= 2 ^ k * eta`
  have hrare : unifProb Rare ≤ ((2 ^ k : ℕ) : ℝ) * η := by
    have hcov : Finset.univ.filter Rare ⊆
        Finset.univ.biUnion fun i : Fin k =>
          (Finset.univ.filter fun c : Fin i.1 → Bool => ¬ isHeavy i c).biUnion fun c =>
            Finset.univ.filter fun ω : Ω => prefOf i.1 (Nat.le_of_lt i.isLt) ω = c := by
      intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨prefOf i.1 (Nat.le_of_lt i.isLt) ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    have hcard_le : ((Finset.univ.filter Rare).card : ℝ) ≤
        ∑ i : Fin k, ∑ c ∈ Finset.univ.filter (fun c : Fin i.1 → Bool => ¬ isHeavy i c),
          ((Finset.univ.filter fun ω : Ω => prefOf i.1 (Nat.le_of_lt i.isLt) ω = c).card : ℝ) := by
      have h1 : (Finset.univ.filter Rare).card ≤
          ∑ i : Fin k, ∑ c ∈ Finset.univ.filter (fun c : Fin i.1 → Bool => ¬ isHeavy i c),
            (Finset.univ.filter fun ω : Ω => prefOf i.1 (Nat.le_of_lt i.isLt) ω = c).card :=
        le_trans (Finset.card_le_card hcov) (le_trans Finset.card_biUnion_le
          (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le))
      exact_mod_cast h1
    have hprob_le : unifProb Rare ≤
        ∑ i : Fin k, ∑ c ∈ Finset.univ.filter (fun c : Fin i.1 → Bool => ¬ isHeavy i c),
          unifProb (fun ω : Ω => prefOf i.1 (Nat.le_of_lt i.isLt) ω = c) := by
      unfold unifProb
      calc ((Finset.univ.filter Rare).card : ℝ) / (Fintype.card Ω : ℝ)
          ≤ (∑ i : Fin k, ∑ c ∈ Finset.univ.filter (fun c : Fin i.1 → Bool => ¬ isHeavy i c),
              ((Finset.univ.filter fun ω : Ω => prefOf i.1 (Nat.le_of_lt i.isLt) ω = c).card : ℝ)) /
              (Fintype.card Ω : ℝ) := div_le_div_of_nonneg_right hcard_le (by positivity)
        _ = _ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_div _ _ _
    have hgeom : ∑ i : Fin k, (2 ^ i.1 : ℕ) ≤ 2 ^ k := by
      have hbij : ∑ i : Fin k, (2 ^ i.1 : ℕ) = ∑ r ∈ Finset.range k, 2 ^ r :=
        Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_range.mpr i.isLt)
          (fun _ _ _ _ h => Fin.ext h)
          (fun r hr => ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      have hsum_le : ∀ n : ℕ, ∑ r ∈ Finset.range n, 2 ^ r ≤ 2 ^ n := fun n => by
        induction n with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
      rw [hbij]; exact hsum_le k
    calc unifProb Rare
        ≤ ∑ i : Fin k, ∑ _c ∈ Finset.univ.filter (fun c : Fin i.1 → Bool => ¬ isHeavy i c), η :=
          le_trans hprob_le (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c hc => by
            have hlt : ¬ isHeavy i c := (Finset.mem_filter.mp hc).2
            dsimp only [isHeavy] at hlt; linarith)
      _ ≤ ∑ i : Fin k, ((2 ^ i.1 : ℕ) : ℝ) * η := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hη.le
          have hc : (Finset.univ.filter fun c : Fin i.1 → Bool => ¬ isHeavy i c).card ≤
              Fintype.card (Fin i.1 → Bool) := Finset.card_le_univ _
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
          exact_mod_cast hc
      _ = ((∑ i : Fin k, (2 ^ i.1 : ℕ) : ℕ) : ℝ) * η := by rw [← Finset.sum_mul, Nat.cast_sum]
      _ ≤ ((2 ^ k : ℕ) : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hgeom) hη.le
  -- 2. Martingale MGF bound on pruned `C'` with `lam = 4 * t`
  set lam : ℝ := 4 * t
  have hlam : 0 ≤ lam := by dsimp only [lam]; positivity
  let S (m : ℕ) (hm : m ≤ k) (ω : Ω) : ℝ :=
    ∑ j : Fin m, ((if C' ⟨j.1, by omega⟩ ω = true then (1 : ℝ) else 0) - μ)
  have hmgf : ∀ (m : ℕ) (hm : m ≤ k),
      unifExpect (fun ω => Real.exp (lam * S m hm ω)) ≤ Real.exp ((m : ℝ) * (lam ^ 2 / 8)) := by
    intro m; induction m with
    | zero =>
      intro _; have h0 : (fun ω : Ω => Real.exp (lam * S 0 (Nat.zero_le k) ω)) = fun _ => 1 :=
        funext fun _ => by simp [S]
      rw [h0, unifExpect_const]; simp
    | succ m ih =>
      intro hm
      set i : Fin k := ⟨m, hm⟩
      have hm_le : m ≤ k := Nat.le_of_lt hm
      have hS_split : ∀ ω : Ω, S (m + 1) hm ω =
          S m hm_le ω + ((if C' i ω = true then (1 : ℝ) else 0) - μ) := fun ω => by
        dsimp only [S]; rw [Fin.sum_univ_castSucc]; rfl
      -- `S m hm_le w` depends only on `prefOf m hm_le w`!
      have hS_dep : ∀ ω₁ ω₂ : Ω, prefOf m hm_le ω₁ = prefOf m hm_le ω₂ →
          S m hm_le ω₁ = S m hm_le ω₂ := by
        intro ω₁ ω₂ hpeq; dsimp only [S]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hCj : C ⟨j.1, by omega⟩ ω₁ = C ⟨j.1, by omega⟩ ω₂ := congrFun hpeq j
        have hprej : prefOf j.1 (by omega) ω₁ = prefOf j.1 (by omega) ω₂ := funext fun r =>
          congrFun hpeq ⟨r.1, by omega⟩
        have hC'eq : C' ⟨j.1, by omega⟩ ω₁ = C' ⟨j.1, by omega⟩ ω₂ := by
          dsimp only [C']; rw [hCj, hprej]
        rw [hC'eq]
      -- Partition `Omega` by `c : Fin m -> Bool`
      have hpart_sum : ∑ ω : Ω, Real.exp (lam * S (m + 1) hm ω) ≤
          Real.exp (lam ^ 2 / 8) * ∑ ω : Ω, Real.exp (lam * S m hm_le ω) := by
        have hpart : ∀ g : Ω → ℝ, ∑ ω : Ω, g ω =
            ∑ c : Fin m → Bool, ∑ ω ∈ Finset.univ.filter (fun ω => prefOf m hm_le ω = c), g ω :=
          fun g => (Finset.sum_fiberwise Finset.univ (prefOf m hm_le) g).symm
        rw [hpart (fun ω => Real.exp (lam * S (m + 1) hm ω)),
          hpart (fun ω => Real.exp (lam * S m hm_le ω)), Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        set Wc := Finset.univ.filter fun ω : Ω => prefOf m hm_le ω = c
        by_cases hWc : Wc.Nonempty
        · rcases hWc with ⟨ω₀, hω₀⟩
          have hω₀_eq : prefOf m hm_le ω₀ = c := (Finset.mem_filter.mp hω₀).2
          have hconst : ∀ ω ∈ Wc, S m hm_le ω = S m hm_le ω₀ := fun ω hω =>
            hS_dep ω ω₀ ((Finset.mem_filter.mp hω).2.trans hω₀_eq.symm)
          have hLHS : ∑ ω ∈ Wc, Real.exp (lam * S (m + 1) hm ω) =
              Real.exp (lam * S m hm_le ω₀) *
                ∑ ω ∈ Wc, Real.exp (lam * ((if C' i ω = true then (1 : ℝ) else 0) - μ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω hω => ?_
            rw [hS_split ω, hconst ω hω, mul_add, Real.exp_add]
          have hRHS : Real.exp (lam ^ 2 / 8) * ∑ ω ∈ Wc, Real.exp (lam * S m hm_le ω) =
              Real.exp (lam * S m hm_le ω₀) * ((Wc.card : ℝ) * Real.exp (lam ^ 2 / 8)) := by
            rw [Finset.sum_congr rfl (fun ω hω => by rw [hconst ω hω]),
              Finset.sum_const, nsmul_eq_mul]; ring
          rw [hLHS, hRHS]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          by_cases hhv : isHeavy i c
          · -- Heavy prefix: `C' i = C i` on `Wc`, and `p_c <= mu`
            have hCeq : ∀ ω ∈ Wc, C' i ω = C i ω := fun ω hω => by
              have hpeq : prefOf i.1 (Nat.le_of_lt i.isLt) ω = c := (Finset.mem_filter.mp hω).2
              dsimp only [C']; rw [hpeq, decide_eq_true hhv, Bool.and_true]
            set Wc1 := Wc.filter fun ω => C i ω = true
            set Wc0 := Wc.filter fun ω => C i ω ≠ true
            have hdisj : Disjoint Wc1 Wc0 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
            have hunion : Wc1 ∪ Wc0 = Wc := by
              ext ω; simp only [Wc1, Wc0, Finset.mem_union, Finset.mem_filter]; tauto
            have hsum_split :
                ∑ ω ∈ Wc, Real.exp (lam * ((if C' i ω = true then (1 : ℝ) else 0) - μ)) =
                (Wc1.card : ℝ) * Real.exp (lam * (1 - μ)) +
                  (Wc0.card : ℝ) * Real.exp (-(lam * μ)) := by
              rw [← hunion, Finset.sum_union hdisj]
              congr 1
              · have h1 : ∀ ω ∈ Wc1, Real.exp (lam * ((if C' i ω = true then (1 : ℝ) else 0) - μ)) =
                    Real.exp (lam * (1 - μ)) := fun ω hω => by
                  have hωW : ω ∈ Wc := (Finset.mem_filter.mp hω).1
                  have hCt : C i ω = true := (Finset.mem_filter.mp hω).2
                  rw [hCeq ω hωW, hCt]; simp only [↓reduceIte]
                rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
              · have h0 : ∀ ω ∈ Wc0, Real.exp (lam * ((if C' i ω = true then (1 : ℝ) else 0) - μ)) =
                    Real.exp (-(lam * μ)) := fun ω hω => by
                  have hωW : ω ∈ Wc := (Finset.mem_filter.mp hω).1
                  have hCf : C i ω = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hω).2
                  rw [hCeq ω hωW, hCf]; simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, mul_neg]
                rw [Finset.sum_congr rfl h0, Finset.sum_const, nsmul_eq_mul]
            have hcard_sum : (Wc1.card : ℝ) + (Wc0.card : ℝ) = (Wc.card : ℝ) := by
              exact_mod_cast (Finset.card_union_of_disjoint hdisj ▸ congrArg Finset.card hunion)
            have hpc_le : (Wc1.card : ℝ) ≤ μ * (Wc.card : ℝ) := by
              have hs := hstep i c (by
                convert hhv using 2; ext ω; simp [prefOf, funext_iff])
              have hEq1 : unifProb (fun ω => (∀ j : Fin i.1, C ⟨j.1, by omega⟩ ω = c j) ∧ C i ω = true) =
                  (Wc1.card : ℝ) / (Fintype.card Ω : ℝ) := by
                unfold unifProb; congr 3; ext ω
                simp only [Wc1, Wc, prefOf, i, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
              have hEq2 : unifProb (fun ω => ∀ j : Fin i.1, C ⟨j.1, by omega⟩ ω = c j) =
                  (Wc.card : ℝ) / (Fintype.card Ω : ℝ) := by
                unfold unifProb; congr 3; ext ω
                simp only [Wc, prefOf, i, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
              rw [hEq1, hEq2, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)] at hs
              exact hs
            have hexp_mono : Real.exp (-(lam * μ)) ≤ Real.exp (lam * (1 - μ)) :=
              Real.exp_le_exp.mpr (by linarith)
            have hbound1 : (Wc1.card : ℝ) * Real.exp (lam * (1 - μ)) +
                (Wc0.card : ℝ) * Real.exp (-(lam * μ)) ≤
                (Wc.card : ℝ) * (μ * Real.exp (lam * (1 - μ)) + (1 - μ) * Real.exp (-(lam * μ))) := by
              have hWc0 : (Wc0.card : ℝ) = (Wc.card : ℝ) - (Wc1.card : ℝ) := by linarith
              rw [hWc0]
              nlinarith
            rw [hsum_split]
            exact le_trans hbound1
              (mul_le_mul_of_nonneg_left (hoeffding_bernoulli_mgf_le hμ0 hμ1 hlam) (Nat.cast_nonneg _))
          · -- Rare prefix: `C' i = false` everywhere on `Wc`!
            have hC0 : ∀ ω ∈ Wc, C' i ω = false := fun ω hω => by
              have hpeq : prefOf i.1 (Nat.le_of_lt i.isLt) ω = c := (Finset.mem_filter.mp hω).2
              dsimp only [C']; rw [hpeq, decide_eq_false hhv, Bool.and_false]
            have h0 : ∀ ω ∈ Wc, Real.exp (lam * ((if C' i ω = true then (1 : ℝ) else 0) - μ)) =
                Real.exp (-(lam * μ)) := fun ω hω => by
              rw [hC0 ω hω]; simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, mul_neg]
            rw [Finset.sum_congr rfl h0, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
            have hlm : 0 ≤ lam * μ := mul_nonneg hlam hμ0
            have hsq : 0 ≤ lam ^ 2 / 8 := by positivity
            linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hWc; simp [hWc]
      have hE_step : unifExpect (fun ω => Real.exp (lam * S (m + 1) hm ω)) ≤
          Real.exp (lam ^ 2 / 8) * unifExpect (fun ω => Real.exp (lam * S m hm_le ω)) := by
        unfold unifExpect; rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hpart_sum (by positivity)
      calc unifExpect (fun ω => Real.exp (lam * S (m + 1) hm ω))
          ≤ Real.exp (lam ^ 2 / 8) * Real.exp ((m : ℝ) * (lam ^ 2 / 8)) :=
            le_trans hE_step (mul_le_mul_of_nonneg_left (ih hm_le) (Real.exp_pos _).le)
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * (lam ^ 2 / 8)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
  -- 3. Markov on `exp(lam * S k)` gives `unifProb (sum C' >= (mu + t) * k) <= exp (-2 * t^2 * k)`
  have hpruned_prob : unifProb (fun ω : Ω => (μ + t) * (k : ℝ) ≤
      ((Finset.univ.filter fun i : Fin k => C' i ω = true).card : ℝ)) ≤
      Real.exp (-(2 * t ^ 2 * (k : ℝ))) := by
    have hS_eq : ∀ ω : Ω, S k le_rfl ω =
        ((Finset.univ.filter fun i : Fin k => C' i ω = true).card : ℝ) - μ * (k : ℝ) := fun ω => by
      dsimp only [S]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm (k : ℝ) μ]
    have hmark := unifMarkov_mul_le (f := fun ω : Ω => Real.exp (lam * S k le_rfl ω))
      (fun _ => (Real.exp_pos _).le) (t := Real.exp (lam * (t * (k : ℝ)))) (Real.exp_pos _).le
    have hsub : Finset.univ.filter (fun ω : Ω => (μ + t) * (k : ℝ) ≤
          ((Finset.univ.filter fun i : Fin k => C' i ω = true).card : ℝ)) ⊆
        Finset.univ.filter (fun ω : Ω =>
          Real.exp (lam * (t * (k : ℝ))) ≤ Real.exp (lam * S k le_rfl ω)) := by
      intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by rw [hS_eq ω]; linarith) hlam)
    have hp_le : unifProb (fun ω : Ω => (μ + t) * (k : ℝ) ≤
          ((Finset.univ.filter fun i : Fin k => C' i ω = true).card : ℝ)) ≤
        unifProb (fun ω : Ω => Real.exp (lam * (t * (k : ℝ))) ≤ Real.exp (lam * S k le_rfl ω)) := by
      unfold unifProb
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    have hmul_le : Real.exp (lam * (t * (k : ℝ))) *
        unifProb (fun ω : Ω => (μ + t) * (k : ℝ) ≤
          ((Finset.univ.filter fun i : Fin k => C' i ω = true).card : ℝ)) ≤
        Real.exp ((k : ℝ) * (lam ^ 2 / 8)) :=
      le_trans (mul_le_mul_of_nonneg_left hp_le (Real.exp_pos _).le) (le_trans hmark (hmgf k le_rfl))
    have hdiv := (le_div_iff₀' (Real.exp_pos (lam * (t * (k : ℝ))))).mpr hmul_le
    refine le_trans hdiv (le_of_eq ?_)
    rw [← Real.exp_sub]; congr 1; dsimp only [lam]; ring
  -- 4. Combine: `{sum C >= ...} subset Rare cup {sum C' >= ...}`
  have hcov_final : Finset.univ.filter (fun ω : Ω => (μ + t) * (k : ℝ) ≤
        ((Finset.univ.filter fun i : Fin k => C i ω = true).card : ℝ)) ⊆
      Finset.univ.filter Rare ∪
      Finset.univ.filter (fun ω : Ω => (μ + t) * (k : ℝ) ≤
        ((Finset.univ.filter fun i : Fin k => C' i ω = true).card : ℝ)) := by
    intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    by_cases hr : Rare ω
    · exact Or.inl hr
    · refine Or.inr ?_
      have heq_set : (Finset.univ.filter fun i : Fin k => C' i ω = true) =
          (Finset.univ.filter fun i : Fin k => C i ω = true) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, C']
        have hhv : isHeavy i (prefOf i.1 (Nat.le_of_lt i.isLt) ω) := by
          by_contra hno; exact hr ⟨i, hno⟩
        simp [hhv]
      rwa [heq_set]
  have htot : unifProb (fun ω : Ω => (μ + t) * (k : ℝ) ≤
        ((Finset.univ.filter fun i : Fin k => C i ω = true).card : ℝ)) ≤
      unifProb Rare + unifProb (fun ω : Ω => (μ + t) * (k : ℝ) ≤
        ((Finset.univ.filter fun i : Fin k => C' i ω = true).card : ℝ)) := by
    unfold unifProb; rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast le_trans (Finset.card_le_card hcov_final) (Finset.card_union_le _ _)
  linarith

/-- **Rare-Event Absorption Corollary (`k >= 2`):**
Choosing `eta = 2 ^ (-2 * k)` and `t = u + 1 / sqrt k` (`u >= 0`, `mu >= 1 / 2`) absorbs the
`2 ^ (-k)` rare-prefix mass into `exp (-u ^ 2 * k)` with unit prefactor! -/
theorem prefix_pruned_azuma_exact_exp {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {k : ℕ} (hk : 2 ≤ k) (C : Fin k → Ω → Bool) {μ u : ℝ} (hμlo : 1 / 2 ≤ μ) (hμ1 : μ ≤ 1)
    (hu : 0 ≤ u)
    (hstep : ∀ (i : Fin k) (c : Fin i.1 → Bool),
      let W : Ω → Prop := fun ω => ∀ j : Fin i.1, C ⟨j.1, by omega⟩ ω = c j
      ((2 : ℝ) ^ (-(2 * (k : ℝ)))) ≤ unifProb W →
      unifProb (fun ω => W ω ∧ C i ω = true) ≤ μ * unifProb W) :
    unifProb (fun ω : Ω => (μ + u + 1 / Real.sqrt (k : ℝ)) * (k : ℝ) ≤
        ((Finset.univ.filter fun i : Fin k => C i ω = true).card : ℝ)) ≤
      Real.exp (-(u ^ 2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog2_lb : (2 / 3 : ℝ) < Real.log 2 := log_two_bounds.1
  have hlog2_ub : Real.log 2 < (3 / 4 : ℝ) := log_two_bounds.2
  -- If `mu + u + 1 / sqrt k > 1`, the event is empty (`<= k < (mu + u + 1/sqrt k) * k`)
  by_cases hgt1 : 1 < μ + u + 1 / Real.sqrt (k : ℝ)
  · have hemp : Finset.univ.filter (fun ω : Ω => (μ + u + 1 / Real.sqrt (k : ℝ)) * (k : ℝ) ≤
        ((Finset.univ.filter fun i : Fin k => C i ω = true).card : ℝ)) = ∅ := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
      have hcard : ((Finset.univ.filter fun i : Fin k => C i ω = true).card : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_univ _) (by simp)
      nlinarith
    unfold unifProb; simp only [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le
  push Not at hgt1
  set t := u + 1 / Real.sqrt (k : ℝ)
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  have hu_le : u ≤ 1 / 2 := by
    have : 0 ≤ 1 / Real.sqrt (k : ℝ) := by positivity
    linarith
  have haz := prefix_pruned_azuma_ub C (by linarith) hμ1
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) ht_nn hstep
  have hhalf_eq : (1 / 2 : ℝ) * Real.exp (-(u ^ 2 * (k : ℝ))) =
      Real.exp (-(u ^ 2 * (k : ℝ) + Real.log 2)) := by
    rw [show -(u ^ 2 * (k : ℝ) + Real.log 2) = -Real.log 2 + -(u ^ 2 * (k : ℝ)) by ring,
      Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
  have h1 : ((2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ))) ≤
      (1 / 2 : ℝ) * Real.exp (-(u ^ 2 * (k : ℝ))) := by
    have hpow_eq : ((2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ))) =
        Real.exp (-((k : ℝ) * Real.log 2)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num)]
      congr 1; ring
    rw [hpow_eq, hhalf_eq]
    refine Real.exp_le_exp.mpr ?_
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  have h2 : Real.exp (-(2 * t ^ 2 * (k : ℝ))) ≤ (1 / 2 : ℝ) * Real.exp (-(u ^ 2 * (k : ℝ))) := by
    rw [hhalf_eq]
    refine Real.exp_le_exp.mpr ?_
    have ht2 : u ^ 2 + 1 / (k : ℝ) ≤ t ^ 2 := by
      dsimp only [t]
      have hsq : (1 / Real.sqrt (k : ℝ)) ^ 2 = 1 / (k : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt hk_pos.le]
      have hcross : 0 ≤ 2 * u * (1 / Real.sqrt (k : ℝ)) := by positivity
      nlinarith
    have hmul : 2 * (u ^ 2 + 1 / (k : ℝ)) * (k : ℝ) ≤ 2 * t ^ 2 * (k : ℝ) := by nlinarith
    have hsimp : 2 * (u ^ 2 + 1 / (k : ℝ)) * (k : ℝ) = 2 * u ^ 2 * (k : ℝ) + 2 := by
      field_simp [hk_pos.ne']
    have hu2k : 0 ≤ u ^ 2 * (k : ℝ) := by positivity
    linarith
  have hrew : μ + u + 1 / Real.sqrt (k : ℝ) = μ + t := by dsimp only [t]; ring
  rw [hrew]; linarith

end EntropyAndPrunedAzuma

end PNP.AWY18GroupRangeCellProbeLBCore

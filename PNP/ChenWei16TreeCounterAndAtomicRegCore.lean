/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import PNP.ChenWei16RegisterModelCore

/-!
# Tree-Based Regular/Atomic Registers and Modulo-`m` Counter (Chen & Wei, 2016)

Formalizes Section 4 of Tian Ze Chen and Yuanhao Wei, *Step Optimal Implementations of Large
Single-Writer Registers* (OPODIS 2016, `doi:10.4230/LIPIcs.OPODIS.2016.32`; TCS 2020,
`doi:10.1016/j.tcs.2020.04.008`):

## Contents

1. **`2^k`-ary Tree Addressing and Space Bounds (`TreeLayout`):**
   - Exact internal-node accounting for `M`-leaf `2^k`-ary trees (`totalNodes ≤ 4 * ceilDiv M (2^k)`),
     specializing to `Θ(m^2 / 4^k)` internal nodes for Algorithm 2 and `Θ(m / 2^k)` internal nodes
     for the wait-free modulo-`m` counter (`k ≥ 1`).
2. **Unified Tree-Traversal Regularity Theorem (`TreeSwitchTrace`, `tree_regular_read_spec`):**
   - Bottom-up `RegularWrite` and top-down `RegularRead` semantics over `2^k`-ary switches,
     proving by downward induction along the read path that every complete read returns the
     value of either the initial state, the last preceding effective write, or a concurrent write.
3. **Algorithm 1 (`Chaudhuri–Welch`) and Atomicity Refutation:**
   - Regular `m`-valued SWMR register using `2^k`-ary regular switches (`alg1_isRegular`),
     `O(⌈(log₂ m)/k⌉)` wait-free step complexity, `O(m / 2^k)` space, and an explicit
     flickering execution witness (`alg1_flicker_not_atomic`) refuting atomicity at `m = 2, k = 1`.
4. **Algorithm 2 (Theorem 1) and Wait-Free Modulo-`m` Counter (Sections 4.1–4.3):**
   - Unified height-1 atomic switch linearizability proof (`treeAtomic_isAtomic`) covering both:
     * **Algorithm 2 (`alg2_isAtomic`, Theorem 1):** atomic `m`-valued SWMR register over
       `⌈m / 2^(k-1)⌉^2` height-1 atomic switches and regular upper switches.
     * **Wait-Free Modulo-`m` Counter (`modCounter_isAtomic`, Sections 4.2–4.3):** uses
       `⌈m / (2^k - 1)⌉` overlapping `2^k`-ary height-1 blocks (explicitly witnessing why naive
       `⌈m / 2^k⌉` blocks fail to cover `m` wrap-around transitions at `k = 2, m = 4`).
-/

set_option autoImplicit false

namespace PNP.ChenWei16TreeCounterAndAtomicRegCore

open PNP.ChenWei16RegisterModelCore

/-! ## Section 1: `2^k`-ary Tree Addressing and Space Bounds -/

/-- Layout parameters of a `2^k`-ary tree covering `M ≥ 1` leaves (`k ≥ 1`).
At height `h` (`1 ≤ h ≤ height`), only the `⌈M / (2^k)^h⌉` populated internal nodes are
allocated. -/
structure TreeLayout (M k : ℕ) where
  -- Positive leaf count.
  hM : 1 ≤ M
  -- Positive base-register bit width.
  hk : 1 ≤ k

/-- Branching factor `2^k` of a `2^k`-ary tree (`≥ 2` whenever `k ≥ 1`). -/
def TreeLayout.branch {M k : ℕ} (_L : TreeLayout M k) : ℕ :=
  2 ^ k

/-- Uniform tree height `max 1 ⌈⌈log₂ M⌉ / k⌉`. -/
def TreeLayout.height {M k : ℕ} (_L : TreeLayout M k) : ℕ :=
  max 1 (ceilDiv (ceilLog2 M) k)

/-- `branch ≥ 2` whenever `k ≥ 1`. -/
theorem TreeLayout.two_le_branch {M k : ℕ} (L : TreeLayout M k) : 2 ≤ L.branch := by
  unfold TreeLayout.branch
  have h : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) L.hk
  simpa using h

/-- `height ≥ 1`. -/
theorem TreeLayout.one_le_height {M k : ℕ} (L : TreeLayout M k) : 1 ≤ L.height :=
  le_max_left 1 _

/-- Number of leaves `branch ^ height` is at least `M`. -/
theorem TreeLayout.le_branch_pow_height {M k : ℕ} (L : TreeLayout M k) :
    M ≤ L.branch ^ L.height := by
  unfold TreeLayout.branch TreeLayout.height
  rw [← pow_mul]
  have h1 : ceilLog2 M ≤ k * max 1 (ceilDiv (ceilLog2 M) k) := by
    calc ceilLog2 M ≤ k * ceilDiv (ceilLog2 M) k := le_mul_ceilDiv (ceilLog2 M) L.hk
      _ ≤ k * max 1 (ceilDiv (ceilLog2 M) k) := Nat.mul_le_mul_left k (le_max_right _ _)
  exact le_trans (le_two_pow_ceilLog2 M) (Nat.pow_le_pow_right (by decide) h1)

/-- Number of populated internal nodes in a `TreeLayout M k`. -/
def TreeLayout.totalNodes {M k : ℕ} (L : TreeLayout M k) : ℕ :=
  ∑ h ∈ Finset.range L.height, ceilDiv M (L.branch ^ (h + 1))

/-- Geometric halving sum over natural division: `∑ h < H, X / 2^h ≤ 2 * X`. -/
private theorem sum_div_two_pow_le (H X : ℕ) :
    ∑ h ∈ Finset.range H, X / 2 ^ h ≤ 2 * X := by
  induction H generalizing X with
  | zero => simp
  | succ H ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one]
      have hshift : ∑ h ∈ Finset.range H, X / 2 ^ (h + 1) =
          ∑ h ∈ Finset.range H, (X / 2) / 2 ^ h := by
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hshift]
      have hih := ih (X / 2)
      omega

/-- Geometric division sum for any base `B ≥ 2`: `∑ h < H, X / B^h ≤ 2 * X`. -/
private theorem sum_div_pow_le {B : ℕ} (hB : 2 ≤ B) (H X : ℕ) :
    ∑ h ∈ Finset.range H, X / B ^ h ≤ 2 * X := by
  have hle : ∑ h ∈ Finset.range H, X / B ^ h ≤ ∑ h ∈ Finset.range H, X / 2 ^ h := by
    refine Finset.sum_le_sum (fun h _ => ?_)
    exact Nat.div_le_div_left (Nat.pow_le_pow_left hB h) (Nat.pow_pos (by decide))
  exact le_trans hle (sum_div_two_pow_le H X)

/-- Ceiling division by `2^k` upper-bounds tree height: `L.height ≤ 2 * ceilDiv M L.branch`. -/
theorem TreeLayout.height_le_two_mul_ceilDiv {M k : ℕ} (L : TreeLayout M k) :
    L.height ≤ 2 * ceilDiv M L.branch := by
  have hq_pos : 1 ≤ ceilDiv M L.branch :=
    one_le_ceilDiv L.hM (le_trans (by decide) L.two_le_branch)
  unfold TreeLayout.height TreeLayout.branch at *
  by_cases hle : M ≤ 2 ^ k
  · have hclog : ceilLog2 M ≤ k := Nat.clog_le_of_le_pow hle
    have hcd : ceilDiv (ceilLog2 M) k ≤ 1 := (ceilDiv_le_iff L.hk).2 (by simpa using hclog)
    have hmax : max 1 (ceilDiv (ceilLog2 M) k) = 1 := max_eq_left hcd
    omega
  · let q := ceilDiv M (2 ^ k)
    have hM_le : M ≤ 2 ^ k * q := le_mul_ceilDiv M (Nat.pow_pos (by decide))
    have hq_le_pow : q ≤ 2 ^ ceilLog2 q := le_two_pow_ceilLog2 q
    have hM_pow : M ≤ 2 ^ (k + ceilLog2 q) := by
      rw [pow_add]
      exact le_trans hM_le (Nat.mul_le_mul_left (2 ^ k) hq_le_pow)
    have hclog_le : ceilLog2 M ≤ k + ceilLog2 q := Nat.clog_le_of_le_pow hM_pow
    have hclog_q : ceilLog2 q ≤ q := by
      unfold ceilLog2
      exact Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
    have hcd : ceilDiv (ceilLog2 M) k ≤ q + 1 := by
      refine (ceilDiv_le_iff L.hk).2 ?_
      have hmul : k + ceilLog2 q ≤ k * (q + 1) := by
        have : ceilLog2 q ≤ k * q := le_trans hclog_q (Nat.le_mul_of_pos_left q L.hk)
        linarith
      exact le_trans hclog_le hmul
    omega

/-- **Space Bound (`TreeLayout`):** Total internal nodes in a `2^k`-ary tree covering `M` leaves
is at most `4 * ⌈M / 2^k⌉`. -/
theorem TreeLayout.totalNodes_le {M k : ℕ} (L : TreeLayout M k) :
    L.totalNodes ≤ 4 * ceilDiv M L.branch := by
  unfold TreeLayout.totalNodes
  have hB : 2 ≤ L.branch := L.two_le_branch
  have hBpos : 1 ≤ L.branch := le_trans (by decide) hB
  have hsum1 : ∑ h ∈ Finset.range L.height, ceilDiv M (L.branch ^ (h + 1)) ≤
      ∑ h ∈ Finset.range L.height, (M / L.branch ^ (h + 1) + 1) := by
    refine Finset.sum_le_sum (fun h _ => ?_)
    exact ceilDiv_le_div_add_one M (Nat.pow_pos hBpos)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum1
  have hdiv : ∑ h ∈ Finset.range L.height, M / L.branch ^ (h + 1) ≤ 2 * (M / L.branch) := by
    have hcongr : ∑ h ∈ Finset.range L.height, M / L.branch ^ (h + 1) =
        ∑ h ∈ Finset.range L.height, (M / L.branch) / L.branch ^ h := by
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hcongr]
    exact sum_div_pow_le hB L.height (M / L.branch)
  have hdiv_le : M / L.branch ≤ ceilDiv M L.branch := by
    have h1 : M ≤ L.branch * ceilDiv M L.branch := le_mul_ceilDiv M hBpos
    exact le_trans (Nat.div_le_div_right h1) (by rw [Nat.mul_div_right _ hBpos])
  have hh := L.height_le_two_mul_ceilDiv
  omega

/-- Base-`B` address decomposition identity used at every level of a `2^k`-ary tree:
`(x / B^h) * B + (x / B^(h - 1)) % B = x / B^(h - 1)` for `1 ≤ h`. -/
theorem div_pow_mul_add_mod {x B h : ℕ} (hh : 1 ≤ h) :
    (x / B ^ h) * B + (x / B ^ (h - 1)) % B = x / B ^ (h - 1) := by
  obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' hh
  simp only [Nat.add_sub_cancel]
  have hdiv : x / B ^ (h' + 1) = (x / B ^ h') / B := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  rw [hdiv, Nat.mul_comm _ B, Nat.div_add_mod]

/-! ## Section 2: Unified Tree-Traversal Regularity Theorem -/

/-- Effective write event targeting leaf `target < M` during a tree-based execution.
For Algorithm 1, each `RegularWrite` is a single `TreeWriteStep`; for Algorithm 2 and the
modulo-`m` counter, each `Write`/`Increment` decomposes into its `RegularWrite` prefix (`RW₁`)
followed by its atomic height-1 switch step (`RW₂`). -/
structure TreeWriteStep (M H : ℕ) where
  -- Target leaf index `< M`.
  target : ℕ
  -- Target leaf bound.
  target_lt : target < M
  -- Execution interval of this effective write.
  iv : ExecInterval
  -- Base switch write interval at each height `1 ≤ h ≤ H`.
  switchIv : ℕ → ExecInterval
  -- Whether this effective write physically executes a base write at height `h`.
  writesHeight : ℕ → Bool

/-- Top-down `RegularRead` trace record collecting the `H` base switch reads at heights
`H, H-1, ..., 1` and the returned leaf index `nodeIdx 0`. -/
structure TreeReadStep (n M k H : ℕ) (Val : Type) where
  -- High-level read operation record (`iv`, `val`, `proc`).
  op : RegOpRecord n Val
  -- The operation is a read (`isWrite = false`).
  op_isRead : op.isWrite = false
  -- Completion configuration of `op`.
  endCfg : ℕ
  -- Consistency of `op.iv.endCfg = some endCfg`.
  end_eq : op.iv.endCfg = some endCfg
  -- Base read execution interval at height `h` (`1 ≤ h ≤ H`).
  rBaseIv : ℕ → ExecInterval
  -- Base read completion configuration at height `h`.
  rBaseEnd : ℕ → ℕ
  -- Consistency of `rBaseIv h` completion.
  rBaseEnd_eq : ∀ h, 1 ≤ h → h ≤ H → (rBaseIv h).endCfg = some (rBaseEnd h)
  -- Child direction `< 2^k` read at height `h` (`1 ≤ h ≤ H`).
  rDir : ℕ → ℕ
  -- Direction bound `rDir h < 2^k`.
  rDir_lt : ∀ h, 1 ≤ h → h ≤ H → rDir h < 2 ^ k
  -- Every base read lies inside `op.iv`.
  rBase_in_op : ∀ h, 1 ≤ h → h ≤ H →
    op.iv.startCfg ≤ (rBaseIv h).startCfg ∧ rBaseEnd h ≤ endCfg
  -- Top-down order: height `h + 1` precedes height `h`.
  rBase_topDown : ∀ h, 1 ≤ h → h < H →
    (rBaseIv (h + 1)).precedes (rBaseIv h)
  -- Switch write index observed at height `h` (`none` = initial `0`, `some j` = `ewrites[j]`).
  obsWrite : ℕ → Option ℕ

/-- Node index reached by read `r` when entering height `h` (`0 ≤ h ≤ H`): `0` at root `H`,
and `nodeIdx r (h + 1) * 2^k + rDir r (h + 1)` as it descends. -/
def TreeReadStep.nodeIdx {n M k H : ℕ} {Val : Type} (r : TreeReadStep n M k H Val) (d : ℕ) : ℕ :=
  Nat.rec 0 (fun step acc => acc * 2 ^ k + r.rDir (H - step)) (H - d)

/-- Base case at the root (`h = H`): `nodeIdx r H = 0`. -/
theorem TreeReadStep.nodeIdx_root {n M k H : ℕ} {Val : Type} (r : TreeReadStep n M k H Val) :
    r.nodeIdx H = 0 := by
  simp [TreeReadStep.nodeIdx]

/-- Descent recurrence for `TreeReadStep.nodeIdx` from height `h` to `h - 1` (`1 ≤ h ≤ H`). -/
theorem TreeReadStep.nodeIdx_pred {n M k H : ℕ} {Val : Type} (r : TreeReadStep n M k H Val)
    {h : ℕ} (_hh1 : 1 ≤ h) (hhH : h ≤ H) :
    r.nodeIdx (h - 1) = r.nodeIdx h * 2 ^ k + r.rDir h := by
  have heq1 : H - (h - 1) = (H - h) + 1 := by omega
  have heq2 : H - (H - h) = h := by omega
  unfold TreeReadStep.nodeIdx
  rw [heq1]
  dsimp only
  rw [heq2]

/-- Execution trace of a `2^k`-ary tree-switch protocol (covering both Algorithm 1 and the
`RW₁`/`RW₂` decomposition of Algorithm 2 and the modulo-`m` counter). -/
structure TreeSwitchTrace (n M k H : ℕ) (Val : Type) (leafVal : ℕ → Val) where
  -- Tree layout validity.
  hM : 1 ≤ M
  hk : 1 ≤ k
  hH : 1 ≤ H
  hle : M ≤ (2 ^ k) ^ H
  -- Sequential sequence of effective writes.
  ewrites : List (TreeWriteStep M H)
  -- Reads executed against the tree.
  reads : List (TreeReadStep n M k H Val)
  -- Effective writes are sequentially ordered.
  ew_seq : ∀ i j, (hij : i < j) → (hj : j < ewrites.length) →
    (ewrites[i]'(Nat.lt_trans hij hj)).iv.precedes (ewrites[j]'hj).iv
  -- Each read returns `leafVal (r.nodeIdx 0)`.
  read_val_eq : ∀ r ∈ reads, r.op.val = leafVal (r.nodeIdx 0)
  -- Each `switchIv h` starts on or after `ew.iv.startCfg`.
  switch_start_ge : ∀ ew ∈ ewrites, ∀ h, 1 ≤ h → h ≤ H →
    ew.iv.startCfg ≤ (ew.switchIv h).startCfg
  -- Each `switchIv h` ends on or before `ew.iv.endCfg` whenever `ew` completes.
  switch_end_le : ∀ ew ∈ ewrites, ∀ h, 1 ≤ h → h ≤ H → ∀ e,
    ew.iv.endCfg = some e → ∃ eh, (ew.switchIv h).endCfg = some eh ∧ eh ≤ e
  -- Bottom-up prefix completion: if `ew` physically writes height `h ≥ 2`, then its
  -- lower-height write at `h - 1` precedes its write at `h`.
  switch_bottomUp : ∀ ew ∈ ewrites, ∀ h, 2 ≤ h → h ≤ H →
    ew.writesHeight h = true → (ew.switchIv (h - 1)).precedes (ew.switchIv h)
  -- Shared-prefix writes (`RW₁` at `j₀` followed by `RW₂` at `j₀ + 1`): silent writes only omit
  -- heights `≥ 2`, skip all heights `2 .. H` uniformly, and share `target / 2^k` with `j₀`.
  silent_height_rel : ∀ j : Fin ewrites.length, ∀ h, 1 ≤ h → h ≤ H →
    (ewrites[j]).writesHeight h = false →
    2 ≤ h ∧ (∀ h', 2 ≤ h' → h' ≤ H → (ewrites[j]).writesHeight h' = false) ∧
    ∃ j0 : Fin ewrites.length, j0.1 + 1 = j.1 ∧
      (ewrites[j0]).target / 2 ^ k = (ewrites[j]).target / 2 ^ k ∧
      (ewrites[j0]).writesHeight h = true
  -- Regularity of the base switch at `(h, r.nodeIdx h)` for every read `r` and height `h`.
  obs_regular : ∀ r ∈ reads, ∀ h, 1 ≤ h → h ≤ H →
    match r.obsWrite h with
    | none => r.rDir h = 0 ∧
        ∀ j : Fin ewrites.length,
          (ewrites[j]).target / (2 ^ k) ^ h = r.nodeIdx h →
          (ewrites[j]).writesHeight h = true →
          ∀ eh, ((ewrites[j]).switchIv h).endCfg = some eh →
            ¬ eh < (r.rBaseIv h).startCfg
    | some j => ∃ hj : j < ewrites.length,
        (ewrites[j]'hj).writesHeight h = true ∧
        (ewrites[j]'hj).target / (2 ^ k) ^ h = r.nodeIdx h ∧
        ((ewrites[j]'hj).target / (2 ^ k) ^ (h - 1)) % 2 ^ k = r.rDir h ∧
        ((ewrites[j]'hj).switchIv h).startCfg ≤ r.rBaseEnd h ∧
        ∀ j' : Fin ewrites.length, j < j'.1 →
          (ewrites[j']).target / (2 ^ k) ^ h = r.nodeIdx h →
          (ewrites[j']).writesHeight h = true →
          ∀ eh, ((ewrites[j']).switchIv h).endCfg = some eh →
            ¬ eh < (r.rBaseIv h).startCfg

-- Helper: if `a / B = b / B` and `h ≥ 1`, then `a / B^h = b / B^h`.
private theorem div_pow_eq_of_div_eq {a b B h : ℕ} (hh : 1 ≤ h) (heq : a / B = b / B) :
    a / B ^ h = b / B ^ h := by
  have h1 : h = 1 + (h - 1) := by omega
  rw [h1, pow_add, pow_one, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, heq]

-- Downward-induction invariant for `tree_regular_read_spec` at height `d = H - step`.
private def TreeReadInv {n M k H : ℕ} {Val : Type} {leafVal : ℕ → Val}
    (T : TreeSwitchTrace n M k H Val leafVal) (r : TreeReadStep n M k H Val)
    (d : ℕ) (cand : Option (Fin T.ewrites.length)) : Prop :=
  let P_prec := fun j : Fin T.ewrites.length => (T.ewrites[j]).iv.precedes r.op.iv
  match cand with
  | none => r.nodeIdx d = 0 ∧ ∀ j, ¬ P_prec j
  | some j =>
      (T.ewrites[j]).target / (2 ^ k) ^ d = r.nodeIdx d ∧
      (∀ j' : Fin T.ewrites.length, P_prec j' → j'.1 ≤ j.1) ∧
      (1 ≤ d →
        (∀ h', 2 ≤ h' → h' ≤ H → (T.ewrites[j]).writesHeight h' = false) → P_prec j) ∧
      (1 ≤ d →
        ∃ eh, ((T.ewrites[j]).switchIv d).endCfg = some eh ∧
          eh < (r.rBaseIv d).startCfg ∧
          ((T.ewrites[j]).writesHeight d = true ∨
           (2 ≤ d ∧ ∃ j0 : Fin T.ewrites.length, j0.1 + 1 = j.1 ∧
             (T.ewrites[j0]).target / 2 ^ k = (T.ewrites[j]).target / 2 ^ k ∧
             (T.ewrites[j0]).writesHeight d = true ∧
             ∃ eh0, ((T.ewrites[j0]).switchIv d).endCfg = some eh0 ∧
               eh0 < (r.rBaseIv d).startCfg))) ∧
      (¬ P_prec j → (T.ewrites[j]).iv.concurrent r.op.iv)

/-- **Core Tree-Traversal Regularity Theorem:** In any `TreeSwitchTrace`, every read `r` returns
either `leafVal 0` when no effective write precedes `r.op.iv`, or `leafVal (ew.target)` for an
effective write `ew` that is either the last effective write preceding `r.op.iv` or concurrent
with `r.op.iv`. -/
theorem tree_regular_read_spec {n M k H : ℕ} {Val : Type} {leafVal : ℕ → Val}
    (T : TreeSwitchTrace n M k H Val leafVal) :
    ∀ r ∈ T.reads,
      (r.op.val = leafVal 0 ∧ ∀ ew ∈ T.ewrites, ¬ ew.iv.precedes r.op.iv) ∨
      (∃ j : Fin T.ewrites.length,
        r.op.val = leafVal (T.ewrites[j]).target ∧
        (((T.ewrites[j]).iv.precedes r.op.iv ∧
          ∀ j' : Fin T.ewrites.length, (T.ewrites[j']).iv.precedes r.op.iv →
            j'.1 ≤ j.1) ∨
         (T.ewrites[j]).iv.concurrent r.op.iv)) := by
  intro r hr
  classical
  let P_prec := fun j : Fin T.ewrites.length => (T.ewrites[j]).iv.precedes r.op.iv
  let precSet : Finset (Fin T.ewrites.length) := Finset.univ.filter P_prec
  have hdown : ∀ step : ℕ, step ≤ H →
      ∃ cand : Option (Fin T.ewrites.length), TreeReadInv T r (H - step) cand := by
    intro step hstep
    induction step with
    | zero =>
        simp only [Nat.sub_zero]
        by_cases hne : precSet.Nonempty
        · let jmax := precSet.max' hne
          have hjmax_mem := Finset.mem_filter.1 (Finset.max'_mem precSet hne)
          have hjmax_prec : P_prec jmax := hjmax_mem.2
          refine ⟨some jmax, ?_, ?_, fun _ _ => hjmax_prec, ?_,
            fun hnot => False.elim (hnot hjmax_prec)⟩
          · rw [r.nodeIdx_root]
            exact Nat.div_eq_of_lt (lt_of_lt_of_le (T.ewrites[jmax]).target_lt T.hle)
          · intro j' hj'
            have hmem' : j' ∈ precSet := Finset.mem_filter.2 ⟨Finset.mem_univ j', hj'⟩
            exact Finset.le_max' precSet j' hmem'
          · intro h1H
            have hprec_copy : P_prec jmax := hjmax_prec
            rcases hprec_copy with ⟨e, he, hlt⟩
            obtain ⟨eh, heh, heh_le⟩ := T.switch_end_le (T.ewrites[jmax])
              (List.getElem_mem jmax.isLt) H h1H le_rfl e he
            have hstart := (r.rBase_in_op H h1H le_rfl).1
            refine ⟨eh, heh, by omega, ?_⟩
            by_cases hwh : (T.ewrites[jmax]).writesHeight H = true
            · exact Or.inl hwh
            · have hfalse : (T.ewrites[jmax]).writesHeight H = false := Bool.eq_false_iff.2 hwh
              obtain ⟨h2H, _, j0, hj0_eq, hdiv_eq, hwh0⟩ :=
                T.silent_height_rel jmax H h1H le_rfl hfalse
              have hj0_prec : (T.ewrites[j0]).iv.precedes (T.ewrites[jmax]).iv :=
                T.ew_seq j0.1 jmax.1 (by omega) jmax.isLt
              have hj0_r : (T.ewrites[j0]).iv.precedes r.op.iv :=
                ExecInterval.precedes_trans hj0_prec hjmax_prec
              rcases hj0_r with ⟨e0, he0, hlt0⟩
              obtain ⟨eh0, heh0, heh0_le⟩ := T.switch_end_le (T.ewrites[j0])
                (List.getElem_mem j0.isLt) H h1H le_rfl e0 he0
              exact Or.inr ⟨h2H, j0, hj0_eq, hdiv_eq, hwh0, eh0, heh0, by omega⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          refine ⟨none, r.nodeIdx_root, ?_⟩
          intro j hj
          have hmem : j ∈ precSet := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
          rw [hne] at hmem
          exact Finset.notMem_empty j hmem
    | succ step ih =>
        obtain ⟨cand, hcand⟩ := ih (by omega)
        let h := H - step
        have hh1 : 1 ≤ h := by omega
        have hhH : h ≤ H := by omega
        have hsub_eq : H - (step + 1) = h - 1 := by omega
        rw [hsub_eq]
        have hnode_pred : r.nodeIdx (h - 1) = r.nodeIdx h * 2 ^ k + r.rDir h :=
          r.nodeIdx_pred hh1 hhH
        have hobs := T.obs_regular r hr h hh1 hhH
        cases hobs_eq : r.obsWrite h with
        | none =>
            rw [hobs_eq] at hobs
            rcases hobs with ⟨hdir0, hno_done⟩
            cases cand with
            | none =>
                rcases hcand with ⟨hnode0, hnoprec⟩
                refine ⟨none, ?_, hnoprec⟩
                rw [hnode_pred, hnode0, hdir0]
                simp
            | some j =>
                rcases hcand with ⟨htarget, _, _, hswitch, _⟩
                obtain ⟨eh, heh, hlt, hwh⟩ := hswitch hh1
                rcases hwh with htrue | ⟨_, j0, _, hdiv_eq, hwh0, eh0, heh0, hlt0⟩
                · exact False.elim (hno_done j htarget htrue eh heh hlt)
                · have ht0 : (T.ewrites[j0]).target / (2 ^ k) ^ h = r.nodeIdx h := by
                    rw [div_pow_eq_of_div_eq hh1 hdiv_eq, htarget]
                  exact False.elim (hno_done j0 ht0 hwh0 eh0 heh0 hlt0)
        | some jbw =>
            rw [hobs_eq] at hobs
            rcases hobs with ⟨hjbw_lt, hbw_wh, hbw_idx, hbw_dir, hbw_start, hbw_latest⟩
            let jb : Fin T.ewrites.length := ⟨jbw, hjbw_lt⟩
            have hbw_wh' : (T.ewrites[jb]).writesHeight h = true := hbw_wh
            have hbw_start' : ((T.ewrites[jb]).switchIv h).startCfg ≤ r.rBaseEnd h := hbw_start
            have hbw_target_pred : (T.ewrites[jb]).target / (2 ^ k) ^ (h - 1) =
                r.nodeIdx (h - 1) := by
              rw [hnode_pred, ← hbw_idx, ← hbw_dir]
              exact (div_pow_mul_add_mod hh1).symm
            have hbw_conc : ¬ P_prec jb → (T.ewrites[jb]).iv.concurrent r.op.iv := by
              intro hnot
              refine ⟨hnot, ?_⟩
              rintro ⟨er, her, hlt_r⟩
              have hstart_ew := T.switch_start_ge (T.ewrites[jb]) (List.getElem_mem hjbw_lt)
                h hh1 hhH
              have hbase_end := (r.rBase_in_op h hh1 hhH).2
              rw [r.end_eq] at her; cases her
              omega
            have hbw_silent_guard :
                1 ≤ h - 1 →
                  (∀ h', 2 ≤ h' → h' ≤ H → (T.ewrites[jb]).writesHeight h' = false) →
                    P_prec jb := by
              intro h1 hall
              have hh2 : 2 ≤ h := by omega
              have hfalse := hall h hh2 hhH
              rw [hbw_wh'] at hfalse
              cases hfalse
            have hbw_lower : 1 ≤ h - 1 →
                ∃ eh, ((T.ewrites[jb]).switchIv (h - 1)).endCfg = some eh ∧
                  eh < (r.rBaseIv (h - 1)).startCfg ∧
                  ((T.ewrites[jb]).writesHeight (h - 1) = true ∨
                   (2 ≤ h - 1 ∧ ∃ j0 : Fin T.ewrites.length, j0.1 + 1 = jb.1 ∧
                     (T.ewrites[j0]).target / 2 ^ k = (T.ewrites[jb]).target / 2 ^ k ∧
                     (T.ewrites[j0]).writesHeight (h - 1) = true ∧
                     ∃ eh0, ((T.ewrites[j0]).switchIv (h - 1)).endCfg = some eh0 ∧
                       eh0 < (r.rBaseIv (h - 1)).startCfg)) := by
              intro hh_pred
              have hh2 : 2 ≤ h := by omega
              have hbu := T.switch_bottomUp (T.ewrites[jb]) (List.getElem_mem hjbw_lt)
                h hh2 hhH hbw_wh'
              rcases hbu with ⟨eh_prev, heh_prev, hlt_prev⟩
              have hprec_r : (r.rBaseIv h).precedes (r.rBaseIv (h - 1)) := by
                have heq_h : (h - 1) + 1 = h := by omega
                have := r.rBase_topDown (h - 1) hh_pred (by omega)
                rwa [heq_h] at this
              rcases hprec_r with ⟨er_h, her_h, hlt_rh⟩
              have heh_eq := r.rBaseEnd_eq h hh1 hhH
              rw [heh_eq] at her_h; cases her_h
              refine ⟨eh_prev, heh_prev, by omega, ?_⟩
              by_cases hwhp : (T.ewrites[jb]).writesHeight (h - 1) = true
              · exact Or.inl hwhp
              · have hfalse : (T.ewrites[jb]).writesHeight (h - 1) = false :=
                  Bool.eq_false_iff.2 hwhp
                obtain ⟨h2p, _, j0, hj0_eq, hdiv_eq, hwh0⟩ :=
                  T.silent_height_rel jb (h - 1) hh_pred (by omega) hfalse
                have hj0_prec := T.ew_seq j0.1 jb.1 (by omega) jb.isLt
                have hsw_end := T.switch_end_le (T.ewrites[j0]) (List.getElem_mem j0.isLt)
                  (h - 1) hh_pred (by omega)
                rcases hj0_prec with ⟨e0, he0, hlt0⟩
                obtain ⟨eh0, heh0, heh0_le⟩ := hsw_end e0 he0
                have hstart_jb := T.switch_start_ge (T.ewrites[jb])
                  (List.getElem_mem hjbw_lt) h hh1 hhH
                have hlt0' : e0 < (T.ewrites[jb]).iv.startCfg := hlt0
                have hlt_eh0 : eh0 < (r.rBaseIv (h - 1)).startCfg := by omega
                exact Or.inr ⟨h2p, j0, hj0_eq, hdiv_eq, hwh0, eh0, heh0, hlt_eh0⟩
            cases cand with
            | none =>
                exact ⟨some jb, hbw_target_pred, fun j' hj' => False.elim (hcand.2 j' hj'),
                  hbw_silent_guard, hbw_lower, hbw_conc⟩
            | some j =>
                rcases hcand with ⟨htarget, hmax, hj_silent, hswitch, hconc⟩
                obtain ⟨eh, heh, hlt, hwh⟩ := hswitch hh1
                by_cases hj_le : j.1 ≤ jb.1
                · exact ⟨some jb, hbw_target_pred, fun j' hj' => le_trans (hmax j' hj') hj_le,
                    hbw_silent_guard, hbw_lower, hbw_conc⟩
                · have hlt_jb_j : jb.1 < j.1 := by omega
                  rcases hwh with htrue | ⟨_, j0, _, hdiv_eq, hwh0, eh0, heh0, hlt0⟩
                  · exact False.elim (hbw_latest j hlt_jb_j htarget htrue eh heh hlt)
                  · by_cases hlt_jb_j0 : jb.1 < j0.1
                    · have ht0 : (T.ewrites[j0]).target / (2 ^ k) ^ h = r.nodeIdx h := by
                        rw [div_pow_eq_of_div_eq hh1 hdiv_eq, htarget]
                      exact False.elim (hbw_latest j0 hlt_jb_j0 ht0 hwh0 eh0 heh0 hlt0)
                    · have heq_jb_j0 : jb = j0 := Fin.ext (by omega)
                      have hdiv_jb_j : (T.ewrites[jb]).target / 2 ^ k =
                          (T.ewrites[j]).target / 2 ^ k :=
                        (congrArg (fun x => (T.ewrites[x]).target / 2 ^ k) heq_jb_j0).trans hdiv_eq
                      have hj_target_pred : (T.ewrites[j]).target / (2 ^ k) ^ (h - 1) =
                          r.nodeIdx (h - 1) := by
                        rw [div_pow_eq_of_div_eq (by omega) hdiv_jb_j.symm]
                        exact hbw_target_pred
                      have hfalse_j : (T.ewrites[j]).writesHeight h = false := by
                        by_cases hwt : (T.ewrites[j]).writesHeight h = true
                        · exact False.elim (hbw_latest j hlt_jb_j htarget hwt eh heh hlt)
                        · exact Bool.eq_false_iff.2 hwt
                      have hall_j := (T.silent_height_rel j h hh1 hhH hfalse_j).2.1
                      have hPj : P_prec j := hj_silent hh1 hall_j
                      refine ⟨some j, hj_target_pred, hmax, fun _ _ => hPj, ?_, hconc⟩
                      intro hh_pred
                      rcases hPj with ⟨ej, hej, hlt_ej⟩
                      obtain ⟨eh_p, heh_p, heh_p_le⟩ := T.switch_end_le (T.ewrites[j])
                        (List.getElem_mem j.isLt) (h - 1) hh_pred (by omega) ej hej
                      have hstart_p := (r.rBase_in_op (h - 1) hh_pred (by omega)).1
                      refine ⟨eh_p, heh_p, by omega, ?_⟩
                      by_cases hwhp : (T.ewrites[j]).writesHeight (h - 1) = true
                      · exact Or.inl hwhp
                      · have hfalse : (T.ewrites[j]).writesHeight (h - 1) = false :=
                          Bool.eq_false_iff.2 hwhp
                        obtain ⟨h2p, _, j0', hj0'_eq, hdiv', hwh0'⟩ :=
                          T.silent_height_rel j (h - 1) hh_pred (by omega) hfalse
                        have hj0'_prec := T.ew_seq j0'.1 j.1 (by omega) j.isLt
                        rcases hj0'_prec with ⟨e0', he0', hlt0'⟩
                        have hj_end := (T.ewrites[j]).iv.valid ej hej
                        obtain ⟨eh0', heh0', heh0'_le⟩ := T.switch_end_le (T.ewrites[j0'])
                          (List.getElem_mem j0'.isLt) (h - 1) hh_pred (by omega) e0' he0'
                        have hlt0'' : e0' < (T.ewrites[j]).iv.startCfg := hlt0'
                        have hlt_eh0' : eh0' < (r.rBaseIv (h - 1)).startCfg := by omega
                        exact Or.inr ⟨h2p, j0', hj0'_eq, hdiv', hwh0', eh0', heh0', hlt_eh0'⟩
  obtain ⟨cand, hcand⟩ := hdown H (le_refl H)
  rw [Nat.sub_self] at hcand
  cases cand with
  | none =>
      rcases hcand with ⟨hnode0, hnoprec⟩
      left
      refine ⟨by rw [T.read_val_eq r hr, hnode0], ?_⟩
      intro ew hew
      obtain ⟨jN, hj_lt, hj⟩ := List.mem_iff_getElem.1 hew
      rw [← hj]
      exact hnoprec ⟨jN, hj_lt⟩
  | some j =>
      rcases hcand with ⟨htarget, hmax, _, _, hconc⟩
      simp only [pow_zero, Nat.div_one] at htarget
      right
      refine ⟨j, by rw [T.read_val_eq r hr, ← htarget], ?_⟩
      by_cases hP : P_prec j
      · exact Or.inl ⟨hP, hmax⟩
      · exact Or.inr (hconc hP)

/-! ## Section 3: Algorithm 1 (`Chaudhuri–Welch`) and Atomicity Refutation -/

/-- Canonical leaf value map for Algorithm 1 on `m ≥ 1` values: maps leaf index `idx < m` to
`⟨idx, _⟩` and any out-of-range padding leaf to `0`. -/
def alg1LeafVal (m : ℕ) (hm : 1 ≤ m) (idx : ℕ) : Fin m :=
  if h : idx < m then ⟨idx, h⟩ else ⟨0, hm⟩

/-- `alg1LeafVal m hm 0 = ⟨0, hm⟩`. -/
@[simp]
theorem alg1LeafVal_zero (m : ℕ) (hm : 1 ≤ m) : alg1LeafVal m hm 0 = ⟨0, hm⟩ := by
  simp [alg1LeafVal]

/-- `alg1LeafVal m hm v.1 = v` for any `v : Fin m`. -/
@[simp]
theorem alg1LeafVal_fin {m : ℕ} (hm : 1 ≤ m) (v : Fin m) :
    alg1LeafVal m hm v.1 = v := by
  simp [alg1LeafVal, v.isLt]

/-- Execution trace of Algorithm 1 (Chaudhuri & Welch's regular `m`-valued `2^k`-ary tree
register, `n` readers, `1 ≤ m, 1 ≤ k`). Every `RegularWrite` updates all switch heights
`1 .. layout.height` bottom-up. -/
structure Alg1Trace (n m k : ℕ) where
  -- Value domain size `m ≥ 1`.
  hm : 1 ≤ m
  -- Base-register width `k ≥ 1`.
  hk : 1 ≤ k
  -- Tree layout parameters.
  layout : TreeLayout m k
  -- Underlying `2^k`-ary tree switch trace.
  tree : TreeSwitchTrace n m k layout.height (Fin m) (alg1LeafVal m hm)
  -- Every `RegularWrite` updates all heights `1 .. layout.height`.
  all_heights : ∀ ew ∈ tree.ewrites, ∀ h, 1 ≤ h → h ≤ layout.height →
    ew.writesHeight h = true

/-- High-level write operations extracted from an `Alg1Trace`. -/
def Alg1Trace.writes {n m k : ℕ} (A : Alg1Trace n m k) : List (RegOpRecord n (Fin m)) :=
  A.tree.ewrites.map (fun ew => ⟨.writer, true, ⟨ew.target, ew.target_lt⟩, ew.iv⟩)

/-- High-level read operations extracted from an `Alg1Trace`. -/
def Alg1Trace.reads {n m k : ℕ} (A : Alg1Trace n m k) : List (RegOpRecord n (Fin m)) :=
  A.tree.reads.map (fun r => r.op)

/-- **Algorithm 1 Regularity Theorem:** Every valid `Alg1Trace` implements a regular `m`-valued
single-writer register over `2^k`-ary regular switches. -/
theorem alg1_isRegular {n m k : ℕ} (A : Alg1Trace n m k) :
    IsRegularRegTrace ⟨0, A.hm⟩ A.writes A.reads := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases List.mem_map.1 hw with ⟨ew, _, rfl⟩
    exact ⟨rfl, rfl⟩
  · intro r hr
    rcases List.mem_map.1 hr with ⟨rt, _, rfl⟩
    exact rt.op_isRead
  · intro i j hij hj
    simp only [Alg1Trace.writes, List.length_map] at hj
    simp only [Alg1Trace.writes, List.getElem_map]
    exact A.tree.ew_seq i j hij hj
  · intro r hr e he
    rcases List.mem_map.1 hr with ⟨rt, hrt, rfl⟩
    rcases tree_regular_read_spec A.tree rt hrt with ⟨hval, hnone⟩ | ⟨j, hval, hcase⟩
    · left
      refine ⟨by simpa [alg1LeafVal_zero] using hval, ?_⟩
      intro w hw
      rcases List.mem_map.1 hw with ⟨ew, hew, rfl⟩
      exact hnone ew hew
    · right
      let w : RegOpRecord n (Fin m) :=
        ⟨.writer, true, ⟨(A.tree.ewrites[j]).target, (A.tree.ewrites[j]).target_lt⟩,
          (A.tree.ewrites[j]).iv⟩
      have hw_mem : w ∈ A.writes :=
        List.mem_map.2 ⟨A.tree.ewrites[j], List.getElem_mem j.isLt, rfl⟩
      have hw_val : w.val = rt.op.val := by
        rw [hval]
        dsimp [w, alg1LeafVal]
        split_ifs with hlt
        · exact Fin.ext rfl
        · exact absurd (A.tree.ewrites[j]).target_lt hlt
      refine ⟨w, hw_mem, hw_val, ?_⟩
      rcases hcase with ⟨hprec, hlast⟩ | hconc
      · left
        refine ⟨hprec, ?_⟩
        intro w' hw' hprec'
        rcases List.mem_map.1 hw' with ⟨ew', hew', rfl⟩
        obtain ⟨j'N, hj'_lt, hj'⟩ := List.mem_iff_getElem.1 hew'
        have hle := hlast ⟨j'N, hj'_lt⟩ (by simpa [hj'] using hprec')
        rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · left
          have hfin : (⟨j'N, hj'_lt⟩ : Fin A.tree.ewrites.length) = j := Fin.ext heq
          have hew_eq : ew' = A.tree.ewrites[j] := by
            rw [← hj']
            exact congrArg (fun idx : Fin A.tree.ewrites.length => A.tree.ewrites[idx]) hfin
          simp [w, hew_eq]
        · right
          simpa [w, hj'] using A.tree.ew_seq j'N j.1 hlt j.isLt
      · exact Or.inr hconc

/-- **Algorithm 1 Space Bound:** Uses at most `4 * ⌈m / 2^k⌉` `k`-bit regular switch registers. -/
theorem alg1_space_bound {n m k : ℕ} (A : Alg1Trace n m k) :
    A.layout.totalNodes ≤ 4 * ceilDiv m (2 ^ k) :=
  A.layout.totalNodes_le

/-- **Algorithm 1 Step Complexity:** Each `RegularRead` and `RegularWrite` performs at most
`layout.height = max 1 ⌈⌈log₂ m⌉ / k⌉` base register accesses (`O((log m)/k)`, wait-free). -/
theorem alg1_step_bound {n m k : ℕ} (A : Alg1Trace n m k) :
    A.layout.height = max 1 (ceilDiv (ceilLog2 m) k) := rfl

private theorem alg1FlickerLayout : TreeLayout 2 1 := ⟨by decide, by decide⟩

private theorem alg1FlickerLayout_height : alg1FlickerLayout.height = 1 := by
  unfold TreeLayout.height ceilDiv ceilLog2
  have h1 : Nat.clog 2 2 ≤ 1 := Nat.clog_le_of_le_pow (by decide)
  omega

/-- Concrete `m = 2, k = 1` flickering Algorithm 1 trace witnessing that regular height-1
switches do not guarantee atomicity (linearizability): `Write(1)` on `[1, 6]` overlaps sequential
`Read₁` on `[2, 3]` (returning `1`) and `Read₂` on `[4, 5]` (returning `0`). -/
def alg1FlickerTrace : Alg1Trace 1 2 1 where
  hm := by decide
  hk := by decide
  layout := alg1FlickerLayout
  tree :=
    { hM := by decide
      hk := by decide
      hH := by decide
      hle := by decide
      ewrites :=
        [ { target := 1
            target_lt := by decide
            iv := ⟨1, some 6, by decide⟩
            switchIv := fun _ => ⟨1, some 6, by decide⟩
            writesHeight := fun _ => true } ]
      reads :=
        [ { op := ⟨.reader ⟨0, by decide⟩, false, ⟨1, by decide⟩, ⟨2, some 3, by decide⟩⟩
            op_isRead := rfl
            endCfg := 3
            end_eq := rfl
            rBaseIv := fun _ => ⟨2, some 3, by decide⟩
            rBaseEnd := fun _ => 3
            rBaseEnd_eq := fun _ _ _ => rfl
            rDir := fun _ => 1
            rDir_lt := fun _ _ _ => by decide
            rBase_in_op := fun _ _ _ => ⟨by decide, by decide⟩
            rBase_topDown := fun _ _ hlt => by
              have hH := alg1FlickerLayout_height
              change _ < alg1FlickerLayout.height at hlt
              omega
            obsWrite := fun _ => some 0 }
        , { op := ⟨.reader ⟨0, by decide⟩, false, ⟨0, by decide⟩, ⟨4, some 5, by decide⟩⟩
            op_isRead := rfl
            endCfg := 5
            end_eq := rfl
            rBaseIv := fun _ => ⟨4, some 5, by decide⟩
            rBaseEnd := fun _ => 5
            rBaseEnd_eq := fun _ _ _ => rfl
            rDir := fun _ => 0
            rDir_lt := fun _ _ _ => by decide
            rBase_in_op := fun _ _ _ => ⟨by decide, by decide⟩
            rBase_topDown := fun _ _ hlt => by
              have hH := alg1FlickerLayout_height
              change _ < alg1FlickerLayout.height at hlt
              omega
            obsWrite := fun _ => none } ]
      ew_seq := fun i j hij hj => by simp at hj; omega
      read_val_eq := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rfl
      switch_start_ge := fun ew hew _ _ _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hew
        subst hew
        exact le_rfl
      switch_end_le := fun ew hew _ _ _ e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hew
        subst hew
        cases he
        exact ⟨6, rfl, le_rfl⟩
      switch_bottomUp := fun _ _ h hh2 hhH _ => by
        have hH := alg1FlickerLayout_height
        change h ≤ alg1FlickerLayout.height at hhH
        omega
      silent_height_rel := fun j h _ _ hfalse => by
        have hlen : j.1 < 1 := by simp
        have hj0 : j = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp hlen)
        subst hj0
        simp at hfalse
      obs_regular := fun r hr h hh1 hhH => by
        have hH := alg1FlickerLayout_height
        change h ≤ alg1FlickerLayout.height at hhH
        have hh_eq : h = 1 := by omega
        subst hh_eq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · refine ⟨Nat.zero_lt_succ 0, rfl, ?_, rfl, by decide, ?_⟩
          · conv_rhs => arg 2; rw [← hH]
            rw [TreeReadStep.nodeIdx_root]
            rfl
          · intro j' hgt
            have hlen' : j'.1 < 1 := by simp
            omega
        · refine ⟨rfl, ?_⟩
          intro j _ _ eh heh
          have hlen : j.1 < 1 := by simp
          have hj0 : j = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp hlen)
          subst hj0
          cases heh
          decide }
  all_heights := fun ew hew _ _ _ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hew
    subst hew
    rfl

/-- **Refutation Witness (`Alg 1` is not atomic):** `alg1FlickerTrace` is regular (`alg1_isRegular`),
yet fails atomicity (`¬ IsAtomicRegTrace 0 writes reads`) because `Read₁` returns `1` on `[2, 3]`
and `Read₂` returns `0` on `[4, 5]`. -/
theorem alg1_flicker_not_atomic :
    IsRegularRegTrace ⟨0, alg1FlickerTrace.hm⟩ alg1FlickerTrace.writes alg1FlickerTrace.reads ∧
    ¬ IsAtomicRegTrace ⟨0, alg1FlickerTrace.hm⟩
        alg1FlickerTrace.writes alg1FlickerTrace.reads := by
  refine ⟨alg1_isRegular alg1FlickerTrace, ?_⟩
  rintro ⟨hat⟩
  let w0 : Fin alg1FlickerTrace.writes.length :=
    ⟨0, by simp only [alg1FlickerTrace, Alg1Trace.writes, List.length_map, List.length_cons,
      List.length_nil]; exact Nat.zero_lt_succ 0⟩
  let r0 : Fin alg1FlickerTrace.reads.length :=
    ⟨0, by simp only [alg1FlickerTrace, Alg1Trace.reads, List.length_map, List.length_cons,
      List.length_nil]; decide⟩
  let r1 : Fin alg1FlickerTrace.reads.length :=
    ⟨1, by simp only [alg1FlickerTrace, Alg1Trace.reads, List.length_map, List.length_cons,
      List.length_nil]; decide⟩
  have hw0 := Option.isSome_iff_exists.mp (hat.w_complete_lin w0 rfl)
  obtain ⟨pw, hpw⟩ := hw0
  have hr0 := Option.isSome_iff_exists.mp (hat.r_complete_lin r0 rfl)
  obtain ⟨pr0, hpr0⟩ := hr0
  have hr1 := Option.isSome_iff_exists.mp (hat.r_complete_lin r1 rfl)
  obtain ⟨pr1, hpr1⟩ := hr1
  have hpr0_iv := (hat.r_in_iv r0 pr0 hpr0).1
  have hpr1_iv := (hat.r_in_iv r1 pr1 hpr1).1
  have hpr0_le : pr0.1 ≤ 3 := hpr0_iv.2 3 rfl
  have hpr1_ge : 4 ≤ pr1.1 := hpr1_iv.1
  have hpw_le_pr0 : pw.1 ≤ pr0.1 := by
    rcases hat.read_correct r0 pr0 hpr0 with ⟨hval0, _⟩ | ⟨iw, pw', hpw', hlt, _, _⟩
    · simp [alg1FlickerTrace, Alg1Trace.reads, r0] at hval0
    · have hiw0 : iw = w0 := Fin.ext (by
        have := iw.isLt; simp [alg1FlickerTrace, Alg1Trace.writes] at this; dsimp [w0]; omega)
      subst hiw0
      rw [hpw] at hpw'; cases hpw'
      rcases hlt with h | ⟨h, _⟩ <;> omega
  have hpr1_lt_pw : pr1.1 ≤ pw.1 := by
    rcases hat.read_correct r1 pr1 hpr1 with ⟨_, hnone⟩ | ⟨iw, pw', hpw', _, hval1, _⟩
    · have hlt := hnone w0 pw hpw
      rcases hlt with h | ⟨h, _⟩ <;> omega
    · have hiw0 : iw = w0 := Fin.ext (by
        have := iw.isLt; simp [alg1FlickerTrace, Alg1Trace.writes] at this; dsimp [w0]; omega)
      subst hiw0
      simp [alg1FlickerTrace, Alg1Trace.reads, Alg1Trace.writes, r1, w0] at hval1
  omega

/-! ## Section 4: Unified Height-1 Atomic Tree Switch (`TreeAtomicTrace`) -/

/-- Execution trace of a height-1 atomic `2^k`-ary tree protocol (`Algorithm 2` and the
wait-free modulo-`m` counter). Every write `W` executes a regular prefix `RW₁` targeting a
left leaf (`oldval`) followed by a single atomic height-1 switch step `RW₂` at `linStep`
targeting a sibling right leaf (`val`) under the same height-1 parent. -/
structure TreeAtomicTrace (n M k H : ℕ) (Val : Type) (leafVal : ℕ → Val) (initVal : Val) where
  -- Initial value coincides with leaf `0`.
  init_eq : leafVal 0 = initVal
  -- Underlying `2^k`-ary tree trace over `RW₁`/`RW₂` steps.
  tree : TreeSwitchTrace n M k H Val leafVal
  -- High-level write operations (`Write` or `Increment`).
  writes : List (RegOpRecord n Val)
  -- High-level read operations (`Read` or `ReadCounter`).
  reads : List (RegOpRecord n Val)
  -- High-level writes are writer writes.
  writes_valid : ∀ w ∈ writes, w.isWrite = true ∧ w.proc = .writer
  -- High-level reads are reader reads.
  reads_valid : ∀ r ∈ reads, r.isWrite = false
  -- Every high-level read starts at configuration `≥ 1`.
  reads_pos : ∀ r ∈ reads, 1 ≤ r.iv.startCfg
  -- High-level writes are sequential (single writer).
  writes_seq : ∀ i j, (hij : i < j) → (hj : j < writes.length) →
    (writes[i]'(Nat.lt_trans hij hj)).iv.precedes (writes[j]'hj).iv
  -- Number of tree reads matches `reads.length`.
  reads_len : tree.reads.length = reads.length
  -- Correspondence between `reads` and `tree.reads`.
  reads_match : ∀ ir : Fin reads.length,
    (tree.reads[ir.1]'(reads_len.symm ▸ ir.isLt)).op.val = (reads[ir]).val ∧
    (tree.reads[ir.1]'(reads_len.symm ▸ ir.isLt)).op.iv = (reads[ir]).iv
  -- Linearization step (height-1 atomic switch `line 3`) of each high-level write.
  linStep : Fin writes.length → Option ℕ
  -- Every complete high-level write completes its height-1 atomic switch.
  linStep_complete : ∀ iw : Fin writes.length,
    (writes[iw]).iv.endCfg.isSome → (linStep iw).isSome
  -- Every `linStep` lies inside its write's execution interval (`≥ 1`).
  linStep_in_iv : ∀ iw t, linStep iw = some t →
    (writes[iw]).iv.contains t ∧ 1 ≤ t
  -- `linStep` is strictly increasing across sequential writes.
  linStep_mono : ∀ i j : Fin writes.length, ∀ ti tj,
    i < j → linStep i = some ti → linStep j = some tj → ti < tj
  -- No writer `linStep` coincides with a reader's first configuration step.
  lin_ne_read_start : ∀ iw t, linStep iw = some t →
    ∀ ir : Fin reads.length, t ≠ (reads[ir]).iv.startCfg
  -- Index of the high-level write owning each `ewrites[j]`.
  ewWriteIdx : Fin tree.ewrites.length → Fin writes.length
  -- Every `ewrites` step starts on or after its owning high-level write starts.
  ew_start_ge : ∀ j : Fin tree.ewrites.length,
    (writes[ewWriteIdx j]).iv.startCfg ≤ (tree.ewrites[j]).iv.startCfg
  -- Whether `ewrites[j]` is the second (`RW₂` atomic switch) step of its write.
  ewIsSecond : Fin tree.ewrites.length → Bool
  -- `ewrites` steps respect write order and `RW₁ < RW₂`.
  ew_mono : ∀ j1 j2 : Fin tree.ewrites.length, j1 < j2 →
    (ewWriteIdx j1).1 < (ewWriteIdx j2).1 ∨
    (ewWriteIdx j1 = ewWriteIdx j2 ∧ ewIsSecond j1 = false ∧ ewIsSecond j2 = true)
  -- `RW₁` targets the value preceding write `ewWriteIdx j` (`initVal` for write `0`).
  ew_rw1_val : ∀ j : Fin tree.ewrites.length, ewIsSecond j = false →
    leafVal (tree.ewrites[j]).target =
      if _h0 : (ewWriteIdx j).1 = 0 then initVal
      else (writes[(ewWriteIdx j).1 - 1]'(by omega)).val
  -- `RW₂` runs at the singleton interval `[t, t]` of `linStep` and targets `(writes[iw]).val`.
  ew_rw2_spec : ∀ j : Fin tree.ewrites.length, ewIsSecond j = true →
    ∃ t, linStep (ewWriteIdx j) = some t ∧
      (tree.ewrites[j]).iv.startCfg = t ∧
      (tree.ewrites[j]).iv.endCfg = some t ∧
      leafVal (tree.ewrites[j]).target = (writes[ewWriteIdx j]).val
  -- Every write reaching `linStep` has a corresponding `RW₂` entry in `tree.ewrites`.
  rw2_of_linStep : ∀ iw t, linStep iw = some t →
    ∃ j : Fin tree.ewrites.length, ewIsSecond j = true ∧ ewWriteIdx j = iw

-- Helper for Case 2a of `treeAtomic_isAtomic`: when a previous write `iw_last` linearized
-- before `r.startCfg` and no write of `r.val` linearized inside `r.iv`, `r` returns `writes[iw_last].val`.
private theorem treeAtomic_case2a_val {n M k H : ℕ} {Val : Type} {leafVal : ℕ → Val}
    {initVal : Val} (A : TreeAtomicTrace n M k H Val leafVal initVal) (ir : Fin A.reads.length)
    (iw_last : Fin A.writes.length) (t_last : ℕ) (ht_last : A.linStep iw_last = some t_last)
    (ht_last_lt : t_last < (A.reads[ir]).iv.startCfg)
    (hmax_prev : ∀ iw' : Fin A.writes.length, ∀ t',
      A.linStep iw' = some t' → t' < (A.reads[ir]).iv.startCfg → iw'.1 ≤ iw_last.1)
    (hno_hit : ∀ iw : Fin A.writes.length, ∀ t, A.linStep iw = some t →
      (A.reads[ir]).iv.contains t → (A.writes[iw]).val ≠ (A.reads[ir]).val) :
    (A.reads[ir]).val = (A.writes[iw_last]).val := by
  classical
  by_contra hval_ne
  have hir_len : ir.1 < A.tree.reads.length := A.reads_len.symm ▸ ir.isLt
  let tr := A.tree.reads[ir.1]'hir_len
  have htr_mem : tr ∈ A.tree.reads := List.getElem_mem hir_len
  have htr_val : tr.op.val = (A.reads[ir]).val := (A.reads_match ir).1
  have htr_iv : tr.op.iv = (A.reads[ir]).iv := (A.reads_match ir).2
  obtain ⟨j_last, hj_last_sec, hj_last_iw⟩ := A.rw2_of_linStep iw_last t_last ht_last
  obtain ⟨t_last', ht_last', _, hj_last_end, hj_last_val⟩ := A.ew_rw2_spec j_last hj_last_sec
  rw [hj_last_iw, ht_last] at ht_last'
  cases ht_last'
  have hj_last_prec : (A.tree.ewrites[j_last]).iv.precedes tr.op.iv :=
    ⟨t_last, hj_last_end, by rw [htr_iv]; exact ht_last_lt⟩
  let goodSet : Finset (Fin A.tree.ewrites.length) := Finset.univ.filter (fun j =>
    leafVal (A.tree.ewrites[j]).target = (A.reads[ir]).val ∧
    (A.tree.ewrites[j]).iv.concurrent tr.op.iv)
  have hgood_ne : goodSet.Nonempty := by
    rcases tree_regular_read_spec A.tree tr htr_mem with ⟨_, hnone⟩ | ⟨j, hj_val, hj_case⟩
    · exact False.elim (hnone (A.tree.ewrites[j_last]) (List.getElem_mem j_last.isLt) hj_last_prec)
    · have hj_rval : leafVal (A.tree.ewrites[j]).target = (A.reads[ir]).val := by
        rw [← hj_val, htr_val]
      rcases hj_case with ⟨hj_prec, hj_max⟩ | hj_conc
      · have hj_le := hj_max j_last hj_last_prec
        rcases Nat.eq_or_lt_of_le hj_le with heq | hlt
        · have hfin : j_last = j := Fin.ext heq
          have hj_val' : leafVal (A.tree.ewrites[j]).target = (A.writes[iw_last]).val := by
            simpa [← hfin, hj_last_iw] using hj_last_val
          rw [hj_val'] at hj_rval
          exact False.elim (hval_ne hj_rval.symm)
        · have hew_ord := A.ew_mono j_last j hlt
          rcases hew_ord with hidx_lt | ⟨_, hsec_f, _⟩
          · by_cases hcase_next : (A.ewWriteIdx j).1 = iw_last.1 + 1 ∧ A.ewIsSecond j = false
            · have hrw1 := A.ew_rw1_val j hcase_next.2
              have hne0 : (A.ewWriteIdx j).1 ≠ 0 := by omega
              simp only [hne0, ↓reduceDIte] at hrw1
              have hsub1 : (A.ewWriteIdx j).1 - 1 = iw_last.1 := by omega
              have hrw1' : leafVal (A.tree.ewrites[j]).target = (A.writes[iw_last]).val := by
                simpa [hsub1] using hrw1
              rw [hrw1'] at hj_rval
              exact False.elim (hval_ne hj_rval.symm)
            · have hiw1_lt : iw_last.1 + 1 < A.writes.length := by
                have := (A.ewWriteIdx j).isLt; omega
              let iw1 : Fin A.writes.length := ⟨iw_last.1 + 1, hiw1_lt⟩
              have h_ex1 : ∃ t1, A.linStep iw1 = some t1 ∧ t1 < (A.reads[ir]).iv.startCfg := by
                by_cases heq1 : (A.ewWriteIdx j).1 = iw_last.1 + 1
                · have hsec_t : A.ewIsSecond j = true := by
                    cases h : A.ewIsSecond j
                    · exact False.elim (hcase_next ⟨heq1, h⟩)
                    · rfl
                  obtain ⟨tj, htj, _, hj_end, _⟩ := A.ew_rw2_spec j hsec_t
                  have hfin_eq : A.ewWriteIdx j = iw1 := Fin.ext heq1
                  rw [hfin_eq] at htj
                  rcases hj_prec with ⟨ej, hej, hlt_ej⟩
                  rw [hj_end] at hej; cases hej
                  rw [htr_iv] at hlt_ej
                  exact ⟨tj, htj, hlt_ej⟩
                · have h1_lt : iw1.1 < (A.ewWriteIdx j).1 := by
                    change iw_last.1 + 1 < (A.ewWriteIdx j).1
                    have hidx' : (A.ewWriteIdx j_last).1 < (A.ewWriteIdx j).1 := hidx_lt
                    rw [hj_last_iw] at hidx'
                    omega
                  have hprec_w := A.writes_seq iw1.1 (A.ewWriteIdx j).1 h1_lt (A.ewWriteIdx j).isLt
                  rcases hprec_w with ⟨ew1, hew1, hlt_ew1⟩
                  have hiw1_comp : (A.writes[iw1]).iv.endCfg.isSome :=
                    Option.isSome_iff_exists.mpr ⟨ew1, hew1⟩
                  obtain ⟨t1, ht1⟩ :=
                    Option.isSome_iff_exists.mp (A.linStep_complete iw1 hiw1_comp)
                  have ht1_le : t1 ≤ ew1 := (A.linStep_in_iv iw1 t1 ht1).1.2 ew1 hew1
                  have hj_start_ge :
                      (A.writes[(A.ewWriteIdx j).1]'(A.ewWriteIdx j).isLt).iv.startCfg ≤
                        (A.tree.ewrites[j]).iv.startCfg := A.ew_start_ge j
                  rcases hj_prec with ⟨ej, hej, hlt_ej⟩
                  have := (A.tree.ewrites[j]).iv.valid ej hej
                  rw [htr_iv] at hlt_ej
                  exact ⟨t1, ht1, by omega⟩
              obtain ⟨t1, ht1, ht1_lt⟩ := h_ex1
              have hle1 := hmax_prev iw1 t1 ht1 ht1_lt
              change iw_last.1 + 1 ≤ iw_last.1 at hle1
              omega
          · rw [hsec_f] at hj_last_sec; cases hj_last_sec
      · exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj_rval, hj_conc⟩⟩
  let jstar := goodSet.min' hgood_ne
  have hjstar_mem := Finset.mem_filter.1 (Finset.min'_mem goodSet hgood_ne)
  have hjstar_val := hjstar_mem.2.1
  have hjstar_conc := hjstar_mem.2.2
  by_cases hjstar_sec : A.ewIsSecond jstar = true
  · obtain ⟨tstar, htstar, hjstar_start, hjstar_end, hjstar_wval⟩ := A.ew_rw2_spec jstar hjstar_sec
    have hcontain : (A.reads[ir]).iv.contains tstar := by
      refine ⟨?_, ?_⟩
      · by_contra hlt_s
        have hlt' : tstar < (A.reads[ir]).iv.startCfg := by omega
        exact hjstar_conc.1 ⟨tstar, hjstar_end, by rw [htr_iv]; exact hlt'⟩
      · intro e he
        by_contra hlt_e
        have hlt' : e < (A.tree.ewrites[jstar]).iv.startCfg := by rw [hjstar_start]; omega
        exact hjstar_conc.2 ⟨e, by rw [htr_iv]; exact he, hlt'⟩
    have hwval_eq : (A.writes[A.ewWriteIdx jstar]).val = (A.reads[ir]).val := by
      rw [← hjstar_wval, hjstar_val]
    exact False.elim (hno_hit (A.ewWriteIdx jstar) tstar htstar hcontain hwval_eq)
  · have hjstar_f : A.ewIsSecond jstar = false := Bool.eq_false_iff.2 hjstar_sec
    have hrw1 := A.ew_rw1_val jstar hjstar_f
    by_cases hiw0 : (A.ewWriteIdx jstar).1 = 0
    · have hlt_j : jstar < j_last := by
        rcases Nat.lt_trichotomy jstar.1 j_last.1 with h | h | h
        · exact h
        · have hfin : jstar = j_last := Fin.ext h
          rw [hfin, hj_last_sec] at hjstar_f; cases hjstar_f
        · rcases A.ew_mono j_last jstar h with h1 | ⟨_, _, h2⟩
          · rw [hiw0] at h1; omega
          · rw [h2] at hjstar_f; cases hjstar_f
      exact False.elim (hjstar_conc.1
        (ExecInterval.precedes_trans (A.tree.ew_seq jstar.1 j_last.1 hlt_j j_last.isLt) hj_last_prec))
    · have hpos : 0 < (A.ewWriteIdx jstar).1 := Nat.pos_of_ne_zero hiw0
      let iw_prev : Fin A.writes.length := ⟨(A.ewWriteIdx jstar).1 - 1, by omega⟩
      have hcomp_prev : (A.writes[iw_prev]).iv.endCfg.isSome := by
        have hpw := A.writes_seq iw_prev.1 (A.ewWriteIdx jstar).1
          (Nat.sub_lt hpos Nat.one_pos) (A.ewWriteIdx jstar).isLt
        rcases hpw with ⟨ewp, hewp, _⟩
        exact Option.isSome_iff_exists.mpr ⟨ewp, hewp⟩
      obtain ⟨t_prev, ht_prev⟩ :=
        Option.isSome_iff_exists.mp (A.linStep_complete iw_prev hcomp_prev)
      obtain ⟨j_prev, hj_prev_sec, hj_prev_iw⟩ := A.rw2_of_linStep iw_prev t_prev ht_prev
      have hj_prev_lt : j_prev < jstar := by
        by_contra hnot
        have hle : jstar.1 ≤ j_prev.1 := by omega
        rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · have hfin : jstar = j_prev := Fin.ext heq
          rw [hfin, hj_prev_sec] at hjstar_f; cases hjstar_f
        · rcases A.ew_mono jstar j_prev hlt with h1 | ⟨h1, _, _⟩
          · rw [hj_prev_iw] at h1
            change (A.ewWriteIdx jstar).1 < (A.ewWriteIdx jstar).1 - 1 at h1
            omega
          · have h1' : (A.ewWriteIdx jstar).1 = (A.ewWriteIdx j_prev).1 := congrArg Fin.val h1
            rw [hj_prev_iw] at h1'
            change (A.ewWriteIdx jstar).1 = (A.ewWriteIdx jstar).1 - 1 at h1'
            omega
      have hj_prev_val : leafVal (A.tree.ewrites[j_prev]).target = (A.reads[ir]).val := by
        obtain ⟨_, _, _, _, hw2v⟩ := A.ew_rw2_spec j_prev hj_prev_sec
        have hw2v' : leafVal (A.tree.ewrites[j_prev]).target = (A.writes[iw_prev]).val := by
          simpa [hj_prev_iw] using hw2v
        have hrw1' : leafVal (A.tree.ewrites[jstar]).target = (A.writes[iw_prev]).val := by
          simpa [hiw0, iw_prev] using hrw1
        rw [hw2v', ← hrw1', hjstar_val]
      have hj_prev_conc : (A.tree.ewrites[j_prev]).iv.concurrent tr.op.iv := by
        constructor
        · intro hprec_p
          have ht_prev_lt : t_prev < (A.reads[ir]).iv.startCfg := by
            obtain ⟨tp, htp, _, hpend, _⟩ := A.ew_rw2_spec j_prev hj_prev_sec
            rw [hj_prev_iw, ht_prev] at htp; cases htp
            rcases hprec_p with ⟨ep, hep, hlt_ep⟩
            change (A.tree.ewrites[j_prev]).iv.endCfg = some ep at hep
            rw [hpend] at hep; cases hep
            rwa [← htr_iv]
          have hle_p := hmax_prev iw_prev t_prev ht_prev ht_prev_lt
          change iw_prev.1 ≤ iw_last.1 at hle_p
          rcases Nat.eq_or_lt_of_le hle_p with heq_p | hlt_p
          · have hfin_p : iw_prev = iw_last := Fin.ext heq_p
            obtain ⟨_, _, _, _, hw2v⟩ := A.ew_rw2_spec j_prev hj_prev_sec
            have hw2v' : leafVal (A.tree.ewrites[j_prev]).target = (A.writes[iw_last]).val := by
              simpa [hj_prev_iw, hfin_p] using hw2v
            rw [hw2v'] at hj_prev_val
            exact hval_ne hj_prev_val.symm
          · have hlt_jl : jstar < j_last := by
              rcases Nat.lt_trichotomy jstar.1 j_last.1 with h | h | h
              · exact h
              · have hfin : jstar = j_last := Fin.ext h
                rw [hfin, hj_last_sec] at hjstar_f; cases hjstar_f
              · rcases A.ew_mono j_last jstar h with h1 | ⟨_, _, h2⟩
                · rw [hj_last_iw] at h1
                  have hiw_prev_eq : iw_prev.1 + 1 = (A.ewWriteIdx jstar).1 := by
                    dsimp [iw_prev]; omega
                  omega
                · rw [h2] at hjstar_f; cases hjstar_f
            exact hjstar_conc.1
              (ExecInterval.precedes_trans
                (A.tree.ew_seq jstar.1 j_last.1 hlt_jl j_last.isLt) hj_last_prec)
        · intro hprec_r
          exact hjstar_conc.2
            (ExecInterval.precedes_trans hprec_r
              (A.tree.ew_seq j_prev.1 jstar.1 hj_prev_lt jstar.isLt))
      have hj_prev_mem : j_prev ∈ goodSet :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_prev_val, hj_prev_conc⟩
      have hle_star := Finset.min'_le goodSet j_prev hj_prev_mem
      omega

-- Helper for Case 2b of `treeAtomic_isAtomic`: when no write linearized before `r.startCfg` and
-- no write of `r.val` linearized inside `r.iv`, `r` returns `initVal`.
private theorem treeAtomic_case2b_val {n M k H : ℕ} {Val : Type} {leafVal : ℕ → Val}
    {initVal : Val} (A : TreeAtomicTrace n M k H Val leafVal initVal) (ir : Fin A.reads.length)
    (hno_prev : ∀ iw' : Fin A.writes.length, ∀ t',
      A.linStep iw' = some t' → ¬ t' < (A.reads[ir]).iv.startCfg)
    (hno_hit : ∀ iw : Fin A.writes.length, ∀ t, A.linStep iw = some t →
      (A.reads[ir]).iv.contains t → (A.writes[iw]).val ≠ (A.reads[ir]).val) :
    (A.reads[ir]).val = initVal := by
  classical
  by_contra hval_ne
  have hir_len : ir.1 < A.tree.reads.length := A.reads_len.symm ▸ ir.isLt
  let tr := A.tree.reads[ir.1]'hir_len
  have htr_mem : tr ∈ A.tree.reads := List.getElem_mem hir_len
  have htr_val : tr.op.val = (A.reads[ir]).val := (A.reads_match ir).1
  have htr_iv : tr.op.iv = (A.reads[ir]).iv := (A.reads_match ir).2
  let goodSet : Finset (Fin A.tree.ewrites.length) := Finset.univ.filter (fun j =>
    leafVal (A.tree.ewrites[j]).target = (A.reads[ir]).val ∧
    (A.tree.ewrites[j]).iv.concurrent tr.op.iv)
  have hgood_ne : goodSet.Nonempty := by
    rcases tree_regular_read_spec A.tree tr htr_mem with ⟨hval0, _⟩ | ⟨j, hj_val, hj_case⟩
    · rw [htr_val, A.init_eq] at hval0
      exact False.elim (hval_ne hval0)
    · have hj_rval : leafVal (A.tree.ewrites[j]).target = (A.reads[ir]).val := by
        rw [← hj_val, htr_val]
      rcases hj_case with ⟨hj_prec, _⟩ | hj_conc
      · by_cases hiw0 : (A.ewWriteIdx j).1 = 0 ∧ A.ewIsSecond j = false
        · have hrw1 := A.ew_rw1_val j hiw0.2
          simp only [hiw0.1, ↓reduceDIte] at hrw1
          rw [hrw1] at hj_rval
          exact False.elim (hval_ne hj_rval.symm)
        · let iw0 : Fin A.writes.length := ⟨0, by have := (A.ewWriteIdx j).isLt; omega⟩
          have h_ex0 : ∃ t0, A.linStep iw0 = some t0 ∧ t0 < (A.reads[ir]).iv.startCfg := by
            by_cases heq0 : (A.ewWriteIdx j).1 = 0
            · have hsec_t : A.ewIsSecond j = true := by
                cases h : A.ewIsSecond j
                · exact False.elim (hiw0 ⟨heq0, h⟩)
                · rfl
              obtain ⟨tj, htj, _, hj_end, _⟩ := A.ew_rw2_spec j hsec_t
              have hfin_eq : A.ewWriteIdx j = iw0 := Fin.ext heq0
              rw [hfin_eq] at htj
              rcases hj_prec with ⟨ej, hej, hlt_ej⟩
              rw [hj_end] at hej; cases hej
              rw [htr_iv] at hlt_ej
              exact ⟨tj, htj, hlt_ej⟩
            · have h0_lt : 0 < (A.ewWriteIdx j).1 := Nat.pos_of_ne_zero heq0
              have hpw := A.writes_seq 0 (A.ewWriteIdx j).1 h0_lt (A.ewWriteIdx j).isLt
              rcases hpw with ⟨e0, he0, _⟩
              have hcomp0 : (A.writes[iw0]).iv.endCfg.isSome :=
                Option.isSome_iff_exists.mpr ⟨e0, he0⟩
              obtain ⟨t0, ht0⟩ :=
                Option.isSome_iff_exists.mp (A.linStep_complete iw0 hcomp0)
              obtain ⟨j0, hj0_sec, hj0_iw⟩ := A.rw2_of_linStep iw0 t0 ht0
              have hj0_le_j : j0.1 ≤ j.1 := by
                by_contra hnot
                have hlt := A.ew_mono j j0 (by omega)
                rcases hlt with h1 | ⟨h1, _, _⟩
                · rw [hj0_iw] at h1; change (A.ewWriteIdx j).1 < 0 at h1; omega
                · have h00 : (A.ewWriteIdx j).1 = 0 := by rw [h1, hj0_iw]
                  exact absurd h00 heq0
              obtain ⟨tj0, htj0, _, hj0_end, _⟩ := A.ew_rw2_spec j0 hj0_sec
              rw [hj0_iw, ht0] at htj0; cases htj0
              rcases Nat.eq_or_lt_of_le hj0_le_j with heq | hlt
              · have hfin : j0 = j := Fin.ext heq
                rw [← hfin] at hj_prec
                rcases hj_prec with ⟨e0', he0', hlt_e0⟩
                change (A.tree.ewrites[j0]).iv.endCfg = some e0' at he0'
                rw [hj0_end] at he0'; cases he0'
                rw [htr_iv] at hlt_e0
                exact ⟨t0, ht0, hlt_e0⟩
              · have hprec0 := ExecInterval.precedes_trans
                  (A.tree.ew_seq j0.1 j.1 hlt j.isLt) hj_prec
                rcases hprec0 with ⟨e0', he0', hlt_e0⟩
                change (A.tree.ewrites[j0]).iv.endCfg = some e0' at he0'
                rw [hj0_end] at he0'; cases he0'
                rw [htr_iv] at hlt_e0
                exact ⟨t0, ht0, hlt_e0⟩
          obtain ⟨t0, ht0, ht0_lt⟩ := h_ex0
          exact False.elim (hno_prev iw0 t0 ht0 ht0_lt)
      · exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj_rval, hj_conc⟩⟩
  let jstar := goodSet.min' hgood_ne
  have hjstar_mem := Finset.mem_filter.1 (Finset.min'_mem goodSet hgood_ne)
  have hjstar_val := hjstar_mem.2.1
  have hjstar_conc := hjstar_mem.2.2
  by_cases hjstar_sec : A.ewIsSecond jstar = true
  · obtain ⟨tstar, htstar, hjstar_start, hjstar_end, hjstar_wval⟩ := A.ew_rw2_spec jstar hjstar_sec
    have hcontain : (A.reads[ir]).iv.contains tstar := by
      refine ⟨?_, ?_⟩
      · by_contra hlt_s
        have hlt' : tstar < (A.reads[ir]).iv.startCfg := by omega
        exact hjstar_conc.1 ⟨tstar, hjstar_end, by rw [htr_iv]; exact hlt'⟩
      · intro e he
        by_contra hlt_e
        have hlt' : e < (A.tree.ewrites[jstar]).iv.startCfg := by rw [hjstar_start]; omega
        exact hjstar_conc.2 ⟨e, by rw [htr_iv]; exact he, hlt'⟩
    have hwval_eq : (A.writes[A.ewWriteIdx jstar]).val = (A.reads[ir]).val := by
      rw [← hjstar_wval, hjstar_val]
    exact False.elim (hno_hit (A.ewWriteIdx jstar) tstar htstar hcontain hwval_eq)
  · have hjstar_f : A.ewIsSecond jstar = false := Bool.eq_false_iff.2 hjstar_sec
    have hrw1 := A.ew_rw1_val jstar hjstar_f
    by_cases hiw0 : (A.ewWriteIdx jstar).1 = 0
    · simp only [hiw0, ↓reduceDIte] at hrw1
      rw [hrw1] at hjstar_val
      exact False.elim (hval_ne hjstar_val.symm)
    · have hpos : 0 < (A.ewWriteIdx jstar).1 := Nat.pos_of_ne_zero hiw0
      let iw_prev : Fin A.writes.length := ⟨(A.ewWriteIdx jstar).1 - 1, by omega⟩
      have hcomp_prev : (A.writes[iw_prev]).iv.endCfg.isSome := by
        have hpw := A.writes_seq iw_prev.1 (A.ewWriteIdx jstar).1
          (Nat.sub_lt hpos Nat.one_pos) (A.ewWriteIdx jstar).isLt
        rcases hpw with ⟨ewp, hewp, _⟩
        exact Option.isSome_iff_exists.mpr ⟨ewp, hewp⟩
      obtain ⟨t_prev, ht_prev⟩ :=
        Option.isSome_iff_exists.mp (A.linStep_complete iw_prev hcomp_prev)
      obtain ⟨j_prev, hj_prev_sec, hj_prev_iw⟩ := A.rw2_of_linStep iw_prev t_prev ht_prev
      have hj_prev_lt : j_prev < jstar := by
        by_contra hnot
        have hle : jstar.1 ≤ j_prev.1 := by omega
        rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · have hfin : jstar = j_prev := Fin.ext heq
          rw [hfin, hj_prev_sec] at hjstar_f; cases hjstar_f
        · rcases A.ew_mono jstar j_prev hlt with h1 | ⟨h1, _, _⟩
          · rw [hj_prev_iw] at h1
            change (A.ewWriteIdx jstar).1 < (A.ewWriteIdx jstar).1 - 1 at h1
            omega
          · have h1' : (A.ewWriteIdx jstar).1 = (A.ewWriteIdx j_prev).1 := congrArg Fin.val h1
            rw [hj_prev_iw] at h1'
            change (A.ewWriteIdx jstar).1 = (A.ewWriteIdx jstar).1 - 1 at h1'
            omega
      have hj_prev_val : leafVal (A.tree.ewrites[j_prev]).target = (A.reads[ir]).val := by
        obtain ⟨_, _, _, _, hw2v⟩ := A.ew_rw2_spec j_prev hj_prev_sec
        have hw2v' : leafVal (A.tree.ewrites[j_prev]).target = (A.writes[iw_prev]).val := by
          simpa [hj_prev_iw] using hw2v
        have hrw1' : leafVal (A.tree.ewrites[jstar]).target = (A.writes[iw_prev]).val := by
          simpa [hiw0, iw_prev] using hrw1
        rw [hw2v', ← hrw1', hjstar_val]
      have hj_prev_conc : (A.tree.ewrites[j_prev]).iv.concurrent tr.op.iv := by
        constructor
        · intro hprec_p
          obtain ⟨tp, htp, _, hpend, _⟩ := A.ew_rw2_spec j_prev hj_prev_sec
          rw [hj_prev_iw, ht_prev] at htp; cases htp
          rcases hprec_p with ⟨ep, hep, hlt_ep⟩
          change (A.tree.ewrites[j_prev]).iv.endCfg = some ep at hep
          rw [hpend] at hep; cases hep
          rw [htr_iv] at hlt_ep
          exact hno_prev iw_prev t_prev ht_prev hlt_ep
        · intro hprec_r
          exact hjstar_conc.2
            (ExecInterval.precedes_trans hprec_r
              (A.tree.ew_seq j_prev.1 jstar.1 hj_prev_lt jstar.isLt))
      have hle_star := Finset.min'_le goodSet j_prev
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_prev_val, hj_prev_conc⟩)
      omega

/-- **Unified Height-1 Atomic Switch Linearizability Theorem:** Every `TreeAtomicTrace` is
linearizable (`IsAtomicRegTrace initVal writes reads`). Covers both Algorithm 2 (Theorem 1) and
the wait-free modulo-`m` counter (Sections 4.2–4.3). -/
theorem treeAtomic_isAtomic {n M k H : ℕ} {Val : Type} {leafVal : ℕ → Val} {initVal : Val}
    (A : TreeAtomicTrace n M k H Val leafVal initVal) :
    IsAtomicRegTrace initVal A.writes A.reads := by
  classical
  let wLin : Fin A.writes.length → Option LinPt :=
    fun iw => (A.linStep iw).map (fun t => (t, 0))
  let hitSet : Fin A.reads.length → Finset (Fin A.writes.length) := fun ir =>
    Finset.univ.filter (fun iw : Fin A.writes.length =>
      ∃ t, A.linStep iw = some t ∧ (A.reads[ir]).iv.contains t ∧
        (A.writes[iw]).val = (A.reads[ir]).val)
  let rLin : Fin A.reads.length → Option LinPt := fun ir =>
    if (A.reads[ir]).iv.endCfg.isSome then
      if hne : (hitSet ir).Nonempty then
        let iw := (hitSet ir).min' hne
        match A.linStep iw with
        | some t => some (t, ir.1 + 1)
        | none => some ((A.reads[ir]).iv.startCfg, 0)
      else
        some ((A.reads[ir]).iv.startCfg, 0)
    else none
  have hw_in_iv : ∀ idx pt, wLin idx = some pt →
      (A.writes[idx]).iv.contains pt.1 ∧ 1 ≤ pt.1 := by
    intro idx pt hpt
    simp only [wLin, Option.map_eq_some_iff] at hpt
    rcases hpt with ⟨t, ht, rfl⟩
    exact A.linStep_in_iv idx t ht
  have hw_mono : ∀ i j : Fin A.writes.length, ∀ pi pj,
      i < j → wLin i = some pi → wLin j = some pj → LinPt.lt pi pj := by
    intro i j pi pj hij hpi hpj
    simp only [wLin, Option.map_eq_some_iff] at hpi hpj
    rcases hpi with ⟨ti, hti, rfl⟩
    rcases hpj with ⟨tj, htj, rfl⟩
    exact LinPt.lt_of_fst_lt (A.linStep_mono i j ti tj hij hti htj)
  have hr_complete : ∀ idx : Fin A.reads.length,
      (A.reads[idx]).iv.endCfg.isSome → (rLin idx).isSome := by
    intro idx hcomp
    simp only [rLin, hcomp, ↓reduceIte]
    split_ifs with hne
    · have hmem := Finset.min'_mem (hitSet idx) hne
      rcases (Finset.mem_filter.1 hmem).2 with ⟨t, ht, _, _⟩
      simp [ht]
    · rfl
  have hr_in_iv : ∀ idx pt, rLin idx = some pt →
      (A.reads[idx]).iv.contains pt.1 ∧ 1 ≤ pt.1 := by
    intro idx pt hpt
    simp only [rLin] at hpt
    split_ifs at hpt with hcomp hne
    · have hmem := Finset.min'_mem (hitSet idx) hne
      rcases (Finset.mem_filter.1 hmem).2 with ⟨t, ht, hiv, _⟩
      simp only [ht] at hpt
      cases hpt
      have h1t : 1 ≤ t := (A.linStep_in_iv ((hitSet idx).min' hne) t ht).2
      exact ⟨hiv, h1t⟩
    · cases hpt
      have h1s : 1 ≤ (A.reads[idx]).iv.startCfg :=
        A.reads_pos (A.reads[idx]) (List.getElem_mem idx.isLt)
      exact ⟨⟨le_rfl, fun e he => (A.reads[idx]).iv.valid e he⟩, h1s⟩
  refine ⟨⟨A.writes_valid, A.reads_valid, A.writes_seq, wLin, rLin, ?_, hr_complete,
    hw_in_iv, hr_in_iv, hw_mono, ?_, ?_⟩⟩
  · intro idx hcomp
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (A.linStep_complete idx hcomp)
    dsimp [wLin]
    rw [ht]
    rfl
  · intro iw pw ir pr hpw hpr
    simp only [wLin, Option.map_eq_some_iff] at hpw
    rcases hpw with ⟨tw, htw, rfl⟩
    simp only [rLin] at hpr
    split_ifs at hpr with hcomp hne
    · have hmem := Finset.min'_mem (hitSet ir) hne
      rcases (Finset.mem_filter.1 hmem).2 with ⟨t, ht, _, _⟩
      simp only [ht] at hpr
      cases hpr
      intro heq
      cases heq
    · cases hpr
      intro heq
      have hfst : tw = (A.reads[ir]).iv.startCfg := congrArg Prod.fst heq
      exact A.lin_ne_read_start iw tw htw ir hfst
  · intro ir pr hpr
    simp only [rLin] at hpr
    split_ifs at hpr with hcomp hne
    · -- Case 1: Some write of `r.val` linearized inside `r.iv`.
      let iw := (hitSet ir).min' hne
      have hmem := Finset.min'_mem (hitSet ir) hne
      obtain ⟨t, ht, hiv, hval_eq⟩ := (Finset.mem_filter.1 hmem).2
      simp only [ht] at hpr
      cases hpr
      right
      have hpw : wLin iw = some (t, 0) := by dsimp [wLin, iw]; rw [ht]; rfl
      refine ⟨iw, (t, 0), hpw, Or.inr ⟨rfl, by omega⟩, hval_eq.symm, ?_⟩
      intro iw' pw' hpw' hlt'
      simp only [wLin, Option.map_eq_some_iff] at hpw'
      rcases hpw' with ⟨t', ht', rfl⟩
      have ht'_le : t' ≤ t := by
        rcases hlt' with h1 | ⟨h1, h2⟩
        · exact le_of_lt h1
        · exact le_of_eq h1
      have hiw'_le : iw'.1 ≤ iw.1 := by
        by_contra hnot
        have hlt_idx : iw < iw' := by omega
        have ht_lt := A.linStep_mono iw iw' t t' hlt_idx ht ht'
        omega
      rcases Nat.eq_or_lt_of_le hiw'_le with heq | hlt_idx
      · left; exact Fin.ext heq
      · right
        exact LinPt.lt_of_fst_lt (A.linStep_mono iw' iw t' t hlt_idx ht' ht)
    · -- Case 2: No write of `r.val` linearized inside `r.iv`; `pr = (r.startCfg, 0)`.
      cases hpr
      have hno_hit : ∀ iw : Fin A.writes.length, ∀ t, A.linStep iw = some t →
          (A.reads[ir]).iv.contains t → (A.writes[iw]).val ≠ (A.reads[ir]).val := by
        intro iw t ht hiv hveq
        exact hne ⟨iw, Finset.mem_filter.2 ⟨Finset.mem_univ _, t, ht, hiv, hveq⟩⟩
      let prevSet : Finset (Fin A.writes.length) := Finset.univ.filter (fun iw =>
        ∃ t, A.linStep iw = some t ∧ t < (A.reads[ir]).iv.startCfg)
      by_cases hprev_ne : prevSet.Nonempty
      · -- Subcase 2a: there is a last write `iw_last` linearized before `r.startCfg`.
        let iw_last := prevSet.max' hprev_ne
        have hlast_mem := Finset.mem_filter.1 (Finset.max'_mem prevSet hprev_ne)
        obtain ⟨t_last, ht_last, ht_last_lt⟩ := hlast_mem.2
        have hpw_last : wLin iw_last = some (t_last, 0) := by
          dsimp [wLin, iw_last]; rw [ht_last]; rfl
        have hmax_prev : ∀ iw' : Fin A.writes.length, ∀ t',
            A.linStep iw' = some t' → t' < (A.reads[ir]).iv.startCfg → iw'.1 ≤ iw_last.1 := by
          intro iw' t' ht' hlt'
          exact Finset.le_max' prevSet iw'
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, t', ht', hlt'⟩)
        have hval_last :=
          treeAtomic_case2a_val A ir iw_last t_last ht_last ht_last_lt hmax_prev hno_hit
        right
        refine ⟨iw_last, (t_last, 0), hpw_last, LinPt.lt_of_fst_lt ht_last_lt, hval_last, ?_⟩
        intro iw' pw' hpw' hlt'
        simp only [wLin, Option.map_eq_some_iff] at hpw'
        rcases hpw' with ⟨t', ht', rfl⟩
        have ht'_le : t' ≤ (A.reads[ir]).iv.startCfg := by
          rcases hlt' with h1 | ⟨h1, _⟩
          · exact le_of_lt h1
          · exact le_of_eq h1
        have ht'_ne := A.lin_ne_read_start iw' t' ht' ir
        have ht'_lt : t' < (A.reads[ir]).iv.startCfg := by omega
        have hle' := hmax_prev iw' t' ht' ht'_lt
        rcases Nat.eq_or_lt_of_le hle' with heq | hlt_idx
        · left; exact Fin.ext heq
        · right
          exact LinPt.lt_of_fst_lt (A.linStep_mono iw' iw_last t' t_last hlt_idx ht' ht_last)
      · -- Subcase 2b: no write linearized before `r.startCfg`; `r` returns `initVal`.
        have hno_prev : ∀ iw' : Fin A.writes.length, ∀ t',
            A.linStep iw' = some t' → ¬ t' < (A.reads[ir]).iv.startCfg := by
          intro iw' t' ht' hlt'
          exact hprev_ne ⟨iw', Finset.mem_filter.2 ⟨Finset.mem_univ _, t', ht', hlt'⟩⟩
        have hval_init := treeAtomic_case2b_val A ir hno_prev hno_hit
        left
        refine ⟨hval_init, ?_⟩
        intro iw pw hpw
        simp only [wLin, Option.map_eq_some_iff] at hpw
        rcases hpw with ⟨tw, htw, rfl⟩
        have hgt : (A.reads[ir]).iv.startCfg < tw := by
          by_contra hle
          have hne_s := A.lin_ne_read_start iw tw htw ir
          have hlt_s : tw < (A.reads[ir]).iv.startCfg := by omega
          exact hno_prev iw tw htw hlt_s
        exact LinPt.lt_of_fst_lt hgt

/-! ## Section 5: Algorithm 2 (`Theorem 1`) and Wait-Free Modulo-`m` Counter (`[CW16-E3]`) -/

/-- Number of value groups in Algorithm 2: `⌈(2 * m) / 2^k⌉`, equal to `⌈m / 2^(k - 1)⌉` for
every `k ≥ 1`. -/
def alg2Groups (m k : ℕ) : ℕ :=
  ceilDiv (2 * m) (2 ^ k)

/-- `alg2Groups m k = ceilDiv m (2 ^ (k - 1))` whenever `1 ≤ k`. -/
theorem alg2Groups_eq (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    alg2Groups m k = ceilDiv m (2 ^ (k - 1)) := by
  unfold alg2Groups ceilDiv
  have hk1 : k = (k - 1) + 1 := by omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [hk1, pow_succ']
  set b := 2 ^ (k - 1)
  have hbpos : 1 ≤ b := Nat.one_le_two_pow
  rw [hpow]
  have hdiv1 : (2 * m + 2 * b - 1) / (2 * b) = (2 * (m + b - 1) + 1) / (2 * b) := by
    congr 1; omega
  rw [hdiv1]
  set X := m + b - 1
  have hmod : X % b < b := Nat.mod_lt X hbpos
  have h2X : 2 * X + 1 = (2 * b) * (X / b) + (2 * (X % b) + 1) := by
    have hd := Nat.div_add_mod X b
    have hassoc : (2 * b) * (X / b) = 2 * (b * (X / b)) := Nat.mul_assoc 2 b _
    omega
  have hb2 : 0 < 2 * b := by omega
  have hrem : 2 * (X % b) + 1 < 2 * b := by omega
  rw [h2X, Nat.mul_add_div hb2, Nat.div_eq_of_lt hrem, Nat.add_zero]

/-- `1 ≤ alg2Groups m k` whenever `1 ≤ m` and `1 ≤ k`. -/
theorem one_le_alg2Groups {m k : ℕ} (hm : 1 ≤ m) (_hk : 1 ≤ k) : 1 ≤ alg2Groups m k :=
  one_le_ceilDiv (by omega) (Nat.pow_pos (by decide))

/-- `alg2Groups m k ≤ m` whenever `1 ≤ k`. -/
theorem alg2Groups_le_self (m : ℕ) {k : ℕ} (hk : 1 ≤ k) : alg2Groups m k ≤ m := by
  refine (ceilDiv_le_iff (Nat.pow_pos (by decide))).2 ?_
  have h2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  exact Nat.mul_le_mul_right m h2

/-- Total leaf count `(alg2Groups m k)^2 * 2^k` for Algorithm 2 on `m` values and `k`-bit
regular base switches. -/
def alg2LeafCount (m k : ℕ) : ℕ :=
  (alg2Groups m k) ^ 2 * 2 ^ k

/-- `1 ≤ alg2LeafCount m k` whenever `1 ≤ m` and `1 ≤ k`. -/
theorem one_le_alg2LeafCount {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    1 ≤ alg2LeafCount m k := by
  unfold alg2LeafCount
  have hg := one_le_alg2Groups hm hk
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  nlinarith

/-- Leaf address for `RW₁` (`oldVal`) inside the height-1 parent block pairing `oldVal`'s group
with `newVal`'s group in Algorithm 2. -/
def alg2LeftLeaf (m k oldVal newVal : ℕ) : ℕ :=
  let gSize := 2 ^ (k - 1)
  let B := alg2Groups m k
  ((oldVal / gSize) * B + newVal / gSize) * 2 ^ k + oldVal % gSize

/-- Leaf address for `RW₂` (`newVal`) inside the same height-1 parent block as `alg2LeftLeaf`. -/
def alg2RightLeaf (m k oldVal newVal : ℕ) : ℕ :=
  let gSize := 2 ^ (k - 1)
  let B := alg2Groups m k
  ((oldVal / gSize) * B + newVal / gSize) * 2 ^ k + gSize + newVal % gSize

/-- Leaf value decoding for Algorithm 2: reads the left half of each `2^k`-leaf block via
`gOld = block / B` and the right half via `gNew = block % B`. Out-of-range indices map to `0`. -/
def alg2LeafVal (m k : ℕ) (hm : 1 ≤ m) (_hk : 1 ≤ k) (idx : ℕ) : Fin m :=
  let gSize := 2 ^ (k - 1)
  let B := alg2Groups m k
  let blk := idx / 2 ^ k
  let off := idx % 2 ^ k
  let raw := if off < gSize then (blk / B) * gSize + off else (blk % B) * gSize + (off - gSize)
  if h : raw < m then ⟨raw, h⟩ else ⟨0, hm⟩

/-- Leaf `0` in Algorithm 2 decodes to `0`. -/
@[simp]
theorem alg2LeafVal_zero (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    alg2LeafVal m k hm hk 0 = ⟨0, hm⟩ := by
  unfold alg2LeafVal
  have hg : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
  simp [hg]

/-- `alg2LeftLeaf` and `alg2RightLeaf` share the exact same height-1 parent (`idx / 2^k`) for any
`1 ≤ k`. -/
theorem alg2Leaf_same_parent (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (oldVal newVal : ℕ) :
    alg2LeftLeaf m k oldVal newVal / 2 ^ k = alg2RightLeaf m k oldVal newVal / 2 ^ k := by
  unfold alg2LeftLeaf alg2RightLeaf
  dsimp only
  have hk1 : k = (k - 1) + 1 := by omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [hk1, pow_succ']
  have hgpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
  have hppos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hmod1 : oldVal % 2 ^ (k - 1) < 2 ^ k := by
    have := Nat.mod_lt oldVal hgpos; omega
  have hmod2 : 2 ^ (k - 1) + newVal % 2 ^ (k - 1) < 2 ^ k := by
    have := Nat.mod_lt newVal hgpos; omega
  have hL :
      ((oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1)) * 2 ^ k +
        oldVal % 2 ^ (k - 1) =
      2 ^ k * ((oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1)) +
        oldVal % 2 ^ (k - 1) := by
    rw [Nat.mul_comm _ (2 ^ k)]
  have hR :
      ((oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1)) * 2 ^ k +
        2 ^ (k - 1) + newVal % 2 ^ (k - 1) =
      2 ^ k * ((oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1)) +
        (2 ^ (k - 1) + newVal % 2 ^ (k - 1)) := by
    rw [add_assoc, Nat.mul_comm _ (2 ^ k)]
  rw [hL, hR, Nat.mul_add_div hppos, Nat.mul_add_div hppos,
    Nat.div_eq_of_lt hmod1, Nat.div_eq_of_lt hmod2]

/-- `alg2LeftLeaf m k oldVal newVal < alg2LeafCount m k` when `oldVal, newVal < m` and `1 ≤ k`. -/
theorem alg2LeftLeaf_lt {m k oldVal newVal : ℕ} (hk : 1 ≤ k) (hold : oldVal < m)
    (hnew : newVal < m) :
    alg2LeftLeaf m k oldVal newVal < alg2LeafCount m k := by
  unfold alg2LeftLeaf alg2LeafCount
  dsimp only
  have hgpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
  have hk1 : k = (k - 1) + 1 := by omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [hk1, pow_succ']
  have hB : alg2Groups m k = ceilDiv m (2 ^ (k - 1)) := alg2Groups_eq m hk
  have hm_le : m ≤ 2 ^ (k - 1) * alg2Groups m k := by
    rw [hB]; exact le_mul_ceilDiv m hgpos
  have hold_div : oldVal / 2 ^ (k - 1) < alg2Groups m k :=
    (Nat.div_lt_iff_lt_mul hgpos).2 (by rw [mul_comm]; exact lt_of_lt_of_le hold hm_le)
  have hnew_div : newVal / 2 ^ (k - 1) < alg2Groups m k :=
    (Nat.div_lt_iff_lt_mul hgpos).2 (by rw [mul_comm]; exact lt_of_lt_of_le hnew hm_le)
  have hblk_lt : (oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1) <
      (alg2Groups m k) ^ 2 := by
    rw [sq]
    have h1 : (oldVal / 2 ^ (k - 1)) * alg2Groups m k + alg2Groups m k ≤
        alg2Groups m k * alg2Groups m k := by
      have := Nat.succ_le_of_lt hold_div
      nlinarith
    omega
  have hoff_lt : oldVal % 2 ^ (k - 1) < 2 ^ k := by
    have := Nat.mod_lt oldVal hgpos; omega
  have hblk_le : (oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1) + 1 ≤
      (alg2Groups m k) ^ 2 := hblk_lt
  have hmul : ((oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1) + 1) * 2 ^ k ≤
      (alg2Groups m k) ^ 2 * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hblk_le
  rw [add_mul, one_mul] at hmul
  omega

/-- `alg2RightLeaf m k oldVal newVal < alg2LeafCount m k` when `oldVal, newVal < m` and `1 ≤ k`. -/
theorem alg2RightLeaf_lt {m k oldVal newVal : ℕ} (hk : 1 ≤ k) (hold : oldVal < m)
    (hnew : newVal < m) :
    alg2RightLeaf m k oldVal newVal < alg2LeafCount m k := by
  unfold alg2RightLeaf alg2LeafCount
  dsimp only
  have hgpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
  have hk1 : k = (k - 1) + 1 := by omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [hk1, pow_succ']
  have hB : alg2Groups m k = ceilDiv m (2 ^ (k - 1)) := alg2Groups_eq m hk
  have hm_le : m ≤ 2 ^ (k - 1) * alg2Groups m k := by
    rw [hB]; exact le_mul_ceilDiv m hgpos
  have hold_div : oldVal / 2 ^ (k - 1) < alg2Groups m k :=
    (Nat.div_lt_iff_lt_mul hgpos).2 (by rw [mul_comm]; exact lt_of_lt_of_le hold hm_le)
  have hnew_div : newVal / 2 ^ (k - 1) < alg2Groups m k :=
    (Nat.div_lt_iff_lt_mul hgpos).2 (by rw [mul_comm]; exact lt_of_lt_of_le hnew hm_le)
  have hblk_lt : (oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1) <
      (alg2Groups m k) ^ 2 := by
    rw [sq]
    have h1 : (oldVal / 2 ^ (k - 1)) * alg2Groups m k + alg2Groups m k ≤
        alg2Groups m k * alg2Groups m k := by
      have := Nat.succ_le_of_lt hold_div
      nlinarith
    omega
  have hoff_lt : 2 ^ (k - 1) + newVal % 2 ^ (k - 1) < 2 ^ k := by
    have := Nat.mod_lt newVal hgpos; omega
  have hblk_le : (oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1) + 1 ≤
      (alg2Groups m k) ^ 2 := hblk_lt
  have hmul : ((oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1) + 1) * 2 ^ k ≤
      (alg2Groups m k) ^ 2 * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hblk_le
  rw [add_mul, one_mul] at hmul
  omega

/-- Decoding `alg2LeftLeaf m k oldVal newVal` recovers `oldVal` (`oldVal < m, newVal < m`). -/
theorem alg2LeafVal_left {m k oldVal newVal : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hold : oldVal < m) (hnew : newVal < m) :
    alg2LeafVal m k hm hk (alg2LeftLeaf m k oldVal newVal) = ⟨oldVal, hold⟩ := by
  unfold alg2LeafVal alg2LeftLeaf
  have hgpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
  have hppos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hk1 : k = (k - 1) + 1 := by omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [hk1, pow_succ']
  have hB : alg2Groups m k = ceilDiv m (2 ^ (k - 1)) := alg2Groups_eq m hk
  have hm_le : m ≤ 2 ^ (k - 1) * alg2Groups m k := by
    rw [hB]; exact le_mul_ceilDiv m hgpos
  have hnew_div : newVal / 2 ^ (k - 1) < alg2Groups m k :=
    (Nat.div_lt_iff_lt_mul hgpos).2 (by rw [mul_comm]; exact lt_of_lt_of_le hnew hm_le)
  have hmod_lt : oldVal % 2 ^ (k - 1) < 2 ^ k := by
    have := Nat.mod_lt oldVal hgpos; omega
  have hblk : (((oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1)) * 2 ^ k +
      oldVal % 2 ^ (k - 1)) / 2 ^ k =
      (oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1) := by
    rw [mul_comm _ (2 ^ k), Nat.mul_add_div hppos, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
  have hoff : (((oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1)) * 2 ^ k +
      oldVal % 2 ^ (k - 1)) % 2 ^ k = oldVal % 2 ^ (k - 1) := by
    rw [mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
  dsimp only
  rw [hblk, hoff]
  have hlt_g : oldVal % 2 ^ (k - 1) < 2 ^ (k - 1) := Nat.mod_lt oldVal hgpos
  have hBpos : 0 < alg2Groups m k := one_le_alg2Groups hm hk
  have hblk_div : ((oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1)) /
      alg2Groups m k = oldVal / 2 ^ (k - 1) := by
    rw [mul_comm _ (alg2Groups m k), Nat.mul_add_div hBpos, Nat.div_eq_of_lt hnew_div, Nat.add_zero]
  have hrec : (oldVal / 2 ^ (k - 1)) * 2 ^ (k - 1) + oldVal % 2 ^ (k - 1) = oldVal := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  simp only [hlt_g, ↓reduceIte, hblk_div, hrec, hold, ↓reduceDIte]

/-- Decoding `alg2RightLeaf m k oldVal newVal` recovers `newVal` (`oldVal < m, newVal < m`). -/
theorem alg2LeafVal_right {m k oldVal newVal : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (_hold : oldVal < m) (hnew : newVal < m) :
    alg2LeafVal m k hm hk (alg2RightLeaf m k oldVal newVal) = ⟨newVal, hnew⟩ := by
  unfold alg2LeafVal alg2RightLeaf
  have hgpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
  have hppos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hk1 : k = (k - 1) + 1 := by omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [hk1, pow_succ']
  have hB : alg2Groups m k = ceilDiv m (2 ^ (k - 1)) := alg2Groups_eq m hk
  have hm_le : m ≤ 2 ^ (k - 1) * alg2Groups m k := by
    rw [hB]; exact le_mul_ceilDiv m hgpos
  have hnew_div : newVal / 2 ^ (k - 1) < alg2Groups m k :=
    (Nat.div_lt_iff_lt_mul hgpos).2 (by rw [mul_comm]; exact lt_of_lt_of_le hnew hm_le)
  have hmod_lt : 2 ^ (k - 1) + newVal % 2 ^ (k - 1) < 2 ^ k := by
    have := Nat.mod_lt newVal hgpos; omega
  have hblk : (((oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1)) * 2 ^ k +
      2 ^ (k - 1) + newVal % 2 ^ (k - 1)) / 2 ^ k =
      (oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1) := by
    rw [add_assoc, mul_comm _ (2 ^ k), Nat.mul_add_div hppos, Nat.div_eq_of_lt hmod_lt,
      Nat.add_zero]
  have hoff : (((oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1)) * 2 ^ k +
      2 ^ (k - 1) + newVal % 2 ^ (k - 1)) % 2 ^ k = 2 ^ (k - 1) + newVal % 2 ^ (k - 1) := by
    rw [add_assoc, mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
  dsimp only
  rw [hblk, hoff]
  have hnot : ¬ (2 ^ (k - 1) + newVal % 2 ^ (k - 1) < 2 ^ (k - 1)) := by omega
  have hblk_mod : ((oldVal / 2 ^ (k - 1)) * alg2Groups m k + newVal / 2 ^ (k - 1)) %
      alg2Groups m k = newVal / 2 ^ (k - 1) := by
    rw [mul_comm _ (alg2Groups m k), Nat.mul_add_mod, Nat.mod_eq_of_lt hnew_div]
  have hrec : (newVal / 2 ^ (k - 1)) * 2 ^ (k - 1) + newVal % 2 ^ (k - 1) = newVal := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  simp only [hnot, ↓reduceIte, hblk_mod, Nat.add_sub_cancel_left, hrec, hnew, ↓reduceDIte]

/-- Execution trace of Algorithm 2 (Theorem 1: `m`-valued atomic SWMR register over `k`-bit
regular base registers). Each `Write(new)` writes `alg2LeftLeaf` (decoding to `old`) bottom-up
to prepare the shared height-1 parent (`RW₁`), then executes a single height-1 switch step (`RW₂`)
to `alg2RightLeaf` (decoding to `new`). -/
structure Alg2Trace (n m k : ℕ) where
  -- Value domain size `m ≥ 1`.
  hm : 1 ≤ m
  -- Base-register bit width `k ≥ 1`.
  hk : 1 ≤ k
  -- Tree layout for `alg2LeafCount m k` leaves.
  layout : TreeLayout (alg2LeafCount m k) k
  -- Validated height-1 atomic switch tree trace.
  atomic : TreeAtomicTrace n (alg2LeafCount m k) k layout.height (Fin m)
    (alg2LeafVal m k hm hk) ⟨0, hm⟩

/-- **Algorithm 2 Atomicity Theorem (`Theorem 1`):** Every valid `Alg2Trace` implements an atomic
`m`-valued SWMR register over `k`-bit regular base registers. -/
theorem alg2_isAtomic {n m k : ℕ} (A : Alg2Trace n m k) :
    IsAtomicRegTrace ⟨0, A.hm⟩ A.atomic.writes A.atomic.reads :=
  treeAtomic_isAtomic A.atomic

/-- **Algorithm 2 Space Bound (`Theorem 1`):** Algorithm 2 uses at most
`4 * ⌈(2 * m) / 2^k⌉^2` `k`-bit regular base switches (`O(m^2)` binary switches at `k = 1`,
and `O((m / 2^(k-1))^2)` switches for general `k ≥ 1`). -/
theorem alg2_space_bound {n m k : ℕ} (A : Alg2Trace n m k) :
    A.layout.totalNodes ≤ 4 * (ceilDiv (2 * m) (2 ^ k)) ^ 2 := by
  have hle := A.layout.totalNodes_le
  have hdiv : ceilDiv (alg2LeafCount m k) A.layout.branch = (ceilDiv (2 * m) (2 ^ k)) ^ 2 := by
    unfold alg2LeafCount alg2Groups TreeLayout.branch ceilDiv
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hmod : (2 ^ k - 1) < 2 ^ k := Nat.sub_lt hp (by decide)
    rw [Nat.add_sub_assoc (by omega), mul_comm _ (2 ^ k), Nat.mul_add_div hp,
      Nat.div_eq_of_lt hmod, Nat.add_zero]
  rw [hdiv] at hle
  exact hle

/-- **Algorithm 2 Step Bound (`Theorem 1`):** Each `Read` and `Write` accesses at most
`2 * ⌈⌈log₂ m⌉ / k⌉ + 1` base registers (`O((log m) / k)`, wait-free). -/
theorem alg2_step_bound {n m k : ℕ} (A : Alg2Trace n m k) :
    A.layout.height ≤ 2 * ceilDiv (ceilLog2 m) k + 1 := by
  unfold TreeLayout.height
  have hB : alg2Groups m k ≤ m := alg2Groups_le_self m A.hk
  have hleaf : alg2LeafCount m k ≤ 2 ^ (2 * ceilLog2 m + k) := by
    unfold alg2LeafCount
    have hm_pow : m ≤ 2 ^ ceilLog2 m := le_two_pow_ceilLog2 m
    have hB_pow : (alg2Groups m k) ^ 2 ≤ (2 ^ ceilLog2 m) ^ 2 :=
      Nat.pow_le_pow_left (le_trans hB hm_pow) 2
    rw [← pow_mul, mul_comm (ceilLog2 m) 2] at hB_pow
    rw [pow_add]
    exact Nat.mul_le_mul_right (2 ^ k) hB_pow
  have hclog : ceilLog2 (alg2LeafCount m k) ≤ 2 * ceilLog2 m + k :=
    Nat.clog_le_of_le_pow hleaf
  have hq : ceilLog2 m ≤ k * ceilDiv (ceilLog2 m) k := le_mul_ceilDiv (ceilLog2 m) A.hk
  have hmul : 2 * ceilLog2 m + k ≤ k * (2 * ceilDiv (ceilLog2 m) k + 1) := by
    nlinarith
  have hcd : ceilDiv (ceilLog2 (alg2LeafCount m k)) k ≤ 2 * ceilDiv (ceilLog2 m) k + 1 :=
    (ceilDiv_le_iff A.hk).2 (le_trans hclog hmul)
  omega

/-- Number of overlapping height-1 blocks `⌈m / (2^k - 1)⌉` required by the wait-free
modulo-`m` counter (`k ≥ 1`). Every `2^k`-leaf block has stride `2^k - 1` because adjacent
blocks share their endpoint residue so sequential increments always share a height-1 parent. -/
def modCounterBlocks (m k : ℕ) : ℕ :=
  ceilDiv m (2 ^ k - 1)

/-- `1 ≤ modCounterBlocks m k` whenever `1 ≤ m` and `1 ≤ k`. -/
theorem one_le_modCounterBlocks {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    1 ≤ modCounterBlocks m k := by
  have h2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  exact one_le_ceilDiv hm (by omega)

/-- `modCounterBlocks m k ≤ m` whenever `1 ≤ k`. -/
theorem modCounterBlocks_le_self (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    modCounterBlocks m k ≤ m := by
  have h2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  refine (ceilDiv_le_iff (by omega)).2 ?_
  have h1 : 1 ≤ 2 ^ k - 1 := by omega
  nlinarith

/-- Overlapping block count `⌈m / (2^k - 1)⌉` never exceeds `⌈(2 * m) / 2^k⌉` for `1 ≤ k`. -/
theorem modCounterBlocks_le (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    modCounterBlocks m k ≤ ceilDiv (2 * m) (2 ^ k) := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have h2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have hq : 2 * m ≤ 2 ^ k * ceilDiv (2 * m) (2 ^ k) := le_mul_ceilDiv (2 * m) hp
  refine (ceilDiv_le_iff (by omega)).2 ?_
  have hstep : 2 ^ k ≤ 2 * (2 ^ k - 1) := by omega
  have hmul : 2 ^ k * ceilDiv (2 * m) (2 ^ k) ≤ 2 * ((2 ^ k - 1) * ceilDiv (2 * m) (2 ^ k)) := by
    nlinarith
  omega

/-- Total leaf count `modCounterBlocks m k * 2^k` of the wait-free modulo-`m` counter tree. -/
def modCounterLeafCount (m k : ℕ) : ℕ :=
  modCounterBlocks m k * 2 ^ k

/-- `1 ≤ modCounterLeafCount m k` whenever `1 ≤ m` and `1 ≤ k`. -/
theorem one_le_modCounterLeafCount {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    1 ≤ modCounterLeafCount m k := by
  unfold modCounterLeafCount
  have hb := one_le_modCounterBlocks hm hk
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  nlinarith

/-- Leaf value decoding for the modulo-`m` counter: block `b = idx / 2^k` at offset
`off = idx % 2^k` represents `((b * (2^k - 1) + off) % m : Fin m)`. -/
def modCounterLeafVal (m k : ℕ) (hm : 1 ≤ m) (idx : ℕ) : Fin m :=
  ⟨((idx / 2 ^ k) * (2 ^ k - 1) + idx % 2 ^ k) % m, Nat.mod_lt _ hm⟩

/-- Leaf `0` in the modulo-`m` counter decodes to `0`. -/
@[simp]
theorem modCounterLeafVal_zero (m k : ℕ) (hm : 1 ≤ m) :
    modCounterLeafVal m k hm 0 = ⟨0, hm⟩ := by
  simp [modCounterLeafVal]

/-- Left leaf (`RW₁`) for transition `c % m -> (c + 1) % m` in the modulo-`m` counter. -/
def modCounterLeftLeaf (m k c : ℕ) : ℕ :=
  let s := 2 ^ k - 1
  let r := c % m
  (r / s) * 2 ^ k + r % s

/-- Right leaf (`RW₂`) for transition `c % m -> (c + 1) % m` in the modulo-`m` counter. -/
def modCounterRightLeaf (m k c : ℕ) : ℕ :=
  let s := 2 ^ k - 1
  let r := c % m
  (r / s) * 2 ^ k + (r % s + 1)

/-- `modCounterLeftLeaf` and `modCounterRightLeaf` share the exact same height-1 parent
(`idx / 2^k`) for any `1 ≤ k`. -/
theorem modCounterLeaf_same_parent (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (c : ℕ) :
    modCounterLeftLeaf m k c / 2 ^ k = modCounterRightLeaf m k c / 2 ^ k := by
  unfold modCounterLeftLeaf modCounterRightLeaf
  dsimp only
  have h2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have hspos : 0 < 2 ^ k - 1 := by omega
  have hppos : 0 < 2 ^ k := by omega
  have hmod1 : (c % m) % (2 ^ k - 1) < 2 ^ k := by
    have := Nat.mod_lt (c % m) hspos; omega
  have hmod2 : (c % m) % (2 ^ k - 1) + 1 < 2 ^ k := by
    have := Nat.mod_lt (c % m) hspos; omega
  have hL :
      ((c % m) / (2 ^ k - 1)) * 2 ^ k + (c % m) % (2 ^ k - 1) =
      2 ^ k * ((c % m) / (2 ^ k - 1)) + (c % m) % (2 ^ k - 1) := by
    rw [Nat.mul_comm _ (2 ^ k)]
  have hR :
      ((c % m) / (2 ^ k - 1)) * 2 ^ k + ((c % m) % (2 ^ k - 1) + 1) =
      2 ^ k * ((c % m) / (2 ^ k - 1)) + ((c % m) % (2 ^ k - 1) + 1) := by
    rw [Nat.mul_comm _ (2 ^ k)]
  rw [hL, hR, Nat.mul_add_div hppos, Nat.mul_add_div hppos,
    Nat.div_eq_of_lt hmod1, Nat.div_eq_of_lt hmod2]

/-- `modCounterLeftLeaf m k c < modCounterLeafCount m k` whenever `1 ≤ m` and `1 ≤ k`. -/
theorem modCounterLeftLeaf_lt {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (c : ℕ) :
    modCounterLeftLeaf m k c < modCounterLeafCount m k := by
  unfold modCounterLeftLeaf modCounterLeafCount modCounterBlocks
  dsimp only
  have h2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have hspos : 0 < 2 ^ k - 1 := by omega
  have hm_le : m ≤ (2 ^ k - 1) * ceilDiv m (2 ^ k - 1) := le_mul_ceilDiv m hspos
  have hr_lt : c % m < (2 ^ k - 1) * ceilDiv m (2 ^ k - 1) :=
    lt_of_lt_of_le (Nat.mod_lt c hm) hm_le
  have hb_lt : (c % m) / (2 ^ k - 1) < ceilDiv m (2 ^ k - 1) :=
    (Nat.div_lt_iff_lt_mul hspos).2 (by rw [mul_comm]; exact hr_lt)
  have hoff_lt : (c % m) % (2 ^ k - 1) < 2 ^ k := by
    have := Nat.mod_lt (c % m) hspos; omega
  have hmul : ((c % m) / (2 ^ k - 1) + 1) * 2 ^ k ≤ ceilDiv m (2 ^ k - 1) * 2 ^ k :=
    Nat.mul_le_mul_right (2 ^ k) hb_lt
  rw [add_mul, one_mul] at hmul
  omega

/-- `modCounterRightLeaf m k c < modCounterLeafCount m k` whenever `1 ≤ m` and `1 ≤ k`. -/
theorem modCounterRightLeaf_lt {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (c : ℕ) :
    modCounterRightLeaf m k c < modCounterLeafCount m k := by
  unfold modCounterRightLeaf modCounterLeafCount modCounterBlocks
  dsimp only
  have h2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have hspos : 0 < 2 ^ k - 1 := by omega
  have hm_le : m ≤ (2 ^ k - 1) * ceilDiv m (2 ^ k - 1) := le_mul_ceilDiv m hspos
  have hr_lt : c % m < (2 ^ k - 1) * ceilDiv m (2 ^ k - 1) :=
    lt_of_lt_of_le (Nat.mod_lt c hm) hm_le
  have hb_lt : (c % m) / (2 ^ k - 1) < ceilDiv m (2 ^ k - 1) :=
    (Nat.div_lt_iff_lt_mul hspos).2 (by rw [mul_comm]; exact hr_lt)
  have hoff_lt : (c % m) % (2 ^ k - 1) + 1 < 2 ^ k := by
    have := Nat.mod_lt (c % m) hspos; omega
  have hmul : ((c % m) / (2 ^ k - 1) + 1) * 2 ^ k ≤ ceilDiv m (2 ^ k - 1) * 2 ^ k :=
    Nat.mul_le_mul_right (2 ^ k) hb_lt
  rw [add_mul, one_mul] at hmul
  omega

/-- Decoding `modCounterLeftLeaf m k c` returns `⟨c % m, _⟩`. -/
theorem modCounterLeafVal_left {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (c : ℕ) :
    modCounterLeafVal m k hm (modCounterLeftLeaf m k c) = ⟨c % m, Nat.mod_lt c hm⟩ := by
  unfold modCounterLeafVal modCounterLeftLeaf
  dsimp only
  have h2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have hspos : 0 < 2 ^ k - 1 := by omega
  have hppos : 0 < 2 ^ k := by omega
  have hoff_lt : (c % m) % (2 ^ k - 1) < 2 ^ k := by
    have := Nat.mod_lt (c % m) hspos; omega
  have hdiv : (((c % m) / (2 ^ k - 1)) * 2 ^ k + (c % m) % (2 ^ k - 1)) / 2 ^ k =
      (c % m) / (2 ^ k - 1) := by
    rw [mul_comm _ (2 ^ k), Nat.mul_add_div hppos, Nat.div_eq_of_lt hoff_lt, Nat.add_zero]
  have hmod : (((c % m) / (2 ^ k - 1)) * 2 ^ k + (c % m) % (2 ^ k - 1)) % 2 ^ k =
      (c % m) % (2 ^ k - 1) := by
    rw [mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_lt]
  have hrec : ((c % m) / (2 ^ k - 1)) * (2 ^ k - 1) + (c % m) % (2 ^ k - 1) = c % m := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  apply Fin.ext
  dsimp only
  rw [hdiv, hmod, hrec, Nat.mod_eq_of_lt (Nat.mod_lt c hm)]

/-- Decoding `modCounterRightLeaf m k c` returns `⟨(c + 1) % m, _⟩`. -/
theorem modCounterLeafVal_right {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (c : ℕ) :
    modCounterLeafVal m k hm (modCounterRightLeaf m k c) =
      ⟨(c + 1) % m, Nat.mod_lt (c + 1) hm⟩ := by
  unfold modCounterLeafVal modCounterRightLeaf
  dsimp only
  have h2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have hspos : 0 < 2 ^ k - 1 := by omega
  have hppos : 0 < 2 ^ k := by omega
  have hoff_lt : (c % m) % (2 ^ k - 1) + 1 < 2 ^ k := by
    have := Nat.mod_lt (c % m) hspos; omega
  have hdiv : (((c % m) / (2 ^ k - 1)) * 2 ^ k + ((c % m) % (2 ^ k - 1) + 1)) / 2 ^ k =
      (c % m) / (2 ^ k - 1) := by
    rw [mul_comm _ (2 ^ k), Nat.mul_add_div hppos, Nat.div_eq_of_lt hoff_lt, Nat.add_zero]
  have hmod : (((c % m) / (2 ^ k - 1)) * 2 ^ k + ((c % m) % (2 ^ k - 1) + 1)) % 2 ^ k =
      (c % m) % (2 ^ k - 1) + 1 := by
    rw [mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_lt]
  have hrec : ((c % m) / (2 ^ k - 1)) * (2 ^ k - 1) + ((c % m) % (2 ^ k - 1) + 1) =
      c % m + 1 := by
    have hdm := Nat.div_add_mod (c % m) (2 ^ k - 1)
    rw [Nat.mul_comm] at hdm
    omega
  apply Fin.ext
  dsimp only
  rw [hdiv, hmod, hrec]
  simp [Nat.add_mod]

/-- Execution trace of the wait-free single-incrementer modulo-`m` counter (`1 ≤ m`, `1 ≤ k`,
`modCounterBlocks m k = ⌈m / (2^k - 1)⌉` overlapping `2^k`-ary height-1 blocks). Increment `c`
moves from `modCounterLeftLeaf m k c` (`c % m`) to `modCounterRightLeaf m k c` (`(c + 1) % m`)
under the same height-1 parent. -/
structure ModCounterTrace (n m k : ℕ) where
  -- Counter modulus `m ≥ 1`.
  hm : 1 ≤ m
  -- Base-register bit width `k ≥ 1`.
  hk : 1 ≤ k
  -- Tree layout for `modCounterLeafCount m k` leaves.
  layout : TreeLayout (modCounterLeafCount m k) k
  -- Validated height-1 atomic switch trace over `Fin m`.
  atomic : TreeAtomicTrace n (modCounterLeafCount m k) k layout.height (Fin m)
    (modCounterLeafVal m k hm) ⟨0, hm⟩
  -- Sequential `Increment` value invariant: increment `ii` targets `(ii + 1) % m`.
  inc_vals : ∀ ii : Fin atomic.writes.length,
    (atomic.writes[ii]).val = ⟨(ii.1 + 1) % m, Nat.mod_lt _ hm⟩

/-- `Increment` operations extracted from a `ModCounterTrace` as `CounterOpRecord n m`. -/
def ModCounterTrace.incs {n m k : ℕ} (M : ModCounterTrace n m k) : List (CounterOpRecord n m) :=
  M.atomic.writes.map (fun w => ⟨w.proc, w.isWrite, w.val, w.iv⟩)

/-- `ReadCounter` operations extracted from a `ModCounterTrace` as `CounterOpRecord n m`. -/
def ModCounterTrace.reads {n m k : ℕ} (M : ModCounterTrace n m k) : List (CounterOpRecord n m) :=
  M.atomic.reads.map (fun r => ⟨r.proc, r.isWrite, r.val, r.iv⟩)

/-- **Wait-Free Modulo-`m` Counter Atomicity Theorem (`Sections 4.2–4.3`):** Every valid
`ModCounterTrace` is a linearizable modulo-`m` counter (`IsAtomicModCounterTrace hm incs reads`). -/
theorem modCounter_isAtomic {n m k : ℕ} (M : ModCounterTrace n m k) :
    IsAtomicModCounterTrace M.hm M.incs M.reads := by
  classical
  obtain ⟨W⟩ := treeAtomic_isAtomic M.atomic
  let eInc : Fin M.incs.length ≃ Fin M.atomic.writes.length :=
    { toFun := fun i => ⟨i.1, by simpa [ModCounterTrace.incs] using i.isLt⟩
      invFun := fun i => ⟨i.1, by simp [ModCounterTrace.incs]⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eRead : Fin M.reads.length ≃ Fin M.atomic.reads.length :=
    { toFun := fun i => ⟨i.1, by simpa [ModCounterTrace.reads] using i.isLt⟩
      invFun := fun i => ⟨i.1, by simp [ModCounterTrace.reads]⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hinc_iv : ∀ idx : Fin M.incs.length,
      (M.incs[idx]).iv = (M.atomic.writes[eInc idx]).iv := by
    intro idx
    exact congrArg CounterOpRecord.iv (List.getElem_map
      (f := fun w : RegOpRecord n (Fin m) =>
        ({ proc := w.proc, isInc := w.isWrite, val := w.val, iv := w.iv } : CounterOpRecord n m))
      (l := M.atomic.writes) (i := idx.1))
  have hread_iv : ∀ idx : Fin M.reads.length,
      (M.reads[idx]).iv = (M.atomic.reads[eRead idx]).iv := by
    intro idx
    exact congrArg CounterOpRecord.iv (List.getElem_map
      (f := fun r : RegOpRecord n (Fin m) =>
        ({ proc := r.proc, isInc := r.isWrite, val := r.val, iv := r.iv } : CounterOpRecord n m))
      (l := M.atomic.reads) (i := idx.1))
  have hread_val : ∀ idx : Fin M.reads.length,
      (M.reads[idx]).val = (M.atomic.reads[eRead idx]).val := by
    intro idx
    exact congrArg CounterOpRecord.val (List.getElem_map
      (f := fun r : RegOpRecord n (Fin m) =>
        ({ proc := r.proc, isInc := r.isWrite, val := r.val, iv := r.iv } : CounterOpRecord n m))
      (l := M.atomic.reads) (i := idx.1))
  refine ⟨{
    incs_valid := fun c hc => by
      rcases List.mem_map.1 hc with ⟨w, hw, rfl⟩
      exact W.writes_valid w hw
    reads_valid := fun r hr => by
      rcases List.mem_map.1 hr with ⟨r0, hr0, rfl⟩
      exact W.reads_valid r0 hr0
    incs_seq := fun i j hij hj => by
      simp only [ModCounterTrace.incs, List.length_map] at hj
      simp only [ModCounterTrace.incs, List.getElem_map]
      exact W.writes_seq i j hij hj
    iLin := fun i => W.wLin (eInc i)
    rLin := fun i => W.rLin (eRead i)
    i_complete_lin := fun idx hcomp => by
      rw [hinc_iv idx] at hcomp
      exact W.w_complete_lin (eInc idx) hcomp
    r_complete_lin := fun idx hcomp => by
      rw [hread_iv idx] at hcomp
      exact W.r_complete_lin (eRead idx) hcomp
    i_in_iv := fun idx pt hpt => by
      rw [hinc_iv idx]
      exact W.w_in_iv (eInc idx) pt hpt
    r_in_iv := fun idx pt hpt => by
      rw [hread_iv idx]
      exact W.r_in_iv (eRead idx) pt hpt
    i_mono := fun i j pi pj hij hpi hpj =>
      W.w_mono (eInc i) (eInc j) pi pj hij hpi hpj
    ri_disjoint := fun ii pi ir pr hpi hpr heq =>
      W.rw_disjoint (eInc ii) pi (eRead ir) pr hpi hpr heq
    read_correct := fun ir pr hpr => by
      rcases W.read_correct (eRead ir) pr hpr with ⟨hval0, hnone⟩ | ⟨iw, pw, hpw, hlt, hval, hmax⟩
      · refine ⟨0, fun ii pi hpi => ?_, ?_⟩
        · constructor
          · intro hlt
            exact False.elim (LinPt.not_lt_self _ (LinPt.lt_trans hlt (hnone (eInc ii) pi hpi)))
          · intro hlt0
            omega
        · rw [hread_val ir, hval0]
          simp
      · refine ⟨iw.1 + 1, fun ii pi hpi => ?_, ?_⟩
        · constructor
          · intro hlt_pi
            rcases Nat.lt_trichotomy ii.1 iw.1 with hlt_idx | heq_idx | hgt_idx
            · omega
            · omega
            · rcases hmax (eInc ii) pi hpi hlt_pi with heq | hlt_iw
              · have : ii.1 = iw.1 := congrArg Fin.val heq
                omega
              · exact False.elim (LinPt.not_lt_self _
                  (LinPt.lt_trans (W.w_mono iw (eInc ii) pw pi hgt_idx hpw hpi) hlt_iw))
          · intro hii_lt
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hii_lt) with hlt_idx | heq_idx
            · exact LinPt.lt_trans (W.w_mono (eInc ii) iw pi pw hlt_idx hpi hpw) hlt
            · have hfin : eInc ii = iw := Fin.ext heq_idx
              rw [hfin, hpw] at hpi
              cases hpi
              exact hlt
        · rw [hread_val ir, hval, M.inc_vals iw] }⟩

/-- **Wait-Free Modulo-`m` Counter Space Bound:** Uses at most `4 * ⌈(2 * m) / 2^k⌉` `k`-bit
regular base registers (`O(m / 2^k)` total space). -/
theorem modCounter_space_bound {n m k : ℕ} (M : ModCounterTrace n m k) :
    M.layout.totalNodes ≤ 4 * ceilDiv (2 * m) (2 ^ k) := by
  have hle := M.layout.totalNodes_le
  have hdiv : ceilDiv (modCounterLeafCount m k) M.layout.branch = modCounterBlocks m k := by
    unfold modCounterLeafCount TreeLayout.branch ceilDiv
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hmod : (2 ^ k - 1) < 2 ^ k := Nat.sub_lt hp (by decide)
    rw [Nat.add_sub_assoc (by omega), mul_comm _ (2 ^ k), Nat.mul_add_div hp,
      Nat.div_eq_of_lt hmod, Nat.add_zero]
  rw [hdiv] at hle
  have hbl := modCounterBlocks_le m M.hk
  omega

/-- **Wait-Free Modulo-`m` Counter Step Bound:** Each `Increment` and `ReadCounter` accesses at
most `⌈⌈log₂ m⌉ / k⌉ + 1` base registers (`O((log m) / k)`, wait-free). -/
theorem modCounter_step_bound {n m k : ℕ} (M : ModCounterTrace n m k) :
    M.layout.height ≤ ceilDiv (ceilLog2 m) k + 1 := by
  unfold TreeLayout.height
  have hB : modCounterBlocks m k ≤ m := modCounterBlocks_le_self m M.hk
  have hleaf : modCounterLeafCount m k ≤ 2 ^ (ceilLog2 m + k) := by
    unfold modCounterLeafCount
    have hm_pow : m ≤ 2 ^ ceilLog2 m := le_two_pow_ceilLog2 m
    rw [pow_add]
    exact Nat.mul_le_mul_right (2 ^ k) (le_trans hB hm_pow)
  have hclog : ceilLog2 (modCounterLeafCount m k) ≤ ceilLog2 m + k :=
    Nat.clog_le_of_le_pow hleaf
  have hq : ceilLog2 m ≤ k * ceilDiv (ceilLog2 m) k := le_mul_ceilDiv (ceilLog2 m) M.hk
  have hmul : ceilLog2 m + k ≤ k * (ceilDiv (ceilLog2 m) k + 1) := by nlinarith
  have hcd : ceilDiv (ceilLog2 (modCounterLeafCount m k)) k ≤ ceilDiv (ceilLog2 m) k + 1 :=
    (ceilDiv_le_iff M.hk).2 (le_trans hclog hmul)
  omega

/-- **Refutation Witness (`[CW16-E3]` `NC-04`):** At `m = 4, k = 2`, a naive single-block
allocation `ceilDiv 4 (2^2) = 1` with `2^2 - 1 = 3` sequential transitions per overlapping block
covers at most `3 < 4` counter transitions, whereas `modCounterBlocks 4 2 = ceilDiv 4 (2^2 - 1) = 2`
covers `2 * 3 = 6 ≥ 4` transitions and handles all four cyclic transitions `0 -> 1 -> 2 -> 3 -> 0`
inside shared height-1 parents. -/
theorem naive_modCounter_fails_k2_m4 :
    ceilDiv 4 (2 ^ 2) * (2 ^ 2 - 1) < 4 ∧
    modCounterBlocks 4 2 = 2 ∧
    4 ≤ modCounterBlocks 4 2 * (2 ^ 2 - 1) ∧
    (∀ c : Fin 4,
      modCounterLeftLeaf 4 2 c.1 / 2 ^ 2 = modCounterRightLeaf 4 2 c.1 / 2 ^ 2 ∧
      modCounterLeafVal 4 2 (by decide) (modCounterLeftLeaf 4 2 c.1) = c ∧
      (modCounterLeafVal 4 2 (by decide) (modCounterRightLeaf 4 2 c.1)).1 = (c.1 + 1) % 4) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro c
  fin_cases c <;> decide

end PNP.ChenWei16TreeCounterAndAtomicRegCore

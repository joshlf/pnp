/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PD06LogCellProbeLowerBoundTheorem

/-!
# Asymmetric `B`-ary Information Transfer and Dual Update/Query Trade-Offs (Pǎtraşcu–Demaine)

This module proves both directions of the asymmetric update/query trade-off for dynamic partial
sums in the cell-probe model, due to Mihai Pǎtraşcu and Erik D. Demaine (*Logarithmic Lower
Bounds in the Cell-Probe Model*, *SIAM J. Comput.* 35(4):932–963, 2006,
`doi:10.1137/S0097539705447256`; preliminary version *Lower Bounds for Dynamic Connectivity*,
*STOC 2004*, `doi:10.1145/1007352.1007435`):

* `t_q · log (t_u / t_q + 2) = Ω((δ / w) · log N)` (cheap queries), and
* `t_u · log (t_q / t_u + 2) = Ω((δ / w) · log N)` (cheap updates),

so that `t_q = O(1)` forces `t_u = N ^ Ω(1)` and `t_u = O(1)` forces `t_q = N ^ Ω(1)`. It extends
the live symmetric binary-tree development (`PNP.PD06InformationTransferTreeCore`,
`PNP.PD06DynamicPartialSumsLBCore`, `PNP.PD06LogCellProbeLowerBoundTheorem`), whose scope notes
list the asymmetric `B`-ary trade-off as a future extension.

## Contents

1. **Interval information transfer (Section 1).** `ivCard ds ops a l r` counts the cells written
   during the operation interval `L = [a, a + l)` and read during the adjacent interval
   `R = [a + l, a + l + r)` before being overwritten. The address-free encoding reconstructs the
   answers of `R` (`simulateOps_ivEncoding`), and for any family of interval pairs with pairwise
   disjoint rectangles `L × R` the transfers sum to at most the number of read probes
   (`ivCard_sum_le_totalReads`). Left-sibling unions and right-sibling unions of a `B`-ary tree,
   as well as the halves of a binary tree, are instances.
2. **Separator injectivity (Section 2).** For scheduled operation sequences (`schedOps`), a set
   of updates in `L` is *separated* by the queries of `R` (`SepPair`) when every update owns a
   query at or above its index and below every larger separated index; then the answers of `R`
   determine the separated update values (`sched_eq_of_trueAns_eq`).
3. **Averaging master bound (Section 3).** `sched_master_lower_bound`: every separated update
   forces `δ / (4 w)` read probes on average, `δ · ∑ |U i| ≤ 4 · w · P`.
4. **Shifted digit reversal (Sections 4–5).** `revShift B n c` reverses base-`B` digits while
   shifting every digit down by `c`; the shift makes one query serve all tree levels at once.
5. **Query-heavy and update-heavy schedules (Sections 6–7).** Macro-operations of one update
   and `B - 1` shifted queries (respectively one query and `B - 1` shifted updates) yield the
   master inequalities `δ · (h - 1) · B ≤ 128 · w · (t_u + (B - 1) · t_q)`
   (`pd06_query_heavy_master`) and `δ · (h - 1) · B ≤ 128 · w · (t_q + (B - 1) · t_u)`
   (`pd06_update_heavy_master`) for arrays of `N = B ^ h` cells, `B = 2 ^ b ≥ 4`.
6. **Dual trade-offs (Section 8).** `pd06_asym_tradeoff_cheap_query`,
   `pd06_asym_tradeoff_cheap_update`, their logarithmic forms, the polynomial separations
   `pd06_fast_query_forces_poly_update` / `pd06_fast_update_forces_poly_query`, and the packaged
   `pd06_dual_asymmetric_tradeoff`.
7. **Threshold ledger and witnesses (Section 9).** A small ledger separating the statements of
   Pǎtraşcu and Thorup (*Don't Rush into a Union: Take Time to Find Your Roots*, *STOC 2011*,
   `doi:10.1145/1993636.1993711`: update time `o(log n)` for fully dynamic connectivity,
   respectively `o(log n / log log n)` for incremental connectivity, forces query time
   `n ^ (1 - o(1))`) from Pǎtraşcu and Thorup (*Planning for Fast Connectivity Updates*,
   *FOCS 2007*, `doi:10.1109/FOCS.2007.59`), which is a batched emergency-planning *upper*
   bound: after polynomial preprocessing, a batch of `d` edge deletions is absorbed in
   `O(d · polylog n)` time; plus `decide` witnesses.

## Honest Scope Notes

- **Model and constants.** The trade-offs are proved for deterministic structures with
  worst-case probe bounds, for arrays of `N = (2 ^ b) ^ h` cells with `b ≥ 2`, with explicit
  constant `256` and under the stated word-size side conditions (`32 · w · B · t_q ≤ 2 ^ w`,
  respectively `128 · w · B · t_u ≤ 2 ^ w`). The logarithmic forms hold for every branching
  factor `B = 2 ^ b` dominating the update/query ratio; amortized and randomized versions of the
  asymmetric trade-off are not part of this module.
- **Hard instance.** The explicit shifted digit-reversal schedules use the separators of
  children in the bottom quarter against children in the top quarter below nodes whose lowest
  label digit lies in a fixed half; this costs a constant factor against the random hard
  instance of the paper and nothing asymptotically.
- **Dynamic connectivity.** The paper's `Ω(log n)` bound for dynamic connectivity relies on a
  nondeterministic "verify-sum" lower bound over the symmetric group, which is not mechanized
  here. The semantic core of the reduction (connectivity in a layered permutation grid is prefix
  composition) is proved in `PNP.DynamicConnectivitySketchCellProbeAtlas`.
- **Ledger entries.** The entries of Section 9 record published statements; they are not proved
  in this module.

## Prior-Art Credit

This development complements `cslib-frontier`
(`CslibFrontier/DataStructure/PrefixSums/CellProbe/InformationTransfer.lean`, the symmetric
`B = 2` information-transfer argument, whose scope note leaves `B`-ary asymmetric trade-offs and
dynamic connectivity out of scope, and the Fredman–Saks chronogram bounds in
`FredmanSaksRandomized.lean` of the same directory) and `google-deepmind/formal-papers`
(`PaperLib/Computability/QueryComplexity/CellProbe.lean`).
-/

set_option autoImplicit false

namespace PNP.PD06AsymmetricBaryCellProbeCore

open scoped BigOperators
open PNP.PD06InformationTransferTreeCore
open PNP.PD06DynamicPartialSumsLBCore
open PNP.PD06LogCellProbeLowerBoundTheorem

/-! ## Section 1: Information Transfer Between Arbitrary Adjacent Operation Intervals -/

/-- Transfer events of the adjacent operation intervals `L = [a, a + l)` and
`R = [a + l, a + l + r)`: the first fresh reads performed during `R` of cells written during `L`,
recorded as `(stepIdx, addr, val)` triples (`stepIdx` is relative to the start of `R`). -/
def ivEvents {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w) (ops : Fin N → Op)
    (a l r : ℕ) (h : a + l + r ≤ N) : List (ℕ × ℕ × Fin (2 ^ w)) :=
  extractTransferEvents (traceWriteSet (sliceTrace ds ops a l (by omega))) ∅ 0
    (sliceTrace ds ops (a + l) r h)

/-- Address-free read-index encoding of the interval information transfer `L → R`. -/
def ivEncoding {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w) (ops : Fin N → Op)
    (a l r : ℕ) (h : a + l + r ≤ N) : List (ℕ × Fin (2 ^ w)) :=
  (ivEvents ds ops a l r h).map fun p => (p.1, p.2.2)

/-- Size of the interval information transfer `L → R`: the number of distinct cells written
during `L = [a, a + l)` and read during `R = [a + l, a + l + r)` before being overwritten in `R`. -/
def ivCard {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w) (ops : Fin N → Op)
    (a l r : ℕ) (h : a + l + r ≤ N) : ℕ :=
  (ivEvents ds ops a l r h).length

/-- The encoding has exactly `ivCard` entries. -/
theorem ivEncoding_length {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin N → Op) (a l r : ℕ) (h : a + l + r ≤ N) :
    (ivEncoding ds ops a l r h).length = ivCard ds ops a l r h := by
  unfold ivEncoding ivCard
  rw [List.length_map]

/-- The step indices of the encoding are strictly increasing. -/
theorem ivEncoding_pairwise {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin N → Op) (a l r : ℕ) (h : a + l + r ≤ N) :
    ((ivEncoding ds ops a l r h).map Prod.fst).Pairwise (· < ·) := by
  unfold ivEncoding ivEvents
  rw [List.map_map]
  exact extractTransferEvents_pairwise_lt _ _ 0 _

/-- Every step index of the encoding is smaller than the number of probes performed in `R`. -/
theorem ivEncoding_fst_lt {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin N → Op) (a l r : ℕ) (h : a + l + r ≤ N) :
    ∀ p ∈ ivEncoding ds ops a l r h, p.1 < (sliceTrace ds ops (a + l) r h).length := by
  intro p hp
  unfold ivEncoding ivEvents at hp
  rw [List.mem_map] at hp
  obtain ⟨⟨s, x, val⟩, hmem, rfl⟩ := hp
  have hspec := extractTransferEvents_mem_spec _ _ 0 _ hmem
  simpa using hspec.2.2.2.1

/-- **Exact `R` reconstruction for adjacent intervals:** simulating the operations of `R` from
the pre-`L` memory `memAt ds ops a`, with every first fresh read of a cell written in `L` patched
from the address-free encoding, reproduces the answers of `R` verbatim. -/
theorem simulateOps_ivEncoding {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin N → Op) (a l r : ℕ) (h : a + l + r ≤ N) :
    (simulateOps ds (ivEncoding ds ops a l r h) 0 (sliceOps ops (a + l) r h)
      (memAt ds ops a)).1 = sliceAns ds ops (a + l) r h := by
  have hrun := runOps_sliceOps ds ops (a + l) r h
  have htr := runTrace_sliceOps ds ops (a + l) r h
  have hans : (runOps ds (sliceOps ops (a + l) r h) (memAt ds ops (a + l))).1 =
      sliceAns ds ops (a + l) r h := congrArg Prod.fst hrun
  rw [← hans]
  refine simulateOps_eq_runOps ds (traceWriteSet (sliceTrace ds ops a l (by omega)))
    (ivEncoding ds ops a l r h) (ivEncoding_pairwise ds ops a l r h)
    (sliceOps ops (a + l) r h) ∅ 0 (memAt ds ops (a + l)) (memAt ds ops a) ?_ ?_
  · intro x hx
    rcases hx with hx | hx
    · exact absurd hx (Finset.notMem_empty x)
    · symm
      exact memAt_unchanged_of_not_written_slice ds ops a l (by omega) x hx
  · intro s _ _ val
    rw [htr]
    unfold ivEncoding ivEvents
    simp only [List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨s', x, val'⟩, hmem, rfl, rfl⟩
      exact ⟨x, hmem⟩
    · rintro ⟨x, hmem⟩
      exact ⟨(s, x, val), hmem, rfl, rfl⟩

/-- **Encoding injectivity for adjacent intervals:** two operation sequences that agree before
`L` and on `R` and have the same interval encoding produce identical answers throughout `R`. -/
theorem sliceAns_eq_of_ivEncoding_eq {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w)
    (ops₁ ops₂ : Fin N → Op) (a l r : ℕ) (h : a + l + r ≤ N)
    (hpre : ∀ i : Fin N, i.val < a → ops₁ i = ops₂ i)
    (hR : ∀ i : Fin N, a + l ≤ i.val → i.val < a + l + r → ops₁ i = ops₂ i)
    (henc : ivEncoding ds ops₁ a l r h = ivEncoding ds ops₂ a l r h) :
    sliceAns ds ops₁ (a + l) r h = sliceAns ds ops₂ (a + l) r h := by
  have hmem : memAt ds ops₁ a = memAt ds ops₂ a := memAt_eq_of_prefix_eq ds ops₁ ops₂ a hpre
  have hops : sliceOps ops₁ (a + l) r h = sliceOps ops₂ (a + l) r h := by
    unfold sliceOps
    apply List.map_congr_left
    intro i _
    exact hR ⟨a + l + i.val, by omega⟩ (Nat.le_add_right _ _) (by dsimp only; omega)
  rw [← simulateOps_ivEncoding ds ops₁ a l r h, ← simulateOps_ivEncoding ds ops₂ a l r h,
    henc, hmem, hops]

/-- Prefix probe counts are additive over an operation slice. -/
theorem prefixProbes_add_slice {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin N → Op) (lo len : ℕ) (h : lo + len ≤ N) :
    prefixProbes ds ops lo (by omega) + (sliceTrace ds ops lo len h).length =
      prefixProbes ds ops (lo + len) h := by
  unfold prefixProbes
  have hsp := sliceTrace_split ds ops 0 lo len (by omega)
  have hcongr := sliceTrace_congr ds ops (lo₁ := 0 + lo) (lo₂ := lo) (len₁ := len) (len₂ := len)
    (by omega) h (Nat.zero_add _) rfl
  rw [hsp, hcongr, List.length_append]

/-- The number of trace positions holding a read equals the length of the read-filtered trace. -/
theorem card_readPositions {w : ℕ} (L : List (ProbeEvent w)) :
    (Finset.univ.filter (fun g : Fin L.length => (L[g.val]).isRead)).card =
      (L.filter ProbeEvent.isRead).length := by
  induction L with
  | nil => simp
  | cons e rest ih =>
    rw [Finset.card_filter, List.filter_cons]
    have hsum : ∑ g : Fin (e :: rest).length, (if ((e :: rest)[g.val]).isRead then 1 else 0) =
        (if e.isRead then 1 else 0) +
          ∑ g : Fin rest.length, (if (rest[g.val]).isRead then 1 else 0) :=
      Fin.sum_univ_succ (fun g : Fin (rest.length + 1) =>
        if ((e :: rest)[g.val]).isRead then 1 else 0)
    rw [hsum, ← Finset.card_filter, ih]
    by_cases he : e.isRead
    · simp [he, Nat.add_comm]
    · simp [he]

/-- The number of read positions of the full execution trace equals `totalReads`. -/
theorem card_fullTrace_reads {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin (2 ^ k) → Op) :
    (Finset.univ.filter (fun g : Fin (fullTrace ds ops).length =>
      ((fullTrace ds ops)[g.val]).isRead)).card = totalReads ds ops := by
  rw [card_readPositions]
  unfold fullTrace sliceTrace totalReads opReads
  rw [List.filter_flatMap, List.length_flatMap, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2
  ext
  simp

/-- **Global specification of an interval transfer event.** A transfer event `(s, x, val)` of the
adjacent intervals `L = [a, a + l)`, `R = [a + l, a + l + r)` sits at a global trace position `g`
which (1) is a read of cell `x`, (2) belongs to an operation of `R`, and (3) whose most recent
preceding write to `x` belongs to an operation of `L` (and such a write exists). -/
theorem ivEvent_global_spec {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin (2 ^ k) → Op) (a l r : ℕ) (h : a + l + r ≤ 2 ^ k)
    (s x : ℕ) (val : Fin (2 ^ w)) (hmem : (s, x, val) ∈ ivEvents ds ops a l r h) :
    ∃ g, g = prefixProbes ds ops (a + l) (by omega) + s ∧
    g < (fullTrace ds ops).length ∧
    (fullTrace ds ops)[g]? = some (.read x val) ∧
    (∀ t : Fin (2 ^ k), prefixProbes ds ops t.val (Nat.le_of_lt t.isLt) ≤ g →
      g < prefixProbes ds ops (t.val + 1) t.isLt → a + l ≤ t.val ∧ t.val < a + l + r) ∧
    (∀ gw : ℕ, gw < g → (∃ u, (fullTrace ds ops)[gw]? = some (.write x u)) →
      (∀ gw', gw < gw' → gw' < g → ∀ u, (fullTrace ds ops)[gw']? ≠ some (.write x u)) →
      ∀ t : Fin (2 ^ k), prefixProbes ds ops t.val (Nat.le_of_lt t.isLt) ≤ gw →
        gw < prefixProbes ds ops (t.val + 1) t.isLt → a ≤ t.val ∧ t.val < a + l) ∧
    (∃ gw, gw < g ∧ ∃ u, (fullTrace ds ops)[gw]? = some (.write x u)) := by
  obtain ⟨hW, -, -, hslt, hsget, hnowr⟩ := extractTransferEvents_mem_spec _ _ 0 _ hmem
  have hslt' : s < (sliceTrace ds ops (a + l) r h).length := by simpa using hslt
  have hsget' : (sliceTrace ds ops (a + l) r h)[s]? = some (.read x val) := by simpa using hsget
  have hK1 := prefixProbes_add_slice ds ops (a + l) r h
  have hK2 := prefixProbes_add_slice ds ops a l (by omega)
  have hK3 : prefixProbes ds ops (a + l + r) h ≤ (fullTrace ds ops).length :=
    prefixProbes_mono ds ops h (le_refl _)
  generalize hmid : prefixProbes ds ops (a + l) (by omega) = mid at hK1 hK2 ⊢
  -- A write to `x` occurs inside `L`.
  have hwL : ∃ gw0, prefixProbes ds ops a (by omega) ≤ gw0 ∧ gw0 < mid ∧
      ∃ u, (fullTrace ds ops)[gw0]? = some (.write x u) := by
    rw [mem_traceWriteSet_iff] at hW
    obtain ⟨u, hu⟩ := hW
    rw [List.mem_iff_getElem] at hu
    obtain ⟨j, hj, hgetj⟩ := hu
    refine ⟨prefixProbes ds ops a (by omega) + j, Nat.le_add_right _ _, by omega, u, ?_⟩
    have hget := fullTrace_getElem?_offset ds ops a l (by omega) j hj
    rw [hget, List.getElem?_eq_getElem hj, hgetj]
  -- No write to `x` occurs in `R` before the transfer read.
  have hnoR : ∀ idx, mid ≤ idx → idx < mid + s →
      ∀ u, (fullTrace ds ops)[idx]? ≠ some (.write x u) := by
    intro idx hlo hhi u
    have hidx : mid + (idx - mid) = idx := by omega
    have hoff := fullTrace_getElem?_offset ds ops (a + l) r h (idx - mid) (by omega)
    rw [hmid, hidx] at hoff
    rw [hoff]
    exact hnowr (idx - mid) (by omega) u
  refine ⟨mid + s, rfl, by omega, ?_, ?_, ?_, ?_⟩
  · have hoff := fullTrace_getElem?_offset ds ops (a + l) r h s hslt'
    rw [hmid] at hoff
    rw [hoff]
    exact hsget'
  · intro t ht1 ht2
    exact op_bounds_of_prefixProbes ds ops (by omega) h (by rw [hmid]; omega) (by omega) ht1 ht2
  · intro gw hgw hwr hlast t ht1 ht2
    obtain ⟨gw0, hlo0, hhi0, u0, hget0⟩ := hwL
    have h1 : gw0 ≤ gw := by
      by_contra hlt
      exact hlast gw0 (by omega) (by omega) u0 hget0
    have h2 : gw < mid := by
      by_contra hge
      obtain ⟨u, hu⟩ := hwr
      exact hnoR gw (by omega) hgw u hu
    exact op_bounds_of_prefixProbes ds ops (by omega) (by omega) (le_trans hlo0 h1)
      (by rw [hmid]; exact h2) ht1 ht2
  · obtain ⟨gw0, _, hhi0, u0, hget0⟩ := hwL
    exact ⟨gw0, by omega, u0, hget0⟩

/-- **Generalized double-counting identity for interval information transfers.** Let a finite
family of adjacent interval pairs `(L_i, R_i) = ([a i, a i + l i), [a i + l i, a i + l i + r i))`
have pairwise disjoint rectangles `L_i × R_i` (every pair of a write time and a later read time
belongs to at most one member). Then each transfer event maps injectively to a distinct read of
the global execution trace, so `∑ i, |IT(L_i → R_i)| ≤ totalReads`. Complete binary trees,
`B`-ary trees with left-sibling unions, and `B`-ary trees with right-sibling unions are all
instances. -/
theorem ivCard_sum_le_totalReads {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin (2 ^ k) → Op) {ι : Type} [Fintype ι] (a l r : ι → ℕ)
    (hb : ∀ i, a i + l i + r i ≤ 2 ^ k)
    (hdisj : ∀ i j (tw tr : ℕ), a i ≤ tw → tw < a i + l i → a i + l i ≤ tr →
      tr < a i + l i + r i → a j ≤ tw → tw < a j + l j → a j + l j ≤ tr →
      tr < a j + l j + r j → i = j) :
    ∑ i, ivCard ds ops (a i) (l i) (r i) (hb i) ≤ totalReads ds ops := by
  classical
  rw [← card_fullTrace_reads ds ops]
  have hsum_eq : ∑ i, ivCard ds ops (a i) (l i) (r i) (hb i) =
      Fintype.card (Σ i : ι, Fin (ivEvents ds ops (a i) (l i) (r i) (hb i)).length) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.card_fin]
    rfl
  rw [hsum_eq]
  have hmid : ∀ i, a i + l i ≤ 2 ^ k := fun i => by have := hb i; omega
  have hspec : ∀ (i : ι) (e : Fin (ivEvents ds ops (a i) (l i) (r i) (hb i)).length),
      ∃ g, g = prefixProbes ds ops (a i + l i) (hmid i) +
          ((ivEvents ds ops (a i) (l i) (r i) (hb i))[e.val]).1 ∧
        g < (fullTrace ds ops).length ∧
        (fullTrace ds ops)[g]? = some (.read
          ((ivEvents ds ops (a i) (l i) (r i) (hb i))[e.val]).2.1
          ((ivEvents ds ops (a i) (l i) (r i) (hb i))[e.val]).2.2) ∧
        (∀ t : Fin (2 ^ k), prefixProbes ds ops t.val (Nat.le_of_lt t.isLt) ≤ g →
          g < prefixProbes ds ops (t.val + 1) t.isLt →
          a i + l i ≤ t.val ∧ t.val < a i + l i + r i) ∧
        (∀ gw : ℕ, gw < g → (∃ u, (fullTrace ds ops)[gw]? = some (.write
            ((ivEvents ds ops (a i) (l i) (r i) (hb i))[e.val]).2.1 u)) →
          (∀ gw', gw < gw' → gw' < g → ∀ u, (fullTrace ds ops)[gw']? ≠ some (.write
            ((ivEvents ds ops (a i) (l i) (r i) (hb i))[e.val]).2.1 u)) →
          ∀ t : Fin (2 ^ k), prefixProbes ds ops t.val (Nat.le_of_lt t.isLt) ≤ gw →
            gw < prefixProbes ds ops (t.val + 1) t.isLt → a i ≤ t.val ∧ t.val < a i + l i) ∧
        (∃ gw, gw < g ∧ ∃ u, (fullTrace ds ops)[gw]? = some (.write
          ((ivEvents ds ops (a i) (l i) (r i) (hb i))[e.val]).2.1 u)) := fun i e =>
    ivEvent_global_spec ds ops (a i) (l i) (r i) (hb i) _ _ _ (List.getElem_mem e.isLt)
  have hbound : ∀ x : (Σ i : ι, Fin (ivEvents ds ops (a i) (l i) (r i) (hb i)).length),
      prefixProbes ds ops (a x.1 + l x.1) (hmid x.1) +
        ((ivEvents ds ops (a x.1) (l x.1) (r x.1) (hb x.1))[x.2.val]).1 <
        (fullTrace ds ops).length := by
    intro x
    obtain ⟨g, hg, hlt, -⟩ := hspec x.1 x.2
    rw [← hg]
    exact hlt
  let f : (Σ i : ι, Fin (ivEvents ds ops (a i) (l i) (r i) (hb i)).length) →
      Fin (fullTrace ds ops).length := fun x =>
    ⟨prefixProbes ds ops (a x.1 + l x.1) (hmid x.1) +
        ((ivEvents ds ops (a x.1) (l x.1) (r x.1) (hb x.1))[x.2.val]).1, hbound x⟩
  have hf_mem : ∀ x, f x ∈ Finset.univ.filter (fun g : Fin (fullTrace ds ops).length =>
      ((fullTrace ds ops)[g.val]).isRead) := by
    intro x
    obtain ⟨g, hg, hlt, hget, -⟩ := hspec x.1 x.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hfx : (f x).val = g := hg.symm
    rw [List.getElem?_eq_getElem hlt] at hget
    have hval : (fullTrace ds ops)[(f x).val] = (fullTrace ds ops)[g] := by
      congr 1
    rw [hval, Option.some.inj hget]
    rfl
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, e₁⟩ ⟨i₂, e₂⟩ hfeq
    have hg_eq : prefixProbes ds ops (a i₁ + l i₁) (hmid i₁) +
        ((ivEvents ds ops (a i₁) (l i₁) (r i₁) (hb i₁))[e₁.val]).1 =
        prefixProbes ds ops (a i₂ + l i₂) (hmid i₂) +
        ((ivEvents ds ops (a i₂) (l i₂) (r i₂) (hb i₂))[e₂.val]).1 := congrArg Fin.val hfeq
    obtain ⟨g₁, hg₁, hlt₁, hget₁, hR₁, hL₁, hex₁⟩ := hspec i₁ e₁
    obtain ⟨g₂, hg₂, -, hget₂, hR₂, hL₂, -⟩ := hspec i₂ e₂
    have hgg : g₂ = g₁ := by rw [hg₁, hg₂]; exact hg_eq.symm
    subst hgg
    have hx : ((ivEvents ds ops (a i₂) (l i₂) (r i₂) (hb i₂))[e₂.val]).2.1 =
        ((ivEvents ds ops (a i₁) (l i₁) (r i₁) (hb i₁))[e₁.val]).2.1 := by
      rw [hget₁] at hget₂
      injection hget₂ with h1
      injection h1 with h2 _
      exact h2.symm
    rw [hx] at hL₂
    obtain ⟨t_r, htr1, htr2⟩ := exists_op_of_global_idx ds ops g₂ hlt₁
    have hr₁ := hR₁ t_r htr1 htr2
    have hr₂ := hR₂ t_r htr1 htr2
    let writeSet : Finset ℕ := (Finset.range g₂).filter fun idx =>
      ∃ u, (fullTrace ds ops)[idx]? = some (.write
        ((ivEvents ds ops (a i₁) (l i₁) (r i₁) (hb i₁))[e₁.val]).2.1 u)
    have hne_ws : writeSet.Nonempty := by
      obtain ⟨gw0, hgw0, u, hu⟩ := hex₁
      exact ⟨gw0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgw0, u, hu⟩⟩
    have hgw_mem := Finset.max'_mem writeSet hne_ws
    have hgw_lt : writeSet.max' hne_ws < g₂ :=
      Finset.mem_range.mp (Finset.mem_filter.mp hgw_mem).1
    have hgw_wr := (Finset.mem_filter.mp hgw_mem).2
    have hlast : ∀ gw', writeSet.max' hne_ws < gw' → gw' < g₂ →
        ∀ u, (fullTrace ds ops)[gw']? ≠ some (.write
          ((ivEvents ds ops (a i₁) (l i₁) (r i₁) (hb i₁))[e₁.val]).2.1 u) := by
      intro gw' h1 h2 u hu
      have hle : gw' ≤ writeSet.max' hne_ws := Finset.le_max' writeSet gw'
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, u, hu⟩)
      omega
    obtain ⟨t_w, htw1, htw2⟩ := exists_op_of_global_idx ds ops (writeSet.max' hne_ws)
      (lt_trans hgw_lt hlt₁)
    have hl₁ := hL₁ _ hgw_lt hgw_wr hlast t_w htw1 htw2
    have hl₂ := hL₂ _ hgw_lt hgw_wr hlast t_w htw1 htw2
    have hij : i₁ = i₂ :=
      hdisj i₁ i₂ t_w.val t_r.val hl₁.1 hl₁.2 hr₁.1 hr₁.2 hl₂.1 hl₂.2 hr₂.1 hr₂.2
    subst hij
    have hs_eq : ((ivEvents ds ops (a i₁) (l i₁) (r i₁) (hb i₁))[e₁.val]).1 =
        ((ivEvents ds ops (a i₁) (l i₁) (r i₁) (hb i₁))[e₂.val]).1 := by omega
    have hnodup : ((ivEvents ds ops (a i₁) (l i₁) (r i₁) (hb i₁)).map Prod.fst).Nodup :=
      (extractTransferEvents_pairwise_lt _ _ 0 _).imp ne_of_lt
    have hi_eq : e₁.val = e₂.val := by
      have h1 : ((ivEvents ds ops (a i₁) (l i₁) (r i₁) (hb i₁)).map Prod.fst)[e₁.val]'(by simp) =
          ((ivEvents ds ops (a i₁) (l i₁) (r i₁) (hb i₁)).map Prod.fst)[e₂.val]'(by simp) := by
        simpa using hs_eq
      exact (List.Nodup.getElem_inj_iff hnodup).mp h1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hi_eq))
  let g' : (Σ i : ι, Fin (ivEvents ds ops (a i) (l i) (r i) (hb i)).length) →
      {x // x ∈ Finset.univ.filter (fun g : Fin (fullTrace ds ops).length =>
        ((fullTrace ds ops)[g.val]).isRead)} := fun x => ⟨f x, hf_mem x⟩
  have hg_inj : Function.Injective g' := fun x y h => hf_inj (congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective g' hg_inj
  rwa [Fintype.card_coe] at hcard

/-! ## Section 2: Scheduled Partial-Sums Families and Separator Injectivity -/

/-- A *scheduled* operation sequence over `N` time slots: slot `s` updates array cell `idx s` by
the slot's own value `Δ s` when `isUpd s`, and queries the prefix sum at `idx s` otherwise. The
schedule (`isUpd`, `idx`) is fixed; only the update values `Δ` vary. -/
def schedOps {n δ N : ℕ} (isUpd : Fin N → Bool) (idx : Fin N → Fin n)
    (Δ : Fin N → ZMod (2 ^ δ)) : Fin N → PartialSumOp n (2 ^ δ) :=
  fun s => if isUpd s then .update (idx s) (Δ s) else .query (idx s)

/-- Ground-truth answer of a query slot of a scheduled sequence: the sum of the values of all
earlier update slots whose array index is at most the queried index. -/
theorem psTrueAns_schedOps_query {n δ N : ℕ} (isUpd : Fin N → Bool) (idx : Fin N → Fin n)
    (Δ : Fin N → ZMod (2 ^ δ)) (t : Fin N) (ht : isUpd t = false) :
    psTrueAns (schedOps isUpd idx Δ) t =
      ∑ s : Fin N,
        if s.val < t.val ∧ isUpd s = true ∧ (idx s).val ≤ (idx t).val then Δ s else 0 := by
  unfold psTrueAns
  have hop : schedOps isUpd idx Δ t = .query (idx t) := by simp [schedOps, ht]
  rw [hop]
  dsimp only [psAnswer]
  rw [psPrefixSum_psArrayAt]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s.val < t.val
  · by_cases hu : isUpd s = true
    · by_cases hi : (idx s).val ≤ (idx t).val
      · simp [schedOps, hs, hu, hi, opPrefixContrib]
      · simp [schedOps, hs, hu, hi, opPrefixContrib]
    · simp [schedOps, hs, hu, opPrefixContrib]
  · simp [hs]

/-- **Separator structure of an interval pair.** A set `U` of update slots inside
`L = [a, a + l)` is *separated* by the queries of `R = [a + l, a + l + r)` when the array indices
of `U` are pairwise distinct and every `u ∈ U` owns a query slot `s ∈ R` whose index lies at or
above `idx u` but strictly below every larger index of `U`. This is the exact combinatorial
content of an "interleave" in the Pǎtraşcu–Demaine argument. -/
structure SepPair {n N : ℕ} (isUpd : Fin N → Bool) (idx : Fin N → Fin n) (a l r : ℕ)
    (U : Finset (Fin N)) : Prop where
  -- Every unknown is an update slot of `L`.
  inL : ∀ u ∈ U, a ≤ u.val ∧ u.val < a + l ∧ isUpd u = true
  -- Unknowns touch pairwise distinct array cells.
  inj : ∀ u ∈ U, ∀ u' ∈ U, idx u = idx u' → u = u'
  -- Every unknown has a separating query inside `R`.
  sep : ∀ u ∈ U, ∃ s : Fin N, a + l ≤ s.val ∧ s.val < a + l + r ∧ isUpd s = false ∧
    (idx u).val ≤ (idx s).val ∧
    ∀ u' ∈ U, (idx u').val ≤ (idx s).val → (idx u').val ≤ (idx u).val

/-- **Separator injectivity.** If two value assignments agree outside a separated set `U` and
induce the same ground-truth answers on all query slots of `R`, then they are equal: the
separating queries expose every prefix sum of the differences over `U` in sorted index order. -/
theorem sched_eq_of_trueAns_eq {n δ N : ℕ} {isUpd : Fin N → Bool} {idx : Fin N → Fin n}
    {a l r : ℕ} {U : Finset (Fin N)} (hS : SepPair isUpd idx a l r U)
    (Δ₁ Δ₂ : Fin N → ZMod (2 ^ δ)) (hout : ∀ s, s ∉ U → Δ₁ s = Δ₂ s)
    (hans : ∀ s : Fin N, a + l ≤ s.val → s.val < a + l + r → isUpd s = false →
      psTrueAns (schedOps isUpd idx Δ₁) s = psTrueAns (schedOps isUpd idx Δ₂) s) :
    Δ₁ = Δ₂ := by
  classical
  have hD0 : ∀ s, s ∉ U → Δ₁ s - Δ₂ s = 0 := fun s hs => sub_eq_zero.mpr (hout s hs)
  have hprefix : ∀ u ∈ U,
      (∑ u' ∈ U, if (idx u').val ≤ (idx u).val then Δ₁ u' - Δ₂ u' else 0) = 0 := by
    intro u hu
    obtain ⟨s, hs1, hs2, hsq, hle, hsep⟩ := hS.sep u hu
    have heq := hans s hs1 hs2 hsq
    rw [psTrueAns_schedOps_query isUpd idx Δ₁ s hsq,
      psTrueAns_schedOps_query isUpd idx Δ₂ s hsq] at heq
    have hdiff : (∑ s' : Fin N,
        if s'.val < s.val ∧ isUpd s' = true ∧ (idx s').val ≤ (idx s).val
        then Δ₁ s' - Δ₂ s' else 0) = 0 := by
      have hsub : (∑ s' : Fin N,
          if s'.val < s.val ∧ isUpd s' = true ∧ (idx s').val ≤ (idx s).val
          then Δ₁ s' - Δ₂ s' else 0) =
          (∑ s' : Fin N,
            if s'.val < s.val ∧ isUpd s' = true ∧ (idx s').val ≤ (idx s).val
            then Δ₁ s' else 0) -
          (∑ s' : Fin N,
            if s'.val < s.val ∧ isUpd s' = true ∧ (idx s').val ≤ (idx s).val
            then Δ₂ s' else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s' _ => ?_
        split_ifs <;> simp
      rw [hsub, heq, sub_self]
    calc (∑ u' ∈ U, if (idx u').val ≤ (idx u).val then Δ₁ u' - Δ₂ u' else 0)
        = ∑ u' ∈ U, (if u'.val < s.val ∧ isUpd u' = true ∧ (idx u').val ≤ (idx s).val
            then Δ₁ u' - Δ₂ u' else 0) := by
          refine Finset.sum_congr rfl fun u' hu' => ?_
          obtain ⟨h1, h2, h3⟩ := hS.inL u' hu'
          by_cases hc : (idx u').val ≤ (idx u).val
          · rw [ite_eq_left hc, ite_eq_left ⟨by omega, h3, by omega⟩]
          · rw [ite_eq_right hc, ite_eq_right (fun hcon => hc (hsep u' hu' hcon.2.2))]
      _ = ∑ s' : Fin N, (if s'.val < s.val ∧ isUpd s' = true ∧ (idx s').val ≤ (idx s).val
            then Δ₁ s' - Δ₂ s' else 0) :=
          Finset.sum_subset (Finset.subset_univ U) (fun s' _ hs' => by rw [hD0 s' hs']; simp)
      _ = 0 := hdiff
  have hzero : ∀ (m : ℕ), ∀ u ∈ U, (idx u).val = m → Δ₁ u - Δ₂ u = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro u hu hm
      have hp := hprefix u hu
      rw [Finset.sum_eq_single u] at hp
      · rw [ite_eq_left (le_refl _)] at hp
        exact hp
      · intro u' hu' hne
        by_cases hc : (idx u').val ≤ (idx u).val
        · have hlt : (idx u').val < m := by
            rcases Nat.lt_or_eq_of_le hc with h | h
            · omega
            · exact absurd (hS.inj u' hu' u hu (Fin.ext h)) hne
          rw [ite_eq_left hc]
          exact ih _ hlt u' hu' rfl
        · rw [ite_eq_right hc]
      · intro hnu
        exact absurd hu hnu
  funext s
  by_cases hs : s ∈ U
  · exact sub_eq_zero.mp (hzero _ s hs rfl)
  · exact hout s hs

/-! ## Section 3: Encoding Counts per Interval Pair and the Averaging Master Bound -/

/-- Number of slots outside a slot set `U`. -/
theorem card_notMem_subtype {N : ℕ} (U : Finset (Fin N)) :
    Fintype.card {s : Fin N // s ∉ U} = N - U.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- **Per-pair encoding count.** For a data structure that is correct on every member of a
scheduled family, and an interval pair whose unknown set `U` is separated, the number of value
assignments `Δ` whose interval information transfer has at most `q` cells is at most
`|G| ^ (N - |U|) · |BoundedEncoding T q w|`: the values outside `U` together with the bounded
address-free encoding determine `Δ`. -/
theorem card_lowTransfer_le {n δ w N : ℕ} {isUpd : Fin N → Bool} {idx : Fin N → Fin n}
    (ds : CellProbeDS (PartialSumOp n (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : ∀ Δ : Fin N → ZMod (2 ^ δ), CorrectOnSeq ds (schedOps isUpd idx Δ))
    {a l r : ℕ} {U : Finset (Fin N)} (hS : SepPair isUpd idx a l r U) (h : a + l + r ≤ N)
    (T q : ℕ)
    (hT : ∀ Δ : Fin N → ZMod (2 ^ δ),
      (sliceTrace ds (schedOps isUpd idx Δ) (a + l) r h).length ≤ T) :
    (Finset.univ.filter fun Δ : Fin N → ZMod (2 ^ δ) =>
      ivCard ds (schedOps isUpd idx Δ) a l r h ≤ q).card ≤
      (2 ^ δ) ^ (N - U.card) * Fintype.card (BoundedEncoding T q w) := by
  classical
  let Φ : {Δ : Fin N → ZMod (2 ^ δ) // ivCard ds (schedOps isUpd idx Δ) a l r h ≤ q} →
      ({s : Fin N // s ∉ U} → ZMod (2 ^ δ)) × BoundedEncoding T q w := fun x =>
    (fun s => x.1 s.1,
     toBoundedEncoding (ivEncoding ds (schedOps isUpd idx x.1) a l r h)
       (by rw [ivEncoding_length]; exact x.2)
       (ivEncoding_pairwise ds _ a l r h)
       (fun p hp => lt_of_lt_of_le (ivEncoding_fst_lt ds _ a l r h p hp) (hT x.1)))
  have hΦ : Function.Injective Φ := by
    rintro ⟨Δ₁, h₁⟩ ⟨Δ₂, h₂⟩ heq
    have hrest : (fun s : {s : Fin N // s ∉ U} => Δ₁ s.1) = fun s => Δ₂ s.1 :=
      congrArg Prod.fst heq
    have hout : ∀ s, s ∉ U → Δ₁ s = Δ₂ s := fun s hs => congrFun hrest ⟨s, hs⟩
    have hsnd := congrArg Prod.snd heq
    dsimp only [Φ] at hsnd
    have henc : ivEncoding ds (schedOps isUpd idx Δ₁) a l r h =
        ivEncoding ds (schedOps isUpd idx Δ₂) a l r h :=
      toBoundedEncoding_injective _ _ _ _ _ _ hsnd
    have hops : ∀ s : Fin N, s ∉ U → schedOps isUpd idx Δ₁ s = schedOps isUpd idx Δ₂ s := by
      intro s hs
      unfold schedOps
      rw [hout s hs]
    have hans := sliceAns_eq_of_ivEncoding_eq ds _ _ a l r h
      (fun i hi => hops i (fun hiU => by have := (hS.inL i hiU).1; omega))
      (fun i hi1 _ => hops i (fun hiU => by have := (hS.inL i hiU).2.1; omega)) henc
    have hΔ : Δ₁ = Δ₂ := by
      refine sched_eq_of_trueAns_eq hS Δ₁ Δ₂ hout ?_
      intro s hs1 hs2 hsq
      have hq1 : ∃ i, schedOps isUpd idx Δ₁ s = .query i := ⟨idx s, by simp [schedOps, hsq]⟩
      have hq2 : ∃ i, schedOps isUpd idx Δ₂ s = .query i := ⟨idx s, by simp [schedOps, hsq]⟩
      rw [← hcorr Δ₁ s hq1, ← hcorr Δ₂ s hq2]
      unfold sliceAns at hans
      have hpt := (List.map_inj_left.mp hans) ⟨s.val - (a + l), by omega⟩ (List.mem_finRange _)
      have hfin : (⟨a + l + (s.val - (a + l)), by omega⟩ : Fin N) = s :=
        Fin.ext (by dsimp only; omega)
      dsimp only at hpt
      rw [hfin] at hpt
      exact hpt
    exact Subtype.ext hΔ
  have hcard := Fintype.card_le_of_injective Φ hΦ
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, card_notMem_subtype,
    Fintype.card_subtype] at hcard
  exact hcard

/-- The bounded encoding space has at most `2 ^ (2 * w * q)` elements whenever the probe budget
`T` satisfies `4 * T ≤ q * 2 ^ w` (or `q = 0`). -/
theorem card_boundedEncoding_le_two_pow {T q w : ℕ} (hw : 2 ≤ w)
    (h : q = 0 ∨ 4 * T ≤ q * 2 ^ w) :
    Fintype.card (BoundedEncoding T q w) ≤ 2 ^ (2 * w * q) := by
  rw [card_boundedEncoding]
  -- Core estimate for `1 ≤ q ≤ T`.
  have hcore : ∀ q' : ℕ, 1 ≤ q' → q' ≤ T → 4 * T ≤ q' * 2 ^ w →
      ∑ r ∈ Finset.range (q' + 1), T.choose r * (2 ^ w) ^ r ≤ 2 ^ (2 * w * q') := by
    intro q' hq hqT h4
    have hreal : ((∑ r ∈ Finset.range (q' + 1), T.choose r * (2 ^ w) ^ r : ℕ) : ℝ) ≤
        ((2 ^ (2 * w * q') : ℕ) : ℝ) := by
      refine le_trans (sum_choose_mul_pow_le hq hqT) ?_
      have hqpos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq
      have h4' : (4 : ℝ) * (T : ℝ) ≤ (q' : ℝ) * (2 : ℝ) ^ w := by exact_mod_cast h4
      have h1 : 4 * ((T : ℝ) / (q' : ℝ)) ≤ (2 : ℝ) ^ w := by
        rw [← mul_div_assoc, div_le_iff₀ hqpos]
        linarith
      have h2 : 4 * ((T : ℝ) / (q' : ℝ)) * (2 ^ w : ℝ) ≤ (2 : ℝ) ^ w * 2 ^ w :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      calc (4 * ((T : ℝ) / (q' : ℝ)) * (2 ^ w : ℝ)) ^ q'
          ≤ ((2 : ℝ) ^ w * 2 ^ w) ^ q' := pow_le_pow_left₀ (by positivity) h2 q'
        _ = ((2 ^ (2 * w * q') : ℕ) : ℝ) := by
          push_cast
          rw [← pow_add, ← pow_mul]
          congr 1
          ring
    exact_mod_cast hreal
  rcases h with hq0 | h4
  · subst hq0
    simp
  · rcases Nat.eq_zero_or_pos T with hT0 | hTpos
    · subst hT0
      rw [Finset.sum_eq_single 0]
      · simp
        exact Nat.one_le_two_pow
      · intro r _ hr
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr), Nat.zero_mul]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos q)) h0
    · have hq1 : 1 ≤ q := by
        by_contra hq
        have hq0 : q = 0 := by omega
        rw [hq0] at h4
        omega
      rcases Nat.le_total q T with hqT | hTq
      · exact hcore q hq1 hqT h4
      · have htrunc : ∑ r ∈ Finset.range (q + 1), T.choose r * (2 ^ w) ^ r =
            ∑ r ∈ Finset.range (T + 1), T.choose r * (2 ^ w) ^ r := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
          intro r _ hr
          have hlt : T < r := by
            by_contra hle
            exact hr (Finset.mem_range.mpr (by omega))
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.zero_mul]
        rw [htrunc]
        have h4T : 4 * T ≤ T * 2 ^ w := by
          have h4w : 4 ≤ 2 ^ w := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
          calc 4 * T = T * 4 := Nat.mul_comm 4 T
            _ ≤ T * 2 ^ w := Nat.mul_le_mul_left T h4w
        refine le_trans (hcore T hTpos (le_refl T) h4T) ?_
        exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hTq)

/-- **Per-pair averaging bound.** If the encoding count leaves at least half of all value
assignments with an interval information transfer exceeding `q`, then the transfer summed over
all assignments is at least `(q + 1) / 2` times the number of assignments. -/
theorem two_mul_sum_ivCard_ge {n δ w N : ℕ} {isUpd : Fin N → Bool} {idx : Fin N → Fin n}
    (ds : CellProbeDS (PartialSumOp n (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : ∀ Δ : Fin N → ZMod (2 ^ δ), CorrectOnSeq ds (schedOps isUpd idx Δ))
    {a l r : ℕ} {U : Finset (Fin N)} (hS : SepPair isUpd idx a l r U) (h : a + l + r ≤ N)
    (T q : ℕ)
    (hT : ∀ Δ : Fin N → ZMod (2 ^ δ),
      (sliceTrace ds (schedOps isUpd idx Δ) (a + l) r h).length ≤ T)
    (hX : 2 * ((2 ^ δ) ^ (N - U.card) * Fintype.card (BoundedEncoding T q w)) ≤ (2 ^ δ) ^ N) :
    (q + 1) * (2 ^ δ) ^ N ≤
      2 * ∑ Δ : Fin N → ZMod (2 ^ δ), ivCard ds (schedOps isUpd idx Δ) a l r h := by
  classical
  have hA := card_lowTransfer_le ds hcorr hS h T q hT
  have hΩ : Fintype.card (Fin N → ZMod (2 ^ δ)) = (2 ^ δ) ^ N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N → ZMod (2 ^ δ))))
    (fun Δ => ivCard ds (schedOps isUpd idx Δ) a l r h ≤ q)
  rw [Finset.card_univ, hΩ] at hsplit
  have hsum : (q + 1) * (Finset.univ.filter fun Δ : Fin N → ZMod (2 ^ δ) =>
      ¬ ivCard ds (schedOps isUpd idx Δ) a l r h ≤ q).card ≤
      ∑ Δ : Fin N → ZMod (2 ^ δ), ivCard ds (schedOps isUpd idx Δ) a l r h := by
    calc (q + 1) * (Finset.univ.filter fun Δ : Fin N → ZMod (2 ^ δ) =>
          ¬ ivCard ds (schedOps isUpd idx Δ) a l r h ≤ q).card
        = ∑ _Δ ∈ Finset.univ.filter (fun Δ : Fin N → ZMod (2 ^ δ) =>
            ¬ ivCard ds (schedOps isUpd idx Δ) a l r h ≤ q), (q + 1) := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ Δ ∈ Finset.univ.filter (fun Δ : Fin N → ZMod (2 ^ δ) =>
            ¬ ivCard ds (schedOps isUpd idx Δ) a l r h ≤ q),
            ivCard ds (schedOps isUpd idx Δ) a l r h :=
          Finset.sum_le_sum fun Δ hΔ => by
            have := (Finset.mem_filter.mp hΔ).2
            omega
      _ ≤ ∑ Δ : Fin N → ZMod (2 ^ δ), ivCard ds (schedOps isUpd idx Δ) a l r h :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hhalf : (2 ^ δ) ^ N ≤ 2 * (Finset.univ.filter fun Δ : Fin N → ZMod (2 ^ δ) =>
      ¬ ivCard ds (schedOps isUpd idx Δ) a l r h ≤ q).card := by omega
  calc (q + 1) * (2 ^ δ) ^ N
      ≤ (q + 1) * (2 * (Finset.univ.filter fun Δ : Fin N → ZMod (2 ^ δ) =>
          ¬ ivCard ds (schedOps isUpd idx Δ) a l r h ≤ q).card) :=
        Nat.mul_le_mul_left _ hhalf
    _ = 2 * ((q + 1) * (Finset.univ.filter fun Δ : Fin N → ZMod (2 ^ δ) =>
          ¬ ivCard ds (schedOps isUpd idx Δ) a l r h ≤ q).card) := by ring
    _ ≤ 2 * ∑ Δ : Fin N → ZMod (2 ^ δ), ivCard ds (schedOps isUpd idx Δ) a l r h :=
        Nat.mul_le_mul_left _ hsum

/-- **Master averaging lower bound for scheduled partial-sums families.** Let a data structure
be correct on every member of a scheduled family, and let a finite family of interval pairs with
pairwise disjoint rectangles carry separated unknown sets `U i` such that the probes spent in
`R_i` never exceed `|U i| · that` with `16 · w · that ≤ 2 ^ w`. If every member of the family
costs at most `P` read probes in total, then `δ · ∑ i, |U i| ≤ 4 · w · P`: every separated unknown
forces `δ / (4 w)` read probes on average. -/
theorem sched_master_lower_bound {n δ w k : ℕ} {isUpd : Fin (2 ^ k) → Bool}
    {idx : Fin (2 ^ k) → Fin n}
    (ds : CellProbeDS (PartialSumOp n (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : ∀ Δ : Fin (2 ^ k) → ZMod (2 ^ δ), CorrectOnSeq ds (schedOps isUpd idx Δ))
    {ι : Type} [Fintype ι] (a l r : ι → ℕ) (U : ι → Finset (Fin (2 ^ k)))
    (hb : ∀ i, a i + l i + r i ≤ 2 ^ k)
    (hdisj : ∀ i j (tw tr : ℕ), a i ≤ tw → tw < a i + l i → a i + l i ≤ tr →
      tr < a i + l i + r i → a j ≤ tw → tw < a j + l j → a j + l j ≤ tr →
      tr < a j + l j + r j → i = j)
    (hS : ∀ i, SepPair isUpd idx (a i) (l i) (r i) (U i))
    (hU : ∀ i, 0 < (U i).card) (hδ : 1 ≤ δ) (hw : 2 ≤ w)
    (that : ℕ) (hthat : 16 * w * that ≤ 2 ^ w)
    (hT : ∀ i (Δ : Fin (2 ^ k) → ZMod (2 ^ δ)),
      (sliceTrace ds (schedOps isUpd idx Δ) (a i + l i) (r i) (hb i)).length ≤
        (U i).card * that)
    (P : ℕ) (hP : ∀ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
      totalReads ds (schedOps isUpd idx Δ) ≤ P) :
    δ * ∑ i, (U i).card ≤ 4 * w * P := by
  classical
  let q : ι → ℕ := fun i => (δ * (U i).card - 1) / (2 * w)
  have hw0 : 0 < 2 * w := by omega
  have hq_lo : ∀ i, q i * (2 * w) + 1 ≤ δ * (U i).card := by
    intro i
    have h1 := Nat.div_mul_le_self (δ * (U i).card - 1) (2 * w)
    have h2 : 0 < δ * (U i).card := Nat.mul_pos (by omega) (hU i)
    change (δ * (U i).card - 1) / (2 * w) * (2 * w) + 1 ≤ δ * (U i).card
    omega
  have hq_hi : ∀ i, δ * (U i).card ≤ (q i + 1) * (2 * w) := by
    intro i
    have h1 := Nat.lt_mul_div_succ (δ * (U i).card - 1) hw0
    change δ * (U i).card ≤ ((δ * (U i).card - 1) / (2 * w) + 1) * (2 * w)
    rw [Nat.mul_comm ((δ * (U i).card - 1) / (2 * w) + 1)]
    omega
  have hMle : ∀ i, (U i).card ≤ 2 ^ k := fun i => by
    have := Finset.card_le_univ (U i)
    rwa [Fintype.card_fin] at this
  have hBE : ∀ i, Fintype.card (BoundedEncoding ((U i).card * that) (q i) w) ≤
      2 ^ (2 * w * q i) := by
    intro i
    refine card_boundedEncoding_le_two_pow hw ?_
    by_cases hq0 : q i = 0
    · exact Or.inl hq0
    · right
      have hq1 : 1 ≤ q i := Nat.pos_of_ne_zero hq0
      have h1 := hq_hi i
      have h2 : (U i).card ≤ δ * (U i).card := Nat.le_mul_of_pos_left _ (by omega)
      have h3 : (q i + 1) * (2 * w) ≤ 4 * w * q i := by
        have h4 : (q i + 1) * (2 * w) ≤ (q i + q i) * (2 * w) :=
          Nat.mul_le_mul_right _ (by omega)
        have h5 : (q i + q i) * (2 * w) = 4 * w * q i := by ring
        omega
      have h6 : (U i).card ≤ 4 * w * q i := by omega
      calc 4 * ((U i).card * that) = 4 * that * (U i).card := by ring
        _ ≤ 4 * that * (4 * w * q i) := Nat.mul_le_mul_left _ h6
        _ = q i * (16 * w * that) := by ring
        _ ≤ q i * 2 ^ w := Nat.mul_le_mul_left _ hthat
  have hX : ∀ i, 2 * ((2 ^ δ) ^ (2 ^ k - (U i).card) *
      Fintype.card (BoundedEncoding ((U i).card * that) (q i) w)) ≤ (2 ^ δ) ^ (2 ^ k) := by
    intro i
    have h1 : 2 * 2 ^ (2 * w * q i) ≤ (2 ^ δ) ^ (U i).card := by
      rw [← pow_succ', ← pow_mul]
      apply Nat.pow_le_pow_right (by norm_num)
      have h2 := hq_lo i
      have h3 : 2 * w * q i = q i * (2 * w) := by ring
      omega
    calc 2 * ((2 ^ δ) ^ (2 ^ k - (U i).card) *
          Fintype.card (BoundedEncoding ((U i).card * that) (q i) w))
        ≤ 2 * ((2 ^ δ) ^ (2 ^ k - (U i).card) * 2 ^ (2 * w * q i)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hBE i))
      _ = (2 ^ δ) ^ (2 ^ k - (U i).card) * (2 * 2 ^ (2 * w * q i)) := by ring
      _ ≤ (2 ^ δ) ^ (2 ^ k - (U i).card) * (2 ^ δ) ^ (U i).card := Nat.mul_le_mul_left _ h1
      _ = (2 ^ δ) ^ (2 ^ k) := by rw [← pow_add, Nat.sub_add_cancel (hMle i)]
  have hpair : ∀ i, (q i + 1) * (2 ^ δ) ^ (2 ^ k) ≤
      2 * ∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
        ivCard ds (schedOps isUpd idx Δ) (a i) (l i) (r i) (hb i) :=
    fun i => two_mul_sum_ivCard_ge ds hcorr (hS i) (hb i) ((U i).card * that) (q i) (hT i) (hX i)
  have hΩpos : 0 < (2 ^ δ) ^ (2 ^ k) := by positivity
  have hglobal : (∑ i, (q i + 1)) * (2 ^ δ) ^ (2 ^ k) ≤ (2 * P) * (2 ^ δ) ^ (2 ^ k) := by
    calc (∑ i, (q i + 1)) * (2 ^ δ) ^ (2 ^ k)
        = ∑ i, (q i + 1) * (2 ^ δ) ^ (2 ^ k) := Finset.sum_mul _ _ _
      _ ≤ ∑ i, 2 * ∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
            ivCard ds (schedOps isUpd idx Δ) (a i) (l i) (r i) (hb i) :=
          Finset.sum_le_sum fun i _ => hpair i
      _ = 2 * ∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
            ∑ i, ivCard ds (schedOps isUpd idx Δ) (a i) (l i) (r i) (hb i) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 2 * ∑ _Δ : Fin (2 ^ k) → ZMod (2 ^ δ), P :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun Δ _ =>
            le_trans (ivCard_sum_le_totalReads ds _ a l r hb hdisj) (hP Δ))
      _ = (2 * P) * (2 ^ δ) ^ (2 ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
            Fintype.card_fin, smul_eq_mul]
          ring
  have hsumq : ∑ i, (q i + 1) ≤ 2 * P := Nat.le_of_mul_le_mul_right hglobal hΩpos
  calc δ * ∑ i, (U i).card = ∑ i, δ * (U i).card := Finset.mul_sum _ _ _
    _ ≤ ∑ i, (q i + 1) * (2 * w) := Finset.sum_le_sum fun i _ => hq_hi i
    _ = (∑ i, (q i + 1)) * (2 * w) := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * P) * (2 * w) := Nat.mul_le_mul_right _ hsumq
    _ = 4 * w * P := by ring

/-! ## Section 4: Shifted Base-`B` Digit Reversal and Macro-Operation Arithmetic -/

/-- Shifted base-`B` digit reversal: reverse the `n` low base-`B` digits of `x`, cyclically
shifting every digit down by `c` (for `0 ≤ c ≤ B`). With `c = 0` this is plain digit reversal,
the `B`-ary analogue of `bitRevNat`. -/
def revShift (B : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, c, x => ((x % B + (B - c)) % B) * B ^ n + revShift B n c (x / B)

/-- Digit-wise cyclic up-shift of the `n` low base-`B` digits of `x` by `c`. -/
def shiftUp (B : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, c, x => (x % B + c) % B + B * shiftUp B n c (x / B)

/-- `revShift B n c x` is an `n`-digit base-`B` number. -/
theorem revShift_lt {B : ℕ} (hB : 0 < B) (n c x : ℕ) : revShift B n c x < B ^ n := by
  induction n generalizing x with
  | zero => simp [revShift]
  | succ n ih =>
    have hd : (x % B + (B - c)) % B < B := Nat.mod_lt _ hB
    have hr := ih (x / B)
    calc revShift B (n + 1) c x
        = ((x % B + (B - c)) % B) * B ^ n + revShift B n c (x / B) := rfl
      _ < ((x % B + (B - c)) % B) * B ^ n + B ^ n := Nat.add_lt_add_left hr _
      _ = ((x % B + (B - c)) % B + 1) * B ^ n := by ring
      _ ≤ B * B ^ n := Nat.mul_le_mul_right _ hd
      _ = B ^ (n + 1) := by ring

/-- `shiftUp B n c x` is an `n`-digit base-`B` number. -/
theorem shiftUp_lt {B : ℕ} (hB : 0 < B) (n c x : ℕ) : shiftUp B n c x < B ^ n := by
  induction n generalizing x with
  | zero => simp [shiftUp]
  | succ n ih =>
    have hd : (x % B + c) % B < B := Nat.mod_lt _ hB
    have hr := ih (x / B)
    calc shiftUp B (n + 1) c x = (x % B + c) % B + B * shiftUp B n c (x / B) := rfl
      _ < B + B * shiftUp B n c (x / B) := Nat.add_lt_add_right hd _
      _ = B * (shiftUp B n c (x / B) + 1) := by ring
      _ ≤ B * B ^ n := Nat.mul_le_mul_left _ hr
      _ = B ^ (n + 1) := by ring

/-- Splitting law: the reversal of `hi · B ^ m + lo` places the reversed low block above the
reversed high block. -/
theorem revShift_split {B : ℕ} (hB : 0 < B) (m n c hi lo : ℕ) (hlo : lo < B ^ m) :
    revShift B (m + n) c (hi * B ^ m + lo) =
      revShift B m c lo * B ^ n + revShift B n c hi := by
  induction m generalizing lo hi with
  | zero =>
    have h0 : lo = 0 := by simpa using hlo
    subst h0
    simp [revShift]
  | succ m ih =>
    have hx : hi * B ^ (m + 1) + lo = B * (hi * B ^ m) + lo := by ring
    have hmod : (hi * B ^ (m + 1) + lo) % B = lo % B := by rw [hx, Nat.mul_add_mod]
    have hdiv : (hi * B ^ (m + 1) + lo) / B = hi * B ^ m + lo / B := by
      rw [hx, Nat.mul_add_div hB]
    have hlo' : lo / B < B ^ m := by
      rw [Nat.div_lt_iff_lt_mul hB]
      calc lo < B ^ (m + 1) := hlo
        _ = B ^ m * B := by ring
    have hmn : m + 1 + n = (m + n) + 1 := by omega
    have hstep : revShift B (m + 1 + n) c (hi * B ^ (m + 1) + lo) =
        ((lo % B + (B - c)) % B) * B ^ (m + n) +
          revShift B (m + n) c (hi * B ^ m + lo / B) := by
      rw [hmn]
      change ((hi * B ^ (m + 1) + lo) % B + (B - c)) % B * B ^ (m + n) +
        revShift B (m + n) c ((hi * B ^ (m + 1) + lo) / B) = _
      rw [hmod, hdiv]
    rw [hstep, ih hi (lo / B) hlo']
    change _ = (((lo % B + (B - c)) % B) * B ^ m + revShift B m c (lo / B)) * B ^ n +
      revShift B n c hi
    ring

/-- Cancellation in mixed-radix representations: `d₁ · M + r₁ = d₂ · M + r₂` with remainders
below `M` forces `d₁ = d₂` and `r₁ = r₂`. -/
theorem mul_add_eq_cancel {M d₁ d₂ r₁ r₂ : ℕ} (h₁ : r₁ < M) (h₂ : r₂ < M)
    (h : d₁ * M + r₁ = d₂ * M + r₂) : d₁ = d₂ ∧ r₁ = r₂ := by
  have hd : d₁ = d₂ := by
    rcases Nat.lt_trichotomy d₁ d₂ with hlt | heq | hgt
    · exfalso
      have h3 : (d₁ + 1) * M ≤ d₂ * M := Nat.mul_le_mul_right M hlt
      have e : (d₁ + 1) * M = d₁ * M + M := by ring
      omega
    · exact heq
    · exfalso
      have h3 : (d₂ + 1) * M ≤ d₁ * M := Nat.mul_le_mul_right M hgt
      have e : (d₂ + 1) * M = d₂ * M + M := by ring
      omega
  subst hd
  exact ⟨rfl, by omega⟩

/-- Monotone comparison in mixed radix: a larger leading part beats any remainder below `M`. -/
theorem hi_lo_le {M x x' lo lo' : ℕ} (hlo : lo' < M) (h : x' * M + lo ≤ x * M + lo') :
    x' ≤ x := by
  by_contra hlt
  have h3 : (x + 1) * M ≤ x' * M := Nat.mul_le_mul_right M (by omega)
  have e : (x + 1) * M = x * M + M := by ring
  omega

/-- `revShift B n c` is injective on `n`-digit numbers. -/
theorem revShift_inj {B : ℕ} (hB : 0 < B) (n c x y : ℕ)
    (h : revShift B n c x = revShift B n c y) : x % B ^ n = y % B ^ n := by
  induction n generalizing x y with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have hx := revShift_lt hB n c (x / B)
    have hy := revShift_lt hB n c (y / B)
    have h' : ((x % B + (B - c)) % B) * B ^ n + revShift B n c (x / B) =
        ((y % B + (B - c)) % B) * B ^ n + revShift B n c (y / B) := h
    obtain ⟨hq, hr⟩ := mul_add_eq_cancel hx hy h'
    have h2 : x % B % B = y % B % B := Nat.ModEq.add_right_cancel' (B - c) hq
    rw [Nat.mod_mod, Nat.mod_mod] at h2
    have h3 := ih (x / B) (y / B) hr
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul, h2, h3]

/-- Up-shifting by `c` and then reversing with down-shift `c` is plain digit reversal. -/
theorem revShift_shiftUp {B : ℕ} (hB : 0 < B) (n c x : ℕ) (hc : c ≤ B) :
    revShift B n c (shiftUp B n c x) = revShift B n 0 x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hd : (x % B + c) % B < B := Nat.mod_lt _ hB
    have hmod : ((x % B + c) % B + B * shiftUp B n c (x / B)) % B = (x % B + c) % B := by
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hd
    have hdiv : ((x % B + c) % B + B * shiftUp B n c (x / B)) / B = shiftUp B n c (x / B) := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hd, Nat.zero_add]
    have hdig : ((x % B + c) % B + (B - c)) % B = (x % B + (B - 0)) % B := by
      rw [Nat.mod_add_mod]
      have e : x % B + c + (B - c) = x % B + (B - 0) := by omega
      rw [e]
    change (((x % B + c) % B + B * shiftUp B n c (x / B)) % B + (B - c)) % B * B ^ n +
      revShift B n c (((x % B + c) % B + B * shiftUp B n c (x / B)) / B) =
      (x % B + (B - 0)) % B * B ^ n + revShift B n 0 (x / B)
    rw [hmod, hdiv, hdig, ih]

/-- Reversing with down-shift `c` equals plain reversal after up-shifting by `B - c`. -/
theorem revShift_zero_shiftUp {B : ℕ} (hB : 0 < B) (n c x : ℕ) :
    revShift B n 0 (shiftUp B n (B - c) x) = revShift B n c x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hd : (x % B + (B - c)) % B < B := Nat.mod_lt _ hB
    have hmod : ((x % B + (B - c)) % B + B * shiftUp B n (B - c) (x / B)) % B =
        (x % B + (B - c)) % B := by
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hd
    have hdiv : ((x % B + (B - c)) % B + B * shiftUp B n (B - c) (x / B)) / B =
        shiftUp B n (B - c) (x / B) := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hd, Nat.zero_add]
    have hdig : ((x % B + (B - c)) % B + (B - 0)) % B = (x % B + (B - c)) % B := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
    change (((x % B + (B - c)) % B + B * shiftUp B n (B - c) (x / B)) % B + (B - 0)) % B *
      B ^ n + revShift B n 0 (((x % B + (B - c)) % B + B * shiftUp B n (B - c) (x / B)) / B) =
      (x % B + (B - c)) % B * B ^ n + revShift B n c (x / B)
    rw [hmod, hdiv, hdig, ih]

/-- One-step unfolding of `revShift` on `v · B + j` with `j < B`. -/
theorem revShift_succ_mul_add {B : ℕ} (hB : 0 < B) (G c v j : ℕ) (hj : j < B) :
    revShift B (G + 1) c (v * B + j) =
      ((j + (B - c)) % B) * B ^ G + revShift B G c v := by
  have hm : (v * B + j) % B = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hj
  have hd : (v * B + j) / B = v := by
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hj, Nat.add_zero]
  change ((v * B + j) % B + (B - c)) % B * B ^ G + revShift B G c ((v * B + j) / B) = _
  rw [hm, hd]

/-- **Level decomposition.** For a macro-operation rank `v · B ^ (ℓ + 1) + j · B ^ ℓ + ρ` (node
`v` at level `ℓ`, child digit `j`, in-child offset `ρ`), the shifted reversal consists of the
reversed offset, then the shifted child digit, then the reversed node label. -/
theorem revShift_level {B : ℕ} (hB : 0 < B) (ℓ G c v j ρ : ℕ) (hj : j < B) (hρ : ρ < B ^ ℓ) :
    revShift B (ℓ + (G + 1)) c (v * B ^ (ℓ + 1) + j * B ^ ℓ + ρ) =
      (revShift B ℓ c ρ * B + (j + (B - c)) % B) * B ^ G + revShift B G c v := by
  have hx : v * B ^ (ℓ + 1) + j * B ^ ℓ + ρ = (v * B + j) * B ^ ℓ + ρ := by ring
  rw [hx, revShift_split hB ℓ (G + 1) c (v * B + j) ρ hρ, revShift_succ_mul_add hB G c v j hj]
  ring

/-- Level uniqueness: a pair of times cannot be split by the children of nodes at two different
levels of a `B`-ary tree. -/
theorem level_unique {B τw τr ℓ₁ ℓ₂ : ℕ}
    (h1 : τw / B ^ (ℓ₁ + 1) = τr / B ^ (ℓ₁ + 1)) (h1' : τw / B ^ ℓ₁ < τr / B ^ ℓ₁)
    (h2 : τw / B ^ (ℓ₂ + 1) = τr / B ^ (ℓ₂ + 1)) (h2' : τw / B ^ ℓ₂ < τr / B ^ ℓ₂) :
    ℓ₁ = ℓ₂ := by
  have key : ∀ {x y : ℕ}, x < y → τw / B ^ (x + 1) = τr / B ^ (x + 1) →
      ¬ (τw / B ^ y < τr / B ^ y) := by
    intro x y hxy hx hy
    obtain ⟨d, rfl⟩ : ∃ d, y = x + 1 + d := ⟨y - (x + 1), by omega⟩
    rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hx] at hy
    exact lt_irrefl _ hy
  rcases Nat.lt_trichotomy ℓ₁ ℓ₂ with h | h | h
  · exact absurd h2' (key h h1)
  · exact h
  · exact absurd h1' (key h h2)

/-- Quotient of a slot number `X · B + c` (macro-operation `X`, in-macro position `c < B`). -/
theorem slot_div {B X c : ℕ} (hB : 0 < B) (hc : c < B) : (X * B + c) / B = X := by
  rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hc, Nat.add_zero]

/-- Remainder of a slot number `X · B + c` with `c < B`. -/
theorem slot_mod {B X c : ℕ} (hc : c < B) : (X * B + c) % B = c := by
  rw [Nat.mul_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hc

/-- A slot interval of whole macro-operations is cut out by the macro-operation ranks. -/
theorem slot_mem_iff {B s lo hi : ℕ} (hB : 0 < B) :
    (lo * B ≤ s ∧ s < hi * B) ↔ (lo ≤ s / B ∧ s / B < hi) := by
  rw [Nat.le_div_iff_mul_le hB, Nat.div_lt_iff_lt_mul hB]

/-- Probes in an operation slice are bounded by any per-operation cost bound. -/
theorem sliceTrace_length_le_sum_cost {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin N → Op) (cost : ℕ → ℕ) (hcost : ∀ t : Fin N, opProbes ds ops t ≤ cost t.val)
    (lo len : ℕ) (h : lo + len ≤ N) :
    (sliceTrace ds ops lo len h).length ≤ ∑ i ∈ Finset.range len, cost (lo + i) := by
  rw [sliceTrace_length, ← Fin.sum_univ_eq_sum_range (fun i => cost (lo + i)) len]
  exact Finset.sum_le_sum fun i _ => hcost ⟨lo + i.val, by omega⟩

/-- Summing a `B`-periodic cost over `m` whole periods starting at a multiple of `B`. -/
theorem sum_range_mul_periodic (f : ℕ → ℕ) (B lo m : ℕ) (hlo : lo % B = 0) :
    ∑ i ∈ Finset.range (m * B), f ((lo + i) % B) = m * ∑ c ∈ Finset.range B, f c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_one_mul, Finset.sum_range_add, ih, add_one_mul]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' : c < B := Finset.mem_range.mp hc
    have e : (lo + (m * B + c)) % B = c := by
      rw [← Nat.add_assoc, Nat.add_mod, Nat.add_mod lo, hlo, Nat.mul_mod_left]
      simp [Nat.mod_eq_of_lt hc']
    rw [e]

/-- Cost of one macro-operation with one distinguished slot of cost `x` and `B - 1` slots of
cost `y`. -/
theorem sum_range_ite_zero (B x y : ℕ) (hB : 0 < B) :
    ∑ c ∈ Finset.range B, (if c = 0 then x else y) = x + (B - 1) * y := by
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp [Nat.add_comm]

/-- Probes in a slice of `m` whole macro-operations under a `B`-periodic per-slot cost. -/
theorem sliceTrace_macros_le {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin N → Op) (B : ℕ) (f : ℕ → ℕ)
    (hcost : ∀ t : Fin N, opProbes ds ops t ≤ f (t.val % B)) (lo m : ℕ) (hlo : lo % B = 0)
    (h : lo + m * B ≤ N) :
    (sliceTrace ds ops lo (m * B) h).length ≤ m * ∑ c ∈ Finset.range B, f c := by
  refine le_trans (sliceTrace_length_le_sum_cost ds ops (fun s => f (s % B)) hcost lo (m * B) h) ?_
  rw [sum_range_mul_periodic f B lo m hlo]

/-- Per-slot probe bound of a scheduled sequence under worst-case update and query bounds. -/
theorem opProbes_schedOps_le {n δ w N t_u t_q : ℕ} (isUpd : Fin N → Bool) (idx : Fin N → Fin n)
    (ds : CellProbeDS (PartialSumOp n (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hu : ∀ (i : Fin n) (d : ZMod (2 ^ δ)) (m : Mem w),
      treeProbes (ds.prog (.update i d)) m ≤ t_u)
    (hq : ∀ (i : Fin n) (m : Mem w), treeProbes (ds.prog (.query i)) m ≤ t_q)
    (Δ : Fin N → ZMod (2 ^ δ)) (t : Fin N) :
    opProbes ds (schedOps isUpd idx Δ) t ≤ if isUpd t = true then t_u else t_q := by
  unfold opProbes opTrace schedOps
  by_cases ht : isUpd t = true
  · simp only [ht, ↓reduceIte]
    exact hu _ _ _
  · simp only [ht]
    exact hq _ _

/-! ## Section 5: `B`-ary Hard Schedules, Slot Boxes, and Tree Arithmetic -/

/-- The `B`-ary hard schedules use `(2 ^ b) ^ h` macro-operations of `2 ^ b` slots each. -/
theorem slots_eq (b h : ℕ) : 2 ^ (b * h + b) = (2 ^ b) ^ h * 2 ^ b := by
  rw [pow_add, pow_mul]

/-- Array index of time slot `s` of the `B`-ary hard schedules (`B = 2 ^ b`, tree height `h`):
slot `s` belongs to macro-operation `s / B` at in-macro position `c = s % B`, and touches the
array cell obtained by reversing the `h` base-`B` digits of the macro-operation rank with every
digit cyclically shifted down by `c`. -/
def baryIdx (b h : ℕ) (s : Fin (2 ^ (b * h + b))) : Fin (2 ^ (b * h)) :=
  ⟨revShift (2 ^ b) h (s.val % 2 ^ b) (s.val / 2 ^ b), by
    have h1 := revShift_lt (B := 2 ^ b) (Nat.two_pow_pos b) h (s.val % 2 ^ b) (s.val / 2 ^ b)
    rwa [← pow_mul] at h1⟩

/-- Slots whose macro-operation rank lies in `[τlo, τlo + m)` and whose in-macro position lies
in `[clo, clo + e)`. -/
def slotBox (N B τlo m clo e : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun s : Fin N =>
    τlo ≤ s.val / B ∧ s.val / B < τlo + m ∧ clo ≤ s.val % B ∧ s.val % B < clo + e

/-- Membership in a slot box. -/
theorem mem_slotBox {N B τlo m clo e : ℕ} {s : Fin N} :
    s ∈ slotBox N B τlo m clo e ↔
      τlo ≤ s.val / B ∧ s.val / B < τlo + m ∧ clo ≤ s.val % B ∧ s.val % B < clo + e := by
  simp [slotBox]

/-- A slot box inside the slot range has exactly `m · e` slots. -/
theorem card_slotBox (N B τlo m clo e : ℕ) (hB : 0 < B) (hN : (τlo + m) * B ≤ N)
    (he : clo + e ≤ B) : (slotBox N B τlo m clo e).card = m * e := by
  have hcard : (Finset.univ : Finset (Fin m × Fin e)).card = m * e := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [← hcard]
  refine Finset.card_bij'
    (fun s hs => (⟨s.val / B - τlo, by have := mem_slotBox.mp hs; omega⟩,
      ⟨s.val % B - clo, by have := mem_slotBox.mp hs; omega⟩))
    (fun p _ => ⟨(τlo + p.1.val) * B + (clo + p.2.val), by
      have h1 := p.1.isLt
      have h2 := p.2.isLt
      have h3 : (τlo + p.1.val + 1) * B ≤ (τlo + m) * B := Nat.mul_le_mul_right B (by omega)
      have e3 : (τlo + p.1.val + 1) * B = (τlo + p.1.val) * B + B := by ring
      omega⟩)
    ?_ ?_ ?_ ?_
  · intro s _
    exact Finset.mem_univ _
  · intro p _
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    have hc : clo + p.2.val < B := by omega
    rw [mem_slotBox]
    dsimp only
    rw [slot_div hB hc, slot_mod hc]
    omega
  · intro s hs
    have hm := mem_slotBox.mp hs
    apply Fin.ext
    dsimp only
    have hdm := Nat.div_add_mod s.val B
    have e1 : τlo + (s.val / B - τlo) = s.val / B := by omega
    have e2 : clo + (s.val % B - clo) = s.val % B := by omega
    rw [e1, e2, Nat.mul_comm]
    exact hdm
  · intro p _
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    have hc : clo + p.2.val < B := by omega
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [slot_div hB hc]
      omega
    · apply Fin.ext
      dsimp only
      rw [slot_mod hc]
      omega

/-- A node `v < B ^ G` at level `ℓ` of a `B`-ary tree of height `ℓ + (G + 1)` ends inside the
macro-operation range. -/
theorem node_bound {B ℓ G v : ℕ} (hv : v < B ^ G) :
    (v + 1) * B ^ (ℓ + 1) ≤ B ^ (ℓ + (G + 1)) := by
  calc (v + 1) * B ^ (ℓ + 1) ≤ B ^ G * B ^ (ℓ + 1) := Nat.mul_le_mul_right _ hv
    _ = B ^ (ℓ + (G + 1)) := by ring

/-- Index of a slot at in-macro position `0` of macro-operation `v · B ^ (ℓ + 1) + i`
(`i < B · B ^ ℓ`): the level-`ℓ` part is `revShift B ℓ 0 (i % B ^ ℓ) · B + i / B ^ ℓ`, followed by
the reversed node label. -/
theorem revShift_unknown {B : ℕ} (hB : 0 < B) (ℓ G v i : ℕ) (hi : i < B * B ^ ℓ) :
    revShift B (ℓ + (G + 1)) 0 (v * B ^ (ℓ + 1) + i) =
      (revShift B ℓ 0 (i % B ^ ℓ) * B + i / B ^ ℓ) * B ^ G + revShift B G 0 v := by
  have hpos : 0 < B ^ ℓ := Nat.pos_of_ne_zero (pow_ne_zero ℓ (by omega))
  have hj : i / B ^ ℓ < B := (Nat.div_lt_iff_lt_mul hpos).mpr hi
  have hρ : i % B ^ ℓ < B ^ ℓ := Nat.mod_lt _ hpos
  have hdm := Nat.div_add_mod i (B ^ ℓ)
  have e : v * B ^ (ℓ + 1) + i = v * B ^ (ℓ + 1) + (i / B ^ ℓ) * B ^ ℓ + i % B ^ ℓ := by
    rw [Nat.mul_comm (i / B ^ ℓ)]
    omega
  have hdig : (i / B ^ ℓ + (B - 0)) % B = i / B ^ ℓ := by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rw [e, revShift_level hB ℓ G 0 v _ _ hj hρ, hdig]

/-- Index of the separating slot at in-macro position `c` of macro-operation
`v · B ^ (ℓ + 1) + j' · B ^ ℓ + shiftUp B ℓ c ρ`: its level-`ℓ` part coincides with that of the
position-`0` slot of child `j' - c` at offset `ρ`. -/
theorem revShift_separator {B : ℕ} (hB : 0 < B) (ℓ G c v j' ρ : ℕ) (hc : c ≤ j') (hj' : j' < B) :
    revShift B (ℓ + (G + 1)) c (v * B ^ (ℓ + 1) + j' * B ^ ℓ + shiftUp B ℓ c ρ) =
      (revShift B ℓ 0 ρ * B + (j' - c)) * B ^ G + revShift B G c v := by
  have hdig : (j' + (B - c)) % B = j' - c := by
    have e : j' + (B - c) = (j' - c) + B := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [revShift_level hB ℓ G c v j' _ hj' (shiftUp_lt hB ℓ c ρ),
    revShift_shiftUp hB ℓ c ρ (by omega), hdig]

/-- Low-part comparison: when the lowest label digit `ρT` is below the shift `c < B`, the
down-shift wraps around and can only increase the reversed node label. -/
theorem revShift_label_le {B : ℕ} (hB : 0 < B) (G' c v' ρT : ℕ) (hρ : ρT < c) (hc : c < B) :
    revShift B (G' + 1) 0 (v' * B + ρT) ≤ revShift B (G' + 1) c (v' * B + ρT) := by
  have h0 := revShift_lt hB G' 0 v'
  have hd0 : (ρT + (B - 0)) % B = ρT := by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hdc : (ρT + (B - c)) % B = ρT + (B - c) := Nat.mod_eq_of_lt (by omega)
  rw [revShift_succ_mul_add hB G' 0 v' ρT (by omega),
    revShift_succ_mul_add hB G' c v' ρT (by omega), hd0, hdc]
  calc ρT * B ^ G' + revShift B G' 0 v' ≤ ρT * B ^ G' + B ^ G' := by omega
    _ = (ρT + 1) * B ^ G' := by ring
    _ ≤ (ρT + (B - c)) * B ^ G' := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (ρT + (B - c)) * B ^ G' + revShift B G' c v' := Nat.le_add_right _ _

/-- Low-part comparison in the opposite direction: when the lowest label digit `ρT` is at least
the shift `c ≥ 1`, the down-shift does not wrap and strictly decreases the reversed label. -/
theorem revShift_label_ge {B : ℕ} (hB : 0 < B) (G' c v' ρT : ℕ) (hc1 : 1 ≤ c) (hρ : c ≤ ρT)
    (hρB : ρT < B) :
    revShift B (G' + 1) c (v' * B + ρT) ≤ revShift B (G' + 1) 0 (v' * B + ρT) := by
  have hc := revShift_lt hB G' c v'
  have hd0 : (ρT + (B - 0)) % B = ρT := by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hρB]
  have hdc : (ρT + (B - c)) % B = ρT - c := by
    have e : ρT + (B - c) = (ρT - c) + B := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [revShift_succ_mul_add hB G' 0 v' ρT hρB,
    revShift_succ_mul_add hB G' c v' ρT hρB, hd0, hdc]
  calc (ρT - c) * B ^ G' + revShift B G' c v' ≤ (ρT - c) * B ^ G' + B ^ G' := by omega
    _ = (ρT - c + 1) * B ^ G' := by ring
    _ ≤ ρT * B ^ G' := Nat.mul_le_mul_right _ (by omega)
    _ ≤ ρT * B ^ G' + revShift B G' 0 v' := Nat.le_add_right _ _

/-- Tree position facts for a write time in the first `jL` children and a read time in the next
`jR` children (`jL + jR ≤ B`) of node `v` at level `ℓ`: both times lie in node `v`, and the
write-time child index is strictly smaller than the read-time child index. -/
theorem rect_tree_facts {B ℓ v jL jR tw tr : ℕ} (hB : 0 < B) (hj : jL + jR ≤ B)
    (h1 : v * B ^ (ℓ + 1) * B ≤ tw) (h2 : tw < v * B ^ (ℓ + 1) * B + jL * B ^ ℓ * B)
    (h3 : v * B ^ (ℓ + 1) * B + jL * B ^ ℓ * B ≤ tr)
    (h4 : tr < v * B ^ (ℓ + 1) * B + jL * B ^ ℓ * B + jR * B ^ ℓ * B) :
    tw / B / B ^ (ℓ + 1) = v ∧ tr / B / B ^ (ℓ + 1) = v ∧
      tw / B / B ^ ℓ < v * B + jL ∧ v * B + jL ≤ tr / B / B ^ ℓ ∧
      tr / B / B ^ ℓ < v * B + jL + jR := by
  have hpos : 0 < B ^ ℓ := Nat.pos_of_ne_zero (pow_ne_zero ℓ (by omega))
  have hpos1 : 0 < B ^ (ℓ + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have hw1 : v * B ^ (ℓ + 1) ≤ tw / B := (Nat.le_div_iff_mul_le hB).mpr h1
  have hw2 : tw / B < v * B ^ (ℓ + 1) + jL * B ^ ℓ := by
    rw [Nat.div_lt_iff_lt_mul hB, Nat.add_mul]
    exact h2
  have hr1 : v * B ^ (ℓ + 1) + jL * B ^ ℓ ≤ tr / B := by
    rw [Nat.le_div_iff_mul_le hB, Nat.add_mul]
    exact h3
  have hr2 : tr / B < v * B ^ (ℓ + 1) + jL * B ^ ℓ + jR * B ^ ℓ := by
    rw [Nat.div_lt_iff_lt_mul hB, Nat.add_mul, Nat.add_mul]
    exact h4
  have hsum : jL * B ^ ℓ + jR * B ^ ℓ ≤ B ^ (ℓ + 1) := by
    calc jL * B ^ ℓ + jR * B ^ ℓ = (jL + jR) * B ^ ℓ := by ring
      _ ≤ B * B ^ ℓ := Nat.mul_le_mul_right _ hj
      _ = B ^ (ℓ + 1) := by ring
  have e1 : (v + 1) * B ^ (ℓ + 1) = v * B ^ (ℓ + 1) + B ^ (ℓ + 1) := by ring
  have e2 : (v * B + jL) * B ^ ℓ = v * B ^ (ℓ + 1) + jL * B ^ ℓ := by ring
  have e3 : (v * B + jL + jR) * B ^ ℓ = v * B ^ (ℓ + 1) + jL * B ^ ℓ + jR * B ^ ℓ := by ring
  refine ⟨Nat.div_eq_of_lt_le hw1 (by omega), Nat.div_eq_of_lt_le (by omega) (by omega), ?_, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hpos, e2]
    exact hw2
  · rw [Nat.le_div_iff_mul_le hpos, e2]
    exact hr1
  · rw [Nat.div_lt_iff_lt_mul hpos, e3]
    exact hr2

/-- Powers of two: `2 ^ b = 4 · 2 ^ (b - 2)` and `2 ^ (b - 1) = 2 · 2 ^ (b - 2)` for `b ≥ 2`. -/
theorem two_pow_quarters {b : ℕ} (hb : 2 ≤ b) :
    2 ^ b = 4 * 2 ^ (b - 2) ∧ 2 ^ (b - 1) = 2 * 2 ^ (b - 2) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
  have e : b' + 2 - 1 = b' + 1 := by omega
  rw [Nat.add_sub_cancel, e, pow_add, pow_succ]
  constructor <;> ring

/-- A node label `v' · B + ρT` with `v' < B ^ G'` and `ρT < B` is a `(G' + 1)`-digit number. -/
theorem label_lt {B G' v' ρT : ℕ} (hv' : v' < B ^ G') (hρ : ρT < B) :
    v' * B + ρT < B ^ (G' + 1) := by
  have h1 : (v' + 1) * B ≤ B ^ G' * B := Nat.mul_le_mul_right B hv'
  have e1 : (v' + 1) * B = v' * B + B := by ring
  have e2 : B ^ (G' + 1) = B ^ G' * B := pow_succ B G'
  omega

/-! ## Section 6: The Query-Heavy Schedule (Cheap Queries, `t_q · log (t_u / t_q)` Direction) -/

/-- **Query-heavy schedule.** Every macro-operation consists of one update (in-macro position
`0`, touching the digit-reversed cell of the macro-operation) followed by `B - 1` queries; the
query at position `c` reads the digit-reversed cell of the macro-operation whose every digit is
shifted down by `c`. -/
def qhIsUpd (b h : ℕ) (s : Fin (2 ^ (b * h + b))) : Bool := decide (s.val % 2 ^ b = 0)

/-- **Separator structure of the query-heavy schedule.** For a node `v = v' · B + ρT` at level
`ℓ` whose lowest label digit `ρT` is below `B / 2`, and a child `j' = 3B/4 + j''` in the top
quarter, the updates of the children `c' < B / 4` (bottom quarter) are separated by the queries
of child `j'`: the query of macro-operation `(v, j', ρ ⊕ c)` at position `c = j' - c'` lands at
the index of the update of `(v, c', ρ)`, except that the down-shift of the label wraps around
and so only moves the index upwards within the same level-`ℓ` block. -/
theorem qh_sepPair (b h ℓ G' v' ρT j'' : ℕ) (hb : 2 ≤ b) (hh : h = ℓ + (G' + 1 + 1))
    (hv' : v' < (2 ^ b) ^ G') (hρT : ρT < 2 ^ (b - 1)) (hj : j'' < 2 ^ (b - 2)) :
    SepPair (qhIsUpd b h) (baryIdx b h)
      ((v' * 2 ^ b + ρT) * (2 ^ b) ^ (ℓ + 1) * 2 ^ b)
      ((3 * 2 ^ (b - 2) + j'') * (2 ^ b) ^ ℓ * 2 ^ b)
      (1 * (2 ^ b) ^ ℓ * 2 ^ b)
      (slotBox (2 ^ (b * h + b)) (2 ^ b) ((v' * 2 ^ b + ρT) * (2 ^ b) ^ (ℓ + 1))
        (2 ^ (b - 2) * (2 ^ b) ^ ℓ) 0 1) := by
  have hBpos : 0 < 2 ^ b := Nat.two_pow_pos b
  obtain ⟨hB4, hH⟩ := two_pow_quarters hb
  have hQpos : 0 < 2 ^ (b - 2) := Nat.two_pow_pos _
  subst hh
  have hNeq := slots_eq b (ℓ + (G' + 1 + 1))
  have hidx : ∀ s : Fin (2 ^ (b * (ℓ + (G' + 1 + 1)) + b)),
      (baryIdx b (ℓ + (G' + 1 + 1)) s).val =
        revShift (2 ^ b) (ℓ + (G' + 1 + 1)) (s.val % 2 ^ b) (s.val / 2 ^ b) := fun _ => rfl
  have hupd : ∀ s : Fin (2 ^ (b * (ℓ + (G' + 1 + 1)) + b)),
      qhIsUpd b (ℓ + (G' + 1 + 1)) s = decide (s.val % 2 ^ b = 0) := fun _ => rfl
  rw [hH] at hρT
  generalize 2 ^ (b - 2) = Q at hB4 hQpos hj hρT ⊢
  generalize 2 ^ b = B at hBpos hB4 hNeq hidx hupd hv' ⊢
  have hρB : ρT < B := by omega
  have hv := label_lt hv' hρB
  have hnb := node_bound (ℓ := ℓ) hv
  have hposℓ : 0 < B ^ ℓ := Nat.pos_of_ne_zero (pow_ne_zero ℓ (by omega))
  have hslot : ∀ s : Fin (2 ^ (b * (ℓ + (G' + 1 + 1)) + b)),
      s.val / B < B ^ (ℓ + (G' + 1 + 1)) := fun s =>
    (Nat.div_lt_iff_lt_mul hBpos).mpr (hNeq ▸ s.isLt)
  have eA : ((v' * B + ρT) + 1) * B ^ (ℓ + 1) =
      (v' * B + ρT) * B ^ (ℓ + 1) + B * B ^ ℓ := by ring
  have hQB : Q * B ^ ℓ ≤ B * B ^ ℓ := Nat.mul_le_mul_right _ (by omega)
  -- Index of every unknown slot.
  have hunk : ∀ u ∈ slotBox (2 ^ (b * (ℓ + (G' + 1 + 1)) + b)) B
      ((v' * B + ρT) * B ^ (ℓ + 1)) (Q * B ^ ℓ) 0 1,
      ∃ i, i < Q * B ^ ℓ ∧ u.val / B = (v' * B + ρT) * B ^ (ℓ + 1) + i ∧ u.val % B = 0 ∧
        (baryIdx b (ℓ + (G' + 1 + 1)) u).val =
          (revShift B ℓ 0 (i % B ^ ℓ) * B + i / B ^ ℓ) * B ^ (G' + 1) +
            revShift B (G' + 1) 0 (v' * B + ρT) := by
    intro u hu
    obtain ⟨h1, h2, -, h4⟩ := mem_slotBox.mp hu
    have e0 : u.val % B = 0 := by omega
    have hτ : u.val / B = (v' * B + ρT) * B ^ (ℓ + 1) +
        (u.val / B - (v' * B + ρT) * B ^ (ℓ + 1)) := by omega
    refine ⟨u.val / B - (v' * B + ρT) * B ^ (ℓ + 1), by omega, hτ, e0, ?_⟩
    rw [hidx, e0, hτ, revShift_unknown hBpos ℓ (G' + 1) _ _ (by omega)]
    rw [← hτ]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨h1, h2, -, h4⟩ := mem_slotBox.mp hu
    refine ⟨(Nat.le_div_iff_mul_le hBpos).mp h1, ?_, ?_⟩
    · have h5 : Q * B ^ ℓ ≤ (3 * Q + j'') * B ^ ℓ := Nat.mul_le_mul_right _ (by omega)
      have h6 : u.val / B < (v' * B + ρT) * B ^ (ℓ + 1) + (3 * Q + j'') * B ^ ℓ := by omega
      have h7 := (Nat.div_lt_iff_lt_mul hBpos).mp h6
      rw [Nat.add_mul] at h7
      exact h7
    · rw [hupd]
      exact decide_eq_true (by omega)
  · intro u hu u' hu' hEq
    obtain ⟨i, hi, hτ, e0, hval⟩ := hunk u hu
    obtain ⟨i', hi', hτ', e0', hval'⟩ := hunk u' hu'
    have hval2 := congrArg Fin.val hEq
    rw [hidx, hidx, e0, e0'] at hval2
    have hmod := revShift_inj hBpos _ 0 _ _ hval2
    rw [Nat.mod_eq_of_lt (hslot u), Nat.mod_eq_of_lt (hslot u')] at hmod
    apply Fin.ext
    have d1 := Nat.div_add_mod u.val B
    have d2 := Nat.div_add_mod u'.val B
    rw [hmod] at d1
    omega
  · intro u hu
    obtain ⟨i, hi, hτ, e0, hval⟩ := hunk u hu
    have hc' : i / B ^ ℓ < Q := (Nat.div_lt_iff_lt_mul hposℓ).mpr hi
    have hcj : 3 * Q + j'' - i / B ^ ℓ ≤ 3 * Q + j'' := Nat.sub_le _ _
    have hj'B : 3 * Q + j'' < B := by omega
    have hcB : 3 * Q + j'' - i / B ^ ℓ < B := by omega
    have hsh := shiftUp_lt hBpos ℓ (3 * Q + j'' - i / B ^ ℓ) (i % B ^ ℓ)
    have h8 : (3 * Q + j'' + 1) * B ^ ℓ ≤ B * B ^ ℓ := Nat.mul_le_mul_right _ (by omega)
    have e8 : (3 * Q + j'' + 1) * B ^ ℓ = (3 * Q + j'') * B ^ ℓ + B ^ ℓ := by ring
    have hX : (v' * B + ρT) * B ^ (ℓ + 1) + (3 * Q + j'') * B ^ ℓ +
        shiftUp B ℓ (3 * Q + j'' - i / B ^ ℓ) (i % B ^ ℓ) + 1 ≤ B ^ (ℓ + (G' + 1 + 1)) := by
      omega
    have h10 := Nat.mul_le_mul_right B hX
    have e10 : ((v' * B + ρT) * B ^ (ℓ + 1) + (3 * Q + j'') * B ^ ℓ +
        shiftUp B ℓ (3 * Q + j'' - i / B ^ ℓ) (i % B ^ ℓ) + 1) * B =
        ((v' * B + ρT) * B ^ (ℓ + 1) + (3 * Q + j'') * B ^ ℓ +
          shiftUp B ℓ (3 * Q + j'' - i / B ^ ℓ) (i % B ^ ℓ)) * B + B := by ring
    have e11 : ((v' * B + ρT) * B ^ (ℓ + 1) + (3 * Q + j'') * B ^ ℓ +
        shiftUp B ℓ (3 * Q + j'' - i / B ^ ℓ) (i % B ^ ℓ)) * B =
        (v' * B + ρT) * B ^ (ℓ + 1) * B + (3 * Q + j'') * B ^ ℓ * B +
          shiftUp B ℓ (3 * Q + j'' - i / B ^ ℓ) (i % B ^ ℓ) * B := by ring
    have h12 : (shiftUp B ℓ (3 * Q + j'' - i / B ^ ℓ) (i % B ^ ℓ) + 1) * B ≤ B ^ ℓ * B :=
      Nat.mul_le_mul_right B hsh
    have e12 : (shiftUp B ℓ (3 * Q + j'' - i / B ^ ℓ) (i % B ^ ℓ) + 1) * B =
        shiftUp B ℓ (3 * Q + j'' - i / B ^ ℓ) (i % B ^ ℓ) * B + B := by ring
    have e13 : 1 * B ^ ℓ * B = B ^ ℓ * B := by ring
    have hsN : ((v' * B + ρT) * B ^ (ℓ + 1) + (3 * Q + j'') * B ^ ℓ +
        shiftUp B ℓ (3 * Q + j'' - i / B ^ ℓ) (i % B ^ ℓ)) * B +
        (3 * Q + j'' - i / B ^ ℓ) < 2 ^ (b * (ℓ + (G' + 1 + 1)) + b) := by
      rw [hNeq]
      omega
    have hsval : (baryIdx b (ℓ + (G' + 1 + 1)) ⟨_, hsN⟩).val =
        (revShift B ℓ 0 (i % B ^ ℓ) * B + i / B ^ ℓ) * B ^ (G' + 1) +
          revShift B (G' + 1) (3 * Q + j'' - i / B ^ ℓ) (v' * B + ρT) := by
      rw [hidx]
      dsimp only
      rw [slot_mod hcB, slot_div hBpos hcB,
        revShift_separator hBpos ℓ (G' + 1) _ _ _ _ hcj hj'B]
      have ejc : 3 * Q + j'' - (3 * Q + j'' - i / B ^ ℓ) = i / B ^ ℓ := by omega
      rw [ejc]
    have hlab := revShift_label_le hBpos G' (3 * Q + j'' - i / B ^ ℓ) v' ρT (by omega) hcB
    refine ⟨⟨_, hsN⟩, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      omega
    · dsimp only
      omega
    · rw [hupd]
      dsimp only
      rw [slot_mod hcB]
      exact decide_eq_false (by omega)
    · rw [hval, hsval]
      exact Nat.add_le_add_left hlab _
    · intro u' hu' hle
      obtain ⟨i', hi', hτ', e0', hval'⟩ := hunk u' hu'
      rw [hval', hsval] at hle
      rw [hval', hval]
      have hx := hi_lo_le (revShift_lt hBpos (G' + 1) (3 * Q + j'' - i / B ^ ℓ) (v' * B + ρT)) hle
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hx) _

/-- Index type of the interval pairs of both `B`-ary hard schedules: a level `ℓ < h - 1`, the
upper label digits `v' < B ^ (h - 2 - ℓ)`, a half-range digit `< B / 2`, and a quarter-range
digit `< B / 4`. -/
abbrev BaryPair (b h : ℕ) : Type :=
  Σ ℓ : Fin (h - 1), Fin ((2 ^ b) ^ (h - 2 - ℓ.val)) × Fin (2 ^ (b - 1)) × Fin (2 ^ (b - 2))

/-- Total number of separated unknowns of a `B`-ary family in which every pair at level `ℓ`
carries `2 ^ (b - 2) · B ^ ℓ` unknowns: `32 · ∑ = (h - 1) · B ^ (h + 1)`. -/
theorem baryPair_sum_card {b h : ℕ} (hb : 2 ≤ b) (hh : 2 ≤ h) (c : BaryPair b h → ℕ)
    (hc : ∀ π : BaryPair b h, c π = 2 ^ (b - 2) * (2 ^ b) ^ π.1.val) :
    32 * ∑ π : BaryPair b h, c π = (h - 1) * (2 ^ b) ^ (h + 1) := by
  obtain ⟨hB4, hH⟩ := two_pow_quarters hb
  have hfiber : ∀ ℓ : Fin (h - 1),
      (∑ x : Fin ((2 ^ b) ^ (h - 2 - ℓ.val)) × Fin (2 ^ (b - 1)) × Fin (2 ^ (b - 2)),
        c ⟨ℓ, x⟩) = (2 ^ b) ^ (h - 2) * (2 ^ (b - 1) * 2 ^ (b - 2) * 2 ^ (b - 2)) := by
    intro ℓ
    have hℓ := ℓ.isLt
    have hconst : ∀ x : Fin ((2 ^ b) ^ (h - 2 - ℓ.val)) × Fin (2 ^ (b - 1)) × Fin (2 ^ (b - 2)),
        c ⟨ℓ, x⟩ = 2 ^ (b - 2) * (2 ^ b) ^ ℓ.val := fun x => hc ⟨ℓ, x⟩
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
    have e : (2 ^ b) ^ (h - 2) = (2 ^ b) ^ (h - 2 - ℓ.val) * (2 ^ b) ^ ℓ.val := by
      rw [← pow_add]
      congr 1
      omega
    rw [e]
    ring
  rw [Fintype.sum_sigma]
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hH]
  have e3 : (2 ^ b) ^ (h + 1) = (2 ^ b) ^ (h - 2) * (2 ^ b) ^ 3 := by
    rw [← pow_add]
    congr 1
    omega
  rw [e3, hB4]
  ring

/-- **Master inequality of the query-heavy schedule.** Any cell-probe data structure with word
size `w` that is correct on the query-heavy schedule over an array of `N = B ^ h` cells
(`B = 2 ^ b ≥ 4`) with worst-case `t_u` probes per update and `t_q` probes per query satisfies
`δ · (h - 1) · B ≤ 128 · w · (t_u + (B - 1) · t_q)`. -/
theorem pd06_query_heavy_master {b h δ w t_u t_q : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ (b * h)) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : ∀ Δ : Fin (2 ^ (b * h + b)) → ZMod (2 ^ δ),
      CorrectOnSeq ds (schedOps (qhIsUpd b h) (baryIdx b h) Δ))
    (hb : 2 ≤ b) (hδ : 1 ≤ δ) (hw : 2 ≤ w)
    (hu : ∀ (i : Fin (2 ^ (b * h))) (d : ZMod (2 ^ δ)) (m : Mem w),
      treeProbes (ds.prog (.update i d)) m ≤ t_u)
    (hq : ∀ (i : Fin (2 ^ (b * h))) (m : Mem w), treeProbes (ds.prog (.query i)) m ≤ t_q)
    (hword : 16 * w * (t_u + (2 ^ b - 1) * t_q) ≤ 2 ^ w) :
    δ * ((h - 1) * 2 ^ b) ≤ 128 * w * (t_u + (2 ^ b - 1) * t_q) := by
  rcases Nat.lt_or_ge h 2 with hh | hh
  · have h0 : h - 1 = 0 := by omega
    rw [h0]
    simp
  have hBpos : 0 < 2 ^ b := Nat.two_pow_pos b
  obtain ⟨hB4, hH⟩ := two_pow_quarters hb
  have hQpos : 0 < 2 ^ (b - 2) := Nat.two_pow_pos _
  have hNeq := slots_eq b h
  have hnode : ∀ π : BaryPair b h,
      (π.2.1.val * 2 ^ b + π.2.2.1.val + 1) * (2 ^ b) ^ (π.1.val + 1) ≤ (2 ^ b) ^ h := by
    intro π
    have hℓ := π.1.isLt
    have hρB : π.2.2.1.val < 2 ^ b := by
      have := π.2.2.1.isLt
      omega
    have hnb := node_bound (ℓ := π.1.val) (label_lt π.2.1.isLt hρB)
    have e : π.1.val + (h - 2 - π.1.val + 1 + 1) = h := by omega
    rwa [e] at hnb
  have hcost : ∀ (Δ : Fin (2 ^ (b * h + b)) → ZMod (2 ^ δ)) (t : Fin (2 ^ (b * h + b))),
      opProbes ds (schedOps (qhIsUpd b h) (baryIdx b h) Δ) t ≤
        (fun c => if c = 0 then t_u else t_q) (t.val % 2 ^ b) := by
    intro Δ t
    have h1 := opProbes_schedOps_le (qhIsUpd b h) (baryIdx b h) ds hu hq Δ t
    simpa [qhIsUpd] using h1
  have hbnd : ∀ π : BaryPair b h,
      (π.2.1.val * 2 ^ b + π.2.2.1.val) * (2 ^ b) ^ (π.1.val + 1) * 2 ^ b +
        (3 * 2 ^ (b - 2) + π.2.2.2.val) * (2 ^ b) ^ π.1.val * 2 ^ b +
        1 * (2 ^ b) ^ π.1.val * 2 ^ b ≤ 2 ^ (b * h + b) := by
    intro π
    have hj := π.2.2.2.isLt
    have h1 : (3 * 2 ^ (b - 2) + π.2.2.2.val + 1) * (2 ^ b) ^ π.1.val ≤
        2 ^ b * (2 ^ b) ^ π.1.val := Nat.mul_le_mul_right _ (by omega)
    rw [hNeq]
    calc (π.2.1.val * 2 ^ b + π.2.2.1.val) * (2 ^ b) ^ (π.1.val + 1) * 2 ^ b +
          (3 * 2 ^ (b - 2) + π.2.2.2.val) * (2 ^ b) ^ π.1.val * 2 ^ b +
          1 * (2 ^ b) ^ π.1.val * 2 ^ b
        = ((π.2.1.val * 2 ^ b + π.2.2.1.val) * (2 ^ b) ^ (π.1.val + 1) +
            (3 * 2 ^ (b - 2) + π.2.2.2.val + 1) * (2 ^ b) ^ π.1.val) * 2 ^ b := by ring
      _ ≤ ((π.2.1.val * 2 ^ b + π.2.2.1.val) * (2 ^ b) ^ (π.1.val + 1) +
            2 ^ b * (2 ^ b) ^ π.1.val) * 2 ^ b :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left h1 _)
      _ = (π.2.1.val * 2 ^ b + π.2.2.1.val + 1) * (2 ^ b) ^ (π.1.val + 1) * 2 ^ b := by ring
      _ ≤ (2 ^ b) ^ h * 2 ^ b := Nat.mul_le_mul_right _ (hnode π)
  have hcard : ∀ π : BaryPair b h,
      (slotBox (2 ^ (b * h + b)) (2 ^ b)
        ((π.2.1.val * 2 ^ b + π.2.2.1.val) * (2 ^ b) ^ (π.1.val + 1))
        (2 ^ (b - 2) * (2 ^ b) ^ π.1.val) 0 1).card = 2 ^ (b - 2) * (2 ^ b) ^ π.1.val := by
    intro π
    rw [card_slotBox _ _ _ _ 0 1 hBpos ?_ (by omega), Nat.mul_one]
    rw [hNeq]
    refine Nat.mul_le_mul_right _ (le_trans ?_ (hnode π))
    have h1 : 2 ^ (b - 2) * (2 ^ b) ^ π.1.val ≤ 2 ^ b * (2 ^ b) ^ π.1.val :=
      Nat.mul_le_mul_right _ (by omega)
    have e : (π.2.1.val * 2 ^ b + π.2.2.1.val + 1) * (2 ^ b) ^ (π.1.val + 1) =
        (π.2.1.val * 2 ^ b + π.2.2.1.val) * (2 ^ b) ^ (π.1.val + 1) +
          2 ^ b * (2 ^ b) ^ π.1.val := by ring
    omega
  have key := sched_master_lower_bound ds hcorr (ι := BaryPair b h)
    (fun π => (π.2.1.val * 2 ^ b + π.2.2.1.val) * (2 ^ b) ^ (π.1.val + 1) * 2 ^ b)
    (fun π => (3 * 2 ^ (b - 2) + π.2.2.2.val) * (2 ^ b) ^ π.1.val * 2 ^ b)
    (fun π => 1 * (2 ^ b) ^ π.1.val * 2 ^ b)
    (fun π => slotBox (2 ^ (b * h + b)) (2 ^ b)
      ((π.2.1.val * 2 ^ b + π.2.2.1.val) * (2 ^ b) ^ (π.1.val + 1))
      (2 ^ (b - 2) * (2 ^ b) ^ π.1.val) 0 1)
    hbnd ?_ ?_ ?_ hδ hw (t_u + (2 ^ b - 1) * t_q) hword ?_
    ((2 ^ b) ^ h * (t_u + (2 ^ b - 1) * t_q)) ?_
  · have hsum := baryPair_sum_card hb hh
      (fun π => (slotBox (2 ^ (b * h + b)) (2 ^ b)
        ((π.2.1.val * 2 ^ b + π.2.2.1.val) * (2 ^ b) ^ (π.1.val + 1))
        (2 ^ (b - 2) * (2 ^ b) ^ π.1.val) 0 1).card) hcard
    have hBh : 0 < (2 ^ b) ^ h := by positivity
    have h32 := Nat.mul_le_mul_left 32 key
    rw [← Nat.mul_assoc, Nat.mul_comm 32 δ, Nat.mul_assoc, hsum] at h32
    have hfin : δ * ((h - 1) * 2 ^ b) * (2 ^ b) ^ h ≤
        128 * w * (t_u + (2 ^ b - 1) * t_q) * (2 ^ b) ^ h := by
      calc δ * ((h - 1) * 2 ^ b) * (2 ^ b) ^ h = δ * ((h - 1) * (2 ^ b) ^ (h + 1)) := by ring
        _ ≤ 32 * (4 * w * ((2 ^ b) ^ h * (t_u + (2 ^ b - 1) * t_q))) := h32
        _ = 128 * w * (t_u + (2 ^ b - 1) * t_q) * (2 ^ b) ^ h := by ring
    exact Nat.le_of_mul_le_mul_right hfin hBh
  · rintro ⟨ℓ₁, v₁, ρ₁, j₁⟩ ⟨ℓ₂, v₂, ρ₂, j₂⟩ tw tr a1 a2 a3 a4 b1 b2 b3 b4
    dsimp only at a1 a2 a3 a4 b1 b2 b3 b4
    have hj₁ := j₁.isLt
    have hj₂ := j₂.isLt
    have hρ₁ := ρ₁.isLt
    have hρ₂ := ρ₂.isLt
    obtain ⟨f1, f2, f3, f4, f5⟩ := rect_tree_facts hBpos (jR := 1) (by omega) a1 a2 a3 a4
    obtain ⟨g1, g2, g3, g4, g5⟩ := rect_tree_facts hBpos (jR := 1) (by omega) b1 b2 b3 b4
    have hℓ : ℓ₁.val = ℓ₂.val :=
      level_unique (f1.trans f2.symm) (by omega) (g1.trans g2.symm) (by omega)
    have hℓ' : ℓ₁ = ℓ₂ := Fin.ext hℓ
    subst hℓ'
    have hkey : (v₁.val * 2 ^ b + ρ₁.val) * 2 ^ b + (3 * 2 ^ (b - 2) + j₁.val) =
        (v₂.val * 2 ^ b + ρ₂.val) * 2 ^ b + (3 * 2 ^ (b - 2) + j₂.val) := by omega
    obtain ⟨hv, hj⟩ := mul_add_eq_cancel (by omega) (by omega) hkey
    obtain ⟨hv', hρ⟩ := mul_add_eq_cancel (by omega) (by omega) hv
    have e1 : v₁ = v₂ := Fin.ext hv'
    have e2 : ρ₁ = ρ₂ := Fin.ext hρ
    have e3 : j₁ = j₂ := Fin.ext (by omega)
    subst e1 e2 e3
    rfl
  · intro π
    exact qh_sepPair b h π.1.val (h - 2 - π.1.val) π.2.1.val π.2.2.1.val π.2.2.2.val hb
      (by have := π.1.isLt; omega) π.2.1.isLt π.2.2.1.isLt π.2.2.2.isLt
  · intro π
    rw [hcard π]
    positivity
  · intro π Δ
    have hlo : ((π.2.1.val * 2 ^ b + π.2.2.1.val) * (2 ^ b) ^ (π.1.val + 1) * 2 ^ b +
        (3 * 2 ^ (b - 2) + π.2.2.2.val) * (2 ^ b) ^ π.1.val * 2 ^ b) % 2 ^ b = 0 := by
      simp [Nat.add_mod]
    have h1 := sliceTrace_macros_le ds _ (2 ^ b) (fun c => if c = 0 then t_u else t_q) (hcost Δ) _
        (1 * (2 ^ b) ^ π.1.val) hlo
      (hbnd π)
    rw [sum_range_ite_zero _ _ _ hBpos] at h1
    rw [hcard π]
    refine le_trans h1 (Nat.mul_le_mul_right _ ?_)
    have h2 : 1 * (2 ^ b) ^ π.1.val ≤ 2 ^ (b - 2) * (2 ^ b) ^ π.1.val :=
      Nat.mul_le_mul_right _ hQpos
    exact h2
  · intro Δ
    have h0 : 0 + (2 ^ b) ^ h * 2 ^ b ≤ 2 ^ (b * h + b) := by rw [Nat.zero_add, hNeq]
    have h1 := sliceTrace_macros_le ds _ (2 ^ b) (fun c => if c = 0 then t_u else t_q) (hcost Δ) 0
        ((2 ^ b) ^ h) (Nat.zero_mod _) h0
    rw [sum_range_ite_zero _ _ _ hBpos] at h1
    have hc := sliceTrace_congr ds (schedOps (qhIsUpd b h) (baryIdx b h) Δ) (lo₁ := 0)
      (lo₂ := 0) (len₁ := 2 ^ (b * h + b)) (len₂ := (2 ^ b) ^ h * 2 ^ b) (by simp) h0 rfl hNeq
    calc totalReads ds (schedOps (qhIsUpd b h) (baryIdx b h) Δ)
        ≤ totalProbes ds (schedOps (qhIsUpd b h) (baryIdx b h) Δ) :=
          totalReads_le_totalProbes _ _
      _ = (fullTrace ds (schedOps (qhIsUpd b h) (baryIdx b h) Δ)).length :=
          (fullTrace_length ds _).symm
      _ ≤ (2 ^ b) ^ h * (t_u + (2 ^ b - 1) * t_q) := by
          unfold fullTrace
          rw [hc]
          exact h1

/-! ## Section 7: The Update-Heavy Schedule (Cheap Updates, `t_u · log (t_q / t_u)` Direction) -/

/-- **Update-heavy schedule.** Every macro-operation consists of one query (in-macro position
`0`, at the digit-reversed cell of the macro-operation) followed by `B - 1` updates; the update
at position `c` touches the digit-reversed cell of the macro-operation whose every digit is
shifted down by `c`. -/
def uhIsUpd (b h : ℕ) (s : Fin (2 ^ (b * h + b))) : Bool := decide (s.val % 2 ^ b ≠ 0)

/-- **Separator structure of the update-heavy schedule.** For a node `v = v' · B + ρT` at level
`ℓ` whose lowest label digit `ρT = B/2 + ρ''` is at least `B / 2`, and a child `cL < B / 4`, the
updates of child `cL` at in-macro positions `c ∈ [cL + 1, cL + B/4]` are separated by the
queries of the later siblings: the update of `(v, cL, ρ)` at position `c` lands in the level-`ℓ`
block of the query of macro-operation `(v, cL + B - c, ρ ⊖ c)`, and the non-wrapping down-shift
of the label keeps it below that query. -/
theorem uh_sepPair (b h ℓ G' v' ρ'' cL : ℕ) (hb : 2 ≤ b) (hh : h = ℓ + (G' + 1 + 1))
    (hv' : v' < (2 ^ b) ^ G') (hρ'' : ρ'' < 2 ^ (b - 1)) (hcL : cL < 2 ^ (b - 2)) :
    SepPair (uhIsUpd b h) (baryIdx b h)
      ((v' * 2 ^ b + (2 ^ (b - 1) + ρ'')) * (2 ^ b) ^ (ℓ + 1) * 2 ^ b +
        cL * (2 ^ b) ^ ℓ * 2 ^ b)
      (1 * (2 ^ b) ^ ℓ * 2 ^ b)
      ((2 ^ b - 1 - cL) * (2 ^ b) ^ ℓ * 2 ^ b)
      (slotBox (2 ^ (b * h + b)) (2 ^ b)
        ((v' * 2 ^ b + (2 ^ (b - 1) + ρ'')) * (2 ^ b) ^ (ℓ + 1) + cL * (2 ^ b) ^ ℓ)
        ((2 ^ b) ^ ℓ) (cL + 1) (2 ^ (b - 2))) := by
  have hBpos : 0 < 2 ^ b := Nat.two_pow_pos b
  obtain ⟨hB4, hH⟩ := two_pow_quarters hb
  have hQpos : 0 < 2 ^ (b - 2) := Nat.two_pow_pos _
  subst hh
  have hNeq := slots_eq b (ℓ + (G' + 1 + 1))
  have hidx : ∀ s : Fin (2 ^ (b * (ℓ + (G' + 1 + 1)) + b)),
      (baryIdx b (ℓ + (G' + 1 + 1)) s).val =
        revShift (2 ^ b) (ℓ + (G' + 1 + 1)) (s.val % 2 ^ b) (s.val / 2 ^ b) := fun _ => rfl
  have hupd : ∀ s : Fin (2 ^ (b * (ℓ + (G' + 1 + 1)) + b)),
      uhIsUpd b (ℓ + (G' + 1 + 1)) s = decide (s.val % 2 ^ b ≠ 0) := fun _ => rfl
  rw [hH] at hρ'' ⊢
  generalize 2 ^ (b - 2) = Q at hB4 hQpos hcL hρ'' ⊢
  generalize 2 ^ b = B at hBpos hB4 hNeq hidx hupd hv' ⊢
  have hρB : 2 * Q + ρ'' < B := by omega
  have hv := label_lt hv' hρB
  have hnb := node_bound (ℓ := ℓ) hv
  have hcLB : cL < B := by omega
  have eA : ((v' * B + (2 * Q + ρ'')) + 1) * B ^ (ℓ + 1) = (v' * B + (2 * Q + ρ'')) * B ^ (ℓ + 1)
      + B * B ^ ℓ := by ring
  have hcLle : (cL + 1) * B ^ ℓ ≤ B * B ^ ℓ := Nat.mul_le_mul_right _ (by omega)
  have ecL : (cL + 1) * B ^ ℓ = cL * B ^ ℓ + B ^ ℓ := by ring
  -- Index of every unknown slot.
  have hunk : ∀ u ∈ slotBox (2 ^ (b * (ℓ + (G' + 1 + 1)) + b)) B ((v' * B + (2 * Q + ρ'')) * B ^
      (ℓ + 1) + cL * B ^ ℓ) (B ^ ℓ) (cL + 1) Q,
      ∃ ρ c, ρ < B ^ ℓ ∧ cL + 1 ≤ c ∧ c < cL + 1 + Q ∧
        u.val / B = (v' * B + (2 * Q + ρ'')) * B ^ (ℓ + 1) + cL * B ^ ℓ + ρ ∧ u.val % B = c ∧
        (baryIdx b (ℓ + (G' + 1 + 1)) u).val =
          (revShift B ℓ c ρ * B + (cL + (B - c))) * B ^ (G' + 1) +
            revShift B (G' + 1) c (v' * B + (2 * Q + ρ'')) := by
    intro u hu
    obtain ⟨h1, h2, h3, h4⟩ := mem_slotBox.mp hu
    obtain ⟨ρ, hτ⟩ : ∃ ρ, u.val / B = (v' * B + (2 * Q + ρ'')) * B ^ (ℓ + 1) + cL * B ^ ℓ + ρ :=
      ⟨u.val / B - ((v' * B + (2 * Q + ρ'')) * B ^ (ℓ + 1) + cL * B ^ ℓ), by omega⟩
    refine ⟨ρ, u.val % B, by omega, h3, h4, hτ, rfl, ?_⟩
    have hdig : (cL + (B - u.val % B)) % B = cL + (B - u.val % B) :=
      Nat.mod_eq_of_lt (by omega)
    rw [hidx, hτ, revShift_level hBpos ℓ (G' + 1) _ _ cL ρ hcLB (by omega), hdig]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨h1, h2, h3, h4⟩ := mem_slotBox.mp hu
    have e1 : ((v' * B + (2 * Q + ρ'')) * B ^ (ℓ + 1) + cL * B ^ ℓ) * B = (v' * B + (2 * Q + ρ''))
        * B ^ (ℓ + 1) * B + cL * B ^ ℓ * B := by ring
    have e2 : (((v' * B + (2 * Q + ρ'')) * B ^ (ℓ + 1) + cL * B ^ ℓ) + B ^ ℓ) * B =
        (v' * B + (2 * Q + ρ'')) * B ^ (ℓ + 1) * B + cL * B ^ ℓ * B + 1 * B ^ ℓ * B := by ring
    have h5 := (Nat.le_div_iff_mul_le hBpos).mp h1
    have h6 := (Nat.div_lt_iff_lt_mul hBpos).mp h2
    refine ⟨by omega, by omega, ?_⟩
    rw [hupd]
    exact decide_eq_true (by omega)
  · intro u hu u' hu' hEq
    obtain ⟨ρ, c, hρ, hc1, hc2, hτ, hm, hval⟩ := hunk u hu
    obtain ⟨ρ', c', hρ', hc1', hc2', hτ', hm', hval'⟩ := hunk u' hu'
    have hval2 := congrArg Fin.val hEq
    rw [hval, hval'] at hval2
    obtain ⟨hHi, -⟩ := mul_add_eq_cancel (revShift_lt hBpos (G' + 1) c (v' * B + (2 * Q + ρ'')))
      (revShift_lt hBpos (G' + 1) c' (v' * B + (2 * Q + ρ''))) hval2
    obtain ⟨hR, hjj⟩ := mul_add_eq_cancel (by omega) (by omega) hHi
    have hcc : c' = c := by omega
    subst hcc
    have hmod := revShift_inj hBpos ℓ c' ρ ρ' hR
    rw [Nat.mod_eq_of_lt hρ, Nat.mod_eq_of_lt hρ'] at hmod
    apply Fin.ext
    have d1 := Nat.div_add_mod u.val B
    have d2 := Nat.div_add_mod u'.val B
    rw [hτ, hm] at d1
    rw [hτ', hm', ← hmod] at d2
    omega
  · intro u hu
    obtain ⟨ρ, c, hρ, hc1, hc2, hτ, hm, hval⟩ := hunk u hu
    have hjB : cL + (B - c) < B := by omega
    have hsh := shiftUp_lt hBpos ℓ (B - c) ρ
    have h8 : ((cL + (B - c)) + 1) * B ^ ℓ ≤ B * B ^ ℓ := Nat.mul_le_mul_right _ (by omega)
    have e8 : ((cL + (B - c)) + 1) * B ^ ℓ = (cL + (B - c)) * B ^ ℓ + B ^ ℓ := by ring
    have hX : ((v' * B + (2 * Q + ρ'')) * B ^ (ℓ + 1) + (cL + (B - c)) * B ^ ℓ + shiftUp B ℓ (B -
        c) ρ) + 1 ≤ B ^ (ℓ + (G' + 1 + 1)) := by omega
    have h10 := Nat.mul_le_mul_right B hX
    have e10 : (((v' * B + (2 * Q + ρ'')) * B ^ (ℓ + 1) + (cL + (B - c)) * B ^ ℓ + shiftUp B ℓ (B
        - c) ρ) + 1) * B = ((v' * B + (2 * Q + ρ'')) * B ^ (ℓ + 1) + (cL + (B - c)) * B ^ ℓ +
        shiftUp B ℓ (B - c) ρ) * B + B := by ring
    have e11 : ((v' * B + (2 * Q + ρ'')) * B ^ (ℓ + 1) + (cL + (B - c)) * B ^ ℓ + shiftUp B ℓ (B -
        c) ρ) * B = (v' * B + (2 * Q + ρ'')) * B ^ (ℓ + 1) * B + (cL + (B - c)) * B ^ ℓ * B +
        shiftUp B ℓ (B - c) ρ * B := by ring
    have h12 : (cL + 1) * B ^ ℓ * B ≤ (cL + (B - c)) * B ^ ℓ * B :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have e12 : (cL + 1) * B ^ ℓ * B = cL * B ^ ℓ * B + 1 * B ^ ℓ * B := by ring
    have h13 : ((cL + (B - c)) * B ^ ℓ + shiftUp B ℓ (B - c) ρ + 1) * B ≤ B * B ^ ℓ * B :=
      Nat.mul_le_mul_right _ (by omega)
    have e13 : ((cL + (B - c)) * B ^ ℓ + shiftUp B ℓ (B - c) ρ + 1) * B = (cL + (B - c)) * B ^ ℓ *
        B + shiftUp B ℓ (B - c) ρ * B + B := by ring
    have e14 : cL * B ^ ℓ * B + 1 * B ^ ℓ * B + (B - 1 - cL) * B ^ ℓ * B = B * B ^ ℓ * B := by
      have e15 : cL + 1 + (B - 1 - cL) = B := by omega
      calc cL * B ^ ℓ * B + 1 * B ^ ℓ * B + (B - 1 - cL) * B ^ ℓ * B
          = (cL + 1 + (B - 1 - cL)) * B ^ ℓ * B := by ring
        _ = B * B ^ ℓ * B := by rw [e15]
    have hsN : ((v' * B + (2 * Q + ρ'')) * B ^ (ℓ + 1) + (cL + (B - c)) * B ^ ℓ + shiftUp B ℓ (B -
        c) ρ) * B < (2 ^ (b * (ℓ + (G' + 1 + 1)) + b)) := by
      rw [hNeq]
      omega
    have hsval : (baryIdx b (ℓ + (G' + 1 + 1)) ⟨_, hsN⟩).val =
        (revShift B ℓ c ρ * B + (cL + (B - c))) * B ^ (G' + 1) +
          revShift B (G' + 1) 0 (v' * B + (2 * Q + ρ'')) := by
      have hdig : (cL + (B - c) + (B - 0)) % B = cL + (B - c) := by
        rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hjB]
      rw [hidx]
      dsimp only
      rw [Nat.mul_mod_left, Nat.mul_div_cancel _ hBpos,
        revShift_level hBpos ℓ (G' + 1) 0 _ _ _ hjB hsh, revShift_zero_shiftUp hBpos ℓ c ρ,
        hdig]
    have hlab := revShift_label_ge hBpos G' c v' (2 * Q + ρ'') (by omega) (by omega) hρB
    refine ⟨⟨_, hsN⟩, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      omega
    · dsimp only
      omega
    · rw [hupd]
      dsimp only
      rw [Nat.mul_mod_left]
      exact decide_eq_false (fun hne => hne rfl)
    · rw [hval, hsval]
      exact Nat.add_le_add_left hlab _
    · intro u' hu' hle
      obtain ⟨ρ', c', hρ', hc1', hc2', hτ', hm', hval'⟩ := hunk u' hu'
      rw [hval', hsval] at hle
      rw [hval', hval]
      have hx := hi_lo_le (revShift_lt hBpos (G' + 1) 0 (v' * B + (2 * Q + ρ''))) hle
      rcases Nat.lt_or_eq_of_le hx with hlt | heq
      · have h20 : (revShift B ℓ c' ρ' * B + (cL + (B - c')) + 1) * B ^ (G' + 1) ≤
            (revShift B ℓ c ρ * B + (cL + (B - c))) * B ^ (G' + 1) :=
          Nat.mul_le_mul_right _ hlt
        have e20 : (revShift B ℓ c' ρ' * B + (cL + (B - c')) + 1) * B ^ (G' + 1) =
            (revShift B ℓ c' ρ' * B + (cL + (B - c'))) * B ^ (G' + 1) + B ^ (G' + 1) := by
          ring
        have h21 := revShift_lt hBpos (G' + 1) c' (v' * B + (2 * Q + ρ''))
        omega
      · obtain ⟨-, hjj⟩ := mul_add_eq_cancel (by omega) (by omega) heq
        have hcc : c' = c := by omega
        subst hcc
        rw [heq]

/-- **Master inequality of the update-heavy schedule.** Any cell-probe data structure with word
size `w` that is correct on the update-heavy schedule over an array of `N = B ^ h` cells
(`B = 2 ^ b ≥ 4`) with worst-case `t_u` probes per update and `t_q` probes per query satisfies
`δ · (h - 1) · B ≤ 128 · w · (t_q + (B - 1) · t_u)`. -/
theorem pd06_update_heavy_master {b h δ w t_u t_q : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ (b * h)) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : ∀ Δ : Fin (2 ^ (b * h + b)) → ZMod (2 ^ δ),
      CorrectOnSeq ds (schedOps (uhIsUpd b h) (baryIdx b h) Δ))
    (hb : 2 ≤ b) (hδ : 1 ≤ δ) (hw : 2 ≤ w)
    (hu : ∀ (i : Fin (2 ^ (b * h))) (d : ZMod (2 ^ δ)) (m : Mem w),
      treeProbes (ds.prog (.update i d)) m ≤ t_u)
    (hq : ∀ (i : Fin (2 ^ (b * h))) (m : Mem w), treeProbes (ds.prog (.query i)) m ≤ t_q)
    (hword : 16 * w * (4 * (t_q + (2 ^ b - 1) * t_u)) ≤ 2 ^ w) :
    δ * ((h - 1) * 2 ^ b) ≤ 128 * w * (t_q + (2 ^ b - 1) * t_u) := by
  rcases Nat.lt_or_ge h 2 with hh | hh
  · have h0 : h - 1 = 0 := by omega
    rw [h0]
    simp
  have hBpos : 0 < 2 ^ b := Nat.two_pow_pos b
  obtain ⟨hB4, hH⟩ := two_pow_quarters hb
  have hQpos : 0 < 2 ^ (b - 2) := Nat.two_pow_pos _
  have hNeq := slots_eq b h
  have hnode : ∀ π : BaryPair b h, ((π.2.1.val * 2 ^ b + (2 ^ (b - 1) + π.2.2.1.val)) + 1) * (2 ^
      b) ^ (π.1.val + 1) ≤ (2 ^ b) ^ h := by
    intro π
    have hℓ := π.1.isLt
    have hρB : 2 ^ (b - 1) + π.2.2.1.val < 2 ^ b := by
      have := π.2.2.1.isLt
      omega
    have hnb := node_bound (ℓ := π.1.val) (label_lt π.2.1.isLt hρB)
    have e : π.1.val + (h - 2 - π.1.val + 1 + 1) = h := by omega
    rwa [e] at hnb
  have hcost : ∀ (Δ : Fin (2 ^ (b * h + b)) → ZMod (2 ^ δ)) (t : Fin (2 ^ (b * h + b))),
      opProbes ds (schedOps (uhIsUpd b h) (baryIdx b h) Δ) t ≤ (fun c => if c = 0 then t_q else
          t_u) (t.val % 2 ^ b) := by
    intro Δ t
    have h1 := opProbes_schedOps_le (uhIsUpd b h) (baryIdx b h) ds hu hq Δ t
    by_cases ht : t.val % 2 ^ b = 0
    · simpa [uhIsUpd, ht] using h1
    · simpa [uhIsUpd, ht] using h1
  have hsumB : ∀ π : BaryPair b h, π.2.2.2.val + 1 + (2 ^ b - 1 - π.2.2.2.val) = 2 ^ b := by
    intro π
    have := π.2.2.2.isLt
    omega
  have hbnd : ∀ π : BaryPair b h, (π.2.1.val * 2 ^ b + (2 ^ (b - 1) + π.2.2.1.val)) * (2 ^ b) ^
      (π.1.val + 1) * 2 ^ b + π.2.2.2.val * (2 ^ b) ^ π.1.val * 2 ^ b + 1 * (2 ^ b) ^ π.1.val * 2
      ^ b + (2 ^ b - 1 - π.2.2.2.val) * (2 ^ b) ^ π.1.val * 2 ^ b ≤ 2 ^ (b * h + b) := by
    intro π
    rw [hNeq]
    calc (π.2.1.val * 2 ^ b + (2 ^ (b - 1) + π.2.2.1.val)) * (2 ^ b) ^ (π.1.val + 1) * 2 ^ b +
        π.2.2.2.val * (2 ^ b) ^ π.1.val * 2 ^ b + 1 * (2 ^ b) ^ π.1.val * 2 ^ b + (2 ^ b - 1 -
        π.2.2.2.val) * (2 ^ b) ^ π.1.val * 2 ^ b
        = ((π.2.1.val * 2 ^ b + (2 ^ (b - 1) + π.2.2.1.val)) * (2 ^ b) ^ (π.1.val + 1) +
            (π.2.2.2.val + 1 + (2 ^ b - 1 - π.2.2.2.val)) * (2 ^ b) ^ π.1.val) * 2 ^ b := by ring
      _ = ((π.2.1.val * 2 ^ b + (2 ^ (b - 1) + π.2.2.1.val)) * (2 ^ b) ^ (π.1.val + 1) + 2 ^ b *
          (2 ^ b) ^ π.1.val) * 2 ^ b := by rw [hsumB π]
      _ = ((π.2.1.val * 2 ^ b + (2 ^ (b - 1) + π.2.2.1.val)) + 1) * (2 ^ b) ^ (π.1.val + 1) * 2 ^
          b := by ring
      _ ≤ (2 ^ b) ^ h * 2 ^ b := Nat.mul_le_mul_right _ (hnode π)
  have hcard : ∀ π : BaryPair b h, (slotBox (2 ^ (b * h + b)) (2 ^ b) ((π.2.1.val * 2 ^ b + (2 ^
      (b - 1) + π.2.2.1.val)) * (2 ^ b) ^ (π.1.val + 1) + π.2.2.2.val * (2 ^ b) ^ π.1.val) ((2 ^
      b) ^ π.1.val) (π.2.2.2.val + 1) (2 ^ (b - 2))).card = 2 ^ (b - 2) * (2 ^ b) ^ π.1.val := by
    intro π
    have hcl := π.2.2.2.isLt
    rw [card_slotBox _ _ _ _ _ _ hBpos ?_ (by omega), Nat.mul_comm]
    rw [hNeq]
    refine Nat.mul_le_mul_right _ (le_trans ?_ (hnode π))
    have h1 : (π.2.2.2.val + 1) * (2 ^ b) ^ π.1.val ≤ 2 ^ b * (2 ^ b) ^ π.1.val :=
        Nat.mul_le_mul_right _ (by omega)
    have e1 : (π.2.2.2.val + 1) * (2 ^ b) ^ π.1.val = π.2.2.2.val * (2 ^ b) ^ π.1.val + (2 ^ b) ^
        π.1.val := by ring
    have e : ((π.2.1.val * 2 ^ b + (2 ^ (b - 1) + π.2.2.1.val)) + 1) * (2 ^ b) ^ (π.1.val + 1) =
        (π.2.1.val * 2 ^ b + (2 ^ (b - 1) + π.2.2.1.val)) * (2 ^ b) ^ (π.1.val + 1) + 2 ^ b * (2 ^
        b) ^ π.1.val := by ring
    omega
  have key := sched_master_lower_bound ds hcorr (ι := BaryPair b h)
    (fun π => (π.2.1.val * 2 ^ b + (2 ^ (b - 1) + π.2.2.1.val)) * (2 ^ b) ^ (π.1.val + 1) * 2 ^ b
        + π.2.2.2.val * (2 ^ b) ^ π.1.val * 2 ^ b)
    (fun π => 1 * (2 ^ b) ^ π.1.val * 2 ^ b)
    (fun π => (2 ^ b - 1 - π.2.2.2.val) * (2 ^ b) ^ π.1.val * 2 ^ b)
    (fun π => slotBox (2 ^ (b * h + b)) (2 ^ b) ((π.2.1.val * 2 ^ b + (2 ^ (b - 1) + π.2.2.1.val))
        * (2 ^ b) ^ (π.1.val + 1) + π.2.2.2.val * (2 ^ b) ^ π.1.val) ((2 ^ b) ^ π.1.val)
        (π.2.2.2.val + 1) (2 ^ (b - 2)))
    hbnd ?_ ?_ ?_ hδ hw (4 * (t_q + (2 ^ b - 1) * t_u)) hword ?_
    ((2 ^ b) ^ h * (t_q + (2 ^ b - 1) * t_u)) ?_
  · have hsum := baryPair_sum_card hb hh (fun π => (slotBox (2 ^ (b * h + b)) (2 ^ b) ((π.2.1.val
        * 2 ^ b + (2 ^ (b - 1) + π.2.2.1.val)) * (2 ^ b) ^ (π.1.val + 1) + π.2.2.2.val * (2 ^ b) ^
        π.1.val) ((2 ^ b) ^ π.1.val) (π.2.2.2.val + 1) (2 ^ (b - 2))).card) hcard
    have hBh : 0 < (2 ^ b) ^ h := by positivity
    have h32 := Nat.mul_le_mul_left 32 key
    rw [← Nat.mul_assoc, Nat.mul_comm 32 δ, Nat.mul_assoc, hsum] at h32
    have hfin : δ * ((h - 1) * 2 ^ b) * (2 ^ b) ^ h ≤
        128 * w * (t_q + (2 ^ b - 1) * t_u) * (2 ^ b) ^ h := by
      calc δ * ((h - 1) * 2 ^ b) * (2 ^ b) ^ h = δ * ((h - 1) * (2 ^ b) ^ (h + 1)) := by ring
        _ ≤ 32 * (4 * w * ((2 ^ b) ^ h * (t_q + (2 ^ b - 1) * t_u))) := h32
        _ = 128 * w * (t_q + (2 ^ b - 1) * t_u) * (2 ^ b) ^ h := by ring
    exact Nat.le_of_mul_le_mul_right hfin hBh
  · rintro ⟨ℓ₁, v₁, ρ₁, c₁⟩ ⟨ℓ₂, v₂, ρ₂, c₂⟩ tw tr a1 a2 a3 a4 b1 b2 b3 b4
    dsimp only at a1 a2 a3 a4 b1 b2 b3 b4
    have hc₁ := c₁.isLt
    have hc₂ := c₂.isLt
    have hρ₁ := ρ₁.isLt
    have hρ₂ := ρ₂.isLt
    have ea : (c₁.val + 1) * (2 ^ b) ^ ℓ₁.val * 2 ^ b =
        c₁.val * (2 ^ b) ^ ℓ₁.val * 2 ^ b + 1 * (2 ^ b) ^ ℓ₁.val * 2 ^ b := by ring
    have eb : (c₂.val + 1) * (2 ^ b) ^ ℓ₂.val * 2 ^ b =
        c₂.val * (2 ^ b) ^ ℓ₂.val * 2 ^ b + 1 * (2 ^ b) ^ ℓ₂.val * 2 ^ b := by ring
    obtain ⟨f1, f2, f3, f4, -⟩ := rect_tree_facts hBpos (ℓ := ℓ₁.val)
      (v := v₁.val * 2 ^ b + (2 ^ (b - 1) + ρ₁.val)) (jL := c₁.val + 1)
      (jR := 2 ^ b - 1 - c₁.val) (tw := tw) (tr := tr) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    obtain ⟨g1, g2, g3, g4, -⟩ := rect_tree_facts hBpos (ℓ := ℓ₂.val)
      (v := v₂.val * 2 ^ b + (2 ^ (b - 1) + ρ₂.val)) (jL := c₂.val + 1)
      (jR := 2 ^ b - 1 - c₂.val) (tw := tw) (tr := tr) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have hℓ : ℓ₁.val = ℓ₂.val :=
      level_unique (f1.trans f2.symm) (by omega) (g1.trans g2.symm) (by omega)
    have hℓ' : ℓ₁ = ℓ₂ := Fin.ext hℓ
    subst hℓ'
    have hposℓ : 0 < (2 ^ b) ^ ℓ₁.val := by positivity
    have fw : (v₁.val * 2 ^ b + (2 ^ (b - 1) + ρ₁.val)) * 2 ^ b + c₁.val ≤
        tw / 2 ^ b / (2 ^ b) ^ ℓ₁.val := by
      rw [Nat.le_div_iff_mul_le hposℓ, Nat.le_div_iff_mul_le hBpos]
      refine le_trans (le_of_eq ?_) a1
      ring
    have gw : (v₂.val * 2 ^ b + (2 ^ (b - 1) + ρ₂.val)) * 2 ^ b + c₂.val ≤
        tw / 2 ^ b / (2 ^ b) ^ ℓ₁.val := by
      rw [Nat.le_div_iff_mul_le hposℓ, Nat.le_div_iff_mul_le hBpos]
      refine le_trans (le_of_eq ?_) b1
      ring
    have hkey : (v₁.val * 2 ^ b + (2 ^ (b - 1) + ρ₁.val)) * 2 ^ b + c₁.val =
        (v₂.val * 2 ^ b + (2 ^ (b - 1) + ρ₂.val)) * 2 ^ b + c₂.val := by omega
    obtain ⟨hv, hc⟩ := mul_add_eq_cancel (by omega) (by omega) hkey
    obtain ⟨hv', hρ⟩ := mul_add_eq_cancel (by omega) (by omega) hv
    have e1 : v₁ = v₂ := Fin.ext hv'
    have e2 : ρ₁ = ρ₂ := Fin.ext (by omega)
    have e3 : c₁ = c₂ := Fin.ext hc
    subst e1 e2 e3
    rfl
  · intro π
    exact uh_sepPair b h π.1.val (h - 2 - π.1.val) π.2.1.val π.2.2.1.val π.2.2.2.val hb
      (by have := π.1.isLt; omega) π.2.1.isLt π.2.2.1.isLt π.2.2.2.isLt
  · intro π
    rw [hcard π]
    positivity
  · intro π Δ
    have hlo : ((π.2.1.val * 2 ^ b + (2 ^ (b - 1) + π.2.2.1.val)) * (2 ^ b) ^ (π.1.val + 1) * 2 ^
        b + π.2.2.2.val * (2 ^ b) ^ π.1.val * 2 ^ b + 1 * (2 ^ b) ^ π.1.val * 2 ^ b) % 2 ^ b = 0
        := by
      simp [Nat.add_mod]
    have h1 := sliceTrace_macros_le ds _ (2 ^ b) (fun c => if c = 0 then t_q else t_u)
      (hcost Δ) _ ((2 ^ b - 1 - π.2.2.2.val) * (2 ^ b) ^ π.1.val) hlo (hbnd π)
    rw [sum_range_ite_zero _ _ _ hBpos] at h1
    rw [hcard π]
    refine le_trans h1 ?_
    calc (2 ^ b - 1 - π.2.2.2.val) * (2 ^ b) ^ π.1.val * (t_q + (2 ^ b - 1) * t_u)
        ≤ 2 ^ b * (2 ^ b) ^ π.1.val * (t_q + (2 ^ b - 1) * t_u) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = 2 ^ (b - 2) * (2 ^ b) ^ π.1.val * (4 * (t_q + (2 ^ b - 1) * t_u)) := by
          have e5 : ∀ x y p t : ℕ, x = 4 * y → x * p * t = y * p * (4 * t) := by
            intro x y p t hx
            rw [hx]
            ring
          exact e5 _ _ _ _ hB4
  · intro Δ
    have h0 : 0 + (2 ^ b) ^ h * 2 ^ b ≤ 2 ^ (b * h + b) := by rw [Nat.zero_add, hNeq]
    have h1 := sliceTrace_macros_le ds _ (2 ^ b) (fun c => if c = 0 then t_q else t_u)
      (hcost Δ) 0 ((2 ^ b) ^ h) (Nat.zero_mod _) h0
    rw [sum_range_ite_zero _ _ _ hBpos] at h1
    have hc := sliceTrace_congr ds (schedOps (uhIsUpd b h) (baryIdx b h) Δ) (lo₁ := 0)
      (lo₂ := 0) (len₁ := 2 ^ (b * h + b)) (len₂ := (2 ^ b) ^ h * 2 ^ b) (by simp) h0 rfl hNeq
    calc totalReads ds (schedOps (uhIsUpd b h) (baryIdx b h) Δ)
        ≤ totalProbes ds (schedOps (uhIsUpd b h) (baryIdx b h) Δ) := totalReads_le_totalProbes _ _
      _ = (fullTrace ds (schedOps (uhIsUpd b h) (baryIdx b h) Δ)).length := (fullTrace_length ds
          _).symm
      _ ≤ (2 ^ b) ^ h * (t_q + (2 ^ b - 1) * t_u) := by
          unfold fullTrace
          rw [hc]
          exact h1

/-! ## Section 8: Dual Asymmetric Update/Query Trade-Offs -/

/-- **Asymmetric trade-off, cheap-query direction (`t_q · log (t_u / t_q) = Ω((δ / w) · log N)`).**
Let `ds` solve dynamic partial sums on `N = B ^ h` cells (`B = 2 ^ b ≥ 4`) over `ZMod (2 ^ δ)`
with worst-case `t_u` probes per update and `t_q` probes per query. If the branching factor
dominates the update/query ratio (`t_u ≤ B · t_q`) and the word is large enough to index one
macro-operation (`32 · w · B · t_q ≤ 2 ^ w`), then `t_q ≥ (δ / (256 · w)) · (h - 1)` where
`h = log_B N`. -/
theorem pd06_asym_tradeoff_cheap_query {b h δ w t_u t_q : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ (b * h)) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : CorrectPartialSumDS ds) (hb : 2 ≤ b) (hδ : 1 ≤ δ) (hw : 2 ≤ w)
    (hu : ∀ (i : Fin (2 ^ (b * h))) (d : ZMod (2 ^ δ)) (m : Mem w),
      treeProbes (ds.prog (.update i d)) m ≤ t_u)
    (hq : ∀ (i : Fin (2 ^ (b * h))) (m : Mem w), treeProbes (ds.prog (.query i)) m ≤ t_q)
    (hratio : t_u ≤ 2 ^ b * t_q) (hword : 32 * w * (2 ^ b * t_q) ≤ 2 ^ w) :
    δ * (h - 1) ≤ 256 * w * t_q := by
  have hBpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hthat : t_u + (2 ^ b - 1) * t_q ≤ 2 * (2 ^ b * t_q) := by
    have h1 : (2 ^ b - 1) * t_q ≤ 2 ^ b * t_q := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  have hword' : 16 * w * (t_u + (2 ^ b - 1) * t_q) ≤ 2 ^ w := by
    calc 16 * w * (t_u + (2 ^ b - 1) * t_q) ≤ 16 * w * (2 * (2 ^ b * t_q)) :=
          Nat.mul_le_mul_left _ hthat
      _ = 32 * w * (2 ^ b * t_q) := by ring
      _ ≤ 2 ^ w := hword
  have hm := pd06_query_heavy_master ds (fun Δ => hcorr _ _) hb hδ hw hu hq hword'
  have hfin : δ * (h - 1) * 2 ^ b ≤ 256 * w * t_q * 2 ^ b := by
    calc δ * (h - 1) * 2 ^ b = δ * ((h - 1) * 2 ^ b) := by ring
      _ ≤ 128 * w * (t_u + (2 ^ b - 1) * t_q) := hm
      _ ≤ 128 * w * (2 * (2 ^ b * t_q)) := Nat.mul_le_mul_left _ hthat
      _ = 256 * w * t_q * 2 ^ b := by ring
  exact Nat.le_of_mul_le_mul_right hfin hBpos

/-- **Asymmetric trade-off, cheap-update direction (`t_u · log (t_q / t_u) = Ω((δ / w) · log N)`).**
Symmetrically, if `t_q ≤ B · t_u` and `128 · w · B · t_u ≤ 2 ^ w`, then
`t_u ≥ (δ / (256 · w)) · (h - 1)` where `h = log_B N`. -/
theorem pd06_asym_tradeoff_cheap_update {b h δ w t_u t_q : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ (b * h)) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : CorrectPartialSumDS ds) (hb : 2 ≤ b) (hδ : 1 ≤ δ) (hw : 2 ≤ w)
    (hu : ∀ (i : Fin (2 ^ (b * h))) (d : ZMod (2 ^ δ)) (m : Mem w),
      treeProbes (ds.prog (.update i d)) m ≤ t_u)
    (hq : ∀ (i : Fin (2 ^ (b * h))) (m : Mem w), treeProbes (ds.prog (.query i)) m ≤ t_q)
    (hratio : t_q ≤ 2 ^ b * t_u) (hword : 128 * w * (2 ^ b * t_u) ≤ 2 ^ w) :
    δ * (h - 1) ≤ 256 * w * t_u := by
  have hBpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hthat : t_q + (2 ^ b - 1) * t_u ≤ 2 * (2 ^ b * t_u) := by
    have h1 : (2 ^ b - 1) * t_u ≤ 2 ^ b * t_u := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  have hword' : 16 * w * (4 * (t_q + (2 ^ b - 1) * t_u)) ≤ 2 ^ w := by
    calc 16 * w * (4 * (t_q + (2 ^ b - 1) * t_u)) ≤ 16 * w * (4 * (2 * (2 ^ b * t_u))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hthat)
      _ = 128 * w * (2 ^ b * t_u) := by ring
      _ ≤ 2 ^ w := hword
  have hm := pd06_update_heavy_master ds (fun Δ => hcorr _ _) hb hδ hw hu hq hword'
  have hfin : δ * (h - 1) * 2 ^ b ≤ 256 * w * t_u * 2 ^ b := by
    calc δ * (h - 1) * 2 ^ b = δ * ((h - 1) * 2 ^ b) := by ring
      _ ≤ 128 * w * (t_q + (2 ^ b - 1) * t_u) := hm
      _ ≤ 128 * w * (2 * (2 ^ b * t_u)) := Nat.mul_le_mul_left _ hthat
      _ = 256 * w * t_u * 2 ^ b := by ring
  exact Nat.le_of_mul_le_mul_right hfin hBpos

/-- Exponent bookkeeping: `log₂ N - log₂ B = (h - 1) · b` for `N = B ^ h`, `B = 2 ^ b`. -/
theorem mul_sub_self_eq (b h : ℕ) : b * h - b = (h - 1) * b := by
  rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]

/-- **Logarithmic form, cheap-query direction.** With `log₂ N = b · h` and `log₂ B = b`:
`t_q · log₂ B ≥ (δ / (256 · w)) · (log₂ N - log₂ B)` for every branching factor
`B = 2 ^ b ≥ max (4, t_u / t_q)`. Taking `B ≈ t_u / t_q + 2` gives the Pǎtraşcu–Demaine form
`t_q · log (t_u / t_q + 2) = Ω((δ / w) · log N)`. -/
theorem pd06_asym_tradeoff_cheap_query_log {b h δ w t_u t_q : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ (b * h)) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : CorrectPartialSumDS ds) (hb : 2 ≤ b) (hδ : 1 ≤ δ) (hw : 2 ≤ w)
    (hu : ∀ (i : Fin (2 ^ (b * h))) (d : ZMod (2 ^ δ)) (m : Mem w),
      treeProbes (ds.prog (.update i d)) m ≤ t_u)
    (hq : ∀ (i : Fin (2 ^ (b * h))) (m : Mem w), treeProbes (ds.prog (.query i)) m ≤ t_q)
    (hratio : t_u ≤ 2 ^ b * t_q) (hword : 32 * w * (2 ^ b * t_q) ≤ 2 ^ w) :
    δ * (b * h - b) ≤ 256 * w * (t_q * b) := by
  have h1 := pd06_asym_tradeoff_cheap_query ds hcorr hb hδ hw hu hq hratio hword
  calc δ * (b * h - b) = δ * (h - 1) * b := by rw [mul_sub_self_eq, Nat.mul_assoc]
    _ ≤ 256 * w * t_q * b := Nat.mul_le_mul_right _ h1
    _ = 256 * w * (t_q * b) := by ring

/-- **Logarithmic form, cheap-update direction:**
`t_u · log₂ B ≥ (δ / (256 · w)) · (log₂ N - log₂ B)` for every `B = 2 ^ b ≥ max (4, t_q / t_u)`,
i.e. `t_u · log (t_q / t_u + 2) = Ω((δ / w) · log N)`. -/
theorem pd06_asym_tradeoff_cheap_update_log {b h δ w t_u t_q : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ (b * h)) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : CorrectPartialSumDS ds) (hb : 2 ≤ b) (hδ : 1 ≤ δ) (hw : 2 ≤ w)
    (hu : ∀ (i : Fin (2 ^ (b * h))) (d : ZMod (2 ^ δ)) (m : Mem w),
      treeProbes (ds.prog (.update i d)) m ≤ t_u)
    (hq : ∀ (i : Fin (2 ^ (b * h))) (m : Mem w), treeProbes (ds.prog (.query i)) m ≤ t_q)
    (hratio : t_q ≤ 2 ^ b * t_u) (hword : 128 * w * (2 ^ b * t_u) ≤ 2 ^ w) :
    δ * (b * h - b) ≤ 256 * w * (t_u * b) := by
  have h1 := pd06_asym_tradeoff_cheap_update ds hcorr hb hδ hw hu hq hratio hword
  calc δ * (b * h - b) = δ * (h - 1) * b := by rw [mul_sub_self_eq, Nat.mul_assoc]
    _ ≤ 256 * w * t_u * b := Nat.mul_le_mul_right _ h1
    _ = 256 * w * (t_u * b) := by ring

/-- **Fast queries force polynomial updates (`t_q = O(1) ⇒ t_u = N ^ Ω(1)`).** If the query time
is below the threshold `δ · (h - 1) / (256 · w)`, then `t_u > B · t_q` with `B = N ^ (1 / h)`:
for `δ = w` and constant `t_q`, choosing the constant `h = 256 · t_q + 2` forces
`t_u > N ^ (1 / (256 · t_q + 2))`. -/
theorem pd06_fast_query_forces_poly_update {b h δ w t_u t_q : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ (b * h)) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : CorrectPartialSumDS ds) (hb : 2 ≤ b) (hδ : 1 ≤ δ) (hw : 2 ≤ w)
    (hu : ∀ (i : Fin (2 ^ (b * h))) (d : ZMod (2 ^ δ)) (m : Mem w),
      treeProbes (ds.prog (.update i d)) m ≤ t_u)
    (hq : ∀ (i : Fin (2 ^ (b * h))) (m : Mem w), treeProbes (ds.prog (.query i)) m ≤ t_q)
    (hfast : 256 * w * t_q < δ * (h - 1)) (hword : 32 * w * (2 ^ b * t_q) ≤ 2 ^ w) :
    2 ^ b * t_q < t_u := by
  by_contra hle
  have h1 := pd06_asym_tradeoff_cheap_query ds hcorr hb hδ hw hu hq (Nat.le_of_not_lt hle) hword
  omega

/-- **Fast updates force polynomial queries (`t_u = O(1) ⇒ t_q = N ^ Ω(1)`).** If the update
time is below the threshold `δ · (h - 1) / (256 · w)`, then `t_q > B · t_u` with
`B = N ^ (1 / h)`. -/
theorem pd06_fast_update_forces_poly_query {b h δ w t_u t_q : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ (b * h)) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : CorrectPartialSumDS ds) (hb : 2 ≤ b) (hδ : 1 ≤ δ) (hw : 2 ≤ w)
    (hu : ∀ (i : Fin (2 ^ (b * h))) (d : ZMod (2 ^ δ)) (m : Mem w),
      treeProbes (ds.prog (.update i d)) m ≤ t_u)
    (hq : ∀ (i : Fin (2 ^ (b * h))) (m : Mem w), treeProbes (ds.prog (.query i)) m ≤ t_q)
    (hfast : 256 * w * t_u < δ * (h - 1)) (hword : 128 * w * (2 ^ b * t_u) ≤ 2 ^ w) :
    2 ^ b * t_u < t_q := by
  by_contra hle
  have h1 := pd06_asym_tradeoff_cheap_update ds hcorr hb hδ hw hu hq (Nat.le_of_not_lt hle) hword
  omega

/-- **Dual-direction asymmetric Pǎtraşcu–Demaine trade-off (packaged).** For every correct
dynamic partial-sums data structure on `N = (2 ^ b) ^ h` cells with worst-case `t_u` / `t_q`:
1. `t_u ≤ B · t_q` and `32 · w · B · t_q ≤ 2 ^ w` imply `δ · (h - 1) ≤ 256 · w · t_q`;
2. `t_q ≤ B · t_u` and `128 · w · B · t_u ≤ 2 ^ w` imply `δ · (h - 1) ≤ 256 · w · t_u`. -/
theorem pd06_dual_asymmetric_tradeoff {b h δ w t_u t_q : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ (b * h)) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : CorrectPartialSumDS ds) (hb : 2 ≤ b) (hδ : 1 ≤ δ) (hw : 2 ≤ w)
    (hu : ∀ (i : Fin (2 ^ (b * h))) (d : ZMod (2 ^ δ)) (m : Mem w),
      treeProbes (ds.prog (.update i d)) m ≤ t_u)
    (hq : ∀ (i : Fin (2 ^ (b * h))) (m : Mem w), treeProbes (ds.prog (.query i)) m ≤ t_q) :
    (t_u ≤ 2 ^ b * t_q → 32 * w * (2 ^ b * t_q) ≤ 2 ^ w → δ * (h - 1) ≤ 256 * w * t_q) ∧
    (t_q ≤ 2 ^ b * t_u → 128 * w * (2 ^ b * t_u) ≤ 2 ^ w → δ * (h - 1) ≤ 256 * w * t_u) :=
  ⟨fun h1 h2 => pd06_asym_tradeoff_cheap_query ds hcorr hb hδ hw hu hq h1 h2,
   fun h1 h2 => pd06_asym_tradeoff_cheap_update ds hcorr hb hδ hw hu hq h1 h2⟩

/-! ## Section 9: Threshold Ledger (`PT '11` vs. `PT '07`) and Concrete Witnesses -/

/-- Kind of a recorded literature bound. -/
inductive BoundKind : Type where
  | lower
  | upper
  deriving DecidableEq

/-- Update model of a recorded dynamic connectivity statement. -/
inductive ConnModel : Type where
  | fullyDynamic
  | incremental
  | batchedDeletions
  deriving DecidableEq

/-- An entry of the dynamic-connectivity threshold ledger. The entries record *statements of the
literature* (they are not proved in this module); the ledger exists to keep the three results
apart: the threshold function is the update time, as a function of `k = log₂ n`, below which the
recorded statement applies. -/
structure ConnLedgerEntry : Type where
  -- Lower bound or upper bound.
  kind : BoundKind
  -- Update model.
  model : ConnModel
  -- Update-time threshold as a function of `k = log₂ n`.
  threshold : ℕ → ℕ

/-- `PT '11` (Pǎtraşcu–Thorup, *STOC 2011*), fully dynamic connectivity: update time
`o(log n)` forces query time `n ^ (1 - o(1))`. Threshold `k = log₂ n`. -/
def pt11FullyDynamic : ConnLedgerEntry :=
  { kind := .lower, model := .fullyDynamic, threshold := fun k => k }

/-- `PT '11` (Pǎtraşcu–Thorup, *STOC 2011*), incremental connectivity (union–find): update time
`o(log n / log log n)` forces query time `n ^ (1 - o(1))`. Threshold `k / log₂ k`. -/
def pt11Incremental : ConnLedgerEntry :=
  { kind := .lower, model := .incremental, threshold := fun k => k / Nat.log 2 k }

/-- `PT '07` (Pǎtraşcu–Thorup, *FOCS 2007*), "planning for fast connectivity updates": an
*upper* bound for emergency planning, absorbing a batch of `d` edge deletions in
`O(d · polylog n)` time after polynomial preprocessing; it is not a lower bound and does not
concern the fully dynamic model. The threshold field is unused. -/
def pt07EmergencyPlanning : ConnLedgerEntry :=
  { kind := .upper, model := .batchedDeletions, threshold := fun _ => 0 }

/-- The ledger keeps the three statements apart: `PT '07` is an upper bound in the batched
deletion model, while both `PT '11` statements are lower bounds in distinct update models. -/
theorem ledger_kinds_distinct :
    pt07EmergencyPlanning.kind = BoundKind.upper ∧
    pt07EmergencyPlanning.model = ConnModel.batchedDeletions ∧
    pt11FullyDynamic.kind = BoundKind.lower ∧ pt11Incremental.kind = BoundKind.lower ∧
    pt11FullyDynamic.model ≠ pt11Incremental.model ∧
    pt07EmergencyPlanning.model ≠ pt11FullyDynamic.model := by
  decide

/-- The incremental threshold `log n / log log n` lies strictly below the fully dynamic
threshold `log n` as soon as `log n ≥ 4`. -/
theorem pt11_thresholds_ordered (k : ℕ) (hk : 4 ≤ k) :
    pt11Incremental.threshold k < pt11FullyDynamic.threshold k := by
  change k / Nat.log 2 k < k
  have hlog : 2 ≤ Nat.log 2 k := by
    have h1 : Nat.log 2 4 ≤ Nat.log 2 k := Nat.log_mono_right hk
    have h2 : Nat.log 2 4 = 2 := by
      have e4 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [e4, Nat.log_pow (by norm_num)]
    omega
  exact Nat.div_lt_self (by omega) (by omega)

/-- Concrete witness at `n = 2 ^ 20`: `4.32 ≤ log₂ 20 < 4.33` (`2 ^ 432 ≤ 20 ^ 100 < 2 ^ 433`,
written with `2 ^ 432 = (2 ^ 216) ^ 2`), so the incremental threshold `20 / log₂ 20` lies in
`[4.61, 4.63]`, against the fully dynamic threshold `20`. -/
theorem witness_pt11_threshold_n20 :
    (2 ^ 216) ^ 2 ≤ 20 ^ 100 ∧ 20 ^ 100 < (2 ^ 216) ^ 2 * 2 ∧ 461 * 433 ≤ 200000 ∧
    200000 ≤ 463 * 432 ∧ pt11FullyDynamic.threshold 20 = 20 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

/-- Concrete witness: a `B = 4`, `h = 3` tree has `4 ^ 3 = 64` macro-operations and hence
`64 · 63 / 2 = 2016` (write time, read time) pairs, each assigned to exactly one interval pair by
its lowest common ancestor; the permutation-grid reduction for dynamic connectivity uses
`4! = 24` permutations per column of a `4 × 4` grid. -/
theorem witness_lca_pairs_and_grid : 4 ^ 3 = 64 ∧ 64 * 63 / 2 = 2016 ∧ Nat.factorial 4 = 24 := by
  decide

/-- Concrete witness: shifted digit reversal for `B = 4`, `h = 3`. Macro-operation `27 = (1,2,3)₄`
updates cell `57 = (3,2,1)₄`; its query at position `c = 1` reads cell
`36 = (2,1,0)₄ = revShift 4 3 0 6`, the update cell of macro-operation `6 = (0,1,2)₄`. -/
theorem witness_revShift_base4 :
    revShift 4 3 0 27 = 57 ∧ revShift 4 3 1 27 = 36 ∧ revShift 4 3 0 6 = 36 ∧
    shiftUp 4 3 1 6 = 27 := by
  decide

/-- Concrete witness: the wrap-around rule. With `B = 4` and label digit `ρT = 1 < c = 3` the
shifted label digit is `(1 + 4 - 3) % 4 = 2 > 1` (the query lands above the update), while with
`ρT = 3 ≥ c = 1` it is `(3 + 4 - 1) % 4 = 2 < 3` (the update lands below the query). -/
theorem witness_wraparound : (1 + (4 - 3)) % 4 = 2 ∧ 1 < 2 ∧ (3 + (4 - 1)) % 4 = 2 ∧ 2 < 3 := by
  decide

/-- Concrete witness of the cheap-query threshold: at `δ = w = 64`, `B = 2 ^ 8`, `h = 1026`
(`N = 2 ^ 8208`), every query time `t_q ≤ 3` violates `δ · (h - 1) ≤ 256 · w · t_q`, so update
time must exceed `B · t_q`. -/
theorem witness_threshold_instance :
    256 * 64 * 3 < 64 * (1026 - 1) ∧ 32 * 64 * (2 ^ 8 * 3) ≤ 2 ^ 64 := by
  decide

end PNP.PD06AsymmetricBaryCellProbeCore

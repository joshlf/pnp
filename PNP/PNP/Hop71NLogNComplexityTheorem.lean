/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Hop71PartitionRefinementCore
import PNP.Hop71SmallerHalfWorklistCore

/-!
# Hopcroft (`1971`) `n log n` Complexity Theorem (`Hop71NLogNComplexityTheorem`)

This module proves the complexity results of John Hopcroft, *An `n log n` Algorithm for
Minimizing States in a Finite Automaton*, in *Theory of Machines and Computations* (Z. Kohavi &
A. Paz, eds.), Academic Press, pp. 189–196 (1971), `doi:10.1016/b978-0-12-417750-5.50022-1`, for
the worklist algorithm of `PNP.Hop71SmallerHalfWorklistCore`.

## Main Results

1. **Smaller-Half Halving Lemma (`hop71_smaller_half_halving_bound`):**
   - Once a splitter `(C, a)` with `q ∈ C` has been popped, every later worklist entry `(C', a)`
     with `q ∈ C'` satisfies `2 * |C'| ≤ |C|` (`halving_after_pop`).
   - Along every execution trace from `initState A` (for every pop order), the number of popped
     splitters `(C, a)` with `q ∈ C` satisfies `2 ^ popCount ≤ 2 * |Q|`, hence
     `popCount ≤ Nat.log 2 |Q| + 1` (`popCount_le_log`).
2. **`O(|Σ| · |Q| · log |Q|)` Work Bound (`hop71_nlogn_work_bound`):**
   - The abstract work measure `hopcroftWork` charges, for every popped splitter `(C, a)`, the
     inverse-edge scan `|δ_a⁻¹(C)|`, the splitter scan `|C|`, and one unit of pop overhead.
   - Exact double-counting identities (`splitterScanWork_eq_sum_popCount`,
     `inverseScanWork_eq_sum_popCount`) reduce the work to per-state pop counts and yield
     `hopcroftWork A trace ≤ 3 · |Σ| · |Q| · (Nat.log 2 |Q| + 1)`.
3. **Minimal DFA Compiler & Moore Contrast (`hop71_minimal_dfa_uniqueness_and_separation`):**
   - `hopcroftMinimize A` (trim, then quotient by `hopcroftRefine`) preserves the language, has
     the minimum state count among all finite DFAs for `A.lang`, and is unique up to isomorphism.
   - Moore's round-based refinement `moorePartition` is characterized exactly by bounded-length
     Nerode equivalence (`moorePartition_equiv_iff`); on the `n`-state unary chain `chainDFA`,
     Moore needs at least `n - 2` rounds of `|Q| · |Σ|` scans (`moore_chain_rounds_lower_bound`),
     whereas Hopcroft's work is `O(n log n)`; for `n ≥ 64` the separation is strict
     (`moore_quadratic_vs_hopcroft_nlogn`).
   - Kernel-checked minimal-DFA witnesses (`evenOnesDFA`, `mod3DFA`, the redundant six-state
     `redundant6DFA` collapsing to two states, and the `n = 8` chain round bound) use `decide` only.

## Scope Notes

The work measure counts abstract inverse-transition and block-split operations; it is not a
pointer-level RAM bit-complexity statement. The matching `Ω(n log n)` worst-case witnesses for
Hopcroft's algorithm (Berstel–Carton de Bruijn and Fibonacci families) are not mechanized here.
-/

namespace PNP.Hop71NLogNComplexityTheorem

open PNP.Hop71PartitionRefinementCore PNP.Hop71SmallerHalfWorklistCore

section HalvingLemma

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]

/-- Number of popped splitters `(C, a)` in `trace` whose letter is `a` and whose block contains
`q`. -/
def popCount (q : Q) (a : α) : List (Finset Q × α) → ℕ
  | [] => 0
  | p :: rest => (if p.2 = a ∧ q ∈ p.1 then 1 else 0) + popCount q a rest

/-- Every Hopcroft step preserves worklist validity (`W ⊆ P.blocks × α`). -/
theorem hopcroftStep_worklist_valid (A : HopDFA Q α) (st : HopState Q α) (C : Finset Q) (a : α) :
    ∀ p ∈ (hopcroftStep A st C a).W, p.1 ∈ (hopcroftStep A st C a).P.blocks := by
  intro ⟨B', b⟩ hp
  obtain ⟨Y, hY, hBY⟩ := Finset.mem_biUnion.mp hp
  exact (mem_refinePartition_iff st.P _ B').mpr
    ⟨Y, hY, mem_splitPieces_of_mem_updateBlockWorklist (st.P.nonempty Y hY) hBY⟩

/-- After one Hopcroft step, the block of `q` is contained in its previous block. -/
theorem hopcroftStep_blockOf_subset (A : HopDFA Q α) (st : HopState Q α) (C : Finset Q) (a : α)
    (q : Q) : (hopcroftStep A st C a).P.blockOf q ⊆ st.P.blockOf q := by
  change (refinePartition st.P (preimage A a C)).blockOf q ⊆ st.P.blockOf q
  rw [refinePartition_blockOf]
  split_ifs
  · exact Finset.inter_subset_left
  · exact Finset.sdiff_subset

/-- The per-state halving invariant with pop budget `k`: the block of `q` has
`2 ^ k · |block| ≤ 2 · |Q|`, sharpened to `≤ |Q|` while `(block, a)` is queued. -/
def HalvingInv (st : HopState Q α) (q : Q) (a : α) (k : ℕ) : Prop :=
  ((st.P.blockOf q, a) ∈ st.W → 2 ^ k * (st.P.blockOf q).card ≤ Fintype.card Q) ∧
    2 ^ k * (st.P.blockOf q).card ≤ 2 * Fintype.card Q

omit [Fintype α] in
/-- The halving invariant holds with budget `0` in every state. -/
theorem halvingInv_zero (st : HopState Q α) (q : Q) (a : α) : HalvingInv st q a 0 := by
  have h : (st.P.blockOf q).card ≤ Fintype.card Q := Finset.card_le_univ _
  refine ⟨fun _ => ?_, ?_⟩ <;> simp only [pow_zero, one_mul] <;> omega

/-- One Hopcroft step preserves the halving invariant, charging one unit of budget exactly when
the popped splitter is `(blockOf q, a)`. -/
theorem halvingInv_step (A : HopDFA Q α) (st : HopState Q α)
    (hvalid : ∀ p ∈ st.W, p.1 ∈ st.P.blocks) {C : Finset Q} {a₀ : α} (hmem : (C, a₀) ∈ st.W)
    (q : Q) (a : α) (k : ℕ) (hinv : HalvingInv st q a k) :
    HalvingInv (hopcroftStep A st C a₀) q a (k + if a₀ = a ∧ q ∈ C then 1 else 0) := by
  have hsub : (hopcroftStep A st C a₀).P.blockOf q ⊆ st.P.blockOf q :=
    hopcroftStep_blockOf_subset A st C a₀ q
  have hcard : ((hopcroftStep A st C a₀).P.blockOf q).card ≤ (st.P.blockOf q).card :=
    Finset.card_le_card hsub
  obtain ⟨hinW, hall⟩ := hinv
  split_ifs with hpop
  · obtain ⟨rfl, hqC⟩ := hpop
    have hCB : C = st.P.blockOf q := (st.P.blockOf_eq_of_mem (hvalid (C, a₀) hmem) hqC).symm
    have hBW : (st.P.blockOf q, a₀) ∈ st.W := hCB ▸ hmem
    have hbound : 2 ^ k * (st.P.blockOf q).card ≤ Fintype.card Q := hinW hBW
    have hnot : (st.P.blockOf q, a₀) ∉ st.W.erase (C, a₀) := by
      rw [← hCB]
      exact Finset.notMem_erase _ _
    refine ⟨fun hin => ?_, ?_⟩
    · have hhalf : 2 * ((hopcroftStep A st C a₀).P.blockOf q).card ≤ (st.P.blockOf q).card :=
        two_mul_card_le_of_fresh_enqueue A st C a₀ a₀ q hnot hin
      calc 2 ^ (k + 1) * ((hopcroftStep A st C a₀).P.blockOf q).card
          = 2 ^ k * (2 * ((hopcroftStep A st C a₀).P.blockOf q).card) := by ring
        _ ≤ 2 ^ k * (st.P.blockOf q).card := Nat.mul_le_mul_left _ hhalf
        _ ≤ Fintype.card Q := hbound
    · calc 2 ^ (k + 1) * ((hopcroftStep A st C a₀).P.blockOf q).card
          = 2 * (2 ^ k * ((hopcroftStep A st C a₀).P.blockOf q).card) := by ring
        _ ≤ 2 * (2 ^ k * (st.P.blockOf q).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard)
        _ ≤ 2 * Fintype.card Q := Nat.mul_le_mul_left _ hbound
  · rw [Nat.add_zero]
    refine ⟨fun hin => ?_, ?_⟩
    · by_cases hold : (st.P.blockOf q, a) ∈ st.W.erase (C, a₀)
      · calc 2 ^ k * ((hopcroftStep A st C a₀).P.blockOf q).card
            ≤ 2 ^ k * (st.P.blockOf q).card := Nat.mul_le_mul_left _ hcard
          _ ≤ Fintype.card Q := hinW (Finset.mem_of_mem_erase hold)
      · have hhalf : 2 * ((hopcroftStep A st C a₀).P.blockOf q).card ≤ (st.P.blockOf q).card :=
          two_mul_card_le_of_fresh_enqueue A st C a₀ a q hold hin
        have h2 : 2 * (2 ^ k * ((hopcroftStep A st C a₀).P.blockOf q).card) ≤
            2 * Fintype.card Q :=
          calc 2 * (2 ^ k * ((hopcroftStep A st C a₀).P.blockOf q).card)
              = 2 ^ k * (2 * ((hopcroftStep A st C a₀).P.blockOf q).card) := by ring
            _ ≤ 2 ^ k * (st.P.blockOf q).card := Nat.mul_le_mul_left _ hhalf
            _ ≤ 2 * Fintype.card Q := hall
        omega
    · calc 2 ^ k * ((hopcroftStep A st C a₀).P.blockOf q).card
          ≤ 2 ^ k * (st.P.blockOf q).card := Nat.mul_le_mul_left _ hcard
        _ ≤ 2 * Fintype.card Q := hall

/-- The halving invariant propagates along every execution trace, charging `popCount q a trace`
units of budget. -/
theorem halvingInv_of_run {A : HopDFA Q α} {st st_f : HopState Q α}
    {trace : List (Finset Q × α)} (hrun : HopRun A st st_f trace)
    (hvalid : ∀ p ∈ st.W, p.1 ∈ st.P.blocks) (q : Q) (a : α) :
    ∀ k, HalvingInv st q a k → HalvingInv st_f q a (k + popCount q a trace) := by
  induction hrun with
  | nil => intro k hk; simpa [popCount] using hk
  | @cons st₀ _ C a₀ rest hmem _ ih =>
      intro k hk
      have hstep := halvingInv_step A st₀ hvalid hmem q a k hk
      have hrest := ih (hopcroftStep_worklist_valid A st₀ C a₀) _ hstep
      simpa only [popCount, Nat.add_assoc] using hrest

/-- **Per-state pop-count bound:** along every trace from `initState A`, `2 ^ popCount ≤ 2|Q|`. -/
theorem two_pow_popCount_le {A : HopDFA Q α} {st_f : HopState Q α}
    {trace : List (Finset Q × α)} (hrun : HopRun A (initState A) st_f trace) (q : Q) (a : α) :
    2 ^ popCount q a trace ≤ 2 * Fintype.card Q := by
  have h := halvingInv_of_run hrun (hopcroftInvariant_init A).worklist_valid q a 0
    (halvingInv_zero _ q a)
  rw [Nat.zero_add] at h
  have hpos : 1 ≤ (st_f.P.blockOf q).card := Finset.card_pos.mpr (st_f.P.blockOf_nonempty q)
  calc 2 ^ popCount q a trace = 2 ^ popCount q a trace * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ popCount q a trace * (st_f.P.blockOf q).card := Nat.mul_le_mul_left _ hpos
    _ ≤ 2 * Fintype.card Q := h.2

/-- **Logarithmic pop-count bound:** every state `q` lies in at most `⌊log₂ |Q|⌋ + 1` popped
splitters for each letter `a`. -/
theorem popCount_le_log {A : HopDFA Q α} {st_f : HopState Q α}
    {trace : List (Finset Q × α)} (hrun : HopRun A (initState A) st_f trace) (q : Q) (a : α) :
    popCount q a trace ≤ Nat.log 2 (Fintype.card Q) + 1 := by
  have : Nonempty Q := ⟨q⟩
  have hQ : Fintype.card Q ≠ 0 := Fintype.card_ne_zero
  have h := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (two_pow_popCount_le hrun q a)
  rwa [Nat.mul_comm, Nat.log_mul_base (by norm_num) hQ] at h

/-- The post-pop halving invariant (`blockOf q ⊆ C`, and any queued `(blockOf q, a)` has at most
half the size of `C`) is preserved along every execution trace. -/
theorem halving_preserved {A : HopDFA Q α} {s₁ s₂ : HopState Q α}
    {trace : List (Finset Q × α)} (hrun : HopRun A s₁ s₂ trace) (C : Finset Q) (q : Q) (a : α)
    (h : s₁.P.blockOf q ⊆ C ∧ ((s₁.P.blockOf q, a) ∈ s₁.W → 2 * (s₁.P.blockOf q).card ≤ C.card)) :
    s₂.P.blockOf q ⊆ C ∧ ((s₂.P.blockOf q, a) ∈ s₂.W → 2 * (s₂.P.blockOf q).card ≤ C.card) := by
  induction hrun with
  | nil => exact h
  | @cons st₀ _ C₀ a₀ _ _ _ ih =>
      apply ih
      obtain ⟨hsub0, hW0⟩ := h
      have hsub : (hopcroftStep A st₀ C₀ a₀).P.blockOf q ⊆ st₀.P.blockOf q :=
        hopcroftStep_blockOf_subset A st₀ C₀ a₀ q
      refine ⟨hsub.trans hsub0, fun hin => ?_⟩
      have h2 : ((hopcroftStep A st₀ C₀ a₀).P.blockOf q).card ≤ (st₀.P.blockOf q).card :=
        Finset.card_le_card hsub
      by_cases hold : (st₀.P.blockOf q, a) ∈ st₀.W.erase (C₀, a₀)
      · have h1 := hW0 (Finset.mem_of_mem_erase hold)
        omega
      · have h1 : 2 * ((hopcroftStep A st₀ C₀ a₀).P.blockOf q).card ≤ (st₀.P.blockOf q).card :=
          two_mul_card_le_of_fresh_enqueue A st₀ C₀ a₀ a q hold hin
        have h3 : (st₀.P.blockOf q).card ≤ C.card := Finset.card_le_card hsub0
        omega

/-- **Smaller-half halving after a pop:** once `(C, a)` with `q ∈ C` is popped, every later state
keeps `blockOf q ⊆ C`, and any later queued `(blockOf q, a)` has at most half the size of `C`. -/
theorem halving_after_pop (A : HopDFA Q α) (st : HopState Q α)
    (hvalid : ∀ p ∈ st.W, p.1 ∈ st.P.blocks) {C : Finset Q} {a : α} (hmem : (C, a) ∈ st.W)
    {q : Q} (hq : q ∈ C) {st₂ : HopState Q α} {mid : List (Finset Q × α)}
    (hrun : HopRun A (hopcroftStep A st C a) st₂ mid) :
    st₂.P.blockOf q ⊆ C ∧ ((st₂.P.blockOf q, a) ∈ st₂.W → 2 * (st₂.P.blockOf q).card ≤ C.card) := by
  have hCB : st.P.blockOf q = C := st.P.blockOf_eq_of_mem (hvalid (C, a) hmem) hq
  apply halving_preserved hrun C q a
  have hsub : (hopcroftStep A st C a).P.blockOf q ⊆ st.P.blockOf q :=
    hopcroftStep_blockOf_subset A st C a q
  rw [hCB] at hsub
  refine ⟨hsub, fun hin => ?_⟩
  have hnot : (st.P.blockOf q, a) ∉ st.W.erase (C, a) := by
    rw [hCB]
    exact Finset.notMem_erase _ _
  have h : 2 * ((hopcroftStep A st C a).P.blockOf q).card ≤ (st.P.blockOf q).card :=
    two_mul_card_le_of_fresh_enqueue A st C a a q hnot hin
  rwa [hCB] at h

/-- **Flagship Theorem 1 (`hop71_smaller_half_halving_bound`):** the Smaller-Half Halving Lemma.
(1) Any splitter `(C', a)` containing `q` that is queued after `(C, a) ∋ q` was popped has
`2 · |C'| ≤ |C|`; (2) along every trace from `initState A`, each state `q` appears in at most
`⌊log₂ |Q|⌋ + 1` popped splitters per letter `a`. -/
theorem hop71_smaller_half_halving_bound (A : HopDFA Q α) :
    (∀ (st : HopState Q α), (∀ p ∈ st.W, p.1 ∈ st.P.blocks) →
      ∀ (C : Finset Q) (a : α) (q : Q), (C, a) ∈ st.W → q ∈ C →
      ∀ (st₂ : HopState Q α) (mid : List (Finset Q × α)),
        HopRun A (hopcroftStep A st C a) st₂ mid →
        ∀ C' : Finset Q, (C', a) ∈ st₂.W → q ∈ C' → 2 * C'.card ≤ C.card) ∧
    (∀ (st_f : HopState Q α) (trace : List (Finset Q × α)),
      HopRun A (initState A) st_f trace →
      ∀ (q : Q) (a : α), 2 ^ popCount q a trace ≤ 2 * Fintype.card Q ∧
        popCount q a trace ≤ Nat.log 2 (Fintype.card Q) + 1) := by
  refine ⟨?_, fun st_f trace hrun q a => ⟨two_pow_popCount_le hrun q a, popCount_le_log hrun q a⟩⟩
  intro st hvalid C a q hmem hq st₂ mid hrun C' hmem' hq'
  have hvalid₂ := hrun.worklist_valid (hopcroftStep_worklist_valid A st C a)
  have hC' : st₂.P.blockOf q = C' := st₂.P.blockOf_eq_of_mem (hvalid₂ (C', a) hmem') hq'
  have h := (halving_after_pop A st hvalid hmem hq hrun).2 (hC' ▸ hmem')
  rwa [hC'] at h

end HalvingLemma

section WorkBound

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]

/-- Total splitter-scan work `∑_{(C, a) popped} |C|`. -/
def splitterScanWork : List (Finset Q × α) → ℕ
  | [] => 0
  | p :: rest => p.1.card + splitterScanWork rest

/-- Total inverse-edge scan work `∑_{(C, a) popped} |δ_a⁻¹(C)|`. -/
def inverseScanWork (A : HopDFA Q α) : List (Finset Q × α) → ℕ
  | [] => 0
  | p :: rest => (preimage A p.2 p.1).card + inverseScanWork A rest

/-- Abstract work of a Hopcroft trace: inverse-edge scans, splitter scans, and one unit of
pop overhead per popped splitter. -/
def hopcroftWork (A : HopDFA Q α) (trace : List (Finset Q × α)) : ℕ :=
  inverseScanWork A trace + splitterScanWork trace + trace.length

omit [Fintype Q] [Fintype α] in
/-- Summing the indicator of `p.2 = a ∧ q ∈ p.1` over all letters collapses to `q ∈ p.1`. -/
theorem sum_letters_indicator (p : Finset Q × α) (q : Q) [Fintype α] :
    (∑ a : α, if p.2 = a ∧ q ∈ p.1 then 1 else 0) = if q ∈ p.1 then 1 else 0 := by
  simp only [ite_and]
  rw [Finset.sum_ite_eq]
  simp

/-- Double counting: splitter-scan work equals the sum of all per-state pop counts. -/
theorem splitterScanWork_eq_sum_popCount (trace : List (Finset Q × α)) :
    splitterScanWork trace = ∑ q : Q, ∑ a : α, popCount q a trace := by
  induction trace with
  | nil => simp [splitterScanWork, popCount]
  | cons p rest ih =>
      simp only [splitterScanWork, popCount, Finset.sum_add_distrib, ← ih,
        sum_letters_indicator]
      congr 1
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]

/-- Double counting: inverse-edge scan work equals the sum of pop counts at transition targets. -/
theorem inverseScanWork_eq_sum_popCount (A : HopDFA Q α) (trace : List (Finset Q × α)) :
    inverseScanWork A trace = ∑ q : Q, ∑ b : α, popCount (A.step q b) b trace := by
  induction trace with
  | nil => simp [inverseScanWork, popCount]
  | cons p rest ih =>
      simp only [inverseScanWork, popCount, Finset.sum_add_distrib, ← ih]
      congr 1
      have h : ∀ q : Q, (∑ b : α, if p.2 = b ∧ A.step q b ∈ p.1 then 1 else 0) =
          if A.step q p.2 ∈ p.1 then 1 else 0 := by
        intro q
        simp only [ite_and]
        rw [Finset.sum_ite_eq]
        simp
      rw [Finset.sum_congr rfl (fun q _ => h q), preimage, Finset.card_filter]

omit [DecidableEq Q] [DecidableEq α] in
/-- Summing a per-state, per-letter bound `L` over all states and letters. -/
theorem sum_sum_le_of_le (f : Q → α → ℕ) (L : ℕ) (h : ∀ q a, f q a ≤ L) :
    ∑ q : Q, ∑ a : α, f q a ≤ Fintype.card α * Fintype.card Q * L := by
  calc ∑ q : Q, ∑ a : α, f q a ≤ ∑ _q : Q, ∑ _a : α, L :=
        Finset.sum_le_sum (fun q _ => Finset.sum_le_sum (fun a _ => h q a))
    _ = Fintype.card α * Fintype.card Q * L := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        push_cast
        ring

/-- Splitter-scan work along any trace from `initState A` is `≤ |Σ| · |Q| · (log₂ |Q| + 1)`. -/
theorem splitterScanWork_le {A : HopDFA Q α} {st_f : HopState Q α}
    {trace : List (Finset Q × α)} (hrun : HopRun A (initState A) st_f trace) :
    splitterScanWork trace ≤
      Fintype.card α * Fintype.card Q * (Nat.log 2 (Fintype.card Q) + 1) := by
  rw [splitterScanWork_eq_sum_popCount]
  exact sum_sum_le_of_le _ _ (fun q a => popCount_le_log hrun q a)

/-- Inverse-edge scan work along any trace from `initState A` is
`≤ |Σ| · |Q| · (log₂ |Q| + 1)`. -/
theorem inverseScanWork_le {A : HopDFA Q α} {st_f : HopState Q α}
    {trace : List (Finset Q × α)} (hrun : HopRun A (initState A) st_f trace) :
    inverseScanWork A trace ≤
      Fintype.card α * Fintype.card Q * (Nat.log 2 (Fintype.card Q) + 1) := by
  rw [inverseScanWork_eq_sum_popCount]
  exact sum_sum_le_of_le _ _ (fun q b => popCount_le_log hrun (A.step q b) b)

/-- **Flagship Theorem 2 (`hop71_nlogn_work_bound`):** every execution trace of Hopcroft's
smaller-half worklist algorithm from `initState A` (for every pop order) has abstract work
`hopcroftWork ≤ 3 · |Σ| · |Q| · (⌊log₂ |Q|⌋ + 1)`. -/
theorem hop71_nlogn_work_bound {A : HopDFA Q α} {st_f : HopState Q α}
    {trace : List (Finset Q × α)} (hrun : HopRun A (initState A) st_f trace) :
    hopcroftWork A trace ≤
      3 * Fintype.card α * Fintype.card Q * (Nat.log 2 (Fintype.card Q) + 1) := by
  have h1 := inverseScanWork_le hrun
  have h2 := splitterScanWork_le hrun
  have h3 : trace.length ≤ Fintype.card α * Fintype.card Q * (Nat.log 2 (Fintype.card Q) + 1) :=
    hrun.length_le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  unfold hopcroftWork
  calc inverseScanWork A trace + splitterScanWork trace + trace.length
      ≤ Fintype.card α * Fintype.card Q * (Nat.log 2 (Fintype.card Q) + 1) * 3 := by omega
    _ = 3 * Fintype.card α * Fintype.card Q * (Nat.log 2 (Fintype.card Q) + 1) := by ring

/-- The canonical loop `hopcroftLoop A` satisfies the `n log n` work bound. -/
theorem hopcroftLoop_work_bound (A : HopDFA Q α) :
    hopcroftWork A (hopcroftLoop A).2 ≤
      3 * Fintype.card α * Fintype.card Q * (Nat.log 2 (Fintype.card Q) + 1) :=
  hop71_nlogn_work_bound (hopcroftLoop_run A).1

end WorkBound

section MinimalCompiler

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- Quotienting by a stable refinement equal to the Nerode partition leaves no two distinct
Nerode-equivalent states. -/
theorem quotientDFA_reduced_of_eq_nerode {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : HopDFA Q α) (P : FinPartition Q) (hAcc : Refines P (acceptPartition A))
    (hStab : IsStable P A) (hP : P = nerodePartition A) :
    ∀ b₁ b₂, nerodeEquiv (quotientDFA A P hAcc hStab) b₁ b₂ → b₁ = b₂ := by
  intro b₁ b₂ heq
  obtain ⟨q₁, rfl⟩ := quotientHom_surjective A P hAcc hStab b₁
  obtain ⟨q₂, rfl⟩ := quotientHom_surjective A P hAcc hStab b₂
  have hner : nerodeEquiv A q₁ q₂ := fun w =>
    ((quotientHom A P hAcc hStab).acceptsFrom_iff q₁ w).symm.trans
      ((heq w).trans ((quotientHom A P hAcc hStab).acceptsFrom_iff q₂ w))
  have hPeq : P.Equiv q₁ q₂ := by
    subst hP
    exact (nerodePartition_equiv_iff A q₁ q₂).mpr hner
  exact Subtype.ext hPeq

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- State type of Hopcroft's minimal DFA: blocks of `hopcroftRefine A.trim`. -/
abbrev HopMinState (A : HopDFA Q α) : Type _ :=
  {B : Finset {q : Q // q ∈ A.reachableStates} // B ∈ (hopcroftRefine A.trim).blocks}

/-- **Hopcroft's minimal DFA compiler:** trim `A` to its reachable states, run Hopcroft's
smaller-half worklist refinement, and quotient by the resulting partition. -/
noncomputable def hopcroftMinimize (A : HopDFA Q α) : HopDFA (HopMinState A) α :=
  quotientDFA A.trim (hopcroftRefine A.trim)
    (hopcroftRefine_refines_accept A.trim) (hopcroftRefine_isStable A.trim)

/-- `hopcroftMinimize A` recognizes exactly `A.lang`. -/
theorem hopcroftMinimize_lang (A : HopDFA Q α) : (hopcroftMinimize A).lang = A.lang := by
  unfold hopcroftMinimize
  rw [quotientDFA_lang, A.trim_lang]

/-- `hopcroftMinimize A` is trim. -/
theorem hopcroftMinimize_isTrim (A : HopDFA Q α) : (hopcroftMinimize A).IsTrim :=
  quotientDFA_isTrim _ _ _ _ A.trim_isTrim

/-- `hopcroftMinimize A` has no two distinct Nerode-equivalent states. -/
theorem hopcroftMinimize_reduced (A : HopDFA Q α) :
    ∀ x y, nerodeEquiv (hopcroftMinimize A) x y → x = y :=
  quotientDFA_reduced_of_eq_nerode _ _ _ _ (hopcroft_returns_nerode_partition A.trim)

/-- **Exact minimality:** every finite DFA recognizing `A.lang` has at least as many states as
`hopcroftMinimize A`. -/
theorem hopcroftMinimize_card_le {Q' : Type*} [Fintype Q'] (A : HopDFA Q α) (B : HopDFA Q' α)
    (hlang : B.lang = A.lang) : Fintype.card (HopMinState A) ≤ Fintype.card Q' :=
  trim_reduced_card_le (hopcroftMinimize A) B (hopcroftMinimize_isTrim A)
    (hopcroftMinimize_reduced A) (hlang.trans (hopcroftMinimize_lang A).symm)

/-- **Uniqueness up to isomorphism:** every finite DFA recognizing `A.lang` with at most
`|HopMinState A|` states is isomorphic to `hopcroftMinimize A`. -/
theorem hopcroftMinimize_unique_iso {Q' : Type*} [Fintype Q'] (A : HopDFA Q α) (B : HopDFA Q' α)
    (hlang : B.lang = A.lang) (hcard : Fintype.card Q' ≤ Fintype.card (HopMinState A)) :
    Nonempty (DFAIso (hopcroftMinimize A) B) :=
  trim_reduced_unique_iso (hopcroftMinimize A) B (hopcroftMinimize_isTrim A)
    (hopcroftMinimize_reduced A) (hlang.trans (hopcroftMinimize_lang A).symm) hcard

/-- `hopcroftMinimize A` never has more states than `A`. -/
theorem hopcroftMinimize_card_le_self (A : HopDFA Q α) :
    Fintype.card (HopMinState A) ≤ Fintype.card Q :=
  calc Fintype.card (HopMinState A)
      = (hopcroftRefine A.trim).blocks.card := Fintype.card_coe _
    _ ≤ Fintype.card {q : Q // q ∈ A.reachableStates} := (hopcroftRefine A.trim).card_blocks_le
    _ ≤ Fintype.card Q := A.trim_card_le

/-- `hopcroftMinimize A` is isomorphic to the canonical Myhill–Nerode minimal DFA `minimalDFA A`. -/
theorem hopcroftMinimize_iso_minimalDFA (A : HopDFA Q α) :
    Nonempty (DFAIso (hopcroftMinimize A) (minimalDFA A)) :=
  hopcroftMinimize_unique_iso A (minimalDFA A) (minimalDFA_lang A)
    (minimalDFA_card_le A (hopcroftMinimize A) (hopcroftMinimize_lang A))

omit [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] in
/-- A DFA whose every state is reached by a given word is trim. -/
theorem isTrim_of_reachWords (M : HopDFA Q α) (f : Q → List α) (hf : ∀ q, M.eval (f q) = q) :
    M.IsTrim :=
  fun q => ⟨f q, hf q⟩

omit [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] in
/-- A DFA in which every pair of states agreeing on a finite list of test words is equal has no
two distinct Nerode-equivalent states. -/
theorem reduced_of_testWords (M : HopDFA Q α) (ws : List (List α))
    (h : ∀ x y, (∀ w ∈ ws, M.accept (M.evalFrom x w) = M.accept (M.evalFrom y w)) → x = y) :
    ∀ x y, nerodeEquiv M x y → x = y :=
  fun x y hner => h x y (fun w _ => Bool.eq_iff_iff.mpr (hner w))

/-- A trim reduced DFA already has the minimum number of states: Hopcroft's minimal DFA has
exactly `|Q|` states. -/
theorem card_hopMinState_of_trim_reduced (M : HopDFA Q α) (htrim : M.IsTrim)
    (hred : ∀ x y, nerodeEquiv M x y → x = y) :
    Fintype.card (HopMinState M) = Fintype.card Q :=
  le_antisymm (hopcroftMinimize_card_le_self M)
    (trim_reduced_card_le M (hopcroftMinimize M) htrim hred (hopcroftMinimize_lang M))

end MinimalCompiler

section MooreContrast

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Fintype α]

/-- One Moore round: two states stay together iff they are together and all their successors are
together. -/
def mooreRel (A : HopDFA Q α) (P : FinPartition Q) (q₁ q₂ : Q) : Prop :=
  P.Equiv q₁ q₂ ∧ ∀ a : α, P.Equiv (A.step q₁ a) (A.step q₂ a)

instance mooreRel_decidable (A : HopDFA Q α) (P : FinPartition Q) :
    DecidableRel (mooreRel A P) :=
  fun q₁ q₂ => inferInstanceAs
    (Decidable (P.Equiv q₁ q₂ ∧ ∀ a : α, P.Equiv (A.step q₁ a) (A.step q₂ a)))

omit [Fintype α] in
/-- `mooreRel A P` is an equivalence relation. -/
theorem mooreRel_equivalence (A : HopDFA Q α) (P : FinPartition Q) :
    Equivalence (mooreRel A P) where
  refl _ := ⟨rfl, fun _ => rfl⟩
  symm h := ⟨h.1.symm, fun a => (h.2 a).symm⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, fun a => (h₁.2 a).trans (h₂.2 a)⟩

/-- One full Moore refinement round. -/
def mooreRefine (A : HopDFA Q α) (P : FinPartition Q) : FinPartition Q :=
  FinPartition.ofEquiv (mooreRel A P) (mooreRel_equivalence A P)

/-- Moore's partition after `k` refinement rounds starting from `acceptPartition A`. -/
def moorePartition (A : HopDFA Q α) : ℕ → FinPartition Q
  | 0 => acceptPartition A
  | k + 1 => mooreRefine A (moorePartition A k)

/-- Bounded-length Nerode equivalence: agreement on all words of length at most `k`. -/
def boundedEquiv (A : HopDFA Q α) (k : ℕ) (q₁ q₂ : Q) : Prop :=
  ∀ w : List α, w.length ≤ k → (A.acceptsFrom q₁ w ↔ A.acceptsFrom q₂ w)

/-- **Moore characterization:** after `k` rounds, Moore's partition is exactly bounded-length
Nerode equivalence for words of length `≤ k`. -/
theorem moorePartition_equiv_iff (A : HopDFA Q α) (k : ℕ) (q₁ q₂ : Q) :
    (moorePartition A k).Equiv q₁ q₂ ↔ boundedEquiv A k q₁ q₂ := by
  induction k generalizing q₁ q₂ with
  | zero =>
      change (acceptPartition A).Equiv q₁ q₂ ↔ _
      rw [acceptPartition_equiv_iff]
      constructor
      · intro h w hw
        rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)]
        exact Bool.eq_iff_iff.mp h
      · intro h
        exact Bool.eq_iff_iff.mpr (h [] le_rfl)
  | succ k ih =>
      change (mooreRefine A (moorePartition A k)).Equiv q₁ q₂ ↔ _
      unfold mooreRefine
      rw [FinPartition.ofEquiv_equiv_iff]
      unfold mooreRel
      simp only [ih]
      constructor
      · rintro ⟨h0, hs⟩ w hw
        cases w with
        | nil => exact h0 [] (Nat.zero_le _)
        | cons a w =>
            simp only [List.length_cons] at hw
            exact hs a w (by omega)
      · intro h
        refine ⟨fun w hw => h w (by omega), fun a w hw => ?_⟩
        exact h (a :: w) (by simp only [List.length_cons]; omega)

/-- Abstract cost of `k` Moore rounds: each round inspects every state-letter pair. -/
def mooreWork (_A : HopDFA Q α) (k : ℕ) : ℕ :=
  k * (Fintype.card Q * Fintype.card α)

/-- The unary chain DFA on `m + 1` states `0 → 1 → ⋯ → m ⟲`, accepting only `m`. -/
def chainDFA (m : ℕ) : HopDFA (Fin (m + 1)) Unit where
  start := 0
  step i _ := ⟨min (i.val + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  accept i := decide (i.val = m)

/-- Evaluation in `chainDFA m` advances by the word length, saturating at `m`. -/
theorem chainDFA_evalFrom_val (m : ℕ) (i : Fin (m + 1)) (w : List Unit) :
    ((chainDFA m).evalFrom i w).val = min (i.val + w.length) m := by
  induction w generalizing i with
  | nil =>
      simp only [HopDFA.evalFrom_nil, List.length_nil, Nat.add_zero]
      exact (min_eq_left (Nat.le_of_lt_succ i.isLt)).symm
  | cons a w ih =>
      rw [HopDFA.evalFrom_cons, ih]
      change min (min (i.val + 1) m + w.length) m = min (i.val + (w.length + 1)) m
      simp only [Nat.min_def]
      split_ifs <;> omega

/-- State `i` of `chainDFA m` accepts `w` iff `m ≤ i + |w|`. -/
theorem chainDFA_acceptsFrom_iff (m : ℕ) (i : Fin (m + 1)) (w : List Unit) :
    (chainDFA m).acceptsFrom i w ↔ m ≤ i.val + w.length := by
  unfold HopDFA.acceptsFrom
  change decide (((chainDFA m).evalFrom i w).val = m) = true ↔ _
  rw [decide_eq_true_iff, chainDFA_evalFrom_val]
  simp only [Nat.min_def]
  split_ifs <;> omega

/-- States `0` and `1` of `chainDFA m` are not Nerode-equivalent (for `m ≥ 1`). -/
theorem chainDFA_zero_one_not_nerode (m : ℕ) (hm : 1 ≤ m) :
    ¬ nerodeEquiv (chainDFA m) 0 ⟨1, by omega⟩ := by
  intro h
  have h1 := h (List.replicate (m - 1) ())
  rw [chainDFA_acceptsFrom_iff, chainDFA_acceptsFrom_iff, List.length_replicate] at h1
  simp only [Fin.val_zero] at h1
  omega

/-- States `0` and `1` of `chainDFA m` agree on all words of length `≤ m - 2` (for `m ≥ 2`). -/
theorem chainDFA_zero_one_boundedEquiv (m : ℕ) (hm : 2 ≤ m) :
    boundedEquiv (chainDFA m) (m - 2) 0 ⟨1, by omega⟩ := by
  intro w hw
  rw [chainDFA_acceptsFrom_iff, chainDFA_acceptsFrom_iff]
  change m ≤ 0 + w.length ↔ m ≤ 1 + w.length
  constructor <;> intro h <;> omega

/-- **Moore round lower bound on the chain:** for `m ≥ 2`, the first `m - 1` Moore partitions
(rounds `0, …, m - 2`) all differ from the Nerode partition of `chainDFA m`. -/
theorem moore_chain_rounds_lower_bound (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : k ≤ m - 2) :
    moorePartition (chainDFA m) k ≠ nerodePartition (chainDFA m) := by
  intro heq
  have hb : boundedEquiv (chainDFA m) k 0 ⟨1, by omega⟩ :=
    fun w hw => chainDFA_zero_one_boundedEquiv m (by omega) w (le_trans hw hk)
  have hmoore := (moorePartition_equiv_iff _ k _ _).mpr hb
  rw [heq, nerodePartition_equiv_iff] at hmoore
  exact chainDFA_zero_one_not_nerode m (by omega) hmoore

/-- Moore reaches the Nerode partition of `chainDFA m` only after at least `m - 1` rounds, i.e.
after `≥ (n - 2) · n` state-letter scans on the `n = m + 1` state chain. -/
theorem moore_chain_work_lower_bound (m : ℕ) (hm : 2 ≤ m) (k : ℕ)
    (hk : moorePartition (chainDFA m) k = nerodePartition (chainDFA m)) :
    (m - 1) * (m + 1) ≤ mooreWork (chainDFA m) k := by
  have hk' : m - 1 ≤ k := by
    by_contra hlt
    exact moore_chain_rounds_lower_bound m hm k (by omega) hk
  unfold mooreWork
  simp only [Fintype.card_fin, Fintype.card_unit, Nat.mul_one]
  exact Nat.mul_le_mul_right _ hk'

/-- Elementary growth fact: `3L + 6 ≤ 2 ^ L` for all `L ≥ 6`. -/
theorem three_mul_add_six_le_two_pow (L : ℕ) (hL : 6 ≤ L) : 3 * L + 6 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L _ ih =>
      rw [pow_succ]
      omega

/-- For `n ≥ 64`, `3 · n · (log₂ n + 1) < (n - 2) · n`. -/
theorem nlogn_lt_quadratic (m : ℕ) (hm : 63 ≤ m) :
    3 * (m + 1) * (Nat.log 2 (m + 1) + 1) < (m - 1) * (m + 1) := by
  set L := Nat.log 2 (m + 1)
  have hpow : 2 ^ L ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
  have hL : 6 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hgrow := three_mul_add_six_le_two_pow L hL
  have hlt : 3 * (L + 1) < m - 1 := by omega
  calc 3 * (m + 1) * (L + 1) = 3 * (L + 1) * (m + 1) := by ring
    _ < (m - 1) * (m + 1) := Nat.mul_lt_mul_of_pos_right hlt (by omega)

/-- **Sharpness contrast (`moore_quadratic_vs_hopcroft_nlogn`):** on the `n = m + 1` state unary
chain, Moore's round-based refinement needs `≥ (n - 2) · n` scans before reaching the Nerode
partition, while every Hopcroft trace costs `≤ 3 · n · (log₂ n + 1)`; for `n ≥ 64` the
Hopcroft bound is strictly below Moore's lower bound. -/
theorem moore_quadratic_vs_hopcroft_nlogn (m : ℕ) (hm : 63 ≤ m) :
    (∀ k, moorePartition (chainDFA m) k = nerodePartition (chainDFA m) →
      (m - 1) * (m + 1) ≤ mooreWork (chainDFA m) k) ∧
    (∀ (st_f : HopState (Fin (m + 1)) Unit) (trace : List (Finset (Fin (m + 1)) × Unit)),
      HopRun (chainDFA m) (initState (chainDFA m)) st_f trace →
      hopcroftWork (chainDFA m) trace ≤ 3 * (m + 1) * (Nat.log 2 (m + 1) + 1)) ∧
    3 * (m + 1) * (Nat.log 2 (m + 1) + 1) < (m - 1) * (m + 1) := by
  refine ⟨fun k hk => moore_chain_work_lower_bound m (by omega) k hk, fun st_f trace hrun => ?_,
    nlogn_lt_quadratic m hm⟩
  have h := hop71_nlogn_work_bound hrun
  simpa only [Fintype.card_fin, Fintype.card_unit, Nat.mul_one] using h

end MooreContrast

section Witnesses

/-- Two-state DFA over `Bool` accepting words with an even number of `true` letters. -/
def evenOnesDFA : HopDFA (Fin 2) Bool where
  start := 0
  step q b := if b then ⟨(q.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ else q
  accept q := decide (q.val = 0)

/-- Three-state DFA reading binary numerals (most significant bit first), accepting multiples
of `3`. -/
def mod3DFA : HopDFA (Fin 3) Bool where
  start := 0
  step q b := ⟨(2 * q.val + if b then 1 else 0) % 3, Nat.mod_lt _ (by decide)⟩
  accept q := decide (q.val = 0)

/-- Redundant six-state DFA counting `true` letters modulo `6` and accepting even counts. -/
def redundant6DFA : HopDFA (Fin 6) Bool where
  start := 0
  step q b := if b then ⟨(q.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ else q
  accept q := decide (q.val % 2 = 0)

/-- The parity homomorphism collapsing `redundant6DFA` onto `evenOnesDFA`. -/
def redundant6ToEvenOnes : DFAHom redundant6DFA evenOnesDFA where
  toFun q := ⟨q.val % 2, Nat.mod_lt _ (by decide)⟩
  map_start := by decide
  map_step := by decide
  map_accept := by decide

/-- `evenOnesDFA` is trim. -/
theorem evenOnesDFA_isTrim : evenOnesDFA.IsTrim :=
  isTrim_of_reachWords evenOnesDFA (fun q => if q.val = 0 then [] else [true]) (by decide)

/-- `evenOnesDFA` has no two distinct Nerode-equivalent states. -/
theorem evenOnesDFA_reduced : ∀ x y, nerodeEquiv evenOnesDFA x y → x = y :=
  reduced_of_testWords evenOnesDFA [[]] (by decide)

/-- `mod3DFA` is trim. -/
theorem mod3DFA_isTrim : mod3DFA.IsTrim :=
  isTrim_of_reachWords mod3DFA
    (fun q => if q.val = 0 then [] else if q.val = 1 then [true] else [true, false]) (by decide)

/-- `mod3DFA` has no two distinct Nerode-equivalent states. -/
theorem mod3DFA_reduced : ∀ x y, nerodeEquiv mod3DFA x y → x = y :=
  reduced_of_testWords mod3DFA [[], [true]] (by decide)

/-- Hopcroft's minimal DFA for `EVEN_ONES` has exactly `2` states. -/
theorem evenOnes_minimal_card : Fintype.card (HopMinState evenOnesDFA) = 2 :=
  card_hopMinState_of_trim_reduced evenOnesDFA evenOnesDFA_isTrim evenOnesDFA_reduced

/-- Hopcroft's minimal DFA for `MOD_3` has exactly `3` states. -/
theorem mod3_minimal_card : Fintype.card (HopMinState mod3DFA) = 3 :=
  card_hopMinState_of_trim_reduced mod3DFA mod3DFA_isTrim mod3DFA_reduced

/-- `redundant6DFA` recognizes the same language as `evenOnesDFA`. -/
theorem redundant6DFA_lang : redundant6DFA.lang = evenOnesDFA.lang :=
  redundant6ToEvenOnes.lang_eq.symm

/-- **Redundant `6 → 2` collapse:** Hopcroft's minimal DFA for `redundant6DFA` has exactly `2`
states and is isomorphic to `evenOnesDFA`. -/
theorem redundant6_collapse :
    Fintype.card (HopMinState redundant6DFA) = 2 ∧
      Nonempty (DFAIso (hopcroftMinimize redundant6DFA) evenOnesDFA) := by
  have hle : Fintype.card (HopMinState redundant6DFA) ≤ 2 :=
    hopcroftMinimize_card_le redundant6DFA evenOnesDFA redundant6DFA_lang.symm
  have hge : 2 ≤ Fintype.card (HopMinState redundant6DFA) :=
    trim_reduced_card_le evenOnesDFA (hopcroftMinimize redundant6DFA) evenOnesDFA_isTrim
      evenOnesDFA_reduced ((hopcroftMinimize_lang redundant6DFA).trans redundant6DFA_lang)
  have hcard : Fintype.card (HopMinState redundant6DFA) = 2 := le_antisymm hle hge
  refine ⟨hcard, hopcroftMinimize_unique_iso redundant6DFA evenOnesDFA
    redundant6DFA_lang.symm ?_⟩
  rw [hcard]
  rfl

/-- **`n = 8` chain sweep:** on the eight-state unary chain, every Moore partition of rounds
`0, …, 5` still differs from the Nerode partition. -/
theorem chain8_moore_sweeps (k : ℕ) (hk : k ≤ 5) :
    moorePartition (chainDFA 7) k ≠ nerodePartition (chainDFA 7) :=
  moore_chain_rounds_lower_bound 7 (by norm_num) k (by omega)

/-- **Flagship Theorem 3 (`hop71_minimal_dfa_uniqueness_and_separation`):** Hopcroft's compiler
`hopcroftMinimize` preserves languages, is exactly minimal, and is unique up to isomorphism; on
`n ≥ 64` state unary chains Moore's quadratic scan lower bound strictly exceeds Hopcroft's
`n log n` upper bound; and the `EVEN_ONES`, `MOD_3`, and redundant `6 → 2` witnesses hold. -/
theorem hop71_minimal_dfa_uniqueness_and_separation :
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α] (A : HopDFA Q α),
      (hopcroftMinimize A).lang = A.lang ∧
      (∀ (Q' : Type) [Fintype Q'] (B : HopDFA Q' α),
        B.lang = A.lang → Fintype.card (HopMinState A) ≤ Fintype.card Q') ∧
      (∀ (Q' : Type) [Fintype Q'] (B : HopDFA Q' α),
        B.lang = A.lang → Fintype.card Q' ≤ Fintype.card (HopMinState A) →
        Nonempty (DFAIso (hopcroftMinimize A) B))) ∧
    (∀ m : ℕ, 63 ≤ m →
      (∀ k, moorePartition (chainDFA m) k = nerodePartition (chainDFA m) →
        (m - 1) * (m + 1) ≤ mooreWork (chainDFA m) k) ∧
      (∀ (st_f : HopState (Fin (m + 1)) Unit) (trace : List (Finset (Fin (m + 1)) × Unit)),
        HopRun (chainDFA m) (initState (chainDFA m)) st_f trace →
        hopcroftWork (chainDFA m) trace ≤ 3 * (m + 1) * (Nat.log 2 (m + 1) + 1)) ∧
      3 * (m + 1) * (Nat.log 2 (m + 1) + 1) < (m - 1) * (m + 1)) ∧
    Fintype.card (HopMinState evenOnesDFA) = 2 ∧
    Fintype.card (HopMinState mod3DFA) = 3 ∧
    Fintype.card (HopMinState redundant6DFA) = 2 ∧
    (∀ k ≤ 5, moorePartition (chainDFA 7) k ≠ nerodePartition (chainDFA 7)) :=
  ⟨fun A => ⟨hopcroftMinimize_lang A, fun _ _ B h => hopcroftMinimize_card_le A B h,
      fun _ _ B h hc => hopcroftMinimize_unique_iso A B h hc⟩,
    moore_quadratic_vs_hopcroft_nlogn, evenOnes_minimal_card, mod3_minimal_card,
    redundant6_collapse.1, chain8_moore_sweeps⟩

end Witnesses

end PNP.Hop71NLogNComplexityTheorem

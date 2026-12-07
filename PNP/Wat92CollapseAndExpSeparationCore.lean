/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Wat92OneTTSparseAndLeftSetCore
import PNP.OgiwaraWatanabePeqNPTheorem

/-!
# Watanabe (1992) Flagship Theorems: `1-tt` Sign-Aware Pruning and `EXP` Non-Reducibility

This module proves both flagship theorems of Osamu Watanabe, *"On polynomial time one-truth-table
reducibility to a sparse set"*, *Journal of Computer and System Sciences* **44**(3):500–516 (1992),
`doi:10.1016/0022-0000(92)90015-b`:

1. **Exact `1-tt` Sign-Aware Interval Pruning (`wat92_prune_interval_chain`):**
   - Given a strictly ordered list of candidate intervals `Is` (`Is.length ≥ 2 * s + 2`) and
     boundary `1-tt` records `recs` (`recs.length + 1 = Is.length`) evaluated on the left endpoints
     `a_{i+1}` (`0 ≤ i < recs.length`) separating adjacent intervals under a sparse oracle `S` with
     census bound `s`:
     * **Case 1 (Constant truth table):** `op_i = const0` implies `kMax < a_{i+1}`, eliminating all
       intervals at index `≥ i + 1`; `op_i = const1` implies `a_{i+1} ≤ kMax`, eliminating all
       intervals at index `≤ i`.
     * **Case 2 (Same-query collision `q_i = q_j`, `i < j`):**
       - Same sign (`op_i = op_j`): `a_{i+1} ∈ Left ↔ a_{j+1} ∈ Left`, so `kMax` cannot lie in
         `[a_{i+1}, a_{j+1} - 1]`, excising every interval `k` with `i + 1 ≤ k ≤ j`.
       - Opposite sign (`op_i ≠ op_j`, one `pos` and one `neg`): `a_{i+1} ∈ Left ↔ a_{j+1} ∉ Left`,
         so downward closure forces `a_{i+1} ≤ kMax < a_{j+1}`, retaining only the strict middle
         slice `(Is.take (j + 1)).drop (i + 1)`.
     * **Case 3 (Pairwise distinct non-constant queries):** Since `recs.length ≥ 2 * s + 1`, by
       pigeonhole either `> s` boundaries are `pos` (forcing the rightmost `pos` boundary
       `a_{iMax+1} ∉ Left`, eliminating every interval `≥ iMax + 1`) or `> s` boundaries are `neg`
       (forcing the leftmost `neg` boundary `a_{iMin+1} ∈ Left`, eliminating every interval
       `≤ iMin`).
   - **Flagship Theorem 1 (`wat92_np_1tt_sparse_implies_p_eq_np`):** Compiles Watanabe's exact
     sign-aware `1-tt` interval pruning directly into a `WordProg` / `CorePolyTimeFn` decider
     `wat92SatSolver` maintaining frontier size `≤ 2 * s + 1` (linear in the sparsity census `s`),
     proving `satLang ∈ InP`, `P = NP`, and `P = coNP`.
2. **Flagship Theorem 2 (`wat92_no_sparse_1tt_hard_for_exp` and `wat92_tally_compl_1tt_not_m`):**
   - Builds a reusable `ExpWordFn` combinator algebra over step-charged `WordExpr` programs
     (including `callBounded` universal self-simulation and bounded-accumulator exponential loops).
   - Proves unconditional `P ⊊ EXP` (`wat92ExpDiag_inEXP` and `wat92ExpDiag_not_inP`).
   - Constructs an explicit `InEXP` census-collision diagonalizer `wat92ExpSparseDiag` that defeats
     every `Poly1TTRed` reduction to every sparse set simultaneously, proving unconditionally that
     `EXP` has no sparse `≤_{1-tt}^p`-hard set (`wat92_no_sparse_1tt_hard_for_exp`).
   - Constructs a concrete non-`P` tally language `wat92DiagTally` (`IsTally` and `IsSparse`) whose
     complement satisfies `Poly1TTRed (complLang T) T` yet `¬ PolyManyOneRed (complLang T) T`
     (`wat92_tally_compl_1tt_not_m`).
-/

set_option autoImplicit false

namespace PNP.Wat92CollapseAndExpSeparationCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice
  (pairWord unpairWord fstWord sndWord isPairWord pairWord_length fstWord_pairWord
    sndWord_pairWord isPairWord_pairWord fstWord_length_le sndWord_length_le encodeWordList
    WordExpr encodeExpr decodeExpr decodeExpr_encodeExpr evalExpr evalLoop evalExpr_mono
    evalExpr_ge_rem evalExpr_length_le evalExpr_closed1 evalExpr_rem_le IsClosed isClosed_mono
    PolyWitness PolyTimeFn polyTimeFn_callBounded nat_pow_pos)
open PNP.HeytingFPBinaryBridge
  (IsCoreWordExpr CorePolyWitness CorePolyTimeFn core_id core_const core_comp core_pair core_fst
    core_snd core_fst_of core_snd_of core_ite core_iteBool core_eq core_consBit core_consBit_of
    core_headBit core_tailW core_tailW_of core_isNil core_append core_polyBudget
    core_loopBits_bounded)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup wordsUpTo mem_wordsUpTo_iff)
open PNP.SecondOrderPHHierarchy (core_notBool core_andBool core_orBool core_lenEq)
open PNP.OgiwaraWatanabeLeftSetCore
  (SparseWitness natToWordLsb natToWordLsb_length wordToNat_natToWordLsb wordToNat_lt_two_pow
    natToWordLsb_wordToNat bvLe bvLe_iff bvMid bvMid_length wordToNat_bvMid bvSucc bvSucc_length
    wordToNat_bvSucc leadingTrues leadingTrues_encodeFormula core_leadingTrues core_bvLe core_bvMid
    core_bvSucc leftSatWord leftSatWord_encodeFormula_iff leftSatWord_zero_iff_satWord)
open PNP.OgiwaraWatanabeTreePruningCore
  (Interval StrictlyOrdered strictlyOrdered_singleton strictlyOrdered_sublist InIntervals maxWidth
    width_le_maxWidth splitInterval splitIntervals splitIntervals_length_le
    splitIntervals_strictlyOrdered splitIntervals_upper_lt splitIntervals_inIntervals
    splitIntervals_maxWidth_le)
open PNP.OgiwaraWatanabePeqNPTheorem
  (unaryWord unaryWord_length decodeWordList length_decodeWordList_le encodeWordList_sublist_length_le
    core_foldWordList core_foldWordList_add core_loopN_bounded revWordListW revWordListW_eq
    revWordListW_length_le core_revWordListW filterWordListW core_filterWordListW
    flatMapWordListW flatMapWordListW_encodeWordList core_flatMapWordListW
    anyWordListW anyWordListW_encodeWordList core_anyWordListW
    countWordListW countWordListW_eq core_countWordListW
    findWordListW findWordListW_encodeWordList core_findWordListW
    tailWordListW core_tailWordListW rangeUnaryW core_rangeUnaryW
    getElemUnaryW getElemUnaryW_encodeWordList core_getElemUnaryW
    enumWordListW core_enumWordListW unaryMulNat core_unaryMulNat unaryPowNat core_unaryPowNat
    unaryLeW core_unaryLeW splitIntervalW splitIntervalsW)
open PNP.YapThirdLevelCollapseCore
  (wordToNat wordToNat_testBit evalFormulaWord core_evalFormulaWord
    evalFormulaWord_encodeFormula evalFormulaWord_of_satWord_false core_isPairWord)
open PNP.Wat92OneTTSparseAndLeftSetCore

/-! ## Section 1: Exact `1-tt` Sign-Aware Interval Pruning Combinatorics -/

/-- A single-query `1-tt` record `(q, op)` produced for a boundary point of an interval chain. -/
structure OneTTRec where
  -- Single oracle query word.
  q : Word
  -- 1-bit Boolean operation in `{const0, const1, pos, neg}`.
  op : OneTTType
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a `OneTTRec` against oracle `S`. -/
def OneTTRec.eval (r : OneTTRec) (S : Lang) : Bool := r.op.eval (S r.q)

/-- Alignment predicate between a strictly ordered list of intervals `Is` and boundary `1-tt`
records `recs`: `recs.length + 1 = Is.length`, and for every boundary index `i < recs.length`,
`recs[i]` evaluates under `S` to `decide (Is[i + 1].1 ≤ kMax)` and queries a word of length
`≤ qLenMax`. -/
def BoundaryAligned (Is : List Interval) (recs : List OneTTRec) (S : Lang)
    (kMax qLenMax : Nat) : Prop :=
  ∃ hlen : recs.length + 1 = Is.length,
  ∀ (i : Nat) (hi : i < recs.length),
    recs[i].q.length ≤ qLenMax ∧
    recs[i].eval S = decide ((Is[i + 1]'(by omega)).1 ≤ kMax)

/-- Helper: given a `StrictlyOrdered` list `Is` and `i < j < Is.length`, we have `Is[i].2 < Is[j].1`. -/
theorem strictlyOrdered_getElem_lt {Is : List Interval} (hso : StrictlyOrdered Is)
    {i j : Nat} (hij : i < j) (hj : j < Is.length) :
    (Is[i]'(Nat.lt_trans hij hj)).2 < (Is[j]'hj).1 :=
  List.pairwise_iff_getElem.mp hso.2 i j (Nat.lt_trans hij hj) hj hij

/-- Helper: in a `StrictlyOrdered` list `Is`, if `kMax < Is[b].1`, then every interval containing
`kMax` has index `< b` (so `Is.take b` still contains `kMax`). -/
theorem inIntervals_take_of_lt {Is : List Interval} (hso : StrictlyOrdered Is)
    {kMax b : Nat} (hb : b < Is.length) (hdrop : kMax < Is[b].1)
    (hin : InIntervals kMax Is) : InIntervals kMax (Is.take b) := by
  rcases hin with ⟨iv, hiv, hlo, hhi⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hiv
  have hlt : idx < b := by
    by_contra hge
    have hle : b ≤ idx := Nat.le_of_not_lt hge
    rcases Nat.eq_or_lt_of_le hle with rfl | hblt
    · omega
    · have h1 := strictlyOrdered_getElem_lt hso hblt hidx
      have h2 := hso.1 Is[b] (List.getElem_mem hb)
      omega
  refine ⟨Is[idx], ?_, hlo, hhi⟩
  rw [List.mem_iff_getElem]
  exact ⟨idx, by simp; omega, by simp⟩

/-- Helper: in a `StrictlyOrdered` list `Is`, if `Is[b].1 ≤ kMax`, then every interval containing
`kMax` has index `≥ b` (so `Is.drop b` still contains `kMax`). -/
theorem inIntervals_drop_of_le {Is : List Interval} (hso : StrictlyOrdered Is)
    {kMax b : Nat} (hb : b < Is.length) (hkeep : Is[b].1 ≤ kMax)
    (hin : InIntervals kMax Is) : InIntervals kMax (Is.drop b) := by
  rcases hin with ⟨iv, hiv, hlo, hhi⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hiv
  have hge : b ≤ idx := by
    by_contra hlt
    have hidxb : idx < b := Nat.lt_of_not_le hlt
    have h1 := strictlyOrdered_getElem_lt hso hidxb hb
    omega
  refine ⟨Is[idx], ?_, hlo, hhi⟩
  rw [List.mem_iff_getElem]
  refine ⟨idx - b, by simp; omega, ?_⟩
  simp [Nat.add_sub_of_le hge]

/-- Helper: removing indices `i + 1, ..., j` (`i < j < Is.length - 1`) preserves `InIntervals kMax`
whenever `Is[i + 1].1 ≤ kMax ↔ Is[j + 1].1 ≤ kMax`. -/
theorem inIntervals_excise_of_iff {Is : List Interval} (hso : StrictlyOrdered Is)
    {kMax i j : Nat} (hij : i < j) (hj : j + 1 < Is.length)
    (hiff : Is[i + 1].1 ≤ kMax ↔ Is[j + 1].1 ≤ kMax)
    (hin : InIntervals kMax Is) :
    InIntervals kMax (Is.take (i + 1) ++ Is.drop (j + 1)) := by
  rcases hin with ⟨iv, hiv, hlo, hhi⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hiv
  by_cases hleft : idx < i + 1
  · refine ⟨Is[idx], List.mem_append_left _ ?_, hlo, hhi⟩
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simp; omega, by simp⟩
  · by_cases hright : j + 1 ≤ idx
    · refine ⟨Is[idx], List.mem_append_right _ ?_, hlo, hhi⟩
      rw [List.mem_iff_getElem]
      exact ⟨idx - (j + 1), by simp; omega, by simp [Nat.add_sub_of_le hright]⟩
    · -- Contradiction: `i + 1 ≤ idx < j + 1` forces `Is[i + 1].1 ≤ kMax` and `kMax < Is[j + 1].1`!
      have hge1 : i + 1 ≤ idx := Nat.le_of_not_lt hleft
      have hlt2 : idx < j + 1 := Nat.lt_of_not_le hright
      have hlower : Is[i + 1].1 ≤ kMax := by
        rcases Nat.eq_or_lt_of_le hge1 with rfl | hlt1
        · exact hlo
        · have h1 := strictlyOrdered_getElem_lt hso hlt1 hidx
          have h2 := hso.1 Is[i + 1] (List.getElem_mem (by omega))
          omega
      have hupper : kMax < Is[j + 1].1 := by
        have h1 := strictlyOrdered_getElem_lt hso hlt2 hj
        omega
      have hge_j := hiff.mp hlower
      omega

/-- Helper: `Is.take a ++ Is.drop b` is a sublist of `Is` whenever `a ≤ b`. -/
theorem take_append_drop_sublist {α : Type} (Is : List α) {a b : Nat} (hab : a ≤ b) :
    (Is.take a ++ Is.drop b).Sublist Is := by
  have hdrop : (Is.drop a).take (b - a) ++ Is.drop b = Is.drop a := by
    have h1 := List.take_append_drop (b - a) (Is.drop a)
    rwa [List.drop_drop, Nat.add_sub_of_le hab] at h1
  have hsplit : (Is.take a ++ (Is.drop a).take (b - a)) ++ Is.drop b = Is := by
    rw [List.append_assoc, hdrop, List.take_append_drop]
  have h1 : (Is.take a).Sublist (Is.take a ++ (Is.drop a).take (b - a)) :=
    List.sublist_append_left _ _
  have h2 := List.Sublist.append h1 (List.Sublist.refl (Is.drop b))
  rwa [hsplit] at h2

/-- Find the first index `i < recs.length` whose `op` is constant (`const0` or `const1`). -/
def findConstIdx (recs : List OneTTRec) : Option (Nat × Bool) :=
  (List.range recs.length).findSome? fun i =>
    match recs[i]?.map OneTTRec.op with
    | some .const0 => some (i, false)
    | some .const1 => some (i, true)
    | _ => none

/-- Find the first pair `(i, j)` with `i < j < recs.length` sharing the same query `q_i = q_j`. -/
def findDupPair (recs : List OneTTRec) : Option (Nat × Nat) :=
  (List.range recs.length).findSome? fun i =>
    (List.range recs.length).findSome? fun j =>
      if i < j && recs[i]?.map OneTTRec.q == recs[j]?.map OneTTRec.q then some (i, j) else none

/-- Indices of all `pos` records in `recs`. -/
def posIndices (recs : List OneTTRec) : List Nat :=
  (List.range recs.length).filter fun i => recs[i]?.map OneTTRec.op == some .pos

/-- Indices of all `neg` records in `recs`. -/
def negIndices (recs : List OneTTRec) : List Nat :=
  (List.range recs.length).filter fun i => recs[i]?.map OneTTRec.op == some .neg

/-- **Watanabe's Single Sign-Aware `1-tt` Pruning Step (`wat92PruneStep`):**
Given `Is` (`Is.length ≥ 2 * s + 2`) and boundary records `recs` (`recs.length + 1 = Is.length`):
1. If any boundary `i` has `op = const0`, keep `Is.take (i + 1)`; if `op = const1`, keep
   `Is.drop (i + 1)`.
2. Else if two boundaries `i < j` share the same query `q_i = q_j`:
   - If `op_i = op_j` (same sign), excise `(i + 1)..j`: keep `Is.take (i + 1) ++ Is.drop (j + 1)`.
   - If `op_i ≠ op_j` (opposite sign), keep strictly the middle slice `(Is.take (j + 1)).drop (i + 1)`.
3. Else all `recs.length ≥ 2 * s + 1` queries are pairwise distinct and strictly in `{pos, neg}`:
   - If `(posIndices recs).length > s`, take the rightmost `pos` index `iMax` and keep
     `Is.take (iMax + 1)`.
   - Otherwise `(negIndices recs).length > s`: take the leftmost `neg` index `iMin` and keep
     `Is.drop (iMin + 1)`. -/
def wat92PruneStep (s : Nat) (Is : List Interval) (recs : List OneTTRec) : List Interval :=
  match findConstIdx recs with
  | some (i, false) => Is.take (i + 1)
  | some (i, true) => Is.drop (i + 1)
  | none =>
      match findDupPair recs with
      | some (i, j) =>
          if recs[i]?.map OneTTRec.op == recs[j]?.map OneTTRec.op then
            Is.take (i + 1) ++ Is.drop (j + 1)
          else
            (Is.take (j + 1)).drop (i + 1)
      | none =>
          let ps := posIndices recs
          if s < ps.length then
            match ps.getLast? with
            | some iMax => Is.take (iMax + 1)
            | none => Is
          else
            let ns := negIndices recs
            match ns.head? with
            | some iMin => Is.drop (iMin + 1)
            | none => Is

private theorem findSome?_eq_some_iff {α β : Type} {xs : List α} {f : α → Option β} {b : β} :
    xs.findSome? f = some b → ∃ x ∈ xs, f x = some b := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      intro h
      simp only [List.findSome?_cons] at h
      cases hfa : f a with
      | some v =>
          rw [hfa] at h
          injection h with hv; subst hv
          exact ⟨a, List.mem_cons_self .., hfa⟩
      | none =>
          rw [hfa] at h
          obtain ⟨x, hx, hfx⟩ := ih h
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

private theorem findSome?_eq_none_iff {α β : Type} {xs : List α} {f : α → Option β} :
    xs.findSome? f = none → ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => intro _ _ h; cases h
  | cons a rest ih =>
      intro h x hx
      simp only [List.findSome?_cons] at h
      cases hfa : f a with
      | some v => rw [hfa] at h; cases h
      | none =>
          rw [hfa] at h
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact hfa
          · exact ih h x hrest

/-- Every sublist of `Is` preserves `StrictlyOrdered`, upper bounds, and `maxWidth`. -/
theorem maxWidth_le_of_sublist {Is₁ Is₂ : List Interval} (hsub : Is₁.Sublist Is₂) :
    maxWidth Is₁ ≤ maxWidth Is₂ := by
  unfold maxWidth
  have hfold : ∀ (ls : List Interval) (acc M : Nat),
      acc ≤ M → (∀ iv ∈ ls, iv.2 - iv.1 ≤ M) →
      ls.foldl (fun a iv => max a (iv.2 - iv.1)) acc ≤ M := by
    intro ls
    induction ls with
    | nil => intro _ _ h _; exact h
    | cons a rest ih =>
        intro acc M hacc hall
        exact ih (max acc (a.2 - a.1)) M (max_le hacc (hall a (List.mem_cons_self ..)))
          fun iv hiv => hall iv (List.mem_cons_of_mem _ hiv)
  exact hfold Is₁ 0 (maxWidth Is₂) (Nat.zero_le _) fun iv hiv => width_le_maxWidth (hsub.mem hiv)

private theorem exists_false_oracle_in_indices {recs : List OneTTRec} {S : Lang}
    {cs ks s qLenMax : Nat} (hS : SparseCensus S cs ks)
    (hs : cs * (qLenMax + 1) ^ ks ≤ s)
    (hqlen : ∀ (i : Nat) (hi : i < recs.length), recs[i].q.length ≤ qLenMax)
    (hdistinct : ∀ (i j : Nat) (hi : i < recs.length) (hj : j < recs.length),
      i < j → recs[i].q ≠ recs[j].q)
    {idxs : List Nat} (hnodup : idxs.Nodup) (hbound : ∀ i ∈ idxs, i < recs.length)
    (hgt : s < idxs.length) :
    ∃ (i : Nat) (hi : i < recs.length), i ∈ idxs ∧ S recs[i].q = false := by
  by_contra hall
  push Not at hall
  have hallT : ∀ i ∈ idxs, ∀ hi : i < recs.length, S recs[i].q = true := by
    intro i hi hlt
    cases hval : S recs[i].q with
    | true => rfl
    | false => exact False.elim (hall i hlt hi hval)
  let qs : List Word := idxs.map fun i => (recs[i]?).map OneTTRec.q |>.getD []
  have hqs_len : qs.length = idxs.length := by simp [qs]
  have hqs_nodup : qs.Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup]
    intro i hi j hj heq
    have hilt := hbound i hi; have hjlt := hbound j hj
    simp only [List.getElem?_eq_getElem hilt, List.getElem?_eq_getElem hjlt, Option.map_some,
      Option.getD_some] at heq
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt'
    · exact False.elim (hdistinct i j hilt hjlt hlt heq)
    · rfl
    · exact False.elim (hdistinct j i hjlt hilt hgt' heq.symm)
  have hqs_mem : ∀ q ∈ qs, q.length ≤ qLenMax ∧ S q = true := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨i, hi, rfl⟩
    have hilt := hbound i hi
    simp only [List.getElem?_eq_getElem hilt, Option.map_some, Option.getD_some]
    exact ⟨hqlen i hilt, hallT i hi hilt⟩
  have hcard := sparseCensus_nodup_le hS hqs_nodup hqs_mem
  omega

/-- **Watanabe's Exact Sign-Aware Interval-Chain Pruning Lemma (`wat92_prune_interval_chain`):**
Whenever `Is` is `StrictlyOrdered`, `Is.length ≥ 2 * s + 2`, `InIntervals kMax Is`, and `recs` is
`BoundaryAligned` with `Is` under a sparse oracle `S` with census `≤ s` at length `qLenMax`,
one call to `wat92PruneStep s Is recs` produces a **strictly shorter** sublist `Is'` of `Is` that
preserves `StrictlyOrdered`, upper bounds, `maxWidth`, and `InIntervals kMax`! -/
theorem wat92_prune_interval_chain {Is : List Interval} {recs : List OneTTRec}
    {S : Lang} {cs ks s kMax qLenMax : Nat}
    (hS : SparseCensus S cs ks) (hs : cs * (qLenMax + 1) ^ ks ≤ s)
    (hso : StrictlyOrdered Is) (hin : InIntervals kMax Is)
    (halign : BoundaryAligned Is recs S kMax qLenMax)
    (hbig : 2 * s + 2 ≤ Is.length) :
    let Is' := wat92PruneStep s Is recs
    Is'.Sublist Is ∧ Is'.length < Is.length ∧ StrictlyOrdered Is' ∧ InIntervals kMax Is' := by
  intro Is'
  rcases halign with ⟨hlen, hrec⟩
  have hrec_len : 2 * s + 1 ≤ recs.length := by omega
  cases hconst : findConstIdx recs with
  | some p =>
      rcases p with ⟨i, b⟩
      obtain ⟨i', hi', hmatch⟩ := findSome?_eq_some_iff hconst
      have hi'_lt : i' < recs.length := List.mem_range.mp hi'
      simp only [List.getElem?_eq_getElem hi'_lt, Option.map_some] at hmatch
      cases hop : recs[i'].op with
      | const0 =>
          rw [hop] at hmatch; injection hmatch with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          have hIs'_eq : Is' = Is.take (i' + 1) := by simp [Is', wat92PruneStep, hconst]
          rw [hIs'_eq]
          have hev := (hrec i' hi'_lt).2
          simp only [OneTTRec.eval, hop, OneTTType.eval] at hev
          have hlt_k : kMax < (Is[i' + 1]'(by omega)).1 := by
            by_contra hge
            have hle : (Is[i' + 1]'(by omega)).1 ≤ kMax := Nat.le_of_not_lt hge
            simp [hle] at hev
          have hsub : (Is.take (i' + 1)).Sublist Is := List.take_sublist _ _
          have hlen_lt : (Is.take (i' + 1)).length < Is.length := by simp; omega
          exact ⟨hsub, hlen_lt, strictlyOrdered_sublist hsub hso,
            inIntervals_take_of_lt hso (by omega) hlt_k hin⟩
      | const1 =>
          rw [hop] at hmatch; injection hmatch with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          have hIs'_eq : Is' = Is.drop (i' + 1) := by simp [Is', wat92PruneStep, hconst]
          rw [hIs'_eq]
          have hev := (hrec i' hi'_lt).2
          simp only [OneTTRec.eval, hop, OneTTType.eval] at hev
          have hle_k : (Is[i' + 1]'(by omega)).1 ≤ kMax :=
            of_decide_eq_true hev.symm
          have hsub : (Is.drop (i' + 1)).Sublist Is := List.drop_sublist _ _
          have hlen_lt : (Is.drop (i' + 1)).length < Is.length := by simp; omega
          exact ⟨hsub, hlen_lt, strictlyOrdered_sublist hsub hso,
            inIntervals_drop_of_le hso (by omega) hle_k hin⟩
      | pos => rw [hop] at hmatch; cases hmatch
      | neg => rw [hop] at hmatch; cases hmatch
  | none =>
      have hno_const : ∀ (i : Nat) (hi : i < recs.length),
          recs[i].op = .pos ∨ recs[i].op = .neg := by
        intro i hi
        have hnone := findSome?_eq_none_iff hconst i (List.mem_range.mpr hi)
        simp only [List.getElem?_eq_getElem hi, Option.map_some] at hnone
        cases hop : recs[i].op with
        | const0 => rw [hop] at hnone; cases hnone
        | const1 => rw [hop] at hnone; cases hnone
        | pos => exact Or.inl rfl
        | neg => exact Or.inr rfl
      cases hdup : findDupPair recs with
      | some ij =>
          rcases ij with ⟨i, j⟩
          obtain ⟨i', hi', hinner⟩ := findSome?_eq_some_iff hdup
          obtain ⟨j', hj', hcond⟩ := findSome?_eq_some_iff hinner
          have hi'_lt : i' < recs.length := List.mem_range.mp hi'
          have hj'_lt : j' < recs.length := List.mem_range.mp hj'
          by_cases htest : (i' < j' && (recs[i']?.map OneTTRec.q == recs[j']?.map OneTTRec.q)) = true
          · simp only [htest, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcond
            rcases hcond with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
              List.getElem?_eq_getElem hi'_lt, List.getElem?_eq_getElem hj'_lt, Option.map_some,
              Option.some.injEq] at htest
            rcases htest with ⟨hij, hqeq⟩
            dsimp only [Is']
            unfold wat92PruneStep
            rw [hconst, hdup]
            simp only [List.getElem?_eq_getElem hi'_lt, List.getElem?_eq_getElem hj'_lt,
              Option.map_some]
            by_cases hsame : (some recs[i'].op == some recs[j'].op) = true
            · simp only [hsame, ↓reduceIte]
              have hopeq : recs[i'].op = recs[j'].op := by
                simpa using beq_iff_eq.mp hsame
              have hiff : (Is[i' + 1]'(by omega)).1 ≤ kMax ↔ (Is[j' + 1]'(by omega)).1 ≤ kMax := by
                have h1 := (hrec i' hi'_lt).2
                have h2 := (hrec j' hj'_lt).2
                have heq : recs[i'].eval S = recs[j'].eval S := by
                  simp [OneTTRec.eval, hopeq, hqeq]
                rw [h1, h2] at heq
                constructor
                · intro ha; exact of_decide_eq_true (heq.symm.trans (decide_eq_true ha))
                · intro hb; exact of_decide_eq_true (heq.trans (decide_eq_true hb))
              have hsub := take_append_drop_sublist Is (by omega : i' + 1 ≤ j' + 1)
              have hlen_lt : (Is.take (i' + 1) ++ Is.drop (j' + 1)).length < Is.length := by
                simp; omega
              exact ⟨hsub, hlen_lt, strictlyOrdered_sublist hsub hso,
                inIntervals_excise_of_iff hso hij (by omega) hiff hin⟩
            · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
              have hopne : recs[i'].op ≠ recs[j'].op := fun h => hsame (by simp [h])
              have h1 := (hrec i' hi'_lt).2
              have h2 := (hrec j' hj'_lt).2
              have hflip : recs[i'].eval S = !recs[j'].eval S := by
                rcases hno_const i' hi'_lt with hiP | hiN <;>
                rcases hno_const j' hj'_lt with hjP | hjN
                · exact False.elim (hopne (hiP.trans hjP.symm))
                · simp [OneTTRec.eval, OneTTType.eval, hiP, hjN, hqeq]
                · simp [OneTTRec.eval, OneTTType.eval, hiN, hjP, hqeq]
                · exact False.elim (hopne (hiN.trans hjN.symm))
              rw [h1, h2] at hflip
              have hord : (Is[i' + 1]'(by omega)).1 < (Is[j' + 1]'(by omega)).1 := by
                have hlt := strictlyOrdered_getElem_lt hso (by omega : i' + 1 < j' + 1) (by omega)
                have hle := hso.1 Is[i' + 1] (List.getElem_mem (by omega))
                omega
              have hle_i : (Is[i' + 1]'(by omega)).1 ≤ kMax := by
                by_contra hlt_i
                have hnot_i : ¬ (Is[i' + 1]'(by omega)).1 ≤ kMax := hlt_i
                have hnot_j : ¬ (Is[j' + 1]'(by omega)).1 ≤ kMax := by omega
                simp [hnot_i, hnot_j] at hflip
              have hlt_j : kMax < (Is[j' + 1]'(by omega)).1 := by
                by_contra hge_j
                have hle_j : (Is[j' + 1]'(by omega)).1 ≤ kMax := Nat.le_of_not_lt hge_j
                simp [hle_i, hle_j] at hflip
              have hsub1 : (Is.take (j' + 1)).Sublist Is := List.take_sublist _ _
              have hsub2 : ((Is.take (j' + 1)).drop (i' + 1)).Sublist (Is.take (j' + 1)) :=
                List.drop_sublist _ _
              have hsub := hsub2.trans hsub1
              have hlen_lt : ((Is.take (j' + 1)).drop (i' + 1)).length < Is.length := by
                simp; omega
              have hin1 : InIntervals kMax (Is.take (j' + 1)) :=
                inIntervals_take_of_lt hso (by omega) hlt_j hin
              have hso1 : StrictlyOrdered (Is.take (j' + 1)) := strictlyOrdered_sublist hsub1 hso
              let T := Is.take (j' + 1)
              have hi_take : i' + 1 < T.length := by simp [T]; omega
              have hle_take : (T[i' + 1]'hi_take).1 ≤ kMax := by
                simpa [T] using hle_i
              exact ⟨hsub, hlen_lt, strictlyOrdered_sublist hsub hso,
                inIntervals_drop_of_le hso1 hi_take hle_take hin1⟩
          · simp [htest] at hcond
      | none =>
          have hdistinct : ∀ (i j : Nat) (hi : i < recs.length) (hj : j < recs.length),
              i < j → recs[i].q ≠ recs[j].q := by
            intro i j hi hj hij hqeq
            have hnone1 := findSome?_eq_none_iff hdup i (List.mem_range.mpr hi)
            have hnone2 := findSome?_eq_none_iff hnone1 j (List.mem_range.mpr hj)
            simp [hij, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hqeq] at hnone2
          dsimp only [Is']
          unfold wat92PruneStep
          rw [hconst, hdup]
          dsimp only
          have hps_nodup : (posIndices recs).Nodup := (List.nodup_range).filter _
          have hns_nodup : (negIndices recs).Nodup := (List.nodup_range).filter _
          have hps_bound : ∀ i ∈ posIndices recs, i < recs.length := fun i hi =>
            List.mem_range.mp (List.mem_filter.mp hi).1
          have hns_bound : ∀ i ∈ negIndices recs, i < recs.length := fun i hi =>
            List.mem_range.mp (List.mem_filter.mp hi).1
          by_cases hpos_big : s < (posIndices recs).length
          · simp only [hpos_big, ↓reduceIte]
            obtain ⟨i₀, hi₀, hi₀_mem, hS₀⟩ :=
              exists_false_oracle_in_indices hS hs (fun i hi => (hrec i hi).1) hdistinct
                hps_nodup hps_bound hpos_big
            have hne_nil : posIndices recs ≠ [] := List.ne_nil_of_mem hi₀_mem
            cases hlast : (posIndices recs).getLast? with
            | none => exact False.elim (hne_nil (List.getLast?_eq_none_iff.mp hlast))
            | some iMax =>
                have hiMax_mem : iMax ∈ posIndices recs := List.mem_of_getLast? hlast
                have hiMax_lt : iMax < recs.length := hps_bound iMax hiMax_mem
                have hps_sorted : (posIndices recs).Pairwise (· < ·) :=
                  List.pairwise_lt_range.filter _
                have hi₀_le : i₀ ≤ iMax := by
                  let ps := posIndices recs
                  have hlast_eq : ps.getLast hne_nil = iMax := by
                    rw [List.getLast?_eq_some_getLast hne_nil] at hlast
                    exact Option.some.inj hlast
                  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (show i₀ ∈ ps from hi₀_mem)
                  have hlen_pos : 0 < ps.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
                  have hlast_idx : ps[ps.length - 1]'(by omega) = iMax := by
                    rw [← List.getLast_eq_getElem hne_nil]; exact hlast_eq
                  by_cases heq : k = ps.length - 1
                  · subst heq; exact Nat.le_of_eq hlast_idx
                  · have hps_last : ps.length - 1 < ps.length := by omega
                    have hlt := List.pairwise_iff_getElem.mp hps_sorted k (ps.length - 1)
                      hk hps_last (by omega)
                    rw [hlast_idx] at hlt; exact Nat.le_of_lt hlt
                have hop₀ : recs[i₀].op = .pos := by
                  have hf := (List.mem_filter.mp hi₀_mem).2
                  simp [List.getElem?_eq_getElem hi₀] at hf
                  exact hf
                have hev₀ := (hrec i₀ hi₀).2
                simp only [OneTTRec.eval, hop₀, OneTTType.eval, hS₀] at hev₀
                have hlt₀ : kMax < (Is[i₀ + 1]'(by omega)).1 := by
                  by_contra hge
                  have hle : (Is[i₀ + 1]'(by omega)).1 ≤ kMax := Nat.le_of_not_lt hge
                  simp [hle] at hev₀
                have hlt_max : kMax < (Is[iMax + 1]'(by omega)).1 := by
                  rcases Nat.eq_or_lt_of_le hi₀_le with rfl | hlt_idx
                  · exact hlt₀
                  · have h1 := strictlyOrdered_getElem_lt hso (by omega : i₀ + 1 < iMax + 1) (by omega)
                    have h2 := hso.1 Is[i₀ + 1] (List.getElem_mem (by omega))
                    omega
                have hsub : (Is.take (iMax + 1)).Sublist Is := List.take_sublist _ _
                have hlen_lt : (Is.take (iMax + 1)).length < Is.length := by simp; omega
                exact ⟨hsub, hlen_lt, strictlyOrdered_sublist hsub hso,
                  inIntervals_take_of_lt hso (by omega) hlt_max hin⟩
          · simp only [hpos_big, ↓reduceIte]
            have hsum_len : (posIndices recs).length + (negIndices recs).length = recs.length := by
              have hpart : ∀ (xs : List Nat),
                  (∀ i ∈ xs, i < recs.length) →
                  (xs.filter fun i => recs[i]?.map OneTTRec.op == some .pos).length +
                  (xs.filter fun i => recs[i]?.map OneTTRec.op == some .neg).length = xs.length := by
                intro xs
                induction xs with
                | nil => intro _; simp
                | cons a rest ih =>
                    intro hall
                    have ha : a < recs.length := hall a (List.mem_cons_self ..)
                    have ihr := ih fun j hj => hall j (List.mem_cons_of_mem _ hj)
                    rcases hno_const a ha with hP | hN
                    · simp [List.getElem?_eq_getElem ha, hP]; omega
                    · simp [List.getElem?_eq_getElem ha, hN]; omega
              simpa [posIndices, negIndices] using
                hpart (List.range recs.length) (fun i hi => List.mem_range.mp hi)
            have hneg_big : s < (negIndices recs).length := by omega
            obtain ⟨i₀, hi₀, hi₀_mem, hS₀⟩ :=
              exists_false_oracle_in_indices hS hs (fun i hi => (hrec i hi).1) hdistinct
                hns_nodup hns_bound hneg_big
            have hne_nil : negIndices recs ≠ [] := List.ne_nil_of_mem hi₀_mem
            cases hhead : (negIndices recs).head? with
            | none => exact False.elim (hne_nil (List.head?_eq_none_iff.mp hhead))
            | some iMin =>
                have hiMin_mem : iMin ∈ negIndices recs := List.mem_of_head? hhead
                have hiMin_lt : iMin < recs.length := hns_bound iMin hiMin_mem
                have hns_sorted : (negIndices recs).Pairwise (· < ·) :=
                  List.pairwise_lt_range.filter _
                have hiMin_le : iMin ≤ i₀ := by
                  cases hns_eq : negIndices recs with
                  | nil => exact False.elim (hne_nil hns_eq)
                  | cons hd tl =>
                      rw [hns_eq] at hhead hi₀_mem hns_sorted
                      simp only [List.head?_cons, Option.some.injEq] at hhead
                      subst hhead
                      rcases List.mem_cons.mp hi₀_mem with rfl | htl
                      · exact Nat.le_refl _
                      · exact Nat.le_of_lt ((List.pairwise_cons.mp hns_sorted).1 i₀ htl)
                have hop₀ : recs[i₀].op = .neg := by
                  have hf := (List.mem_filter.mp hi₀_mem).2
                  simp [List.getElem?_eq_getElem hi₀] at hf
                  exact hf
                have hev₀ := (hrec i₀ hi₀).2
                simp only [OneTTRec.eval, hop₀, OneTTType.eval, hS₀, Bool.not_false] at hev₀
                have hle₀ : (Is[i₀ + 1]'(by omega)).1 ≤ kMax := of_decide_eq_true hev₀.symm
                have hle_min : (Is[iMin + 1]'(by omega)).1 ≤ kMax := by
                  rcases Nat.eq_or_lt_of_le hiMin_le with rfl | hlt_idx
                  · exact hle₀
                  · have h1 := strictlyOrdered_getElem_lt hso (by omega : iMin + 1 < i₀ + 1) (by omega)
                    have h2 := hso.1 Is[iMin + 1] (List.getElem_mem (by omega))
                    omega
                have hsub : (Is.drop (iMin + 1)).Sublist Is := List.drop_sublist _ _
                have hlen_lt : (Is.drop (iMin + 1)).length < Is.length := by simp; omega
                exact ⟨hsub, hlen_lt, strictlyOrdered_sublist hsub hso,
                  inIntervals_drop_of_le hso (by omega) hle_min hin⟩

/-- Iteratively apply `wat92PruneStep` up to `fuel` times until `Is.length ≤ 2 * s + 1`. -/
def wat92PruneLoop (s : Nat) (mkRec : Nat → OneTTRec) : Nat → List Interval → List Interval
  | 0, Is => Is
  | fuel + 1, Is =>
      if Is.length ≤ 2 * s + 1 then Is
      else
        let recs := Is.tail.map fun iv => mkRec iv.1
        wat92PruneLoop s mkRec fuel (wat92PruneStep s Is recs)

/-- **Exact Termination and Invariant Theorem for `wat92PruneLoop`:**
Starting from any `StrictlyOrdered` list `Is` with `InIntervals kMax Is` and `fuel ≥ Is.length`,
`wat92PruneLoop s mkRec fuel Is` returns a sublist `Is'` of length `≤ 2 * s + 1` preserving
`StrictlyOrdered` and `InIntervals kMax`. -/
theorem wat92PruneLoop_spec {S : Lang} {cs ks s kMax qLenMax : Nat}
    {mkRec : Nat → OneTTRec}
    (hS : SparseCensus S cs ks) (hs : cs * (qLenMax + 1) ^ ks ≤ s)
    (hmk : ∀ v, (mkRec v).q.length ≤ qLenMax ∧ (mkRec v).eval S = decide (v ≤ kMax)) :
    ∀ (fuel : Nat) (Is : List Interval),
      Is.length ≤ fuel + (2 * s + 1) →
      StrictlyOrdered Is → InIntervals kMax Is →
      let Is' := wat92PruneLoop s mkRec fuel Is
      Is'.Sublist Is ∧ Is'.length ≤ 2 * s + 1 ∧ StrictlyOrdered Is' ∧ InIntervals kMax Is'
  | 0, Is, hfuel, hso, hin => by
      dsimp only [wat92PruneLoop]
      exact ⟨List.Sublist.refl Is, by omega, hso, hin⟩
  | fuel + 1, Is, hfuel, hso, hin => by
      dsimp only [wat92PruneLoop]
      by_cases hle : Is.length ≤ 2 * s + 1
      · simp only [hle, ↓reduceIte]
        exact ⟨List.Sublist.refl Is, trivial, hso, hin⟩
      · simp only [hle, ↓reduceIte]
        have hbig : 2 * s + 2 ≤ Is.length := by omega
        let recs := Is.tail.map fun iv => mkRec iv.1
        have halign : BoundaryAligned Is recs S kMax qLenMax := by
          refine ⟨?_, fun i hi => ?_⟩
          · cases Is with
            | nil => simp at hbig
            | cons _ tl => simp [recs]
          · cases Is with
            | nil => simp at hbig
            | cons hd tl =>
                simp only [recs, List.tail_cons, List.length_map] at hi
                simp only [recs, List.tail_cons, List.getElem_map, List.getElem_cons_succ]
                exact hmk tl[i].1
        obtain ⟨hsub1, hlt1, hso1, hin1⟩ :=
          wat92_prune_interval_chain hS hs hso hin halign hbig
        obtain ⟨hsub2, hlen2, hso2, hin2⟩ :=
          wat92PruneLoop_spec hS hs hmk fuel (wat92PruneStep s Is recs) (by omega) hso1 hin1
        exact ⟨hsub2.trans hsub1, hlen2, hso2, hin2⟩

/-! ## Section 2: `CorePolyTimeFn` / `WordProg` Realization and Flagship Theorem 1 (`NP ≤_{1-tt}^p SPARSE ⇒ P = NP`) -/

/-- Word-level encoding of a `OneTTRec`: `pairWord r.q (encodeOneTTType r.op)`. -/
def encodeOneTTRec (r : OneTTRec) : Word := pairWord r.q (encodeOneTTType r.op)

/-- Word-level decoding of a `OneTTRec`. -/
def decodeOneTTRec (w : Word) : OneTTRec := ⟨fstWord w, decodeOneTTType (sndWord w)⟩

/-- Round-trip law `decodeOneTTRec (encodeOneTTRec r) = r`. -/
@[simp] theorem decodeOneTTRec_encodeOneTTRec (r : OneTTRec) :
    decodeOneTTRec (encodeOneTTRec r) = r := by
  simp [decodeOneTTRec, encodeOneTTRec]

/-- Word-level list drop of `nU.length` elements from an encoded word list `xs`. -/
def dropWordListW (nU xs : Word) : Word :=
  nU.foldl (fun acc _ => tailWordListW acc) xs

private theorem dropWordListW_encodeWordList : ∀ (n : Nat) (ws : List Word),
    dropWordListW (unaryWord n) (encodeWordList ws) = encodeWordList (ws.drop n)
  | 0, ws => by simp [dropWordListW, unaryWord]
  | n + 1, [] => by
      unfold dropWordListW unaryWord
      rw [List.replicate_succ, List.foldl_cons]
      have ht : tailWordListW (encodeWordList []) = encodeWordList [] := rfl
      rw [ht]
      simpa [dropWordListW, unaryWord] using dropWordListW_encodeWordList n []
  | n + 1, w :: ws => by
      unfold dropWordListW unaryWord
      rw [List.replicate_succ, List.foldl_cons]
      have ht : tailWordListW (encodeWordList (w :: ws)) = encodeWordList ws := by
        simp [tailWordListW, encodeWordList, isPairWord_pairWord, sndWord_pairWord]
      rw [ht]
      simpa [dropWordListW, unaryWord] using dropWordListW_encodeWordList n ws

/-- `dropWordListW` never increases bit-length. -/
theorem dropWordListW_length_le (nU xs : Word) : (dropWordListW nU xs).length ≤ xs.length := by
  unfold dropWordListW
  induction nU generalizing xs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (ih _) (OgiwaraWatanabePeqNPTheorem.tailWordListW_length_le xs)

/-- `dropWordListW` is computable in `CorePolyTimeFn`. -/
theorem core_dropWordListW {nFn xsFn : Word → Word}
    (hn : CorePolyTimeFn nFn) (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => dropWordListW (nFn u) (xsFn u)) := by
  rcases hxs with ⟨wxs⟩
  have hstep : CorePolyTimeFn (fun p : Word => tailWordListW (fstWord (sndWord p))) :=
    core_tailWordListW (core_fst_of core_snd)
  exact core_loopBits_bounded hn ⟨wxs⟩ hstep
    (fun u acc => acc.length ≤ (xsFn u).length) wxs.coeff wxs.deg
    (fun _ => Nat.le_refl _)
    (fun u _ acc hacc => ⟨Nat.le_trans hacc (wxs.len_le u),
      Nat.le_trans (OgiwaraWatanabePeqNPTheorem.tailWordListW_length_le acc) hacc⟩)

private theorem core_headD_false_local {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [(f u).headD false]) :=
  have hnil : CorePolyTimeFn (fun u => [(f u).isEmpty]) := core_comp core_isNil hf
  (core_iteBool hnil (core_const [false]) (core_comp core_headBit hf)).of_eq
    fun u => by cases f u <;> rfl

/-- Word-level partner search for `wat92PruneStepW`: given enumerated record `e₁ = (i, (q_i, op_i))`
and `enumRecs`, find the first `e₂ = (j, (q_j, op_j))` in `enumRecs` with `i < j` and `q_i = q_j`. -/
def findDupPartnerW (e₁ enumRecs : Word) : Word :=
  findWordListW
    (fun e₂ ctx => unaryLeW (true :: fstWord ctx) (fstWord e₂) &&
      (fstWord (sndWord ctx) == fstWord (sndWord e₂)))
    enumRecs e₁

/-- `findDupPartnerW` is computable in `CorePolyTimeFn`. -/
theorem core_findDupPartnerW {eFn enumFn : Word → Word}
    (he : CorePolyTimeFn eFn) (henum : CorePolyTimeFn enumFn) :
    CorePolyTimeFn (fun u => findDupPartnerW (eFn u) (enumFn u)) := by
  have hp : CorePolyTimeFn (fun p =>
      [unaryLeW (true :: fstWord (sndWord p)) (fstWord (fstWord p)) &&
        (fstWord (sndWord (sndWord p)) == fstWord (sndWord (fstWord p)))]) :=
    core_andBool
      (core_unaryLeW (core_consBit_of (core_fst_of core_snd) true) (core_fst_of core_fst))
      (core_eq (core_fst_of (core_snd_of core_snd)) (core_fst_of (core_snd_of core_fst)))
  exact core_findWordListW henum he hp

/-- Word-level realization of Watanabe's exact sign-aware `1-tt` pruning step `wat92PruneStep`. -/
def wat92PruneStepW (sU isW recsW : Word) : Word :=
  let enumRecs := enumWordListW recsW
  let cRes := findWordListW
    (fun e _ => let opW := sndWord (sndWord e); (opW == [false, false]) || (opW == [true, true]))
    enumRecs []
  if (fstWord cRes).headD false then
    let e := sndWord cRes
    let iU := fstWord e
    if sndWord (sndWord e) == [false, false] then
      OgiwaraWatanabePeqNPTheorem.takeWordListW (true :: iU) isW
    else
      dropWordListW (true :: iU) isW
  else
    let dupOuter := findWordListW
      (fun e₁ ctx => (fstWord (findDupPartnerW e₁ ctx)).headD false)
      enumRecs enumRecs
    if (fstWord dupOuter).headD false then
      let e₁ := sndWord dupOuter
      let e₂ := sndWord (findDupPartnerW e₁ enumRecs)
      let iU := fstWord e₁
      let jU := fstWord e₂
      if sndWord (sndWord e₁) == sndWord (sndWord e₂) then
        OgiwaraWatanabePeqNPTheorem.appendWordListW
          (OgiwaraWatanabePeqNPTheorem.takeWordListW (true :: iU) isW)
          (dropWordListW (true :: jU) isW)
      else
        dropWordListW (true :: iU) (OgiwaraWatanabePeqNPTheorem.takeWordListW (true :: jU) isW)
    else
      let posEnums := filterWordListW (fun e _ => sndWord (sndWord e) == [false, true]) enumRecs []
      if unaryLeW (true :: sU) (countWordListW posEnums) then
        let revPos := revWordListW posEnums
        if isPairWord revPos then
          OgiwaraWatanabePeqNPTheorem.takeWordListW (true :: fstWord (fstWord revPos)) isW
        else isW
      else
        let negEnums := filterWordListW (fun e _ => sndWord (sndWord e) == [true, false]) enumRecs []
        if isPairWord negEnums then
          dropWordListW (true :: fstWord (fstWord negEnums)) isW
        else isW

/-- `wat92PruneStepW` is computable in `CorePolyTimeFn`. -/
theorem core_wat92PruneStepW {sFn isFn recsFn : Word → Word}
    (hs : CorePolyTimeFn sFn) (his : CorePolyTimeFn isFn) (hrecs : CorePolyTimeFn recsFn) :
    CorePolyTimeFn (fun u => wat92PruneStepW (sFn u) (isFn u) (recsFn u)) := by
  have henum := core_enumWordListW hrecs
  have hcPred : CorePolyTimeFn (fun p =>
      [(sndWord (sndWord (fstWord p)) == [false, false]) ||
        (sndWord (sndWord (fstWord p)) == [true, true])]) :=
    core_orBool
      (core_eq (core_snd_of (core_snd_of core_fst)) (core_const [false, false]))
      (core_eq (core_snd_of (core_snd_of core_fst)) (core_const [true, true]))
  have hcRes := @core_findWordListW
    (fun e _ => let opW := sndWord (sndWord e); (opW == [false, false]) || (opW == [true, true]))
    _ _ henum (core_const []) hcPred
  have he := core_snd_of hcRes
  have hiU := core_fst_of he
  have hbr1 := core_iteBool
    (core_eq (core_snd_of (core_snd_of he)) (core_const [false, false]))
    (OgiwaraWatanabePeqNPTheorem.core_takeWordListW (core_consBit_of hiU true) his)
    (core_dropWordListW (core_consBit_of hiU true) his)
  have hdupPred : CorePolyTimeFn (fun p =>
      [(fstWord (findDupPartnerW (fstWord p) (sndWord p))).headD false]) :=
    core_headD_false_local (core_fst_of (core_findDupPartnerW core_fst core_snd))
  have hdupOuter := @core_findWordListW
    (fun e₁ ctx => (fstWord (findDupPartnerW e₁ ctx)).headD false)
    _ _ henum henum hdupPred
  have he₁ := core_snd_of hdupOuter
  have he₂ := core_snd_of (core_findDupPartnerW he₁ henum)
  have hi₁ := core_fst_of he₁
  have hj₁ := core_fst_of he₂
  have hbr2 := core_iteBool
    (core_eq (core_snd_of (core_snd_of he₁)) (core_snd_of (core_snd_of he₂)))
    (OgiwaraWatanabePeqNPTheorem.core_appendWordListW
      (OgiwaraWatanabePeqNPTheorem.core_takeWordListW (core_consBit_of hi₁ true) his)
      (core_dropWordListW (core_consBit_of hj₁ true) his))
    (core_dropWordListW (core_consBit_of hi₁ true)
      (OgiwaraWatanabePeqNPTheorem.core_takeWordListW (core_consBit_of hj₁ true) his))
  have hposEnums := @core_filterWordListW
    (fun e _ => sndWord (sndWord e) == [false, true]) _ _ henum (core_const [])
    (core_eq (core_snd_of (core_snd_of core_fst)) (core_const [false, true]))
  have hrevPos := core_revWordListW hposEnums
  have hbr3a := core_iteBool (core_isPairWord hrevPos)
    (OgiwaraWatanabePeqNPTheorem.core_takeWordListW
      (core_consBit_of (core_fst_of (core_fst_of hrevPos)) true) his)
    his
  have hnegEnums := @core_filterWordListW
    (fun e _ => sndWord (sndWord e) == [true, false]) _ _ henum (core_const [])
    (core_eq (core_snd_of (core_snd_of core_fst)) (core_const [true, false]))
  have hbr3b := core_iteBool (core_isPairWord hnegEnums)
    (core_dropWordListW (core_consBit_of (core_fst_of (core_fst_of hnegEnums)) true) his)
    his
  have hbr3 := core_iteBool
    (core_unaryLeW (core_consBit_of hs true) (core_countWordListW hposEnums))
    hbr3a hbr3b
  have hbr23 := core_iteBool (core_headD_false_local (core_fst_of hdupOuter)) hbr2 hbr3
  exact (core_iteBool (core_headD_false_local (core_fst_of hcRes)) hbr1 hbr23).of_eq fun _ => rfl

private theorem list_find?_map_iff_range {α : Type} (g : Nat → α) (p : α → Bool) :
    ∀ (xs : List Nat),
      (xs.map g).find? p = (xs.find? (fun i => p (g i))).map g
  | [] => rfl
  | a :: rest => by
      simp only [List.map_cons, List.find?_cons]
      cases p (g a) <;> simp [list_find?_map_iff_range g p rest]

private theorem find?_eq_findSome? {α β : Type} (xs : List α) (p : α → Bool) (h : α → β) :
    xs.findSome? (fun a => if p a then some (h a) else none) = (xs.find? p).map h := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.findSome?_cons, List.find?_cons]
      cases p a <;> simp [ih]

/-- Exact simulation lemma: `wat92PruneStepW` applied to encoded intervals `Is` and boundary records
`recs` returns the exact encoding of `wat92PruneStep s Is recs`! -/
theorem wat92PruneStepW_encode {encIv : Interval → Word} (s : Nat)
    (Is : List Interval) (recs : List OneTTRec) :
    wat92PruneStepW (unaryWord s) (encodeWordList (Is.map encIv))
      (encodeWordList (recs.map encodeOneTTRec)) =
      encodeWordList ((wat92PruneStep s Is recs).map encIv) := by
  let recWs : List Word := recs.map encodeOneTTRec
  let enumList : List Word :=
    (List.range recs.length).map fun j => pairWord (unaryWord j) (recWs[j]!)
  have henum_eq : enumWordListW (encodeWordList recWs) = encodeWordList enumList := by
    simp [recWs, enumList]
  have hrecWs_get : ∀ j (hj : j < recs.length), recWs[j]! = encodeOneTTRec recs[j] := fun j hj => by
    have hj' : j < recWs.length := by simp [recWs, hj]
    rw [getElem!_pos recWs j hj']
    simp [recWs]
  let pConst : Word → Word → Bool := fun e _ =>
    let opW := sndWord (sndWord e); (opW == [false, false]) || (opW == [true, true])
  have hcRes_eq : findWordListW pConst (encodeWordList enumList) [] =
      match (List.range recs.length).find? (fun j => pConst (pairWord (unaryWord j) recWs[j]!) []) with
      | none => pairWord [false] []
      | some j => pairWord [true] (pairWord (unaryWord j) recWs[j]!) := by
    rw [findWordListW_encodeWordList, list_find?_map_iff_range]
    cases (List.range recs.length).find? (fun j => pConst (pairWord (unaryWord j) recWs[j]!) []) <;> rfl
  have hfindConst_match : findConstIdx recs =
      ((List.range recs.length).find? (fun j => pConst (pairWord (unaryWord j) recWs[j]!) [])).map
        (fun j => (j, recs[j]?.map OneTTRec.op == some .const1)) := by
    unfold findConstIdx
    have haux : ∀ (xs : List Nat), (∀ j ∈ xs, j < recs.length) →
        xs.findSome? (fun i =>
          match recs[i]?.map OneTTRec.op with
          | some .const0 => some (i, false)
          | some .const1 => some (i, true)
          | _ => none) =
        (xs.find? (fun j => pConst (pairWord (unaryWord j) recWs[j]!) [])).map
          (fun j => (j, recs[j]?.map OneTTRec.op == some .const1)) := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons j rest ih =>
          intro hall
          have hj : j < recs.length := hall j (List.mem_cons_self ..)
          have ihr := ih fun k hk => hall k (List.mem_cons_of_mem _ hk)
          simp only [List.findSome?_cons, List.find?_cons, List.getElem?_eq_getElem hj,
            Option.map_some, pConst, hrecWs_get j hj, encodeOneTTRec, sndWord_pairWord]
          cases hop : recs[j].op with
          | const0 =>
              simp only [hop, encodeOneTTType, beq_self_eq_true, Bool.true_or,
                Option.map_some, List.getElem?_eq_getElem hj,
                show (some OneTTType.const0 == some OneTTType.const1) = false by decide]
          | const1 =>
              simp only [hop, encodeOneTTType, beq_self_eq_true, Bool.or_true,
                Option.map_some, List.getElem?_eq_getElem hj]
          | pos =>
              have hf : (encodeOneTTType .pos == [false, false] || encodeOneTTType .pos == [true, true]) = false := rfl
              rw [hf]
              simpa [pConst] using ihr
          | neg =>
              have hf : (encodeOneTTType .neg == [false, false] || encodeOneTTType .neg == [true, true]) = false := rfl
              rw [hf]
              simpa [pConst] using ihr
    exact haux (List.range recs.length) fun j hj => List.mem_range.mp hj
  unfold wat92PruneStepW wat92PruneStep
  dsimp only
  rw [show enumWordListW (encodeWordList (List.map encodeOneTTRec recs)) = encodeWordList enumList from henum_eq]
  change (if (fstWord (findWordListW pConst (encodeWordList enumList) [])).headD false = true then _ else _) = _
  rw [hcRes_eq, hfindConst_match]
  cases hfc : (List.range recs.length).find? (fun j => pConst (pairWord (unaryWord j) recWs[j]!) []) with
  | some j =>
      have hj_mem : j ∈ List.range recs.length := List.mem_of_find?_eq_some hfc
      have hj_lt : j < recs.length := List.mem_range.mp hj_mem
      have hj_p : pConst (pairWord (unaryWord j) recWs[j]!) [] = true := by
        simpa using List.find?_some hfc
      simp only [Option.map_some, fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte,
        hrecWs_get j hj_lt, encodeOneTTRec, List.getElem?_eq_getElem hj_lt, Option.map_some]
      simp only [pConst, hrecWs_get j hj_lt, encodeOneTTRec, sndWord_pairWord] at hj_p
      cases hop : recs[j].op with
      | const0 =>
          simp only [encodeOneTTType, beq_self_eq_true, ↓reduceIte,
            show (some OneTTType.const0 == some OneTTType.const1) = false by decide]
          have h1 : true :: unaryWord j = unaryWord (j + 1) := by simp [unaryWord, List.replicate_succ]
          rw [h1, OgiwaraWatanabePeqNPTheorem.takeWordListW_encodeWordList, List.map_take]
      | const1 =>
          simp only [encodeOneTTType, show ([true, true] == [false, false]) = false by decide,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          have h1 : true :: unaryWord j = unaryWord (j + 1) := by simp [unaryWord, List.replicate_succ]
          rw [h1, dropWordListW_encodeWordList, List.map_drop]
      | pos => simp [hop, encodeOneTTType] at hj_p
      | neg => simp [hop, encodeOneTTType] at hj_p
  | none =>
      simp only [Option.map_none, fstWord_pairWord, List.headD_cons, Bool.false_eq_true, ↓reduceIte]
      have hpartner : ∀ i (hi : i < recs.length),
          findDupPartnerW (pairWord (unaryWord i) recWs[i]!) (encodeWordList enumList) =
            match (List.range recs.length).find? (fun j =>
              decide (i < j) && (recs[i]?.map OneTTRec.q == recs[j]?.map OneTTRec.q)) with
            | none => pairWord [false] []
            | some j => pairWord [true] (pairWord (unaryWord j) recWs[j]!) := by
        intro i hi
        unfold findDupPartnerW
        rw [findWordListW_encodeWordList, list_find?_map_iff_range]
        have hcongr : (List.range recs.length).find? (fun j =>
            unaryLeW (true :: fstWord (pairWord (unaryWord i) recWs[i]!))
              (fstWord (pairWord (unaryWord j) recWs[j]!)) &&
            (fstWord (sndWord (pairWord (unaryWord i) recWs[i]!)) ==
              fstWord (sndWord (pairWord (unaryWord j) recWs[j]!)))) =
            (List.range recs.length).find? (fun j =>
              decide (i < j) && (recs[i]?.map OneTTRec.q == recs[j]?.map OneTTRec.q)) := by
          have haux : ∀ (xs : List Nat), (∀ j ∈ xs, j < recs.length) →
              xs.find? (fun j =>
                unaryLeW (true :: fstWord (pairWord (unaryWord i) recWs[i]!))
                  (fstWord (pairWord (unaryWord j) recWs[j]!)) &&
                (fstWord (sndWord (pairWord (unaryWord i) recWs[i]!)) ==
                  fstWord (sndWord (pairWord (unaryWord j) recWs[j]!)))) =
              xs.find? (fun j =>
                decide (i < j) && (recs[i]?.map OneTTRec.q == recs[j]?.map OneTTRec.q)) := by
            intro xs
            induction xs with
            | nil => intro _; rfl
            | cons j rest ih =>
                intro hall
                have hj : j < recs.length := hall j (List.mem_cons_self ..)
                have hcond : (unaryLeW (true :: fstWord (pairWord (unaryWord i) recWs[i]!))
                    (fstWord (pairWord (unaryWord j) recWs[j]!)) &&
                    (fstWord (sndWord (pairWord (unaryWord i) recWs[i]!)) ==
                      fstWord (sndWord (pairWord (unaryWord j) recWs[j]!)))) =
                    (decide (i < j) && (recs[i]?.map OneTTRec.q == recs[j]?.map OneTTRec.q)) := by
                  simp only [fstWord_pairWord, sndWord_pairWord, hrecWs_get i hi, hrecWs_get j hj,
                    encodeOneTTRec, OgiwaraWatanabePeqNPTheorem.unaryLeW_eq, List.length_cons,
                    unaryWord_length, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
                    Option.map_some]
                  rfl
                simp only [List.find?_cons, hcond, ih fun k hk => hall k (List.mem_cons_of_mem _ hk)]
          exact haux (List.range recs.length) fun j hj => List.mem_range.mp hj
        rw [hcongr]
        cases (List.range recs.length).find? (fun j =>
            decide (i < j) && (recs[i]?.map OneTTRec.q == recs[j]?.map OneTTRec.q)) <;> rfl
      have hdup_outer_eq : findWordListW
          (fun e₁ ctx => (fstWord (findDupPartnerW e₁ ctx)).headD false)
          (encodeWordList enumList) (encodeWordList enumList) =
          match findDupPair recs with
          | none => pairWord [false] []
          | some (i, _) => pairWord [true] (pairWord (unaryWord i) recWs[i]!) := by
        rw [findWordListW_encodeWordList, list_find?_map_iff_range]
        unfold findDupPair
        have haux : ∀ (xs : List Nat), (∀ i ∈ xs, i < recs.length) →
            (match xs.find? (fun i =>
              (fstWord (findDupPartnerW (pairWord (unaryWord i) recWs[i]!)
                (encodeWordList enumList))).headD false) with
            | none => pairWord [false] []
            | some i => pairWord [true] (pairWord (unaryWord i) recWs[i]!)) =
            (match xs.findSome? (fun i =>
              (List.range recs.length).findSome? fun j =>
                if (i < j && (recs[i]?.map OneTTRec.q == recs[j]?.map OneTTRec.q)) = true
                then some (i, j) else none) with
            | none => pairWord [false] []
            | some (i, _) => pairWord [true] (pairWord (unaryWord i) recWs[i]!)) := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons i rest ih =>
              intro hall
              have hi : i < recs.length := hall i (List.mem_cons_self ..)
              have hinner_eq : (List.range recs.length).findSome? (fun j =>
                  if (i < j && (recs[i]?.map OneTTRec.q == recs[j]?.map OneTTRec.q)) = true
                  then some (i, j) else none) =
                  ((List.range recs.length).find? (fun j =>
                    decide (i < j) && (recs[i]?.map OneTTRec.q == recs[j]?.map OneTTRec.q))).map
                    (fun j => (i, j)) := by
                simpa using find?_eq_findSome? (List.range recs.length)
                  (fun j => decide (i < j) && (recs[i]?.map OneTTRec.q == recs[j]?.map OneTTRec.q))
                  (fun j => (i, j))
              simp only [List.find?_cons, List.findSome?_cons, hpartner i hi, hinner_eq]
              cases hf : (List.range recs.length).find? (fun j =>
                  decide (i < j) && (recs[i]?.map OneTTRec.q == recs[j]?.map OneTTRec.q)) with
              | none =>
                  simp only [fstWord_pairWord, List.headD_cons, Option.map_none]
                  exact ih fun k hk => hall k (List.mem_cons_of_mem _ hk)
              | some j =>
                  simp only [fstWord_pairWord, List.headD_cons, Option.map_some]
        have hres := haux (List.range recs.length) fun i hi => List.mem_range.mp hi
        cases hfind : (List.range recs.length).find? (fun i =>
            (fstWord (findDupPartnerW (pairWord (unaryWord i) recWs[i]!)
              (encodeWordList enumList))).headD false) with
        | none =>
            rw [hfind] at hres
            simpa only [Option.map_none] using hres
        | some i =>
            rw [hfind] at hres
            simpa only [Option.map_some] using hres
      rw [hdup_outer_eq]
      cases hdup : findDupPair recs with
      | some ij =>
          rcases ij with ⟨i, j⟩
          obtain ⟨i', hi', hinner⟩ := findSome?_eq_some_iff hdup
          obtain ⟨j', hj', hcond⟩ := findSome?_eq_some_iff hinner
          have hi_lt : i' < recs.length := List.mem_range.mp hi'
          have hj_lt : j' < recs.length := List.mem_range.mp hj'
          have hij_eq : i' = i ∧ j' = j := by
            split at hcond
            · injection hcond with hpair; exact Prod.mk.inj hpair
            · cases hcond
          rcases hij_eq with ⟨rfl, rfl⟩
          have hj_find : (List.range recs.length).find? (fun k =>
              decide (i' < k) && (recs[i']?.map OneTTRec.q == recs[k]?.map OneTTRec.q)) = some j' := by
            have h1 := find?_eq_findSome? (List.range recs.length)
              (fun k => decide (i' < k) && (recs[i']?.map OneTTRec.q == recs[k]?.map OneTTRec.q))
              (fun k => (i', k))
            have h1' : ((List.range recs.length).find? (fun k =>
                decide (i' < k) && (recs[i']?.map OneTTRec.q == recs[k]?.map OneTTRec.q))).map
                (fun k => (i', k)) = some (i', j') := by
              rw [← h1]; exact hinner
            cases hq : (List.range recs.length).find? (fun k =>
                decide (i' < k) && (recs[i']?.map OneTTRec.q == recs[k]?.map OneTTRec.q)) with
            | none => simp [hq] at h1'
            | some k =>
                simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1'
                rw [h1'.2]
          have hpartner_i' : findDupPartnerW (pairWord (unaryWord i') recWs[i']!) (encodeWordList enumList) =
              pairWord [true] (pairWord (unaryWord j') recWs[j']!) := by
            rw [hpartner i' hi_lt, hj_find]
          simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte]
          rw [hpartner_i']
          simp only [fstWord_pairWord, sndWord_pairWord, hrecWs_get i' hi_lt, hrecWs_get j' hj_lt,
            encodeOneTTRec, List.getElem?_eq_getElem hi_lt, List.getElem?_eq_getElem hj_lt,
            Option.map_some]
          have hop_beq : (encodeOneTTType recs[i'].op == encodeOneTTType recs[j'].op) =
              (some recs[i'].op == some recs[j'].op) := by
            apply Bool.eq_iff_iff.mpr
            simp only [beq_iff_eq, Option.some.injEq]
            exact ⟨encodeOneTTType_inj, fun h => by rw [h]⟩
          rw [hop_beq]
          have hi1 : true :: unaryWord i' = unaryWord (i' + 1) := by simp [unaryWord, List.replicate_succ]
          have hj1 : true :: unaryWord j' = unaryWord (j' + 1) := by simp [unaryWord, List.replicate_succ]
          cases hsame : (some recs[i'].op == some recs[j'].op)
          · simp only [Bool.false_eq_true, ↓reduceIte, hi1, hj1,
              OgiwaraWatanabePeqNPTheorem.takeWordListW_encodeWordList,
              dropWordListW_encodeWordList, List.map_take, List.map_drop]
          · simp only [↓reduceIte, hi1, hj1,
              OgiwaraWatanabePeqNPTheorem.takeWordListW_encodeWordList,
              dropWordListW_encodeWordList, OgiwaraWatanabePeqNPTheorem.appendWordListW_encodeWordList,
              List.map_append, List.map_take, List.map_drop]
      | none =>
          simp only [fstWord_pairWord, List.headD_cons, Bool.false_eq_true, ↓reduceIte]
          have hfilter_eq : ∀ (target : OneTTType),
              filterWordListW (fun e _ => sndWord (sndWord e) == encodeOneTTType target)
                (encodeWordList enumList) [] =
              encodeWordList (((List.range recs.length).filter
                (fun i => recs[i]?.map OneTTRec.op == some target)).map
                  fun i => pairWord (unaryWord i) recWs[i]!) := by
            intro target
            rw [OgiwaraWatanabePeqNPTheorem.filterWordListW_encodeWordList]
            congr 1
            have haux : ∀ (xs : List Nat), (∀ i ∈ xs, i < recs.length) →
                (xs.map fun i => pairWord (unaryWord i) recWs[i]!).filter
                  (fun e => sndWord (sndWord e) == encodeOneTTType target) =
                (xs.filter fun i => recs[i]?.map OneTTRec.op == some target).map
                  (fun i => pairWord (unaryWord i) recWs[i]!) := by
              intro xs
              induction xs with
              | nil => intro _; rfl
              | cons i rest ih =>
                  intro hall
                  have hi : i < recs.length := hall i (List.mem_cons_self ..)
                  have heq_b : (sndWord (sndWord (pairWord (unaryWord i) recWs[i]!)) ==
                      encodeOneTTType target) = (recs[i]?.map OneTTRec.op == some target) := by
                    simp only [sndWord_pairWord, hrecWs_get i hi, encodeOneTTRec,
                      List.getElem?_eq_getElem hi, Option.map_some]
                    apply Bool.eq_iff_iff.mpr
                    simp only [beq_iff_eq, Option.some.injEq]
                    exact ⟨encodeOneTTType_inj, fun h => by rw [h]⟩
                  simp only [List.map_cons, List.filter_cons, heq_b]
                  have hih := ih fun k hk => hall k (List.mem_cons_of_mem _ hk)
                  cases hcond : (recs[i]?.map OneTTRec.op == some target) with
                  | false => exact hih
                  | true => exact congrArg (List.cons _) hih
            exact haux (List.range recs.length) fun i hi => List.mem_range.mp hi
          have hpos_eq : filterWordListW (fun e _ => sndWord (sndWord e) == [false, true])
              (encodeWordList enumList) [] =
              encodeWordList ((posIndices recs).map fun i => pairWord (unaryWord i) recWs[i]!) :=
            hfilter_eq .pos
          have hneg_eq : filterWordListW (fun e _ => sndWord (sndWord e) == [true, false])
              (encodeWordList enumList) [] =
              encodeWordList ((negIndices recs).map fun i => pairWord (unaryWord i) recWs[i]!) :=
            hfilter_eq .neg
          rw [hpos_eq]
          have hcnt : countWordListW
              (encodeWordList ((posIndices recs).map fun i => pairWord (unaryWord i) recWs[i]!)) =
              unaryWord (posIndices recs).length := by
            rw [countWordListW_eq, OgiwaraWatanabePeqNPTheorem.decodeWordList_encodeWordList,
              List.length_map]
          rw [hcnt]
          have hle_eq : unaryLeW (true :: unaryWord s) (unaryWord (posIndices recs).length) =
              decide (s < (posIndices recs).length) := by
            rw [OgiwaraWatanabePeqNPTheorem.unaryLeW_eq]
            simp only [List.length_cons, unaryWord_length]
            apply Bool.eq_iff_iff.mpr; simp
          rw [hle_eq]
          by_cases hps : s < (posIndices recs).length
          · simp only [hps, decide_true, ↓reduceIte,
              OgiwaraWatanabePeqNPTheorem.revWordListW_encodeWordList, ← List.map_reverse]
            cases hrev : (posIndices recs).reverse with
            | nil =>
                have hnil : posIndices recs = [] := List.reverse_eq_nil_iff.mp hrev
                rw [hnil] at hps; simp at hps
            | cons iMax tl =>
                have hlast : (posIndices recs).getLast? = some iMax := by
                  rw [← List.head?_reverse, hrev]; rfl
                rw [hlast]
                simp only [List.map_cons, encodeWordList, isPairWord_pairWord, ↓reduceIte,
                  fstWord_pairWord]
                have h1 : true :: unaryWord iMax = unaryWord (iMax + 1) := by
                  simp [unaryWord, List.replicate_succ]
                rw [h1, OgiwaraWatanabePeqNPTheorem.takeWordListW_encodeWordList, List.map_take]
          · simp only [hps, decide_false, Bool.false_eq_true, ↓reduceIte, hneg_eq]
            cases hns : negIndices recs with
            | nil =>
                simp only [List.map_nil, encodeWordList, List.head?_nil]
                have hnf : isPairWord [] = false := by decide
                simp [hnf]
            | cons iMin tl =>
                simp only [List.head?_cons, List.map_cons, encodeWordList, isPairWord_pairWord,
                  ↓reduceIte, fstWord_pairWord]
                have h1 : true :: unaryWord iMin = unaryWord (iMin + 1) := by
                  simp [unaryWord, List.replicate_succ]
                rw [h1, dropWordListW_encodeWordList, List.map_drop]

/-- Word-level `splitIntervalW` is computable in `CorePolyTimeFn`. -/
theorem core_splitIntervalW_local : CorePolyTimeFn splitIntervalW := by
  have hlo := core_fst
  have hhi := core_snd
  have hhiP := core_iteBool (core_lenEq hhi hlo) hhi hlo
  have heqLen : ∀ iv, (fstWord iv).length =
      (if (sndWord iv).length == (fstWord iv).length then sndWord iv else fstWord iv).length := fun iv => by
    by_cases h : (sndWord iv).length = (fstWord iv).length <;> simp [h]
  have hmid := core_bvMid hlo hhiP heqLen
  have h1 := core_pair (core_pair hlo hmid) (core_pair (core_pair (core_bvSucc hmid) hhiP) (core_const []))
  exact (core_iteBool (core_notBool (core_bvLe hlo hhiP heqLen)) (core_const [])
    (core_iteBool (core_eq hlo hhiP) (core_pair core_id (core_const [])) h1)).of_eq fun _ => rfl

private theorem splitIntervalW_length_le_local (iv : Word) :
    (splitIntervalW iv).length ≤ 12 * iv.length + 6 := by
  have hlo := fstWord_length_le iv; have hhi := sndWord_length_le iv
  let lo := fstWord iv; let hi := sndWord iv
  let hiPad := if hi.length == lo.length then hi else lo
  have hpad : hiPad.length ≤ iv.length := by dsimp only [hiPad]; split <;> assumption
  have heq : lo.length = hiPad.length := by
    dsimp only [hiPad]; split
    · rename_i h; exact (beq_iff_eq.mp h).symm
    · rfl
  have hmid : (bvMid lo hiPad).length = lo.length := bvMid_length heq
  have hsucc : (bvSucc (bvMid lo hiPad)).length = lo.length := by rw [bvSucc_length, hmid]
  change (if !bvLe lo hiPad then [] else if lo == hiPad then encodeWordList [iv]
    else encodeWordList [pairWord lo (bvMid lo hiPad), pairWord (bvSucc (bvMid lo hiPad)) hiPad]).length ≤
      12 * iv.length + 6
  split
  · simp
  · split <;> simp only [encodeWordList, pairWord_length, List.length_nil] <;> omega

/-- Word-level `splitIntervalsW` is computable in `CorePolyTimeFn`. -/
theorem core_splitIntervalsW_local {isFn : Word → Word} (his : CorePolyTimeFn isFn) :
    CorePolyTimeFn (fun u => splitIntervalsW (isFn u)) := by
  rcases his with ⟨wi⟩
  exact core_flatMapWordListW ⟨wi⟩ (core_const []) (core_comp core_splitIntervalW_local core_fst)
    (12 * wi.coeff + 6) wi.deg fun u w hw => by
      have h1 : 1 ≤ (u.length + 1) ^ wi.deg := Nat.pow_pos (Nat.succ_pos _)
      have hbd := Nat.le_trans hw (wi.len_le u)
      have hsl := splitIntervalW_length_le_local w
      rw [Nat.add_mul, Nat.mul_assoc]; omega

private theorem splitIntervalW_encode_local {m : Nat} {iv : Interval}
    (hle : iv.1 ≤ iv.2) (hhi : iv.2 < 2 ^ m) :
    splitIntervalW (pairWord (natToWordLsb m iv.1) (natToWordLsb m iv.2)) =
      encodeWordList ((splitInterval iv).map fun ab => pairWord (natToWordLsb m ab.1) (natToWordLsb m ab.2)) := by
  let lo := natToWordLsb m iv.1; let hi := natToWordLsb m iv.2
  have hwlo : wordToNat lo = iv.1 := wordToNat_natToWordLsb m iv.1 (Nat.lt_of_le_of_lt hle hhi)
  have hwhi : wordToNat hi = iv.2 := wordToNat_natToWordLsb m iv.2 hhi
  have hleq : lo.length = hi.length := by simp [lo, hi]
  have hble : bvLe lo hi = true := (bvLe_iff hleq).mpr (by rw [hwlo, hwhi]; exact hle)
  have hlen_beq : ((natToWordLsb m iv.2).length == (natToWordLsb m iv.1).length) = true := by simp
  have hble' : bvLe (natToWordLsb m iv.1) (natToWordLsb m iv.2) = true := hble
  dsimp only [splitIntervalW, splitInterval]
  simp only [fstWord_pairWord, sndWord_pairWord, hlen_beq, ↓reduceIte, hble',
    Bool.not_true, Bool.false_eq_true]
  by_cases hlt : iv.1 < iv.2
  · have hne : natToWordLsb m iv.1 ≠ natToWordLsb m iv.2 := fun h => by
      have : wordToNat lo = wordToNat hi := congrArg wordToNat h; omega
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hlt]
    let mid := bvMid lo hi
    have hmlen : mid.length = m := (bvMid_length hleq).trans (natToWordLsb_length m iv.1)
    have hmval : wordToNat mid = (iv.1 + iv.2) / 2 := by rw [wordToNat_bvMid hleq, hwlo, hwhi]
    have hm_enc : bvMid (natToWordLsb m iv.1) (natToWordLsb m iv.2) =
        natToWordLsb m ((iv.1 + iv.2) / 2) := by
      simpa only [mid, lo, hi, hmlen, hmval] using (natToWordLsb_wordToNat mid).symm
    have hsucc_lt : wordToNat mid + 1 < 2 ^ mid.length := by rw [hmval, hmlen]; omega
    have hsval : wordToNat (bvSucc mid) = (iv.1 + iv.2) / 2 + 1 := by rw [wordToNat_bvSucc hsucc_lt, hmval]
    have hslen : (bvSucc mid).length = m := by rw [bvSucc_length, hmlen]
    have hs_enc : bvSucc (bvMid (natToWordLsb m iv.1) (natToWordLsb m iv.2)) =
        natToWordLsb m ((iv.1 + iv.2) / 2 + 1) := by
      simpa only [mid, lo, hi, hslen, hsval] using (natToWordLsb_wordToNat (bvSucc mid)).symm
    rw [hs_enc, hm_enc]; rfl
  · have heq : iv.2 = iv.1 := by omega
    simp [heq]

/-- `splitIntervalsW` commutes with `encodeWordList` on `StrictlyOrdered` bounded interval lists. -/
theorem splitIntervalsW_encode_local {m : Nat} {Is : List Interval}
    (hso : StrictlyOrdered Is) (hup : ∀ iv ∈ Is, iv.2 < 2 ^ m) :
    let encIv : Interval → Word := fun iv => pairWord (natToWordLsb m iv.1) (natToWordLsb m iv.2)
    splitIntervalsW (encodeWordList (Is.map encIv)) = encodeWordList ((splitIntervals Is).map encIv) := by
  intro encIv
  unfold splitIntervalsW splitIntervals
  rw [flatMapWordListW_encodeWordList]
  have haux : ∀ (ls : List Interval), (∀ iv ∈ ls, iv.1 ≤ iv.2 ∧ iv.2 < 2 ^ m) →
      ((ls.map encIv).flatMap fun iv => decodeWordList (splitIntervalW iv)) =
        (ls.flatMap splitInterval).map encIv := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons iv rest ih =>
        intro hall
        obtain ⟨hle, hlt⟩ := hall iv (List.mem_cons_self ..)
        simp only [List.map_cons, List.flatMap_cons, List.map_append]
        congr 1
        · dsimp only [encIv]
          rw [splitIntervalW_encode_local hle hlt,
            OgiwaraWatanabePeqNPTheorem.decodeWordList_encodeWordList]
        · exact ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
  rw [haux Is fun iv hiv => ⟨hso.1 iv hiv, hup iv hiv⟩]

/-- Length envelope `wat92MaxLenU sU mU` bounding any encoded list of `≤ 2 * s + 1` intervals of
`m`-bit words (`(2 * s + 1) * (6 * m + 3)` unary bits). -/
def wat92MaxLenU (sU mU : Word) : Word :=
  unaryWord ((2 * sU.length + 1) * (6 * mU.length + 3))

/-- `wat92MaxLenU` is computable in `CorePolyTimeFn`. -/
theorem core_wat92MaxLenU {sFn mFn : Word → Word}
    (hs : CorePolyTimeFn sFn) (hm : CorePolyTimeFn mFn) :
    CorePolyTimeFn (fun u => wat92MaxLenU (sFn u) (mFn u)) := by
  have h1 : CorePolyTimeFn (fun u => true :: unaryMulNat 2 (sFn u)) :=
    core_consBit_of (core_unaryMulNat 2 hs) true
  have h2 : CorePolyTimeFn (fun u => true :: true :: true :: unaryMulNat 6 (mFn u)) :=
    core_consBit_of (core_consBit_of (core_consBit_of (core_unaryMulNat 6 hm) true) true) true
  exact (PNP.HeytingFPBinaryBridge.core_unaryLenMul h1 h2).of_eq fun u => by
    simp [wat92MaxLenU, unaryWord, unaryMulNat]

/-- One guarded step of `wat92PruneLoopW` inside `Nat.repeat`: if `isW` has `> 2 * s + 1` intervals,
evaluate `recFn (pairWord x (fstWord iv))` on `tailWordListW isW` and apply `wat92PruneStepW`,
clamping length to `isW.length` on malformed inputs. -/
def wat92PruneOneGuardW (recFn : Word → Word) (sU x isW : Word) : Word :=
  if unaryLeW (countWordListW isW) (true :: unaryMulNat 2 sU) then isW
  else
    let recsW := OgiwaraWatanabePeqNPTheorem.mapWordListW
      (fun iv ctx => recFn (pairWord ctx (fstWord iv))) (tailWordListW isW) x
    let nextW := wat92PruneStepW sU isW recsW
    if unaryLeW nextW isW then nextW else isW

/-- `wat92PruneOneGuardW` is computable in `CorePolyTimeFn`. -/
theorem core_wat92PruneOneGuardW {recFn : Word → Word} (hrec : CorePolyTimeFn recFn)
    {sFn xFn isFn : Word → Word}
    (hs : CorePolyTimeFn sFn) (hx : CorePolyTimeFn xFn) (his : CorePolyTimeFn isFn) :
    CorePolyTimeFn (fun u => wat92PruneOneGuardW recFn (sFn u) (xFn u) (isFn u)) := by
  rcases hrec with ⟨wr⟩
  rcases hx with ⟨wx⟩
  rcases his with ⟨wis⟩
  have hcond := core_unaryLeW (core_countWordListW ⟨wis⟩) (core_consBit_of (core_unaryMulNat 2 hs) true)
  have hf_map : CorePolyTimeFn (fun p => recFn (pairWord (sndWord p) (fstWord (fstWord p)))) :=
    core_comp ⟨wr⟩ (core_pair core_snd (core_fst_of core_fst))
  let D := max wx.deg wis.deg
  let C := wr.coeff * (2 * wx.coeff + wis.coeff + 2) ^ wr.deg
  have hrecsW := @OgiwaraWatanabePeqNPTheorem.core_mapWordListW
    (fun iv ctx => recFn (pairWord ctx (fstWord iv))) _ _
    (core_tailWordListW ⟨wis⟩) ⟨wx⟩ hf_map C (D * wr.deg)
    (fun u w hw => by
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hw_le : w.length ≤ (isFn u).length :=
        Nat.le_trans hw (OgiwaraWatanabePeqNPTheorem.tailWordListW_length_le (isFn u))
      have hfst : (fstWord w).length ≤ (isFn u).length := Nat.le_trans (fstWord_length_le w) hw_le
      have harg : (pairWord (xFn u) (fstWord w)).length + 1 ≤
          (2 * wx.coeff + wis.coeff + 2) * (u.length + 1) ^ D := by
        have h1 : (xFn u).length ≤ wx.coeff * (u.length + 1) ^ D :=
          Nat.le_trans (wx.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
        have h2 : (fstWord w).length ≤ wis.coeff * (u.length + 1) ^ D :=
          Nat.le_trans hfst (Nat.le_trans (wis.len_le u)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _))))
        have h1pow : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
        rw [pairWord_length, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
        omega
      have hpow := Nat.pow_le_pow_left harg wr.deg
      rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
      have hrl := wr.toPolyWitness.len_le (pairWord (xFn u) (fstWord w))
      calc (recFn (pairWord (xFn u) (fstWord w))).length
          ≤ wr.coeff * ((pairWord (xFn u) (fstWord w)).length + 1) ^ wr.deg := hrl
        _ ≤ wr.coeff * ((2 * wx.coeff + wis.coeff + 2) ^ wr.deg * (u.length + 1) ^ (D * wr.deg)) :=
            Nat.mul_le_mul_left _ hpow
        _ = C * (u.length + 1) ^ (D * wr.deg) := by dsimp only [C]; ring)
  have hnext := core_wat92PruneStepW hs ⟨wis⟩ hrecsW
  have hguard := core_iteBool (core_unaryLeW hnext ⟨wis⟩) hnext ⟨wis⟩
  exact (core_iteBool hcond ⟨wis⟩ hguard).of_eq fun _ => rfl

/-- One bisection-and-pruning round in `WordProg` / `CorePolyTimeFn`:
split every surviving interval at its midpoint (`splitIntervalsW`), then run `2 * s + 1` iterations
of Watanabe's exact sign-aware `wat92PruneOneGuardW` to compress back to `≤ 2 * s + 1` intervals. -/
def wat92BisectStepW (recFn : Word → Word) (sU x mU isW : Word) : Word :=
  let splitW := splitIntervalsW isW
  let pruned := Nat.repeat (fun acc => wat92PruneOneGuardW recFn sU x acc) (2 * sU.length + 1) splitW
  if unaryLeW pruned (wat92MaxLenU sU mU) then pruned else isW

/-- `wat92BisectStepW` is computable in `CorePolyTimeFn`. -/
theorem core_wat92BisectStepW {recFn : Word → Word} (hrec : CorePolyTimeFn recFn)
    {sFn xFn mFn isFn : Word → Word}
    (hs : CorePolyTimeFn sFn) (hx : CorePolyTimeFn xFn)
    (hm : CorePolyTimeFn mFn) (his : CorePolyTimeFn isFn) :
    CorePolyTimeFn (fun u => wat92BisectStepW recFn (sFn u) (xFn u) (mFn u) (isFn u)) := by
  have hsplit := core_splitIntervalsW_local his
  rcases hsplit with ⟨wsp⟩
  have hbd := core_consBit_of (core_unaryMulNat 2 hs) true
  have hstep := core_wat92PruneOneGuardW hrec (core_comp hs (core_snd_of core_snd))
    (core_comp hx (core_snd_of core_snd)) (core_fst_of core_snd)
  have hpruned : CorePolyTimeFn (fun u =>
      Nat.repeat (fun acc => wat92PruneOneGuardW recFn (sFn u) (xFn u) acc)
        (true :: unaryMulNat 2 (sFn u)).length (splitIntervalsW (isFn u))) :=
    @core_loopN_bounded (fun u => true :: unaryMulNat 2 (sFn u))
      (fun u => splitIntervalsW (isFn u))
      (fun acc u => wat92PruneOneGuardW recFn (sFn u) (xFn u) acc)
      hbd ⟨wsp⟩ hstep (fun u acc => acc.length ≤ (splitIntervalsW (isFn u)).length)
      wsp.coeff wsp.deg
      (fun _ => Nat.le_refl _)
      (fun u acc hacc => by
        refine ⟨Nat.le_trans hacc (wsp.len_le u), ?_⟩
        dsimp only [wat92PruneOneGuardW]
        split
        · exact hacc
        · split
          · rename_i hle
            simp only [OgiwaraWatanabePeqNPTheorem.unaryLeW_eq, decide_eq_true_eq] at hle
            exact Nat.le_trans hle hacc
          · exact hacc)
  have hpruned' : CorePolyTimeFn (fun u =>
      Nat.repeat (fun acc => wat92PruneOneGuardW recFn (sFn u) (xFn u) acc)
        (2 * (sFn u).length + 1) (splitIntervalsW (isFn u))) :=
    hpruned.of_eq fun u => by simp [unaryMulNat]
  have hmax := core_wat92MaxLenU hs hm
  exact (core_iteBool (core_unaryLeW hpruned' hmax) hpruned' his).of_eq fun _ => rfl

/-- **Watanabe's Exact Sign-Aware Polynomial-Time `SAT` Solver (`wat92SatSolver`):**
Given a `1-tt` left-set record emitter `recFn : Word → Word` and polynomial unary sparsity bound
`sFn : Word → Word`, maintains at most `2 * s + 1` candidate intervals across `m = |leadingTrues x|`
bisection rounds and checks whether any surviving endpoint satisfies `x`. -/
def wat92SatSolver (recFn sFn : Word → Word) (x : Word) : Bool :=
  let mU := leadingTrues x
  let z0 := List.replicate mU.length false
  let is0 := encodeWordList [pairWord z0 mU]
  let isFin := Nat.repeat (fun acc => wat92BisectStepW recFn (sFn x) x mU acc) mU.length is0
  anyWordListW (fun iv ctx => evalFormulaWord ctx (fstWord iv) == [true]) isFin x

/-- `wat92SatSolver recFn sFn` lies in `InP` (computable by a clocked `WordProg`). -/
theorem wat92SatSolver_inP {recFn sFn : Word → Word}
    (hrec : CorePolyTimeFn recFn) (hs : CorePolyTimeFn sFn) :
    InP (wat92SatSolver recFn sFn) := by
  rw [InP, polyWordFn_iff_corePolyTimeFn]
  have hmU : CorePolyTimeFn leadingTrues := core_leadingTrues core_id
  have hz0 : CorePolyTimeFn (fun x => List.replicate (leadingTrues x).length false) :=
    core_zeroOutBits hmU
  have his0 : CorePolyTimeFn (fun x =>
      encodeWordList [pairWord (List.replicate (leadingTrues x).length false) (leadingTrues x)]) :=
    core_pair (core_pair hz0 hmU) (core_const [])
  have hstep := core_wat92BisectStepW hrec (core_comp hs (core_snd_of core_snd))
    (core_snd_of core_snd) (core_leadingTrues (core_snd_of core_snd)) (core_fst_of core_snd)
  rcases core_wat92MaxLenU hs hmU with ⟨wm⟩
  have hloop := @core_loopN_bounded leadingTrues
    (fun x => encodeWordList [pairWord (List.replicate (leadingTrues x).length false) (leadingTrues x)])
    (fun acc x => wat92BisectStepW recFn (sFn x) x (leadingTrues x) acc)
    hmU his0 hstep (fun x acc => acc.length ≤ (wat92MaxLenU (sFn x) (leadingTrues x)).length)
    wm.coeff wm.deg
    (fun x => by
      have hlen0 : (encodeWordList [pairWord (List.replicate (leadingTrues x).length false)
          (leadingTrues x)]).length = 6 * (leadingTrues x).length + 3 := by
        simp only [encodeWordList, pairWord_length, List.length_replicate, List.length_nil]; omega
      rw [hlen0, wat92MaxLenU, unaryWord_length]
      exact Nat.le_mul_of_pos_left _ (by omega))
    (fun x acc hacc => by
      refine ⟨Nat.le_trans hacc (wm.len_le x), ?_⟩
      dsimp only [wat92BisectStepW]
      split
      · rename_i hle
        simp only [OgiwaraWatanabePeqNPTheorem.unaryLeW_eq, decide_eq_true_eq] at hle
        exact hle
      · exact hacc)
  exact (@core_anyWordListW (fun iv ctx => evalFormulaWord ctx (fstWord iv) == [true]) _ _
    hloop core_id (core_eq (core_evalFormulaWord core_snd (core_fst_of core_fst)) (core_const [true]))).of_eq
    fun _ => rfl

private theorem encodeWordList_iv_length_le {m : Nat} (Is : List Interval) :
    let encIv : Interval → Word := fun iv => pairWord (natToWordLsb m iv.1) (natToWordLsb m iv.2)
    (encodeWordList (Is.map encIv)).length = Is.length * (6 * m + 3) := by
  intro encIv
  induction Is with
  | nil => simp [encodeWordList]
  | cons iv rest ih =>
      simp only [List.map_cons, encodeWordList, pairWord_length, encIv, natToWordLsb_length,
        List.length_cons, ih]
      ring

private theorem repeat_wat92PruneOneGuardW_eq {recFn : Word → Word} {S : Lang}
    {cs ks s kMax qLenMax m : Nat} {x : Word} {mkRec : Nat → OneTTRec}
    (hS : SparseCensus S cs ks) (hs : cs * (qLenMax + 1) ^ ks ≤ s)
    (hrec_eq : ∀ v < 2 ^ m, recFn (pairWord x (natToWordLsb m v)) = encodeOneTTRec (mkRec v))
    (hmk : ∀ v < 2 ^ m, (mkRec v).q.length ≤ qLenMax ∧ (mkRec v).eval S = decide (v ≤ kMax)) :
    ∀ (fuel : Nat) (Is : List Interval),
      Is.length ≤ fuel + (2 * s + 1) →
      StrictlyOrdered Is → (∀ iv ∈ Is, iv.2 < 2 ^ m) → InIntervals kMax Is →
      let encIv : Interval → Word := fun iv => pairWord (natToWordLsb m iv.1) (natToWordLsb m iv.2)
      ∃ Is' : List Interval,
        Nat.repeat (fun acc => wat92PruneOneGuardW recFn (unaryWord s) x acc) fuel
          (encodeWordList (Is.map encIv)) = encodeWordList (Is'.map encIv) ∧
        Is'.Sublist Is ∧ Is'.length ≤ 2 * s + 1 ∧ StrictlyOrdered Is' ∧
        (∀ iv ∈ Is', iv.2 < 2 ^ m) ∧ InIntervals kMax Is'
  | 0, Is, hfuel, hso, hup, hin => by
      intro encIv
      exact ⟨Is, rfl, List.Sublist.refl Is, by omega, hso, hup, hin⟩
  | fuel + 1, Is, hfuel, hso, hup, hin => by
      intro encIv
      have hrep_step : ∀ {α : Type} (f : α → α) (n : Nat) (a : α),
          Nat.repeat f (n + 1) a = Nat.repeat f n (f a) := by
        intro α f n
        induction n with
        | zero => intro _; rfl
        | succ n ihn => intro a; change f (Nat.repeat f (n + 1) a) = f (Nat.repeat f n (f a)); rw [ihn]
      rw [hrep_step]
      have hcnt : countWordListW (encodeWordList (Is.map encIv)) = unaryWord Is.length := by
        rw [countWordListW_eq, OgiwaraWatanabePeqNPTheorem.decodeWordList_encodeWordList,
          List.length_map]
      have hle_eq : unaryLeW (countWordListW (encodeWordList (Is.map encIv)))
          (true :: unaryMulNat 2 (unaryWord s)) = decide (Is.length ≤ 2 * s + 1) := by
        rw [hcnt, OgiwaraWatanabePeqNPTheorem.unaryLeW_eq]
        simp [unaryMulNat]
      by_cases hle : Is.length ≤ 2 * s + 1
      · have hone : wat92PruneOneGuardW recFn (unaryWord s) x (encodeWordList (Is.map encIv)) =
            encodeWordList (Is.map encIv) := by
          unfold wat92PruneOneGuardW; rw [hle_eq]; simp [hle]
        rw [hone]
        exact repeat_wat92PruneOneGuardW_eq hS hs hrec_eq hmk fuel Is (by omega) hso hup hin
      · have hbig : 2 * s + 2 ≤ Is.length := by omega
        let recs : List OneTTRec := Is.tail.map fun iv => mkRec iv.1
        have htail_eq : tailWordListW (encodeWordList (Is.map encIv)) =
            encodeWordList (Is.tail.map encIv) := by
          cases Is with
          | nil => simp at hbig
          | cons hd tl =>
              simp [tailWordListW, encodeWordList, isPairWord_pairWord, sndWord_pairWord]
        have hmap_eq : OgiwaraWatanabePeqNPTheorem.mapWordListW
            (fun iv ctx => recFn (pairWord ctx (fstWord iv)))
            (tailWordListW (encodeWordList (Is.map encIv))) x =
            encodeWordList (recs.map encodeOneTTRec) := by
          rw [htail_eq, OgiwaraWatanabePeqNPTheorem.mapWordListW_encodeWordList]
          congr 1
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun iv hiv => ?_
          have hiv_mem : iv ∈ Is := List.mem_of_mem_tail hiv
          have hiv_lt : iv.1 < 2 ^ m := Nat.lt_of_le_of_lt (hso.1 iv hiv_mem) (hup iv hiv_mem)
          simp only [Function.comp_apply, encIv, fstWord_pairWord, hrec_eq iv.1 hiv_lt]
        have hstep_eq : wat92PruneStepW (unaryWord s) (encodeWordList (Is.map encIv))
            (encodeWordList (recs.map encodeOneTTRec)) =
            encodeWordList ((wat92PruneStep s Is recs).map encIv) :=
          wat92PruneStepW_encode s Is recs
        have halign : BoundaryAligned Is recs S kMax qLenMax := by
          refine ⟨?_, fun i hi => ?_⟩
          · cases Is with
            | nil => simp at hbig
            | cons _ tl => simp [recs]
          · cases Is with
            | nil => simp at hbig
            | cons hd tl =>
                simp only [recs, List.tail_cons, List.length_map] at hi
                simp only [recs, List.tail_cons, List.getElem_map, List.getElem_cons_succ]
                have hmem : tl[i] ∈ hd :: tl := List.mem_cons_of_mem _ (List.getElem_mem hi)
                exact hmk tl[i].1 (Nat.lt_of_le_of_lt (hso.1 _ hmem) (hup _ hmem))
        obtain ⟨hsub1, hlt1, hso1, hin1⟩ :=
          wat92_prune_interval_chain hS hs hso hin halign hbig
        have hup1 : ∀ iv ∈ wat92PruneStep s Is recs, iv.2 < 2 ^ m :=
          fun iv hiv => hup iv (hsub1.mem hiv)
        have hlen_le : (encodeWordList ((wat92PruneStep s Is recs).map encIv)).length ≤
            (encodeWordList (Is.map encIv)).length := by
          rw [encodeWordList_iv_length_le, encodeWordList_iv_length_le]
          exact Nat.mul_le_mul_right _ (Nat.le_of_lt hlt1)
        have hone : wat92PruneOneGuardW recFn (unaryWord s) x (encodeWordList (Is.map encIv)) =
            encodeWordList ((wat92PruneStep s Is recs).map encIv) := by
          unfold wat92PruneOneGuardW
          rw [hle_eq]
          simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, hmap_eq, hstep_eq,
            OgiwaraWatanabePeqNPTheorem.unaryLeW_eq, hlen_le, decide_true]
        rw [hone]
        obtain ⟨Is', heq', hsub2, hlen2, hso2, hup2, hin2⟩ :=
          repeat_wat92PruneOneGuardW_eq hS hs hrec_eq hmk fuel (wat92PruneStep s Is recs)
            (by omega) hso1 hup1 hin1
        exact ⟨Is', heq', hsub2.trans hsub1, hlen2, hso2, hup2, hin2⟩

private theorem wat92BisectStepW_repeat_spec {recFn : Word → Word} {S : Lang}
    {cs ks s kMax qLenMax m : Nat} {x : Word} {mkRec : Nat → OneTTRec}
    (hS : SparseCensus S cs ks) (hs : cs * (qLenMax + 1) ^ ks ≤ s)
    (hrec_eq : ∀ v < 2 ^ m, recFn (pairWord x (natToWordLsb m v)) = encodeOneTTRec (mkRec v))
    (hmk : ∀ v < 2 ^ m, (mkRec v).q.length ≤ qLenMax ∧ (mkRec v).eval S = decide (v ≤ kMax)) :
    ∀ (r : Nat) (Is : List Interval),
      Is.length ≤ 2 * s + 1 →
      StrictlyOrdered Is → (∀ iv ∈ Is, iv.2 < 2 ^ m) → InIntervals kMax Is →
      let encIv : Interval → Word := fun iv => pairWord (natToWordLsb m iv.1) (natToWordLsb m iv.2)
      ∃ Is' : List Interval,
        Nat.repeat (fun acc => wat92BisectStepW recFn (unaryWord s) x (unaryWord m) acc) r
          (encodeWordList (Is.map encIv)) = encodeWordList (Is'.map encIv) ∧
        Is'.length ≤ 2 * s + 1 ∧ StrictlyOrdered Is' ∧ (∀ iv ∈ Is', iv.2 < 2 ^ m) ∧
        maxWidth Is' ≤ maxWidth Is / 2 ^ r ∧ InIntervals kMax Is'
  | 0, Is, hlen, hso, hup, hin => by
      intro encIv
      exact ⟨Is, rfl, hlen, hso, hup, by simp, hin⟩
  | r + 1, Is, hlen, hso, hup, hin => by
      intro encIv
      have hrep_step : ∀ {α : Type} (f : α → α) (n : Nat) (a : α),
          Nat.repeat f (n + 1) a = Nat.repeat f n (f a) := by
        intro α f n
        induction n with
        | zero => intro _; rfl
        | succ n ihn => intro a; change f (Nat.repeat f (n + 1) a) = f (Nat.repeat f n (f a)); rw [ihn]
      rw [hrep_step]
      have hsp_eq := splitIntervalsW_encode_local hso hup
      have hsp_so := splitIntervals_strictlyOrdered hso
      have hsp_up := splitIntervals_upper_lt hup
      have hsp_in := splitIntervals_inIntervals hin
      have hsp_len : (splitIntervals Is).length ≤ (2 * s + 1) + (2 * s + 1) := by
        have := splitIntervals_length_le Is; omega
      obtain ⟨Is1, hpr1, hsub1, hlen1, hso1, hup1, hin1⟩ :=
        repeat_wat92PruneOneGuardW_eq hS hs hrec_eq hmk (2 * s + 1) (splitIntervals Is)
          hsp_len hsp_so hsp_up hsp_in
      have hmw1 : maxWidth Is1 ≤ maxWidth Is / 2 :=
        Nat.le_trans (maxWidth_le_of_sublist hsub1) splitIntervals_maxWidth_le
      have hmax_ok : (encodeWordList (Is1.map encIv)).length ≤
          (wat92MaxLenU (unaryWord s) (unaryWord m)).length := by
        rw [encodeWordList_iv_length_le, wat92MaxLenU, unaryWord_length, unaryWord_length,
          unaryWord_length]
        exact Nat.mul_le_mul_right _ hlen1
      have hbis1 : wat92BisectStepW recFn (unaryWord s) x (unaryWord m)
          (encodeWordList (Is.map encIv)) = encodeWordList (Is1.map encIv) := by
        unfold wat92BisectStepW
        dsimp only
        rw [hsp_eq, unaryWord_length, hpr1, OgiwaraWatanabePeqNPTheorem.unaryLeW_eq]
        have hmax' : (encodeWordList (Is1.map fun iv => pairWord (natToWordLsb m iv.1) (natToWordLsb m iv.2))).length ≤
            (wat92MaxLenU (unaryWord s) (unaryWord m)).length := hmax_ok
        simp [hmax', encIv]
      rw [hbis1]
      obtain ⟨Is2, heq2, hlen2, hso2, hup2, hmw2, hin2⟩ :=
        wat92BisectStepW_repeat_spec hS hs hrec_eq hmk r Is1 hlen1 hso1 hup1 hin1
      refine ⟨Is2, heq2, hlen2, hso2, hup2, ?_, hin2⟩
      exact Nat.le_trans hmw2 (by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right hmw1)

private theorem anyWordListW_eq_false_of_forall_local (p : Word → Word → Bool) (xs ctx : Word)
    (hfalse : ∀ w, p w ctx = false) : anyWordListW p xs ctx = false := by
  unfold anyWordListW
  suffices h : ∀ ws : List Word,
      ws.foldl (fun acc w => if acc == [true] then [true] else [p w ctx]) [false] = [false] by
    rw [h (decodeWordList xs)]; rfl
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.foldl_cons, show ([false] == [true]) = false by rfl,
        Bool.false_eq_true, ↓reduceIte, hfalse w, ih]

/-- **Exact Correctness of `wat92SatSolver`:** whenever `recFn` encodes a `1-tt` reduction from
`leftSatLang` to a sparse set `S` under unary census bound `sFn`, `wat92SatSolver recFn sFn x = satLang x`
for every binary word `x`. -/
theorem wat92SatSolver_eq_satLang {recFn sFn : Word → Word} {S : Lang}
    {cs ks : Nat} (hS : SparseCensus S cs ks)
    (hspec : ∀ x : Word, ∃ s qLenMax : Nat,
      sFn x = unaryWord s ∧ cs * (qLenMax + 1) ^ ks ≤ s ∧
      ∀ w : Word, w.length = (leadingTrues x).length →
        ∃ r : OneTTRec, recFn (pairWord x w) = encodeOneTTRec r ∧
          r.q.length ≤ qLenMax ∧ r.eval S = leftSatLang (pairWord x w)) :
    ∀ x : Word, wat92SatSolver recFn sFn x = satLang x := by
  intro x
  cases hsat : satLang x with
  | false =>
      dsimp only [wat92SatSolver]
      exact anyWordListW_eq_false_of_forall_local _ _ x fun iv => by
        rw [evalFormulaWord_of_satWord_false hsat (fstWord iv)]; rfl
  | true =>
      cases hd : decodeFormula x with
      | none => simp [satLang, satWord, hd] at hsat
      | some mf =>
          rcases mf with ⟨m, f⟩
          have hx_eq : x = encodeFormula f := decodeFormula_sound hd
          subst hx_eq
          obtain ⟨s, qLenMax, hs_eq, hs_bd, hrec_at⟩ := hspec (encodeFormula f)
          obtain ⟨kMax, hkMax_lt, hkMax_ev, hkMax_iff⟩ :=
            (wat92_leftSet_monotone_interval f).2.1 hsat
          have hlt_eq : leadingTrues (encodeFormula f) = unaryWord m := by
            simp [leadingTrues_encodeFormula, unaryWord]
          let mkRec : Nat → OneTTRec := fun v =>
            decodeOneTTRec (recFn (pairWord (encodeFormula f) (natToWordLsb m v)))
          have hrec_eq : ∀ v < 2 ^ m,
              recFn (pairWord (encodeFormula f) (natToWordLsb m v)) = encodeOneTTRec (mkRec v) := by
            intro v _
            obtain ⟨r, hr_enc, _, _⟩ := hrec_at (natToWordLsb m v) (by simp [hlt_eq])
            dsimp only [mkRec]; rw [hr_enc, decodeOneTTRec_encodeOneTTRec]
          have hmk : ∀ v < 2 ^ m,
              (mkRec v).q.length ≤ qLenMax ∧ (mkRec v).eval S = decide (v ≤ kMax) := by
            intro v hv
            obtain ⟨r, hr_enc, hr_len, hr_ev⟩ := hrec_at (natToWordLsb m v) (by simp [hlt_eq])
            have hmk_eq : mkRec v = r := by dsimp only [mkRec]; rw [hr_enc, decodeOneTTRec_encodeOneTTRec]
            rw [hmk_eq]
            refine ⟨hr_len, ?_⟩
            rw [hr_ev]
            apply Bool.eq_iff_iff.mpr
            rw [hkMax_iff (natToWordLsb m v) (natToWordLsb_length m v),
              wordToNat_natToWordLsb m v hv, decide_eq_true_eq]
          let encIv : Interval → Word := fun iv => pairWord (natToWordLsb m iv.1) (natToWordLsb m iv.2)
          have hz0_eq : List.replicate m false = natToWordLsb m 0 := by
            have haux : ∀ k : Nat, List.replicate k false = natToWordLsb k 0 := by
              intro k
              induction k with
              | zero => rfl
              | succ k ih => simp [List.replicate_succ, natToWordLsb, ih]
            exact haux m
          have hm1_eq : unaryWord m = natToWordLsb m (2 ^ m - 1) := by
            have hlt_all : ∀ k : Nat, wordToNat (List.replicate k true) = 2 ^ k - 1 := by
              intro k
              induction k with
              | zero => rfl
              | succ k ih =>
                  simp only [List.replicate_succ, wordToNat, ↓reduceIte, ih, Nat.pow_succ]
                  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
                  omega
            have h1 := (natToWordLsb_wordToNat (List.replicate m true)).symm
            rw [List.length_replicate, hlt_all m] at h1
            exact h1
          have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
          have hIs0_so : StrictlyOrdered [(0, 2 ^ m - 1)] := strictlyOrdered_singleton (Nat.zero_le _)
          have hIs0_up : ∀ iv ∈ ([(0, 2 ^ m - 1)] : List Interval), iv.2 < 2 ^ m := by
            intro iv hiv; simp only [List.mem_singleton] at hiv; subst hiv; omega
          have hIs0_in : InIntervals kMax [(0, 2 ^ m - 1)] :=
            ⟨(0, 2 ^ m - 1), List.mem_singleton_self _, Nat.zero_le _, by omega⟩
          obtain ⟨IsFin, hFin_eq, _, hFin_so, _, hFin_mw, hFin_in⟩ :=
            wat92BisectStepW_repeat_spec hS hs_bd hrec_eq hmk m [(0, 2 ^ m - 1)]
              (by simp) hIs0_so hIs0_up hIs0_in
          have hmw0 : maxWidth [(0, 2 ^ m - 1)] = 2 ^ m - 1 := by
            simp [maxWidth]
          have hmw_zero : maxWidth IsFin = 0 := by
            rw [hmw0] at hFin_mw
            have hdiv : (2 ^ m - 1) / 2 ^ m = 0 := Nat.div_eq_of_lt (by omega)
            omega
          obtain ⟨iv, hiv_mem, hiv_lo, hiv_hi⟩ := hFin_in
          have hiv_w : iv.2 - iv.1 = 0 := by
            have := width_le_maxWidth hiv_mem; omega
          have hiv_eq : iv.1 = kMax := by
            have := hFin_so.1 iv hiv_mem; omega
          unfold wat92SatSolver
          dsimp only
          rw [hlt_eq, unaryWord_length, hs_eq]
          have hpair0 : encodeWordList [pairWord (List.replicate m false) (unaryWord m)] =
              encodeWordList ([(0, 2 ^ m - 1)].map encIv) := by
            simp [encIv, hz0_eq, hm1_eq]
          rw [hpair0, hFin_eq, anyWordListW_encodeWordList]
          rw [List.any_eq_true]
          refine ⟨encIv iv, List.mem_map.mpr ⟨iv, hiv_mem, rfl⟩, ?_⟩
          simp only [encIv, fstWord_pairWord, hiv_eq, hkMax_ev, beq_self_eq_true]

/-- **Flagship Theorem 1 (Watanabe 1992 — `Left(SAT) ≤_{1-tt}^p SPARSE ⇒ SAT ∈ P`):**
From a `1-tt` reduction `leftSatLang ≤_{1-tt}^p S` to a sparse set `S`, `wat92SatSolver` decides
`satLang` in `InP` using a linear `2 * s + 1` interval frontier. -/
theorem wat92_leftSat_1tt_sparse_implies_inP_satLang {S : Lang}
    (hS : IsSparse S) (hred : Poly1TTRed leftSatLang S) : InP satLang := by
  rcases hS with ⟨cs, ks, hSc⟩
  rcases hred with ⟨w⟩
  obtain ⟨Cq, Dq, hq_bd⟩ := w.query_poly.len_bound
  let recFn : Word → Word := fun z => pairWord (w.query z) (encodeOneTTType (w.op z))
  have hrecCore : CorePolyTimeFn recFn :=
    core_pair ((polyWordFn_iff_corePolyTimeFn _).mp w.query_poly)
      ((polyWordFn_iff_corePolyTimeFn _).mp w.op_poly)
  let Cq' := Cq * 4 ^ Dq + 1
  let Cs := cs * (Cq' + 1) ^ ks
  let Ds := Dq * ks
  let sFn : Word → Word := fun x => List.replicate (Cs * (x.length + 1) ^ Ds) true
  have hsCore : CorePolyTimeFn sFn := core_polyBudget Cs Ds
  have hsolverP : InP (wat92SatSolver recFn sFn) := wat92SatSolver_inP hrecCore hsCore
  refine inP_of_eq hsolverP (wat92SatSolver_eq_satLang hSc fun x => ?_)
  let qLenMax := Cq' * (x.length + 1) ^ Dq
  refine ⟨Cs * (x.length + 1) ^ Ds, qLenMax, rfl, ?_, fun wc hwc => ?_⟩
  · have h1 : 1 ≤ (x.length + 1) ^ Dq := Nat.pow_pos (Nat.succ_pos _)
    have hq1 : qLenMax + 1 ≤ (Cq' + 1) * (x.length + 1) ^ Dq := by
      calc qLenMax + 1 = Cq' * (x.length + 1) ^ Dq + 1 := rfl
        _ ≤ Cq' * (x.length + 1) ^ Dq + (x.length + 1) ^ Dq := Nat.add_le_add_left h1 _
        _ = (Cq' + 1) * (x.length + 1) ^ Dq := by ring
    have hpow := Nat.pow_le_pow_left hq1 ks
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    calc cs * (qLenMax + 1) ^ ks
        ≤ cs * ((Cq' + 1) ^ ks * (x.length + 1) ^ (Dq * ks)) := Nat.mul_le_mul_left _ hpow
      _ = Cs * (x.length + 1) ^ Ds := by dsimp only [Cs, Ds]; ring
  · refine ⟨⟨w.query (pairWord x wc), w.op (pairWord x wc)⟩, rfl, ?_, (w.spec (pairWord x wc)).symm⟩
    have hm_le : (leadingTrues x).length ≤ x.length := by
      have haux : ∀ u : Word, (leadingTrues u).length ≤ u.length := by
        intro u; induction u with
        | nil => simp [leadingTrues]
        | cons b bs ih =>
            cases b
            · simp [leadingTrues]
            · simp [leadingTrues]; omega
      exact haux x
    have hpair_le : (pairWord x wc).length + 1 ≤ 4 * (x.length + 1) := by
      rw [pairWord_length, hwc]; omega
    have hpow := Nat.pow_le_pow_left hpair_le Dq
    rw [Nat.mul_pow] at hpow
    have h1 : 1 ≤ (x.length + 1) ^ Dq := Nat.pow_pos (Nat.succ_pos _)
    calc (w.query (pairWord x wc)).length
        ≤ Cq * ((pairWord x wc).length + 1) ^ Dq := hq_bd (pairWord x wc)
      _ ≤ Cq * (4 ^ Dq * (x.length + 1) ^ Dq) := Nat.mul_le_mul_left _ hpow
      _ = (Cq * 4 ^ Dq) * (x.length + 1) ^ Dq := by ring
      _ ≤ Cq' * (x.length + 1) ^ Dq := Nat.mul_le_mul_right _ (by dsimp only [Cq']; omega)

/-- **Flagship Theorem 1 (`wat92_np_1tt_sparse_implies_p_eq_np` — Watanabe 1992):**
If there exists a sparse set `S` that is `≤_{1-tt}^p`-hard for `InNP`, then `satLang ∈ InP`,
`P = NP` (`∀ L, InNP L → InP L`), and `P = coNP` (`∀ L, InCoNP L → InP L`). -/
theorem wat92_np_1tt_sparse_implies_p_eq_np {S : Lang}
    (hS : IsSparse S) (hhard : ∀ L : Lang, InNP L → Poly1TTRed L S) :
    InP satLang ∧ (∀ L : Lang, InNP L → InP L) ∧ (∀ L : Lang, InCoNP L → InP L) := by
  have hsatP : InP satLang :=
    wat92_leftSat_1tt_sparse_implies_inP_satLang hS (hhard leftSatLang leftSatLang_inNP)
  have hnp : ∀ L : Lang, InNP L → InP L := fun L hL =>
    polyManyOneRed_inP_of_target (satLang_np_complete hL) hsatP
  have hconp : ∀ L : Lang, InCoNP L → InP L := fun L hL => by
    have hc : InP (complLang L) := hnp (complLang L) hL
    simpa [complLang_complLang] using inP_compl hc
  exact ⟨hsatP, hnp, hconp⟩

/-- Direct `SAT ≤_{1-tt}^p SPARSE ⇒ P = NP` formulation (Watanabe 1992 Main Theorem). -/
theorem wat92_sat_1tt_sparse_implies_p_eq_np {S : Lang}
    (hS : IsSparse S) (hred : Poly1TTRed satLang S) :
    InP satLang ∧ (∀ L : Lang, InNP L → InP L) ∧ (∀ L : Lang, InCoNP L → InP L) :=
  wat92_np_1tt_sparse_implies_p_eq_np hS fun _ hL =>
    polyManyOne_comp_poly1TT (satLang_np_complete hL) hred

/-- Direct `co-SAT ≤_{1-tt}^p SPARSE ⇒ P = NP` and `NP ≤_{1-tt}^p co-SPARSE ⇒ P = NP` corollaries
via `1-tt` complement invariance. -/
theorem wat92_cosat_and_cosparse_1tt_implies_p_eq_np {S : Lang} (hS : IsSparse S) :
    (Poly1TTRed (complLang satLang) S → ∀ L : Lang, InNP L → InP L) ∧
    (Poly1TTRed satLang (complLang S) → ∀ L : Lang, InNP L → InP L) :=
  ⟨fun h => (wat92_sat_1tt_sparse_implies_p_eq_np hS ((poly1TTRed_compl_left_iff satLang S).mpr h)).2.1,
   fun h => (wat92_sat_1tt_sparse_implies_p_eq_np hS ((poly1TTRed_compl_right_iff satLang S).mpr h)).2.1⟩

/-- Tally-set specialization: `NP ≤_{1-tt}^p TALLY ⇒ P = NP`. -/
theorem wat92_np_1tt_tally_implies_p_eq_np {T : Lang}
    (hT : IsTally T) (hred : Poly1TTRed satLang T) :
    InP satLang ∧ (∀ L : Lang, InNP L → InP L) :=
  let h := wat92_sat_1tt_sparse_implies_p_eq_np (isTally_implies_isSparse hT) hred
  ⟨h.1, h.2.1⟩

/-! ## Section 3: Flagship Theorem 2 — `EXP` Has NO Sparse `≤_{1-tt}^p`-Hard Set & Tally `1-tt` vs `≤_m^p` Separation -/

/-- Elementary exponential domination: for every degree `d` and coefficient `a`, `2 ^ n` eventually
dominates `a * (n + 1) ^ d`. -/
theorem exists_two_pow_ge_poly : ∀ (d a : Nat), ∃ M : Nat, ∀ n ≥ M, a * (n + 1) ^ d ≤ 2 ^ n
  | 0, a =>
      ⟨a, fun n hn => by
        simp only [Nat.pow_zero, Nat.mul_one]
        exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
          (Nat.pow_le_pow_right (by decide) hn)⟩
  | d + 1, a => by
      obtain ⟨M₁, hM₁⟩ := exists_two_pow_ge_poly d (2 ^ d * a)
      have hlin : ∀ m ≥ 4, 2 * (m + 1) ≤ 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
            rw [Nat.pow_succ]
            omega
      refine ⟨max (2 * M₁) 8, fun n hn => ?_⟩
      have hm1 : M₁ ≤ n / 2 := by omega
      have hm4 : 4 ≤ n / 2 := by omega
      have hn_le : n + 1 ≤ 2 * (n / 2 + 1) := by omega
      have hpow1 : (n + 1) ^ d ≤ 2 ^ d * (n / 2 + 1) ^ d := by
        rw [← Nat.mul_pow]
        exact Nat.pow_le_pow_left hn_le d
      have hpart1 : a * (n + 1) ^ d ≤ 2 ^ (n / 2) := by
        calc a * (n + 1) ^ d
            ≤ a * (2 ^ d * (n / 2 + 1) ^ d) := Nat.mul_le_mul_left a hpow1
          _ = 2 ^ d * a * (n / 2 + 1) ^ d := by ring
          _ ≤ 2 ^ (n / 2) := hM₁ (n / 2) hm1
      have hpart2 : n + 1 ≤ 2 ^ (n - n / 2) := by
        calc n + 1 ≤ 2 * (n / 2 + 1) := hn_le
          _ ≤ 2 ^ (n / 2) := hlin (n / 2) hm4
          _ ≤ 2 ^ (n - n / 2) := Nat.pow_le_pow_right (by decide) (by omega)
      calc a * (n + 1) ^ (d + 1)
          = a * (n + 1) ^ d * (n + 1) := by rw [Nat.pow_succ]; ring
        _ ≤ 2 ^ (n / 2) * 2 ^ (n - n / 2) := Nat.mul_le_mul hpart1 hpart2
        _ = 2 ^ (n / 2 + (n - n / 2)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ n := by rw [Nat.add_sub_of_le (Nat.div_le_self n 2)]

/-- Pure functional semantics of `WordExpr.callBounded`: decode `code` and evaluate on `[arg]`
with step budget `bud.length`, defaulting to `[]` on decode failure or timeout. -/
def runBounded (code arg bud : Word) : Word :=
  match decodeExpr code with
  | none => []
  | some p =>
      match evalExpr bud.length [arg] p with
      | none => []
      | some (out, _) => out

/-- Uniform exponential-time `Word → Word` computability in `WordExpr`, running in
`2 ^ ((|x| + 2) ^ k)` steps for a fixed exponent `k`. -/
def ExpWordFn (f : Word → Word) : Prop :=
  ∃ (e : WordExpr) (k : Nat), IsClosed 1 e = true ∧
    ∀ x : Word, ∃ r, evalExpr (2 ^ ((x.length + 2) ^ k)) [x] e = some (f x, r)

/-- Pointwise extensionality for `ExpWordFn`. -/
theorem ExpWordFn.of_eq {f g : Word → Word} (hf : ExpWordFn f) (heq : ∀ x, f x = g x) :
    ExpWordFn g := by
  rcases hf with ⟨e, k, hc, hspec⟩
  exact ⟨e, k, hc, fun x => by simpa [heq x] using hspec x⟩

/-- Every `ExpWordFn` outputs words of length `≤ 2 ^ ((|x| + 2) ^ k)`. -/
theorem ExpWordFn.len_le {f : Word → Word} {e : WordExpr} {k : Nat}
    (hspec : ∀ x : Word, ∃ r, evalExpr (2 ^ ((x.length + 2) ^ k)) [x] e = some (f x, r))
    (x : Word) : (f x).length ≤ 2 ^ ((x.length + 2) ^ k) := by
  obtain ⟨r, hr⟩ := hspec x
  exact Nat.le_trans (evalExpr_length_le hr) (Nat.sub_le _ _)

/-- Every `CorePolyTimeFn` is an `ExpWordFn`. -/
theorem expWord_of_core {f : Word → Word} (hf : CorePolyTimeFn f) : ExpWordFn f := by
  rcases hf with ⟨w⟩
  refine ⟨w.prog, w.coeff + w.deg + 2, w.closed, fun x => ?_⟩
  obtain ⟨r, hr⟩ := w.spec x
  exact ⟨_, evalExpr_mono (poly_le_two_pow_shifted w.coeff w.deg x.length) hr⟩

/-- `ExpWordFn` realizing `[L x]` implies `InEXP L`. -/
theorem inEXP_of_expWordFn {L : Lang} (h : ExpWordFn (fun x => [L x])) : InEXP L := by
  rcases h with ⟨e, k, hc, hspec⟩
  exact ⟨⟨e, hc, k, hspec⟩⟩

private theorem nat_succ_le_two_pow : ∀ n : Nat, n + 1 ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_succ_le_two_pow n
      rw [Nat.pow_succ]
      omega

/-- Pure `WordExpr` doubling loop computing `List.replicate (2 ^ x.length) true` from `x`. -/
def expTwoPowExpr : WordExpr :=
  .loopBits (.var 0) (.const [true]) (.appendE (.var 1) (.var 1))

/-- Exact fuel and output specification for `expTwoPowExpr`: computes `List.replicate (2 ^ |x|) true`
in at most `16 * 4 ^ |x| + 2 * |x| + 16` steps. -/
theorem evalExpr_expTwoPowExpr (x : Word) :
    ∃ r, evalExpr (16 * 4 ^ x.length + 2 * x.length + 16) [x] expTwoPowExpr =
      some (List.replicate (2 ^ x.length) true, r) := by
  have hstep_append : ∀ (b : Bool) (k : Nat) (env : List Word) (fuel : Nat),
      4 * k + 5 ≤ fuel →
      evalExpr fuel ([b] :: List.replicate k true :: env) (.appendE (.var 1) (.var 1)) =
        some (List.replicate (2 * k) true, fuel - (4 * k + 4)) := by
    intro b k env fuel hfuel
    obtain ⟨f', hf'⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨f1, hf1⟩ : ∃ f1, f' = f1 + 1 := ⟨f' - 1, by omega⟩
    obtain ⟨f2, hf2⟩ : ∃ f2, f1 - k = f2 + 1 := ⟨f1 - k - 1, by omega⟩
    have hv1 : evalExpr (f1 + 1) ([b] :: List.replicate k true :: env) (.var 1) =
        some (List.replicate k true, f1 - k) := by
      have hk1 : k ≤ f1 := by omega
      simp [evalExpr, hk1]
    have hmin1 : min (f1 - k) (f1 + 1) = f1 - k := Nat.min_eq_left (by omega)
    have hv2 : evalExpr (f2 + 1) ([b] :: List.replicate k true :: env) (.var 1) =
        some (List.replicate k true, f2 - k) := by
      have hk2 : k ≤ f2 := by omega
      simp [evalExpr, hk2]
    have hlt : k + k < f2 - k := by omega
    have hrep : List.replicate k true ++ List.replicate k true = List.replicate (2 * k) true := by
      rw [← List.replicate_add, two_mul]
    rw [hf', evalExpr, hf1, hv1]
    dsimp only
    rw [hmin1, hf2, hv2]
    dsimp only
    simp only [List.length_replicate, hlt, ↓reduceIte, hrep]
    congr 2; omega
  have hloop : ∀ (xs : Word) (k : Nat) (env : List Word) (fuel : Nat),
      (6 * k + 6) * 4 ^ xs.length ≤ fuel →
      ∃ r, evalLoop fuel env xs (List.replicate k true) (.appendE (.var 1) (.var 1)) =
        some (List.replicate (k * 2 ^ xs.length) true, r) := by
    intro xs
    induction xs with
    | nil =>
        intro k env fuel _
        exact ⟨fuel, by simp [evalLoop]⟩
    | cons b bs ih =>
        intro k env fuel hfuel
        have hpos : 1 ≤ 4 ^ bs.length := Nat.one_le_pow _ _ (by decide)
        rw [List.length_cons, Nat.pow_succ] at hfuel
        have hfuel' : (24 * k + 24) * 4 ^ bs.length ≤ fuel := by nlinarith
        have hstep_le : 4 * k + 6 ≤ fuel := by nlinarith
        obtain ⟨f', hf'⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
        subst hf'
        have hs := hstep_append b k env f' (by omega)
        have hmin : min (f' - (4 * k + 4)) f' = f' - (4 * k + 4) := Nat.min_eq_left (by omega)
        have hnext_le : (6 * (2 * k) + 6) * 4 ^ bs.length ≤ f' - (4 * k + 4) := by
          have : (6 * (2 * k) + 6) * 4 ^ bs.length + (4 * k + 5) ≤
              (24 * k + 24) * 4 ^ bs.length := by nlinarith
          omega
        obtain ⟨r, hr⟩ := ih (2 * k) env (f' - (4 * k + 4)) hnext_le
        refine ⟨r, ?_⟩
        simp only [evalLoop, hs, hmin]
        simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hr
  set F := 16 * 4 ^ x.length + 2 * x.length + 16
  have h1 : 1 ≤ 4 ^ x.length := Nat.one_le_pow _ _ (by decide)
  obtain ⟨F1, hF1⟩ : ∃ F1, F = F1 + 1 := ⟨F - 1, by omega⟩
  obtain ⟨F2, hF2⟩ : ∃ F2, F1 = F2 + 1 := ⟨F1 - 1, by omega⟩
  obtain ⟨F3, hF3⟩ : ∃ F3, F2 - x.length = F3 + 1 := ⟨F2 - x.length - 1, by omega⟩
  have hvar0 : evalExpr (F2 + 1) [x] (.var 0) = some (x, F2 - x.length) := by
    have hxle : x.length ≤ F2 := by omega
    simp [evalExpr, hxle]
  have hmin1 : min (F2 - x.length) (F2 + 1) = F2 - x.length := Nat.min_eq_left (by omega)
  have hconst1 : evalExpr (F3 + 1) [x] (.const [true]) = some ([true], F3 - 1) := by
    have h1le : 1 ≤ F3 := by omega
    simp [evalExpr, h1le]
  have hmin2 : min (F3 - 1) (F2 + 1) = F3 - 1 := Nat.min_eq_left (by omega)
  have hloop_bd : (6 * 1 + 6) * 4 ^ x.length ≤ F3 - 1 := by omega
  obtain ⟨r, hr⟩ := hloop x 1 [x] (F3 - 1) hloop_bd
  refine ⟨r, ?_⟩
  rw [hF1, expTwoPowExpr, evalExpr, hF2, hvar0]
  dsimp only
  rw [hmin1, hF3, hconst1]
  dsimp only
  rw [hmin2]
  simpa using hr

/-- `expTwoPowExpr` is 1-closed. -/
theorem isClosed_expTwoPowExpr : IsClosed 1 expTwoPowExpr = true := by decide

/-- `fun x => List.replicate (2 ^ x.length) true` is an `ExpWordFn`. -/
theorem expWord_expTwoPow : ExpWordFn (fun x => List.replicate (2 ^ x.length) true) := by
  refine ⟨expTwoPowExpr, 3, isClosed_expTwoPowExpr, fun x => ?_⟩
  obtain ⟨r, hr⟩ := evalExpr_expTwoPowExpr x
  have hbd : 16 * 4 ^ x.length + 2 * x.length + 16 ≤ 2 ^ ((x.length + 2) ^ 3) := by
    have h4 : 4 ^ x.length = 2 ^ (2 * x.length) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    have hx : x.length ≤ 2 ^ x.length := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ x.length ≤ 4 ^ x.length := Nat.pow_le_pow_left (by decide) _
    have h1 : 1 ≤ 4 ^ x.length := Nat.one_le_pow _ _ (by decide)
    have hexp : 2 * x.length + 6 ≤ (x.length + 2) ^ 3 := by
      have : (x.length + 2) ^ 3 = x.length ^ 3 + 6 * x.length ^ 2 + 12 * x.length + 8 := by ring
      omega
    calc 16 * 4 ^ x.length + 2 * x.length + 16
        ≤ 64 * 4 ^ x.length := by omega
      _ = 2 ^ 6 * 2 ^ (2 * x.length) := by rw [h4]; rfl
      _ = 2 ^ (2 * x.length + 6) := by rw [← Nat.pow_add, Nat.add_comm]
      _ ≤ 2 ^ ((x.length + 2) ^ 3) := Nat.pow_le_pow_right (by decide) hexp
  exact ⟨_, evalExpr_mono hbd hr⟩

private theorem exp_linear_le (n c M : Nat) (hM : 4 ≤ M) (hc : c ≤ 2 ^ 16) :
    c * (n + 1) ≤ 2 ^ ((n + 2) ^ (M + 2)) := by
  have h1 : n + 1 ≤ 2 ^ n := nat_succ_le_two_pow n
  have hexp : n + 16 ≤ (n + 2) ^ (M + 2) := by
    have h4 : (n + 2) ^ 4 ≤ (n + 2) ^ (M + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsq : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
    omega
  calc c * (n + 1) ≤ 2 ^ 16 * 2 ^ n := Nat.mul_le_mul hc h1
    _ = 2 ^ (n + 16) := by rw [← Nat.pow_add, Nat.add_comm]
    _ ≤ 2 ^ ((n + 2) ^ (M + 2)) := Nat.pow_le_pow_right (by decide) hexp

private theorem exp_scale_le (n M : Nat) :
    16 * 2 ^ ((n + 2) ^ (M + 2)) ≤ 2 ^ ((n + 2) ^ (M + 5)) := by
  have hpos : 1 ≤ (n + 2) ^ (M + 2) := Nat.pow_pos (by omega)
  have h8 : 8 ≤ (n + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hexp : (n + 2) ^ (M + 2) + 4 ≤ (n + 2) ^ (M + 5) := by
    have hadd : (n + 2) ^ (M + 5) = (n + 2) ^ (M + 2) * (n + 2) ^ 3 := by
      rw [show M + 5 = (M + 2) + 3 from by omega, Nat.pow_add]
    nlinarith
  calc 16 * 2 ^ ((n + 2) ^ (M + 2))
      = 2 ^ ((n + 2) ^ (M + 2) + 4) := by rw [Nat.pow_add]; ring
    _ ≤ 2 ^ ((n + 2) ^ (M + 5)) := Nat.pow_le_pow_right (by decide) hexp

/-- `ExpWordFn` pairing combinator. -/
theorem expWord_pair {f g : Word → Word} (hf : ExpWordFn f) (hg : ExpWordFn g) :
    ExpWordFn (fun x => pairWord (f x) (g x)) := by
  rcases hf with ⟨ef, kf, hcf, hsf⟩
  rcases hg with ⟨eg, kg, hcg, hsg⟩
  let M := max (max kf kg) 4
  refine ⟨.pairE ef eg, M + 5, by simp [IsClosed, hcf, hcg], fun x => ?_⟩
  set B := 2 ^ ((x.length + 2) ^ (M + 5))
  have hflen := ExpWordFn.len_le hsf x
  have hglen := ExpWordFn.len_le hsg x
  have hsum : 2 ^ ((x.length + 2) ^ kf) + 2 ^ ((x.length + 2) ^ kg) +
      2 * (f x).length + (g x).length + 10 ≤ B := by
    have h1 : 2 ^ ((x.length + 2) ^ kf) ≤ 2 ^ ((x.length + 2) ^ (M + 2)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : 2 ^ ((x.length + 2) ^ kg) ≤ 2 ^ ((x.length + 2) ^ (M + 2)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : 10 * (x.length + 1) ≤ 2 ^ ((x.length + 2) ^ (M + 2)) :=
      exp_linear_le x.length 10 M (le_max_right _ _) (by decide)
    have h4 := exp_scale_le x.length M
    omega
  have hBpos : 1 ≤ B := Nat.one_le_two_pow
  obtain ⟨B', hB'⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  obtain ⟨r₁, hr₁, _, hmin1⟩ := evalExpr_ge_rem
    (margin := 2 ^ ((x.length + 2) ^ kg) + 2 * (f x).length + (g x).length + 4)
    (fuel := B') (by omega) (hsf x).choose_spec
  obtain ⟨r₂, hr₂, hr₂m, _⟩ := evalExpr_ge_rem
    (margin := 2 * (f x).length + (g x).length + 2)
    (fuel := min r₁ B') (by omega) (hsg x).choose_spec
  refine ⟨r₂ - (2 * (f x).length + (g x).length + 1), ?_⟩
  rw [hB', evalExpr, hr₁]
  dsimp only
  rw [hr₂]
  dsimp only
  have hlt : 2 * (f x).length + (g x).length < r₂ := by omega
  simp [hlt]

/-- `ExpWordFn` conditional on the head bit of an `ExpWordFn`. -/
theorem expWord_iteBool {c t f : Word → Word}
    (hc : ExpWordFn c) (ht : ExpWordFn t) (hf : ExpWordFn f) :
    ExpWordFn (fun x => if (c x).head? == some true then t x else f x) := by
  rcases hc with ⟨ec, kc, hcc, hsc⟩
  rcases ht with ⟨et, kt, hct, hst⟩
  rcases hf with ⟨ef, kf, hcf, hsf⟩
  let M := max (max kc (max kt kf)) 4
  refine ⟨.ite ec et ef, M + 5, by simp [IsClosed, hcc, hct, hcf], fun x => ?_⟩
  set B := 2 ^ ((x.length + 2) ^ (M + 5))
  have hge : 2 ^ ((x.length + 2) ^ kc) +
      max (2 ^ ((x.length + 2) ^ kt)) (2 ^ ((x.length + 2) ^ kf)) + 4 ≤ B := by
    have h1 : 2 ^ ((x.length + 2) ^ kc) ≤ 2 ^ ((x.length + 2) ^ (M + 2)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : max (2 ^ ((x.length + 2) ^ kt)) (2 ^ ((x.length + 2) ^ kf)) ≤
        2 ^ ((x.length + 2) ^ (M + 2)) :=
      max_le (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by omega)))
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by omega)))
    have hpos : 1 ≤ 2 ^ ((x.length + 2) ^ (M + 2)) := Nat.one_le_two_pow
    have h4 := exp_scale_le x.length M
    omega
  have hBpos : 1 ≤ B := Nat.one_le_two_pow
  obtain ⟨B', hB'⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  obtain ⟨r₁, hr₁, _, hmin1⟩ := evalExpr_ge_rem
    (margin := max (2 ^ ((x.length + 2) ^ kt)) (2 ^ ((x.length + 2) ^ kf)))
    (fuel := B') (by omega) (hsc x).choose_spec
  rw [hB', evalExpr, hr₁]
  dsimp only
  cases hcond : ((c x).head? == some true) with
  | true =>
      simp only [↓reduceIte]
      exact ⟨_, evalExpr_mono (le_trans (le_max_left _ _) hmin1) (hst x).choose_spec⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, evalExpr_mono (le_trans (le_max_right _ _) hmin1) (hsf x).choose_spec⟩

/-- `ExpWordFn` universal bounded simulation combinator (`WordExpr.callBounded`). -/
theorem expWord_callBounded {codeF argF budF : Word → Word}
    (hc : ExpWordFn codeF) (ha : ExpWordFn argF) (hb : ExpWordFn budF) :
    ExpWordFn (fun x => runBounded (codeF x) (argF x) (budF x)) := by
  rcases hc with ⟨ec, kc, hcc, hsc⟩
  rcases ha with ⟨ea, ka, hca, hsa⟩
  rcases hb with ⟨eb, kb, hcb, hsb⟩
  let M := max (max kc (max ka kb)) 4
  refine ⟨.callBounded ec ea eb, M + 5, by simp [IsClosed, hcc, hca, hcb], fun x => ?_⟩
  set B := 2 ^ ((x.length + 2) ^ (M + 5))
  have hclen := ExpWordFn.len_le hsc x
  have hblen := ExpWordFn.len_le hsb x
  have hge : 2 ^ ((x.length + 2) ^ kc) + 2 ^ ((x.length + 2) ^ ka) + 2 ^ ((x.length + 2) ^ kb) +
      (budF x).length + (codeF x).length + 10 ≤ B := by
    have h1 : 2 ^ ((x.length + 2) ^ kc) ≤ 2 ^ ((x.length + 2) ^ (M + 2)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : 2 ^ ((x.length + 2) ^ ka) ≤ 2 ^ ((x.length + 2) ^ (M + 2)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : 2 ^ ((x.length + 2) ^ kb) ≤ 2 ^ ((x.length + 2) ^ (M + 2)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by omega))
    have h4 : 10 * (x.length + 1) ≤ 2 ^ ((x.length + 2) ^ (M + 2)) :=
      exp_linear_le x.length 10 M (le_max_right _ _) (by decide)
    have h5 := exp_scale_le x.length M
    omega
  have hBpos : 1 ≤ B := Nat.one_le_two_pow
  obtain ⟨B', hB'⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  obtain ⟨r₁, hr₁, _, hmin1⟩ := evalExpr_ge_rem
    (margin := 2 ^ ((x.length + 2) ^ ka) + 2 ^ ((x.length + 2) ^ kb) +
      (budF x).length + (codeF x).length + 4)
    (fuel := B') (by omega) (hsc x).choose_spec
  obtain ⟨r₂, hr₂, _, hmin2⟩ := evalExpr_ge_rem
    (margin := 2 ^ ((x.length + 2) ^ kb) + (budF x).length + (codeF x).length + 2)
    (fuel := min r₁ B') (by omega) (hsa x).choose_spec
  obtain ⟨r₃, hr₃, hr₃m, _⟩ := evalExpr_ge_rem
    (margin := (budF x).length + (codeF x).length + 1)
    (fuel := min r₂ B') (by omega) (hsb x).choose_spec
  have hlt : (budF x).length + (codeF x).length < min r₃ B' :=
    Nat.lt_min.mpr ⟨by omega, by omega⟩
  refine ⟨min r₃ B' - ((budF x).length + (codeF x).length + 1), ?_⟩
  rw [hB', evalExpr, hr₁]
  dsimp only
  rw [hr₂]
  dsimp only
  rw [hr₃]
  dsimp only
  simp only [hlt, ↓reduceIte]
  rfl

/-- Left composition of a `CorePolyTimeFn` onto an `ExpWordFn` stays in `ExpWordFn`. -/
theorem expWord_comp_core {g f : Word → Word} (hg : CorePolyTimeFn g) (hf : ExpWordFn f) :
    ExpWordFn (fun x => g (f x)) := by
  rcases hg with ⟨wg⟩
  rcases hf with ⟨ef, kf, hcf, hsf⟩
  let K := kf + wg.coeff + wg.deg + 6
  refine ⟨.letE ef wg.prog, K,
    by simp [IsClosed, hcf, isClosed_mono (d₁ := 1) (d₂ := 2) (by decide) wg.closed], fun x => ?_⟩
  set B := 2 ^ ((x.length + 2) ^ K)
  have hflen := ExpWordFn.len_le hsf x
  have hge : 2 ^ ((x.length + 2) ^ kf) + wg.coeff * ((f x).length + 1) ^ wg.deg + 4 ≤ B := by
    have hfl1 : (f x).length + 1 ≤ 2 ^ ((x.length + 2) ^ (kf + 1)) := by
      have hx : x.length + 1 ≤ 2 ^ x.length := nat_succ_le_two_pow x.length
      have hstep : (x.length + 2) ^ kf + x.length + 1 ≤ (x.length + 2) ^ (kf + 1) := by
        rw [Nat.pow_succ]
        have h1 : 1 ≤ (x.length + 2) ^ kf := Nat.pow_pos (by omega)
        nlinarith
      have hle1 : x.length + 1 ≤ 2 ^ ((x.length + 2) ^ kf + x.length) :=
        Nat.le_trans hx (Nat.pow_le_pow_right (by decide) (by omega))
      have hle2 : 2 ^ ((x.length + 2) ^ kf) ≤ 2 ^ ((x.length + 2) ^ kf + x.length) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hsum : 2 ^ ((x.length + 2) ^ kf) + (x.length + 1) ≤ 2 ^ ((x.length + 2) ^ (kf + 1)) :=
        calc 2 ^ ((x.length + 2) ^ kf) + (x.length + 1)
            ≤ 2 * 2 ^ ((x.length + 2) ^ kf + x.length) := by omega
          _ = 2 ^ ((x.length + 2) ^ kf + x.length + 1) := by rw [Nat.pow_succ]; ring
          _ ≤ 2 ^ ((x.length + 2) ^ (kf + 1)) := Nat.pow_le_pow_right (by decide) hstep
      omega
    have hpowd : ((f x).length + 1) ^ wg.deg ≤ 2 ^ (wg.deg * (x.length + 2) ^ (kf + 1)) := by
      calc ((f x).length + 1) ^ wg.deg
          ≤ (2 ^ ((x.length + 2) ^ (kf + 1))) ^ wg.deg := Nat.pow_le_pow_left hfl1 wg.deg
        _ = 2 ^ ((x.length + 2) ^ (kf + 1) * wg.deg) := (Nat.pow_mul 2 _ _).symm
        _ = 2 ^ (wg.deg * (x.length + 2) ^ (kf + 1)) := by rw [Nat.mul_comm]
    have hwc : wg.coeff ≤ 2 ^ wg.coeff := Nat.le_of_lt Nat.lt_two_pow_self
    set E := wg.coeff + (wg.deg + 1) * (x.length + 2) ^ (kf + 1)
    have hE_expand : E = wg.coeff + wg.deg * (x.length + 2) ^ (kf + 1) + (x.length + 2) ^ (kf + 1) := by
      dsimp only [E]; rw [Nat.add_mul, Nat.one_mul]; omega
    have hg_le : wg.coeff * ((f x).length + 1) ^ wg.deg ≤ 2 ^ E := by
      calc wg.coeff * ((f x).length + 1) ^ wg.deg
          ≤ 2 ^ wg.coeff * 2 ^ (wg.deg * (x.length + 2) ^ (kf + 1)) := Nat.mul_le_mul hwc hpowd
        _ = 2 ^ (wg.coeff + wg.deg * (x.length + 2) ^ (kf + 1)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by omega)
    have hkf_le : 2 ^ ((x.length + 2) ^ kf) ≤ 2 ^ E := by
      have h1 : (x.length + 2) ^ kf ≤ (x.length + 2) ^ (kf + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hexp_le : E + 4 ≤ (x.length + 2) ^ K := by
      have hge2 : 2 ≤ x.length + 2 := by omega
      have hcd : wg.coeff + wg.deg + 5 ≤ (x.length + 2) ^ (wg.coeff + wg.deg + 5) :=
        Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hge2 _)
      have hprod : (wg.coeff + wg.deg + 5) * (x.length + 2) ^ (kf + 1) ≤ (x.length + 2) ^ K := by
        have hK : K = (wg.coeff + wg.deg + 5) + (kf + 1) := by omega
        calc (wg.coeff + wg.deg + 5) * (x.length + 2) ^ (kf + 1)
            ≤ (x.length + 2) ^ (wg.coeff + wg.deg + 5) * (x.length + 2) ^ (kf + 1) :=
              Nat.mul_le_mul_right _ hcd
          _ = (x.length + 2) ^ ((wg.coeff + wg.deg + 5) + (kf + 1)) := (Nat.pow_add _ _ _).symm
          _ = (x.length + 2) ^ K := by rw [← hK]
      have h1 : 1 ≤ (x.length + 2) ^ (kf + 1) := Nat.pow_pos (by omega)
      have hE_le : E + 4 ≤ (wg.coeff + wg.deg + 5) * (x.length + 2) ^ (kf + 1) := by
        have hcoeff_le : wg.coeff + 4 ≤ (wg.coeff + 4) * (x.length + 2) ^ (kf + 1) :=
          Nat.le_mul_of_pos_right _ h1
        have hsum_mul : (wg.coeff + wg.deg + 5) * (x.length + 2) ^ (kf + 1) =
            (wg.coeff + 4) * (x.length + 2) ^ (kf + 1) + (wg.deg + 1) * (x.length + 2) ^ (kf + 1) := by
          rw [← Nat.add_mul]; congr 1; omega
        dsimp only [E]
        omega
      exact Nat.le_trans hE_le hprod
    have hbig : 16 * 2 ^ E ≤ B := by
      calc 16 * 2 ^ E = 2 ^ (E + 4) := by rw [Nat.pow_add]; ring
        _ ≤ B := Nat.pow_le_pow_right (by decide) hexp_le
    have hpos : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    omega
  have hBpos : 1 ≤ B := Nat.one_le_two_pow
  obtain ⟨B', hB'⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  obtain ⟨r₁, hr₁, _, hmin1⟩ := evalExpr_ge_rem
    (margin := wg.coeff * ((f x).length + 1) ^ wg.deg)
    (fuel := B') (by omega) (hsf x).choose_spec
  rw [hB', evalExpr, hr₁]
  dsimp only
  rw [evalExpr_closed1 _ _ wg.closed]
  exact ⟨_, evalExpr_mono hmin1 (wg.spec (f x)).choose_spec⟩

/-- Right composition of a `CorePolyTimeFn` into an `ExpWordFn` stays in `ExpWordFn`. -/
theorem expWord_comp_right_core {g f : Word → Word} (hg : ExpWordFn g) (hf : CorePolyTimeFn f) :
    ExpWordFn (fun x => g (f x)) := by
  rcases hg with ⟨eg, kg, hcg, hsg⟩
  rcases hf with ⟨wf⟩
  let K := (wf.coeff + wf.deg + 4) * (kg + 1) + 4
  refine ⟨.letE wf.prog eg, K,
    by simp [IsClosed, wf.closed, isClosed_mono (d₁ := 1) (d₂ := 2) (by decide) hcg], fun x => ?_⟩
  set B := 2 ^ ((x.length + 2) ^ K)
  have hflen : (f x).length + 2 ≤ (x.length + 2) ^ (wf.coeff + wf.deg + 4) := by
    have hfl := wf.toPolyWitness.len_le x
    have hc : wf.coeff + 2 ≤ (x.length + 2) ^ (wf.coeff + 2) :=
      Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) _)
    have hd : (x.length + 1) ^ wf.deg ≤ (x.length + 2) ^ wf.deg := Nat.pow_le_pow_left (by omega) _
    have h1 : 1 ≤ (x.length + 2) ^ wf.deg := Nat.pow_pos (by omega)
    calc (f x).length + 2
        ≤ wf.coeff * (x.length + 1) ^ wf.deg + 2 := by omega
      _ ≤ (wf.coeff + 2) * (x.length + 2) ^ wf.deg := by nlinarith
      _ ≤ (x.length + 2) ^ (wf.coeff + 2) * (x.length + 2) ^ wf.deg := Nat.mul_le_mul_right _ hc
      _ = (x.length + 2) ^ (wf.coeff + 2 + wf.deg) := (Nat.pow_add _ _ _).symm
      _ ≤ (x.length + 2) ^ (wf.coeff + wf.deg + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hg_exp : ((f x).length + 2) ^ kg ≤ (x.length + 2) ^ ((wf.coeff + wf.deg + 4) * kg) := by
    calc ((f x).length + 2) ^ kg
        ≤ ((x.length + 2) ^ (wf.coeff + wf.deg + 4)) ^ kg := Nat.pow_le_pow_left hflen kg
      _ = (x.length + 2) ^ ((wf.coeff + wf.deg + 4) * kg) := (Nat.pow_mul _ _ _).symm
  have hge : wf.coeff * (x.length + 1) ^ wf.deg + 2 ^ (((f x).length + 2) ^ kg) + 4 ≤ B := by
    have h1 := poly_le_two_pow_shifted wf.coeff wf.deg x.length
    have h2 : 2 ^ ((x.length + 2) ^ (wf.coeff + wf.deg + 2)) ≤
        2 ^ ((x.length + 2) ^ ((wf.coeff + wf.deg + 4) * (kg + 1))) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by nlinarith))
    have h3 : 2 ^ (((f x).length + 2) ^ kg) ≤
        2 ^ ((x.length + 2) ^ ((wf.coeff + wf.deg + 4) * (kg + 1))) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_trans hg_exp (Nat.pow_le_pow_right (by omega) (by nlinarith)))
    have h4 : 8 * 2 ^ ((x.length + 2) ^ ((wf.coeff + wf.deg + 4) * (kg + 1))) ≤ B := by
      have he : (x.length + 2) ^ ((wf.coeff + wf.deg + 4) * (kg + 1)) + 3 ≤ (x.length + 2) ^ K := by
        have hpos : 1 ≤ (x.length + 2) ^ ((wf.coeff + wf.deg + 4) * (kg + 1)) := Nat.pow_pos (by omega)
        have h16 : 16 ≤ (x.length + 2) ^ 4 := by
          calc 16 = 2 ^ 4 := by decide
            _ ≤ (x.length + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have hadd : (x.length + 2) ^ K =
            (x.length + 2) ^ ((wf.coeff + wf.deg + 4) * (kg + 1)) * (x.length + 2) ^ 4 := by
          rw [show K = (wf.coeff + wf.deg + 4) * (kg + 1) + 4 from rfl, Nat.pow_add]
        nlinarith
      calc 8 * 2 ^ ((x.length + 2) ^ ((wf.coeff + wf.deg + 4) * (kg + 1)))
          = 2 ^ ((x.length + 2) ^ ((wf.coeff + wf.deg + 4) * (kg + 1)) + 3) := by rw [Nat.pow_add]; ring
        _ ≤ B := Nat.pow_le_pow_right (by decide) he
    have hpos : 1 ≤ 2 ^ ((x.length + 2) ^ ((wf.coeff + wf.deg + 4) * (kg + 1))) := Nat.one_le_two_pow
    omega
  have hBpos : 1 ≤ B := Nat.one_le_two_pow
  obtain ⟨B', hB'⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  obtain ⟨r₁, hr₁, _, hmin1⟩ := evalExpr_ge_rem
    (margin := 2 ^ (((f x).length + 2) ^ kg))
    (fuel := B') (by omega) (wf.spec x).choose_spec
  rw [hB', evalExpr, hr₁]
  dsimp only
  rw [evalExpr_closed1 _ _ hcg]
  exact ⟨_, evalExpr_mono hmin1 (hsg (f x)).choose_spec⟩

/-- Exponential-iteration `loopBits` combinator: iterating an `ExpWordFn` step over an
`ExpWordFn` list `xsF x` while maintaining an invariant `Inv x acc` bounding `acc.length`
linearly (`≤ c * (|x| + 1)`) yields an `ExpWordFn`. -/
theorem expWord_loopBits_bounded {xsF initF : Word → Word} {stepF : Word → Word}
    (hxs : ExpWordFn xsF) (hinit : ExpWordFn initF) (hstep : ExpWordFn stepF)
    (Inv : Word → Word → Prop) (c : Nat)
    (hinv0 : ∀ x, Inv x (initF x))
    (hinvStep : ∀ x b acc, Inv x acc →
      acc.length ≤ c * (x.length + 1) ∧ Inv x (stepF (pairWord (pairWord [b] acc) x))) :
    ExpWordFn (fun x => (xsF x).foldl (fun acc b => stepF (pairWord (pairWord [b] acc) x)) (initF x)) := by
  rcases hxs with ⟨exs, kxs, hcxs, hsxs⟩
  rcases hinit with ⟨einit, kinit, hcinit, hsinit⟩
  rcases hstep with ⟨estep, kstep, hcstep, hsstep⟩
  let stepBody : WordExpr := .letE (.pairE (.pairE (.var 0) (.var 1)) (.var 2)) estep
  have hcBody : IsClosed 3 stepBody = true := by
    have h1 : IsClosed 4 estep = true := isClosed_mono (d₁ := 1) (d₂ := 4) (by decide) hcstep
    simp [stepBody, IsClosed, h1]
  have hper : ∀ (x acc : Word) (b : Bool), acc.length ≤ c * (x.length + 1) →
      let p := pairWord (pairWord [b] acc) x
      ∃ r, evalExpr (2 ^ ((p.length + 2) ^ kstep) + 6 * p.length + 20) ([b] :: acc :: [x]) stepBody =
        some (stepF p, r) := by
    intro x acc b hacc
    set p := pairWord (pairWord [b] acc) x
    set Sp := 2 ^ ((p.length + 2) ^ kstep)
    set F := Sp + 6 * p.length + 20
    have hSp : 1 ≤ Sp := Nat.one_le_two_pow
    have hp1_len : (pairWord [b] acc).length = acc.length + 3 := by
      rw [pairWord_length, List.length_singleton]; omega
    have hplen : p.length = 2 * acc.length + x.length + 7 := by
      dsimp only [p]; rw [pairWord_length, hp1_len]; omega
    have hF_eq : F = Sp + 6 * p.length + 20 := rfl
    obtain ⟨F1, hF1⟩ : ∃ F1, F = F1 + 1 := ⟨F - 1, by omega⟩
    obtain ⟨F2, hF2⟩ : ∃ F2, F1 = F2 + 1 := ⟨F1 - 1, by omega⟩
    obtain ⟨F3, hF3⟩ : ∃ F3, F2 = F3 + 1 := ⟨F2 - 1, by omega⟩
    obtain ⟨F4, hF4⟩ : ∃ F4, F3 = F4 + 1 := ⟨F3 - 1, by omega⟩
    have hv0 : evalExpr (F4 + 1) ([b] :: acc :: [x]) (.var 0) = some ([b], F4 - 1) := by
      have : 1 ≤ F4 := by omega
      simp [evalExpr, this]
    have hmin_a : min (F4 - 1) (F4 + 1) = F4 - 1 := Nat.min_eq_left (by omega)
    obtain ⟨F5, hF5⟩ : ∃ F5, F4 - 1 = F5 + 1 := ⟨F4 - 2, by omega⟩
    have hv1 : evalExpr (F5 + 1) ([b] :: acc :: [x]) (.var 1) = some (acc, F5 - acc.length) := by
      have : acc.length ≤ F5 := by omega
      simp [evalExpr, this]
    have hlt1 : 2 * 1 + acc.length < F5 - acc.length := by omega
    have hpair1 : evalExpr (F3 + 1) ([b] :: acc :: [x]) (.pairE (.var 0) (.var 1)) =
        some (pairWord [b] acc, F5 - acc.length - (2 * 1 + acc.length + 1)) := by
      rw [evalExpr, hF4, hv0]
      dsimp only
      rw [hmin_a, hF5, hv1]
      dsimp only
      simp [hlt1]
    set r_p1 := F5 - acc.length - (2 * 1 + acc.length + 1)
    have hr1_eq : r_p1 = F5 - acc.length - (2 * 1 + acc.length + 1) := rfl
    have hmin_b : min r_p1 (F3 + 1) = r_p1 := Nat.min_eq_left (by omega)
    obtain ⟨F6, hF6⟩ : ∃ F6, r_p1 = F6 + 1 := ⟨r_p1 - 1, by omega⟩
    have hv2 : evalExpr (F6 + 1) ([b] :: acc :: [x]) (.var 2) = some (x, F6 - x.length) := by
      have : x.length ≤ F6 := by omega
      simp [evalExpr, this]
    have hlt2 : 2 * (pairWord [b] acc).length + x.length < F6 - x.length := by omega
    have hpair2 : evalExpr (F2 + 1) ([b] :: acc :: [x]) (.pairE (.pairE (.var 0) (.var 1)) (.var 2)) =
        some (p, F6 - x.length - (2 * (pairWord [b] acc).length + x.length + 1)) := by
      rw [evalExpr, hF3, hpair1]
      dsimp only
      rw [hmin_b, hF6, hv2]
      dsimp only
      simp only [hlt2, ↓reduceIte]
      rfl
    set r_p2 := F6 - x.length - (2 * (pairWord [b] acc).length + x.length + 1)
    have hr2_eq : r_p2 = F6 - x.length - (2 * (pairWord [b] acc).length + x.length + 1) := rfl
    have hmin_c : min r_p2 (F2 + 1) = r_p2 := Nat.min_eq_left (by omega)
    have hr_ge : Sp ≤ r_p2 := by omega
    dsimp only
    change ∃ r, evalExpr F ([b] :: acc :: [x]) stepBody = some (stepF p, r)
    rw [hF1, show stepBody = .letE (.pairE (.pairE (.var 0) (.var 1)) (.var 2)) estep from rfl,
      evalExpr, hF2, hpair2]
    dsimp only
    rw [hmin_c, evalExpr_closed1 _ _ hcstep]
    exact ⟨_, evalExpr_mono hr_ge (hsstep p).choose_spec⟩
  let P_exp := (2 * c + 20) * (kstep + 1) + 4
  let K := max kxs (max kinit P_exp) + 6
  refine ⟨.loopBits exs einit stepBody, K, by simp [IsClosed, hcxs, hcinit, hcBody], fun x => ?_⟩
  set B := 2 ^ ((x.length + 2) ^ K)
  set StepBound := 2 ^ ((x.length + 2) ^ P_exp)
  have hstep_le : ∀ (acc : Word) (b : Bool), acc.length ≤ c * (x.length + 1) →
      let p := pairWord (pairWord [b] acc) x
      2 ^ ((p.length + 2) ^ kstep) + 6 * p.length + 20 + 2 ≤ StepBound := by
    intro acc b hacc p
    have hplen : p.length + 2 ≤ (2 * c + 12) * (x.length + 2) := by
      have hp1 : (pairWord [b] acc).length = acc.length + 3 := by
        rw [pairWord_length, List.length_singleton]; omega
      have hp : p.length = 2 * acc.length + x.length + 7 := by
        dsimp only [p]; rw [pairWord_length, hp1]; omega
      nlinarith
    have hplen_pow : p.length + 2 ≤ (x.length + 2) ^ (2 * c + 14) := by
      have h1 : 2 * c + 12 ≤ (x.length + 2) ^ (2 * c + 12) :=
        Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) _)
      calc p.length + 2 ≤ (2 * c + 12) * (x.length + 2) := hplen
        _ ≤ (x.length + 2) ^ (2 * c + 12) * (x.length + 2) := Nat.mul_le_mul_right _ h1
        _ = (x.length + 2) ^ (2 * c + 13) := (Nat.pow_succ _ _).symm
        _ ≤ (x.length + 2) ^ (2 * c + 14) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have hp_k : (p.length + 2) ^ kstep ≤ (x.length + 2) ^ ((2 * c + 14) * kstep) := by
      calc (p.length + 2) ^ kstep
          ≤ ((x.length + 2) ^ (2 * c + 14)) ^ kstep := Nat.pow_le_pow_left hplen_pow kstep
        _ = (x.length + 2) ^ ((2 * c + 14) * kstep) := (Nat.pow_mul _ _ _).symm
    have hlin : 6 * p.length + 22 ≤ 2 ^ ((x.length + 2) ^ (2 * c + 20)) := by
      have h3 : 6 * p.length + 22 ≤ 2 ^ (p.length + 6) := by
        have h4 : ∀ m : Nat, 6 * m + 22 ≤ 2 ^ (m + 6) := by
          intro m; induction m with
          | zero => decide
          | succ m ih => rw [Nat.succ_add, Nat.pow_succ]; omega
        exact h4 p.length
      have h5 : p.length + 6 ≤ (x.length + 2) ^ (2 * c + 20) := by
        have ha : 1 ≤ (x.length + 2) ^ (2 * c + 14) := Nat.pow_pos (by omega)
        have hb : 64 ≤ (x.length + 2) ^ 6 := by
          calc 64 = 2 ^ 6 := by decide
            _ ≤ (x.length + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
        have hmul : (x.length + 2) ^ (2 * c + 20) =
            (x.length + 2) ^ (2 * c + 14) * (x.length + 2) ^ 6 := by
          rw [show 2 * c + 20 = (2 * c + 14) + 6 from by omega, Nat.pow_add]
        nlinarith
      exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide) h5)
    have he1 : (p.length + 2) ^ kstep ≤ (x.length + 2) ^ ((2 * c + 20) * (kstep + 1)) :=
      Nat.le_trans hp_k (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (by omega) (Nat.le_succ kstep)))
    have he2 : (x.length + 2) ^ (2 * c + 20) ≤ (x.length + 2) ^ ((2 * c + 20) * (kstep + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hstep_gap : 2 * 2 ^ ((x.length + 2) ^ ((2 * c + 20) * (kstep + 1))) ≤ StepBound := by
      have hg : (x.length + 2) ^ ((2 * c + 20) * (kstep + 1)) + 1 ≤ (x.length + 2) ^ P_exp := by
        have hpos : 1 ≤ (x.length + 2) ^ ((2 * c + 20) * (kstep + 1)) := Nat.pow_pos (by omega)
        have h16 : 16 ≤ (x.length + 2) ^ 4 := by
          calc 16 = 2 ^ 4 := by decide
            _ ≤ (x.length + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have hadd : (x.length + 2) ^ P_exp =
            (x.length + 2) ^ ((2 * c + 20) * (kstep + 1)) * (x.length + 2) ^ 4 := by
          rw [show P_exp = (2 * c + 20) * (kstep + 1) + 4 from rfl, Nat.pow_add]
        nlinarith
      calc 2 * 2 ^ ((x.length + 2) ^ ((2 * c + 20) * (kstep + 1)))
          = 2 ^ ((x.length + 2) ^ ((2 * c + 20) * (kstep + 1)) + 1) := by rw [Nat.pow_succ]; ring
        _ ≤ StepBound := Nat.pow_le_pow_right (by decide) hg
    have hp1 : 2 ^ ((p.length + 2) ^ kstep) ≤ 2 ^ ((x.length + 2) ^ ((2 * c + 20) * (kstep + 1))) :=
      Nat.pow_le_pow_right (by decide) he1
    have hp2 : 6 * p.length + 22 ≤ 2 ^ ((x.length + 2) ^ ((2 * c + 20) * (kstep + 1))) :=
      Nat.le_trans hlin (Nat.pow_le_pow_right (by decide) he2)
    omega
  have hloop : ∀ (bs : Word) (acc : Word) (fuel : Nat),
      Inv x acc → bs.length * StepBound ≤ fuel →
      ∃ r, evalLoop fuel [x] bs acc stepBody =
        some (bs.foldl (fun a b => stepF (pairWord (pairWord [b] a) x)) acc, r) := by
    intro bs
    induction bs with
    | nil =>
        intro acc fuel _ _
        exact ⟨fuel, by simp [evalLoop]⟩
    | cons b rest ih =>
        intro acc fuel hinv hfuel
        obtain ⟨hacc_len, hinv_next⟩ := hinvStep x b acc hinv
        have hsb_pos : 1 ≤ StepBound := Nat.one_le_two_pow
        have hlen_step : StepBound + rest.length * StepBound ≤ fuel := by
          simpa [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm] using hfuel
        obtain ⟨f', hf'⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
        obtain ⟨r1, hr1, _, hmin1⟩ := evalExpr_ge_rem
          (margin := rest.length * StepBound) (fuel := f')
          (by have := hstep_le acc b hacc_len; omega)
          (hper x acc b hacc_len).choose_spec
        obtain ⟨r2, hr2⟩ := ih (stepF (pairWord (pairWord [b] acc) x)) (min r1 f') hinv_next hmin1
        refine ⟨r2, ?_⟩
        rw [hf', evalLoop, hr1]
        exact hr2
  have hxlen := ExpWordFn.len_le hsxs x
  have htot : 2 ^ ((x.length + 2) ^ kxs) + 2 ^ ((x.length + 2) ^ kinit) +
      (xsF x).length * StepBound + 8 ≤ B := by
    let M := max kxs (max kinit P_exp)
    have hM_ge1 : 1 ≤ M := by
      have : 4 ≤ P_exp := by omega
      exact le_trans (by decide : 1 ≤ 4) (le_trans this (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hM1 : 2 ^ ((x.length + 2) ^ kxs) ≤ 2 ^ ((x.length + 2) ^ M) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hM2 : 2 ^ ((x.length + 2) ^ kinit) ≤ 2 ^ ((x.length + 2) ^ M) :=
      Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hM3 : StepBound ≤ 2 ^ ((x.length + 2) ^ M) :=
      Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hx_le : x.length ≤ 2 ^ ((x.length + 2) ^ M) :=
      Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right (by decide) (by
          calc x.length ≤ x.length + 2 := by omega
            _ = (x.length + 2) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (x.length + 2) ^ M := Nat.pow_le_pow_right (by omega) hM_ge1))
    have hxs_le : (xsF x).length ≤ 2 * 2 ^ ((x.length + 2) ^ M) := by omega
    have hprod : (xsF x).length * StepBound ≤ 2 * 2 ^ (2 * (x.length + 2) ^ M) := by
      calc (xsF x).length * StepBound
          ≤ (2 * 2 ^ ((x.length + 2) ^ M)) * 2 ^ ((x.length + 2) ^ M) := Nat.mul_le_mul hxs_le hM3
        _ = 2 * (2 ^ ((x.length + 2) ^ M) * 2 ^ ((x.length + 2) ^ M)) := by ring
        _ = 2 * 2 ^ ((x.length + 2) ^ M + (x.length + 2) ^ M) := by rw [← Nat.pow_add]
        _ = 2 * 2 ^ (2 * (x.length + 2) ^ M) := by rw [← two_mul ((x.length + 2) ^ M)]
    have hM_le2 : 2 ^ ((x.length + 2) ^ M) ≤ 2 ^ (2 * (x.length + 2) ^ M) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 1 ≤ 2 ^ (2 * (x.length + 2) ^ M) := Nat.one_le_two_pow
    have hbig : 16 * 2 ^ (2 * (x.length + 2) ^ M) ≤ B := by
      have he : 2 * (x.length + 2) ^ M + 4 ≤ (x.length + 2) ^ K := by
        have hposM : 1 ≤ (x.length + 2) ^ M := Nat.pow_pos (by omega)
        have h64 : 64 ≤ (x.length + 2) ^ 6 := by
          calc 64 = 2 ^ 6 := by decide
            _ ≤ (x.length + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
        have hadd : (x.length + 2) ^ K = (x.length + 2) ^ M * (x.length + 2) ^ 6 := by
          rw [show K = M + 6 from rfl, Nat.pow_add]
        nlinarith
      calc 16 * 2 ^ (2 * (x.length + 2) ^ M)
          = 2 ^ (2 * (x.length + 2) ^ M + 4) := by rw [Nat.pow_add]; ring
        _ ≤ B := Nat.pow_le_pow_right (by decide) he
    omega
  have hBpos : 1 ≤ B := Nat.one_le_two_pow
  obtain ⟨B', hB'⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  obtain ⟨r₁, hr₁, _, hmin1⟩ := evalExpr_ge_rem
    (margin := 2 ^ ((x.length + 2) ^ kinit) + (xsF x).length * StepBound + 2)
    (fuel := B') (by omega) (hsxs x).choose_spec
  obtain ⟨r₂, hr₂, _, hmin2⟩ := evalExpr_ge_rem
    (margin := (xsF x).length * StepBound)
    (fuel := min r₁ B') (by omega) (hsinit x).choose_spec
  rw [hB', evalExpr, hr₁]
  dsimp only
  rw [hr₂]
  dsimp only
  exact hloop (xsF x) (initF x) (min r₂ B') (hinv0 x)
    (le_min (le_trans hmin2 (min_le_left _ _))
      (le_trans hmin2 (le_trans (min_le_right _ _) (min_le_right _ _))))

/-- Canonical `EXP \ P` diagonal language over `WordExpr`: flips the output of `decodeExpr x`
simulated on `x` for `2 ^ x.length` steps. -/
def wat92ExpDiag (x : Word) : Bool :=
  !((runBounded x x (List.replicate (2 ^ x.length) true)).head? == some true)

/-- `wat92ExpDiag` belongs to `InEXP`. -/
theorem wat92ExpDiag_inEXP : InEXP wat92ExpDiag := by
  have hcall : ExpWordFn (fun x => runBounded x x (List.replicate (2 ^ x.length) true)) :=
    expWord_callBounded (expWord_of_core core_id) (expWord_of_core core_id) expWord_expTwoPow
  have hfn : ExpWordFn (fun x => [wat92ExpDiag x]) :=
    (expWord_iteBool hcall (expWord_of_core (core_const [false]))
      (expWord_of_core (core_const [true]))).of_eq fun x => by
      dsimp only [wat92ExpDiag]
      cases h : ((runBounded x x (List.replicate (2 ^ x.length) true)).head? == some true) <;> simp
  exact inEXP_of_expWordFn hfn

/-- **Unconditional Separation `wat92ExpDiag ∉ InP` (`P ⊊ EXP`):**
No polynomial-time `WordProg` can decide `wat92ExpDiag`. -/
theorem wat92ExpDiag_not_inP : ¬ InP wat92ExpDiag := by
  intro ⟨w⟩
  obtain ⟨M, hM⟩ := exists_two_pow_ge_poly w.deg (w.coeff + 4)
  let padLen : Nat := M + 16
  let p : WordExpr := .ite (.const [true]) w.prog.expr (.const (List.replicate padLen false))
  let x : Word := encodeExpr p
  have hlen_x : padLen ≤ x.length := by
    simp only [x, p, encodeExpr, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, SATCertificate.unary_length]
    omega
  have hdom : w.coeff * (x.length + 1) ^ w.deg + 4 ≤ 2 ^ x.length := by
    have h1 := hM x.length (by omega)
    have hpow : 1 ≤ (x.length + 1) ^ w.deg := Nat.pow_pos (Nat.succ_pos _)
    nlinarith
  have hwspec := w.spec x
  unfold evalWordProg at hwspec
  rcases Option.map_eq_some_iff.mp hwspec with ⟨⟨v, r⟩, hev, hv⟩
  dsimp only at hv; subst hv
  have hev_p : ∃ r', evalExpr (2 ^ x.length) [x] p = some ([wat92ExpDiag x], r') := by
    have hge : w.coeff * (x.length + 1) ^ w.deg + 4 ≤ 2 ^ x.length := hdom
    obtain ⟨B1, hB1⟩ : ∃ B1, 2 ^ x.length = B1 + 1 := ⟨2 ^ x.length - 1, by omega⟩
    obtain ⟨B2, hB2⟩ : ∃ B2, B1 = B2 + 1 := ⟨B1 - 1, by omega⟩
    have hc1 : evalExpr (B2 + 1) [x] (.const [true]) = some ([true], B2 - 1) := by
      have : 1 ≤ B2 := by omega
      simp [evalExpr, this]
    have hmin : min (B2 - 1) (B2 + 1) = B2 - 1 := Nat.min_eq_left (by omega)
    rw [hB1]
    dsimp only [p]
    rw [evalExpr, hB2, hc1]
    dsimp only
    rw [hmin]
    simp only [List.head?_cons, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, evalExpr_mono (by omega) hev⟩
  obtain ⟨r', hr'⟩ := hev_p
  have hrun : runBounded x x (List.replicate (2 ^ x.length) true) = [wat92ExpDiag x] := by
    simp [runBounded, x, decodeExpr_encodeExpr, hr']
  have hcontra : wat92ExpDiag x = !wat92ExpDiag x := by
    conv_lhs => unfold wat92ExpDiag
    rw [hrun]
    cases wat92ExpDiag x <;> rfl
  cases h : wat92ExpDiag x <;> simp [h] at hcontra

/-- Single collision-check step for Watanabe's `InEXP` sparse-`1-tt` diagonalizer: given
`p = pairWord (pairWord [b] (pairWord v [seen])) x` where `x = pairWord c u`, if `v == u`
halt, otherwise check whether `code_q` emits the same query on `(c, v)` as on `x` within
`2 ^ |u|` steps, update `seen`, and increment `v` via `bvSucc`. -/
def wat92SparseDiagStep (p : Word) : Word :=
  let acc := sndWord (fstWord p)
  let x := sndWord p
  let v := fstWord acc
  let seen := (sndWord acc).headD false
  let c := fstWord x
  let u := sndWord x
  if v == u then acc
  else
    let bud := List.replicate (2 ^ u.length) true
    let qx := runBounded (fstWord c) x bud
    let qv := runBounded (fstWord c) (pairWord c v) bud
    pairWord (bvSucc v) [seen || (qv == qx)]

/-- `wat92SparseDiagStep` is an `ExpWordFn`. -/
theorem expWord_wat92SparseDiagStep : ExpWordFn wat92SparseDiagStep := by
  have hacc : CorePolyTimeFn (fun p => sndWord (fstWord p)) := core_snd_of core_fst
  have hx : CorePolyTimeFn sndWord := core_snd
  have hv : CorePolyTimeFn (fun p => fstWord (sndWord (fstWord p))) := core_fst_of hacc
  have hc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of hx
  have hu : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of hx
  have hbud : ExpWordFn (fun p => List.replicate (2 ^ (sndWord (sndWord p)).length) true) :=
    expWord_comp_right_core expWord_expTwoPow hu
  have hqx : ExpWordFn (fun p =>
      runBounded (fstWord (fstWord (sndWord p))) (sndWord p)
        (List.replicate (2 ^ (sndWord (sndWord p)).length) true)) :=
    expWord_callBounded (expWord_of_core (core_fst_of hc)) (expWord_of_core hx) hbud
  have hqv : ExpWordFn (fun p =>
      runBounded (fstWord (fstWord (sndWord p)))
        (pairWord (fstWord (sndWord p)) (fstWord (sndWord (fstWord p))))
        (List.replicate (2 ^ (sndWord (sndWord p)).length) true)) :=
    expWord_callBounded (expWord_of_core (core_fst_of hc)) (expWord_of_core (core_pair hc hv)) hbud
  have hseenCore : CorePolyTimeFn (fun z =>
      [(sndWord (fstWord z)).headD false || (fstWord (sndWord z) == sndWord (sndWord z))]) :=
    core_orBool (core_headD_false_local (core_snd_of core_fst))
      (core_eq (core_fst_of core_snd) (core_snd_of core_snd))
  have hseen : ExpWordFn (fun p =>
      [(sndWord (sndWord (fstWord p))).headD false ||
        (runBounded (fstWord (fstWord (sndWord p)))
          (pairWord (fstWord (sndWord p)) (fstWord (sndWord (fstWord p))))
          (List.replicate (2 ^ (sndWord (sndWord p)).length) true) ==
         runBounded (fstWord (fstWord (sndWord p))) (sndWord p)
          (List.replicate (2 ^ (sndWord (sndWord p)).length) true))]) :=
    (expWord_comp_core hseenCore (expWord_pair (expWord_of_core hacc) (expWord_pair hqv hqx))).of_eq
      fun p => by simp [fstWord_pairWord, sndWord_pairWord]
  have hbody : ExpWordFn (fun p =>
      pairWord (bvSucc (fstWord (sndWord (fstWord p))))
        [(sndWord (sndWord (fstWord p))).headD false ||
          (runBounded (fstWord (fstWord (sndWord p)))
            (pairWord (fstWord (sndWord p)) (fstWord (sndWord (fstWord p))))
            (List.replicate (2 ^ (sndWord (sndWord p)).length) true) ==
           runBounded (fstWord (fstWord (sndWord p))) (sndWord p)
            (List.replicate (2 ^ (sndWord (sndWord p)).length) true))]) :=
    expWord_pair (expWord_of_core (core_bvSucc hv)) hseen
  have hcond : ExpWordFn (fun p => [fstWord (sndWord (fstWord p)) == sndWord (sndWord p)]) :=
    expWord_of_core (core_eq hv hu)
  exact (expWord_iteBool hcond (expWord_of_core hacc) hbody).of_eq fun p => by
    dsimp only [wat92SparseDiagStep]
    cases h : (fstWord (sndWord (fstWord p)) == sndWord (sndWord p)) <;> simp

/-- Scan all prior `|u|`-bit tags `v < u` to detect whether `code_q` collides with `x`. -/
def wat92SparseDiagLoop (x : Word) : Word :=
  let u := sndWord x
  (List.replicate (2 ^ u.length) true).foldl
    (fun acc b => wat92SparseDiagStep (pairWord (pairWord [b] acc) x))
    (pairWord (List.replicate u.length false) [false])

/-- `wat92SparseDiagLoop` is an `ExpWordFn`. -/
theorem expWord_wat92SparseDiagLoop : ExpWordFn wat92SparseDiagLoop := by
  have hxs : ExpWordFn (fun x => List.replicate (2 ^ (sndWord x).length) true) :=
    expWord_comp_right_core expWord_expTwoPow core_snd
  have hinit : ExpWordFn (fun x => pairWord (List.replicate (sndWord x).length false) [false]) :=
    expWord_of_core (core_pair (core_zeroOutBits core_snd) (core_const [false]))
  let Inv : Word → Word → Prop := fun x acc =>
    ∃ v b, acc = pairWord v [b] ∧ v.length = (sndWord x).length
  exact expWord_loopBits_bounded hxs hinit expWord_wat92SparseDiagStep Inv 3
    (fun x => ⟨List.replicate (sndWord x).length false, false, rfl, by simp⟩)
    (fun x b acc ⟨v, seen, hacc_eq, hvlen⟩ => by
      subst hacc_eq
      have hulen : (sndWord x).length ≤ x.length := sndWord_length_le x
      refine ⟨by simp only [pairWord_length, List.length_singleton]; omega, ?_⟩
      dsimp only [wat92SparseDiagStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      split
      · exact ⟨v, seen, rfl, hvlen⟩
      · exact ⟨bvSucc v, _, rfl, by rw [bvSucc_length, hvlen]⟩)

/-- **Watanabe's Explicit `InEXP` Sparse-`1-tt` Diagonal Language (`wat92ExpSparseDiag`):**
On input `x = pairWord (pairWord code_q code_op) u`, simulates `(code_q, code_op)` with budget
`2 ^ |u|`:
- negates constant `const0`/`const1` outputs directly;
- on non-constant `pos`/`neg` outputs, forces `S(q(x)) = true` on the first occurrence of `q(x)`
  among `v ≤ u`, and forces `S(q(x)) = false` on any repeat occurrence `v < u`! -/
def wat92ExpSparseDiag (x : Word) : Bool :=
  let c := fstWord x
  let u := sndWord x
  let opW := runBounded (sndWord c) x (List.replicate (2 ^ u.length) true)
  let seen := (sndWord (wat92SparseDiagLoop x)).headD false
  if opW == [false, false] then true
  else if opW == [true, true] then false
  else if opW == [false, true] then !seen
  else seen

/-- `wat92ExpSparseDiag` belongs to `InEXP`. -/
theorem wat92ExpSparseDiag_inEXP : InEXP wat92ExpSparseDiag := by
  have hopW : ExpWordFn (fun x =>
      runBounded (sndWord (fstWord x)) x (List.replicate (2 ^ (sndWord x).length) true)) :=
    expWord_callBounded (expWord_of_core (core_snd_of core_fst)) (expWord_of_core core_id)
      (expWord_comp_right_core expWord_expTwoPow core_snd)
  have hcomb : CorePolyTimeFn (fun z =>
      let opW := fstWord z
      let seen := (sndWord (sndWord z)).headD false
      if opW == [false, false] then [true]
      else if opW == [true, true] then [false]
      else if opW == [false, true] then [!seen]
      else [seen]) := by
    have hseen := core_headD_false_local (core_snd_of core_snd)
    have hnotSeen := core_notBool hseen
    exact (core_iteBool (core_eq core_fst (core_const [false, false])) (core_const [true])
      (core_iteBool (core_eq core_fst (core_const [true, true])) (core_const [false])
        (core_iteBool (core_eq core_fst (core_const [false, true])) hnotSeen hseen))).of_eq
      fun _ => rfl
  have hfn : ExpWordFn (fun x => [wat92ExpSparseDiag x]) :=
    (expWord_comp_core hcomb (expWord_pair hopW expWord_wat92SparseDiagLoop)).of_eq fun x => by
      simp only [fstWord_pairWord, sndWord_pairWord, wat92ExpSparseDiag]
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
  exact inEXP_of_expWordFn hfn

private theorem wat92SparseDiagLoop_spec (c : Word) (t : Nat) (qFn : Word → Word)
    (hq : ∀ u : Word, u.length = t →
      runBounded (fstWord c) (pairWord c u) (List.replicate (2 ^ t) true) = qFn (pairWord c u)) :
    ∀ i : Nat, i < 2 ^ t →
      let u := natToWordLsb t i
      (sndWord (wat92SparseDiagLoop (pairWord c u))).headD false =
        decide (∃ j, j < i ∧ qFn (pairWord c (natToWordLsb t j)) = qFn (pairWord c u)) := by
  intro i hi u
  have hulen : u.length = t := natToWordLsb_length t i
  have hstep_init : ∀ (k : Nat), k ≤ i →
      (List.replicate k true).foldl
        (fun acc b => wat92SparseDiagStep (pairWord (pairWord [b] acc) (pairWord c u)))
        (pairWord (List.replicate t false) [false]) =
      pairWord (natToWordLsb t k)
        [decide (∃ j, j < k ∧ qFn (pairWord c (natToWordLsb t j)) = qFn (pairWord c u))] := by
    intro k
    induction k with
    | zero =>
        intro _
        have hz : List.replicate t false = natToWordLsb t 0 := by
          have haux : ∀ m : Nat, List.replicate m false = natToWordLsb m 0 := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm => simp [List.replicate_succ, natToWordLsb, ihm]
          exact haux t
        simp [hz]
    | succ k ih =>
        intro hk
        have hkle : k ≤ i := by omega
        have hklt : k < 2 ^ t := by omega
        have hrep : List.replicate (k + 1) true = List.replicate k true ++ [true] := by
          rw [show ([true] : Word) = List.replicate 1 true from rfl, ← List.replicate_add]
        rw [hrep, List.foldl_append, ih hkle]
        simp only [List.foldl_cons, List.foldl_nil, wat92SparseDiagStep, fstWord_pairWord,
          sndWord_pairWord, List.headD_cons, hulen]
        have hne : natToWordLsb t k ≠ u := by
          intro heq
          have h1 := congrArg wordToNat heq
          rw [wordToNat_natToWordLsb t k hklt, wordToNat_natToWordLsb t i hi] at h1
          omega
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
          hq u hulen, hq (natToWordLsb t k) (natToWordLsb_length t k)]
        have hsucc : bvSucc (natToWordLsb t k) = natToWordLsb t (k + 1) := by
          have hlt_s : wordToNat (natToWordLsb t k) + 1 < 2 ^ (natToWordLsb t k).length := by
            rw [wordToNat_natToWordLsb t k hklt, natToWordLsb_length]; omega
          have hval : wordToNat (bvSucc (natToWordLsb t k)) = k + 1 := by
            rw [wordToNat_bvSucc hlt_s, wordToNat_natToWordLsb t k hklt]
          have hlen : (bvSucc (natToWordLsb t k)).length = t := by
            rw [bvSucc_length, natToWordLsb_length]
          simpa only [hlen, hval] using (natToWordLsb_wordToNat (bvSucc (natToWordLsb t k))).symm
        rw [hsucc]
        congr 1; congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro (⟨j, hj, hqj⟩ | hqk)
          · exact ⟨j, Nat.lt_succ_of_lt hj, hqj⟩
          · exact ⟨k, Nat.lt_succ_self k, hqk⟩
        · rintro ⟨j, hj, hqj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact Or.inl ⟨j, hlt, hqj⟩
          · exact Or.inr hqj
  have hstep_fix : ∀ (m : Nat) (seen : Bool),
      (List.replicate m true).foldl
        (fun acc b => wat92SparseDiagStep (pairWord (pairWord [b] acc) (pairWord c u)))
        (pairWord u [seen]) = pairWord u [seen] := by
    intro m seen
    induction m with
    | zero => rfl
    | succ m ihm =>
        rw [List.replicate_succ, List.foldl_cons]
        have hs : wat92SparseDiagStep (pairWord (pairWord [true] (pairWord u [seen])) (pairWord c u)) =
            pairWord u [seen] := by
          simp [wat92SparseDiagStep]
        rw [hs, ihm]
  unfold wat92SparseDiagLoop
  simp only [sndWord_pairWord, hulen]
  have hsplit : List.replicate (2 ^ t) true = List.replicate i true ++ List.replicate (2 ^ t - i) true := by
    rw [← List.replicate_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
  rw [hsplit, List.foldl_append, hstep_init i (Nat.le_refl i), hstep_fix (2 ^ t - i)]
  simp

/-- **Flagship Theorem 2 (`wat92_no_sparse_1tt_hard_for_exp` — Watanabe 1992):**
NO sparse set `S` can be `≤_{1-tt}^p`-hard for `InEXP`! In fact, the single explicit language
`wat92ExpSparseDiag ∈ InEXP` fails to reduce via `Poly1TTRed` to ANY sparse set `S`. -/
theorem wat92_no_sparse_1tt_hard_for_exp :
    ¬ ∃ S : Lang, IsSparse S ∧ ∀ L : Lang, InEXP L → Poly1TTRed L S := by
  rintro ⟨S, ⟨cs, ks, hSc⟩, hhard⟩
  obtain ⟨w⟩ := hhard wat92ExpSparseDiag wat92ExpSparseDiag_inEXP
  obtain ⟨Cq, Dq, hq_len⟩ := w.query_poly.len_bound
  rcases w.query_poly with ⟨wq⟩
  rcases w.op_poly with ⟨wop⟩
  let c : Word := pairWord (encodeExpr wq.prog.expr) (encodeExpr wop.prog.expr)
  -- For any `t` and `|u| = t`, `|pairWord c u| = 2 * |c| + t + 2`, so `|pairWord c u| + 1 ≤ K₀ * (t + 1)`.
  let K₀ : Nat := 2 * c.length + 3
  let D : Nat := max wq.deg (max wop.deg (Dq * ks))
  let A : Nat := wq.coeff * K₀ ^ wq.deg + wop.coeff * K₀ ^ wop.deg +
    cs * ((Cq * K₀ ^ Dq + 1) ^ ks) + 4
  obtain ⟨t, ht⟩ := exists_two_pow_ge_poly D A
  have ht_dom : A * (t + 1) ^ D ≤ 2 ^ t := ht t (Nat.le_refl t)
  let n : Nat := 2 * c.length + t + 1
  have hn_le : n + 1 ≤ K₀ * (t + 1) := by
    dsimp only [n, K₀]; nlinarith
  have h1D : 1 ≤ (t + 1) ^ D := Nat.pow_pos (Nat.succ_pos _)
  have hq_clock : wq.coeff * (n + 1) ^ wq.deg ≤ 2 ^ t := by
    have hp : (n + 1) ^ wq.deg ≤ K₀ ^ wq.deg * (t + 1) ^ D := by
      calc (n + 1) ^ wq.deg ≤ (K₀ * (t + 1)) ^ wq.deg := Nat.pow_le_pow_left hn_le _
        _ = K₀ ^ wq.deg * (t + 1) ^ wq.deg := Nat.mul_pow _ _ _
        _ ≤ K₀ ^ wq.deg * (t + 1) ^ D :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
    calc wq.coeff * (n + 1) ^ wq.deg
        ≤ (wq.coeff * K₀ ^ wq.deg) * (t + 1) ^ D := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp
      _ ≤ A * (t + 1) ^ D := Nat.mul_le_mul_right _ (by dsimp only [A]; omega)
      _ ≤ 2 ^ t := ht_dom
  have hop_clock : wop.coeff * (n + 1) ^ wop.deg ≤ 2 ^ t := by
    have hp : (n + 1) ^ wop.deg ≤ K₀ ^ wop.deg * (t + 1) ^ D := by
      calc (n + 1) ^ wop.deg ≤ (K₀ * (t + 1)) ^ wop.deg := Nat.pow_le_pow_left hn_le _
        _ = K₀ ^ wop.deg * (t + 1) ^ wop.deg := Nat.mul_pow _ _ _
        _ ≤ K₀ ^ wop.deg * (t + 1) ^ D :=
            Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    calc wop.coeff * (n + 1) ^ wop.deg
        ≤ (wop.coeff * K₀ ^ wop.deg) * (t + 1) ^ D := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp
      _ ≤ A * (t + 1) ^ D := Nat.mul_le_mul_right _ (by dsimp only [A]; omega)
      _ ≤ 2 ^ t := ht_dom
  let qLenMax : Nat := Cq * (n + 1) ^ Dq
  have hsparse_lt : cs * (qLenMax + 1) ^ ks < 2 ^ t := by
    have hq1 : qLenMax + 1 ≤ (Cq * K₀ ^ Dq + 1) * (t + 1) ^ Dq := by
      have hp : (n + 1) ^ Dq ≤ K₀ ^ Dq * (t + 1) ^ Dq := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hn_le _
      have h1 : 1 ≤ (t + 1) ^ Dq := Nat.pow_pos (Nat.succ_pos _)
      calc qLenMax + 1 = Cq * (n + 1) ^ Dq + 1 := rfl
        _ ≤ Cq * (K₀ ^ Dq * (t + 1) ^ Dq) + (t + 1) ^ Dq := Nat.add_le_add (Nat.mul_le_mul_left _ hp) h1
        _ = (Cq * K₀ ^ Dq + 1) * (t + 1) ^ Dq := by ring
    have hpow := Nat.pow_le_pow_left hq1 ks
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hD : (t + 1) ^ (Dq * ks) ≤ (t + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hle : cs * (qLenMax + 1) ^ ks ≤ cs * (Cq * K₀ ^ Dq + 1) ^ ks * (t + 1) ^ D := by
      calc cs * (qLenMax + 1) ^ ks
          ≤ cs * ((Cq * K₀ ^ Dq + 1) ^ ks * (t + 1) ^ (Dq * ks)) := Nat.mul_le_mul_left _ hpow
        _ ≤ cs * ((Cq * K₀ ^ Dq + 1) ^ ks * (t + 1) ^ D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD)
        _ = cs * (Cq * K₀ ^ Dq + 1) ^ ks * (t + 1) ^ D := by ring
    have hlt : cs * (Cq * K₀ ^ Dq + 1) ^ ks * (t + 1) ^ D < A * (t + 1) ^ D := by
      have : cs * (Cq * K₀ ^ Dq + 1) ^ ks < A := by dsimp only [A]; omega
      exact Nat.mul_lt_mul_of_pos_right this h1D
    exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le hlt ht_dom)
  have hrun_q : ∀ u : Word, u.length = t →
      runBounded (fstWord c) (pairWord c u) (List.replicate (2 ^ t) true) = w.query (pairWord c u) := by
    intro u hu
    have hlen : (pairWord c u).length = n := by dsimp only [n]; rw [pairWord_length, hu]
    have hs := wq.spec (pairWord c u)
    unfold evalWordProg at hs
    rcases Option.map_eq_some_iff.mp hs with ⟨⟨v, r⟩, hev, hv⟩
    dsimp only at hv; subst hv
    rw [hlen] at hev
    have hm := evalExpr_mono hq_clock hev
    simp [runBounded, c, decodeExpr_encodeExpr, hm]
  have hrun_op : ∀ u : Word, u.length = t →
      runBounded (sndWord c) (pairWord c u) (List.replicate (2 ^ t) true) =
        encodeOneTTType (w.op (pairWord c u)) := by
    intro u hu
    have hlen : (pairWord c u).length = n := by dsimp only [n]; rw [pairWord_length, hu]
    have hs := wop.spec (pairWord c u)
    unfold evalWordProg at hs
    rcases Option.map_eq_some_iff.mp hs with ⟨⟨v, r⟩, hev, hv⟩
    dsimp only at hv; subst hv
    rw [hlen] at hev
    have hm := evalExpr_mono hop_clock hev
    simp [runBounded, c, decodeExpr_encodeExpr, hm]
  let xi : Nat → Word := fun i => pairWord c (natToWordLsb t i)
  have hdiag_at : ∀ i < 2 ^ t,
      wat92ExpSparseDiag (xi i) =
        let seen := decide (∃ j, j < i ∧ w.query (xi j) = w.query (xi i))
        match w.op (xi i) with
        | .const0 => true
        | .const1 => false
        | .pos => !seen
        | .neg => seen := by
    intro i hi
    unfold wat92ExpSparseDiag
    simp only [xi, fstWord_pairWord, sndWord_pairWord, natToWordLsb_length,
      hrun_op (natToWordLsb t i) (natToWordLsb_length t i),
      wat92SparseDiagLoop_spec c t w.query hrun_q i hi]
    cases w.op (pairWord c (natToWordLsb t i)) <;> rfl
  have hforce : ∀ i < 2 ^ t,
      S (w.query (xi i)) = !decide (∃ j, j < i ∧ w.query (xi j) = w.query (xi i)) := by
    intro i hi
    have h1 := hdiag_at i hi
    have h2 := w.spec (xi i)
    rw [h1] at h2
    cases hop : w.op (xi i) with
    | const0 => simp [hop, OneTTType.eval] at h2
    | const1 => simp [hop, OneTTType.eval] at h2
    | pos =>
        simp [hop, OneTTType.eval] at h2
        cases hSval : S (w.query (xi i)) <;>
          cases hdec : decide (∃ j, j < i ∧ w.query (xi j) = w.query (xi i)) <;>
          simp [hSval, hdec] at h2 ⊢
    | neg =>
        simp [hop, OneTTType.eval] at h2
        cases hSval : S (w.query (xi i)) <;>
          cases hdec : decide (∃ j, j < i ∧ w.query (xi j) = w.query (xi i)) <;>
          simp [hSval, hdec] at h2 ⊢
  have hno_dup : ∀ i j, i < j → j < 2 ^ t → w.query (xi i) ≠ w.query (xi j) := by
    intro i j hij hj heq
    -- Find the least index `k ≤ i` with `w.query (xi k) = w.query (xi j)`.
    have hmin_ex : ∀ m : Nat, (∃ k, k ≤ m ∧ w.query (xi k) = w.query (xi j)) →
        ∃ k₀, k₀ ≤ m ∧ w.query (xi k₀) = w.query (xi j) ∧
          ∀ r, r < k₀ → w.query (xi r) ≠ w.query (xi j) := by
      intro m
      induction m with
      | zero =>
          rintro ⟨k, hk, hqk⟩
          have hk0 : k = 0 := by omega
          subst hk0
          exact ⟨0, Nat.le_refl 0, hqk, fun r hr => False.elim (Nat.not_lt_zero r hr)⟩
      | succ m ih =>
          rintro ⟨k, hk, hqk⟩
          by_cases hprev : ∃ k', k' ≤ m ∧ w.query (xi k') = w.query (xi j)
          · obtain ⟨k₀, hk₀, hqk₀, hall⟩ := ih hprev
            exact ⟨k₀, Nat.le_succ_of_le hk₀, hqk₀, hall⟩
          · have hkm : k = m + 1 := by
              by_contra hne
              exact hprev ⟨k, by omega, hqk⟩
            subst hkm
            exact ⟨m + 1, Nat.le_refl _, hqk, fun r hr hqr => hprev ⟨r, by omega, hqr⟩⟩
    obtain ⟨k₀, hk₀_le, hqk₀, hk₀_min⟩ := hmin_ex i ⟨i, Nat.le_refl i, heq⟩
    have hT : S (w.query (xi k₀)) = true := by
      have hf := hforce k₀ (by omega)
      have hnone : ¬ ∃ r, r < k₀ ∧ w.query (xi r) = w.query (xi k₀) := by
        rintro ⟨r, hr, hqr⟩; exact hk₀_min r hr (hqr.trans hqk₀)
      simpa [hnone] using hf
    have hF : S (w.query (xi j)) = false := by
      have hf := hforce j hj
      have hex : ∃ r, r < j ∧ w.query (xi r) = w.query (xi j) := ⟨k₀, by omega, hqk₀⟩
      simpa [hex] using hf
    rw [hqk₀] at hT
    rw [hT] at hF
    cases hF
  let qs : List Word := (List.range (2 ^ t)).map fun i => w.query (xi i)
  have hqs_nodup : qs.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    have hilt := List.mem_range.mp hi
    have hjlt := List.mem_range.mp hj
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hno_dup i j hlt hjlt heq)
    · rfl
    · exact False.elim (hno_dup j i hgt hilt heq.symm)
  have hqs_mem : ∀ q ∈ qs, q.length ≤ qLenMax ∧ S q = true := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨i, hi, rfl⟩
    have hilt := List.mem_range.mp hi
    refine ⟨?_, ?_⟩
    · have hlen : (xi i).length = n := by
        dsimp only [xi, n]; rw [pairWord_length, natToWordLsb_length]
      simpa [qLenMax, hlen] using hq_len (xi i)
    · have hf := hforce i hilt
      have hnone : ¬ ∃ j, j < i ∧ w.query (xi j) = w.query (xi i) := by
        rintro ⟨j, hj, hqj⟩; exact hno_dup j i hj hilt hqj
      simpa [hnone] using hf
  have hcard := sparseCensus_nodup_le hSc hqs_nodup hqs_mem
  have hqslen : qs.length = 2 ^ t := by simp [qs]
  omega

/-- Bijection `Word → Nat` (`[] ↦ 0`, `b :: ws ↦ 1 + (if b then 1 else 0) + 2 * wordToIdx ws`). -/
def wordToIdx : Word → Nat
  | [] => 0
  | false :: ws => 2 * wordToIdx ws + 1
  | true :: ws => 2 * wordToIdx ws + 2

/-- Inverse bijection `Nat → Word` of `wordToIdx`. -/
def idxToWord : Nat → Word
  | 0 => []
  | n + 1 => (decide (n % 2 = 1)) :: idxToWord (n / 2)

/-- Exact round-trip law `idxToWord (wordToIdx w) = w`. -/
@[simp] theorem idxToWord_wordToIdx : ∀ w : Word, idxToWord (wordToIdx w) = w
  | [] => by simp [wordToIdx, idxToWord]
  | false :: ws => by
      rw [wordToIdx, idxToWord]
      have h1 : (2 * wordToIdx ws) % 2 = 0 := by omega
      have h2 : (2 * wordToIdx ws) / 2 = wordToIdx ws := by omega
      simp [h1, h2, idxToWord_wordToIdx ws]
  | true :: ws => by
      have heq : 2 * wordToIdx ws + 2 = (2 * wordToIdx ws + 1) + 1 := rfl
      rw [wordToIdx, heq, idxToWord]
      have h1 : (2 * wordToIdx ws + 1) % 2 = 1 := by omega
      have h2 : (2 * wordToIdx ws + 1) / 2 = wordToIdx ws := by omega
      simp [h1, h2, idxToWord_wordToIdx ws]

/-- Trailing-zero count in binary (`tzCount (2 ^ m * (2 * r + 1)) = m`), visiting every `m` at
infinitely many positive integers. -/
def tzCount : Nat → Nat
  | 0 => 0
  | n + 1 => if (n + 1) % 2 == 0 then 1 + tzCount ((n + 1) / 2) else 0

/-- `tzCount (2 ^ m * (2 * r + 1)) = m` for every `m, r : Nat`. -/
theorem tzCount_two_pow_mul_odd (r : Nat) : ∀ m : Nat, tzCount (2 ^ m * (2 * r + 1)) = m
  | 0 => by
      have h1 : (2 * r + 1) % 2 = 1 := by omega
      rw [Nat.pow_zero, Nat.one_mul, tzCount]
      simp [h1]
  | m + 1 => by
      set q := 2 ^ m * (2 * r + 1)
      have heq : 2 ^ (m + 1) * (2 * r + 1) = 2 * q := by
        dsimp only [q]; rw [Nat.pow_succ]; ring
      have hpos : 0 < 2 * q := by
        have := Nat.two_pow_pos m; dsimp only [q]; nlinarith
      obtain ⟨k, hk⟩ : ∃ k, 2 * q = k + 1 := ⟨2 * q - 1, by omega⟩
      have heven : (k + 1) % 2 = 0 := by omega
      have hdiv : (k + 1) / 2 = q := by omega
      rw [heq, hk, tzCount]
      simp only [heven, beq_self_eq_true, ↓reduceIte, hdiv]
      rw [tzCount_two_pow_mul_odd r m]
      omega

/-- Super-exponential tower lengths `towerLen 0 = 2`, `towerLen (k + 1) = 2 ^ (towerLen k)`. -/
def towerLen : Nat → Nat
  | 0 => 2
  | k + 1 => 2 ^ towerLen k

/-- `towerLen k ≥ k + 2` for every `k`. -/
theorem towerLen_ge : ∀ k : Nat, k + 2 ≤ towerLen k
  | 0 => by decide
  | k + 1 => by
      have ih := towerLen_ge k
      have h := nat_succ_le_two_pow (towerLen k)
      dsimp only [towerLen]; omega

/-- `towerLen` is strictly monotone (`towerLen k < towerLen (k + 1)`). -/
theorem towerLen_lt_succ (k : Nat) : towerLen k < towerLen (k + 1) :=
  Nat.lt_two_pow_self

/-- `towerLen` is strictly increasing (`j < k → towerLen j < towerLen k`). -/
theorem towerLen_strictMono {j k : Nat} (h : j < k) : towerLen j < towerLen k := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero j h)
  | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · exact Nat.lt_trans (ih hlt) (towerLen_lt_succ k)
      · exact towerLen_lt_succ j

/-- `towerLen` is injective. -/
theorem towerLen_inj {j k : Nat} (h : towerLen j = towerLen k) : j = k := by
  rcases Nat.lt_trichotomy j k with hlt | rfl | hgt
  · exact False.elim (Nat.ne_of_lt (towerLen_strictMono hlt) h)
  · rfl
  · exact False.elim (Nat.ne_of_gt (towerLen_strictMono hgt) h)

/-- Find `j < bound` with `towerLen j = n`, if any. -/
def findTowerIdxBelow (bound n : Nat) : Option Nat :=
  (List.range bound).find? fun j => towerLen j == n

private theorem findTowerIdxBelow_eq_some_iff {bound n j : Nat} :
    findTowerIdxBelow bound n = some j → j < bound ∧ towerLen j = n := by
  intro h
  have hmem := List.mem_of_find?_eq_some h
  have hsat := List.find?_some h
  exact ⟨List.mem_range.mp hmem, beq_iff_eq.mp hsat⟩

private theorem findTowerIdxBelow_of_lt {bound j : Nat} (h : j < bound) :
    findTowerIdxBelow bound (towerLen j) = some j := by
  cases hf : findTowerIdxBelow bound (towerLen j) with
  | none =>
      have hnone := List.find?_eq_none.mp hf j (List.mem_range.mpr h)
      simp at hnone
  | some j' =>
      obtain ⟨_, heq⟩ := findTowerIdxBelow_eq_some_iff hf
      rw [towerLen_inj heq]

/-- Tower-diagonalized bit sequence `towerDiagBit k` defeating every polynomial-time many-one
self-complementation reduction on `wat92DiagTally`. -/
def towerDiagBit : Nat → Bool
  | 0 => true
  | k + 1 =>
      let n := towerLen (k + 1)
      let x := List.replicate n true
      match decodeExpr (idxToWord (tzCount (k + 1))) with
      | none => false
      | some e =>
          match evalExpr (2 ^ n) [x] e with
          | none => false
          | some (y, _) =>
              if y.all id then
                match h : findTowerIdxBelow (k + 1) y.length with
                | some j =>
                    have : j < k + 1 := (findTowerIdxBelow_eq_some_iff h).1
                    towerDiagBit j
                | none => false
              else false
termination_by k => k

/-- Concrete non-trivial sparse tally language `wat92DiagTally` separating `≤_{1-tt}^p` from
`≤_m^p` on sparse/tally targets. -/
def wat92DiagTally (w : Word) : Bool :=
  w.all id &&
    match findTowerIdxBelow w.length w.length with
    | some k => towerDiagBit k
    | none => false

/-- `wat92DiagTally` is a tally language (`IsTally wat92DiagTally`). -/
theorem wat92DiagTally_isTally : IsTally wat92DiagTally := by
  intro w hw b hb
  unfold wat92DiagTally at hw
  simp only [Bool.and_eq_true] at hw
  exact (List.all_eq_true.mp hw.1) b hb

/-- `wat92DiagTally` is sparse (`IsSparse wat92DiagTally`). -/
theorem wat92DiagTally_isSparse : IsSparse wat92DiagTally :=
  isTally_implies_isSparse wat92DiagTally_isTally

/-- On every tower tally word `1^{towerLen k}`, `wat92DiagTally` equals `towerDiagBit k`. -/
theorem wat92DiagTally_tower (k : Nat) :
    wat92DiagTally (List.replicate (towerLen k) true) = towerDiagBit k := by
  have hk_lt : k < towerLen k := by have := towerLen_ge k; omega
  have hall : (List.replicate (towerLen k) true).all id = true := by simp
  unfold wat92DiagTally
  rw [hall, Bool.true_and, List.length_replicate, findTowerIdxBelow_of_lt hk_lt]

/-- `wat92DiagTally` is non-empty (`[true, true]` is accepted) and non-universal (`[false]` is rejected). -/
theorem wat92DiagTally_nontrivial :
    wat92DiagTally [true, true] = true ∧ wat92DiagTally [false] = false := by
  constructor
  · simpa [towerLen, towerDiagBit] using wat92DiagTally_tower 0
  · decide

/-- **Flagship Theorem 2b (`wat92_tally_compl_1tt_not_m` — `≤_m^p` vs `≤_{1-tt}^p` Separation):**
The concrete non-trivial tally (hence sparse) language `T = wat92DiagTally` satisfies:
1. `IsTally T ∧ IsSparse T` (with `T [true, true] = true` and `T [false] = false`);
2. `Poly1TTRed (complLang T) T` (`Tᶜ ≤_{1-tt}^p T` via `op = neg`);
3. `¬ PolyManyOneRed (complLang T) T` (`Tᶜ` does NOT reduce via `≤_m^p` to `T`);
4. `¬ InP T` (`T ∉ P`). -/
theorem wat92_tally_compl_1tt_not_m :
    IsTally wat92DiagTally ∧ IsSparse wat92DiagTally ∧
    Poly1TTRed (complLang wat92DiagTally) wat92DiagTally ∧
    ¬ PolyManyOneRed (complLang wat92DiagTally) wat92DiagTally ∧
    ¬ InP wat92DiagTally := by
  have hnotm : ¬ PolyManyOneRed (complLang wat92DiagTally) wat92DiagTally := by
    rintro ⟨w⟩
    rcases w.f_poly with ⟨wf⟩
    let m : Nat := wordToIdx (encodeExpr wf.prog.expr)
    let d : Nat := max wf.deg 1
    obtain ⟨M, hM⟩ := exists_two_pow_ge_poly d (wf.coeff + 2)
    let r : Nat := M + 1
    let k : Nat := 2 ^ m * (2 * r + 1)
    have hk_ge : M + 1 ≤ k := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      dsimp only [k, r]; nlinarith
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have htz : tzCount (k' + 1) = m := by rw [← hk']; exact tzCount_two_pow_mul_odd r m
    let n : Nat := towerLen (k' + 1)
    have hn_ge : M ≤ n := by have := towerLen_ge (k' + 1); omega
    let x : Word := List.replicate n true
    have hdom : (wf.coeff + 2) * (n + 1) ^ d ≤ 2 ^ n := hM n hn_ge
    have h1d : (n + 1) ≤ (n + 1) ^ d := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right wf.deg 1)
    have hpow_deg : (n + 1) ^ wf.deg ≤ (n + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left wf.deg 1)
    have hclock : wf.coeff * (n + 1) ^ wf.deg ≤ 2 ^ n := by
      calc wf.coeff * (n + 1) ^ wf.deg ≤ wf.coeff * (n + 1) ^ d := Nat.mul_le_mul_left _ hpow_deg
        _ ≤ (wf.coeff + 2) * (n + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 ^ n := hdom
    have hspec_f := wf.spec x
    unfold evalWordProg at hspec_f
    rcases Option.map_eq_some_iff.mp hspec_f with ⟨⟨v, rem⟩, hev, hv⟩
    dsimp only at hv; subst hv
    have hxlen : x.length = n := List.length_replicate
    rw [hxlen] at hev
    have hev2 := evalExpr_mono hclock hev
    have hylen : (w.f x).length < 2 ^ n := by
      have hl : (w.f x).length ≤ wf.coeff * (n + 1) ^ wf.deg :=
        Nat.le_trans (evalExpr_length_le hev) (Nat.sub_le _ _)
      have : wf.coeff * (n + 1) ^ wf.deg ≤ wf.coeff * (n + 1) ^ d := Nat.mul_le_mul_left _ hpow_deg
      rw [Nat.add_mul] at hdom
      omega
    have htx : wat92DiagTally x = towerDiagBit (k' + 1) := wat92DiagTally_tower (k' + 1)
    have hbit_eq : towerDiagBit (k' + 1) =
        if (w.f x).all id then
          match findTowerIdxBelow (k' + 1) (w.f x).length with
          | some j => towerDiagBit j
          | none => false
        else false := by
      rw [towerDiagBit]
      dsimp only
      rw [htz]
      dsimp only [m]
      rw [idxToWord_wordToIdx, decodeExpr_encodeExpr]
      change (match evalExpr (2 ^ n) [x] wf.prog.expr with
        | none => false
        | some (y, _) =>
            if y.all id then
              match h : findTowerIdxBelow (k' + 1) y.length with
              | some j => towerDiagBit j
              | none => false
            else false) = _
      rw [hev2]
      dsimp only
      cases (w.f x).all id with
      | false => rfl
      | true =>
          simp only [↓reduceIte]
          cases findTowerIdxBelow (k' + 1) (w.f x).length <;> rfl
    have hred_eq : (!wat92DiagTally x) = wat92DiagTally (w.f x) := w.spec x
    rw [htx, hbit_eq] at hred_eq
    by_cases hall : (w.f x).all id = true
    · simp only [hall, ↓reduceIte] at hred_eq
      cases hf : findTowerIdxBelow (k' + 1) (w.f x).length with
      | some j =>
          obtain ⟨hj_lt, hj_len⟩ := findTowerIdxBelow_eq_some_iff hf
          have hy_eq : w.f x = List.replicate (towerLen j) true := by
            apply List.ext_getElem (by simp [hj_len])
            intro idx h1 h2
            simp only [List.getElem_replicate]
            exact (List.all_eq_true.mp hall) _ (List.getElem_mem h1)
          rw [hf, hy_eq, wat92DiagTally_tower j] at hred_eq
          cases hbj : towerDiagBit j <;> simp [hbj] at hred_eq
      | none =>
          rw [hf] at hred_eq
          by_cases heq_n : (w.f x).length = n
          · have hy_eq : w.f x = x := by
              apply List.ext_getElem (by simp [x, heq_n])
              intro idx h1 h2
              simp only [x, List.getElem_replicate]
              exact (List.all_eq_true.mp hall) _ (List.getElem_mem h1)
            have hspec' : (!wat92DiagTally x) = wat92DiagTally x := by
              simpa [complLang, hy_eq] using w.spec x
            cases hbx : wat92DiagTally x <;> simp [hbx] at hspec'
          · have hyF : wat92DiagTally (w.f x) = false := by
              unfold wat92DiagTally
              cases hfind : findTowerIdxBelow (w.f x).length (w.f x).length with
              | none => simp
              | some j =>
                  obtain ⟨_, hj_len⟩ := findTowerIdxBelow_eq_some_iff hfind
                  rcases Nat.lt_trichotomy j (k' + 1) with hlt | rfl | hgt
                  · have := findTowerIdxBelow_of_lt hlt
                    rw [hj_len, hf] at this
                    cases this
                  · exact False.elim (heq_n hj_len.symm)
                  · have hge : k' + 2 ≤ j := hgt
                    have hle_j : towerLen (k' + 2) ≤ towerLen j := by
                      rcases Nat.eq_or_lt_of_le hge with rfl | hlt2
                      · exact Nat.le_refl _
                      · exact Nat.le_of_lt (towerLen_strictMono hlt2)
                    have h2n : towerLen (k' + 2) = 2 ^ n := rfl
                    omega
            rw [hyF] at hred_eq
            cases hred_eq
    · have hallF : (w.f x).all id = false := Bool.eq_false_iff.mpr hall
      have hyF : wat92DiagTally (w.f x) = false := by simp [wat92DiagTally, hallF]
      simp [hallF, hyF] at hred_eq
  have hnotP : ¬ InP wat92DiagTally := by
    intro hP
    have hcompP : InP (complLang wat92DiagTally) := inP_compl hP
    apply hnotm
    refine ⟨⟨fun x => if complLang wat92DiagTally x then [true, true] else [false],
      polyWord_iteBool hcompP (polyWord_const [true, true]) (polyWord_const [false]), fun x => ?_⟩⟩
    cases complLang wat92DiagTally x <;> simp [wat92DiagTally_nontrivial]
  exact ⟨wat92DiagTally_isTally, wat92DiagTally_isSparse,
    complLang_poly1TTRed_self wat92DiagTally, hnotm, hnotP⟩

end PNP.Wat92CollapseAndExpSeparationCore

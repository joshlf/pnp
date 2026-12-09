/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BB19AbortMinimaxDirectSumCore
import PNP.GPWRandomizedRectSimulationCore

/-!
# Query & Communication Direct-Sum Core (`Corollaries 3–4` & Polymorphic GPW Lifting)

This module formalizes Section 4 and the polymorphic randomized lifting bridge of Eric Blais and
Joshua Brody, *Optimal Separation and Strong Direct Sum for Randomized Query Complexity*
(*34th CCC*, LIPIcs Vol. 137, pp. 29:1–29:17, 2019,
`https://doi.org/10.4230/LIPIcs.CCC.2019.29`):

1. **Polymorphic Plurality Amplification (`pluralityAlphaDT`, `81`-Run & `53`-Run):**
   - Generalizes majority-vote amplification from `Bool` to arbitrary `[DecidableEq α] [Inhabited α]`
     output types via sequential `collectDT` and strict-majority scan `pluralityAlpha`, proving
     both worst-case depth (`randDT_plurality_amplify`) and average-query
     (`hasAvgRandDT_plurality_amplify`) error reduction to `(4 * ε * (1 - ε)) ^ k`.
   - Specializes to `81`-run amplification (`5 / 12 → 1 / 3`) and `53`-run tuple amplification
     (`1 / 3 → 1 / 20`) using `pow_add` and `pow_mul` arithmetic.
2. **Polymorphic Göös–Pitassi–Watson Lifting (`gpw_bpp_lifting_poly`, `_tight`):**
   - Instantiates `PNP.GPWRandomizedRectSimulationCore.gpw_randomized_query_to_comm_lifting` at
     `D = 12` and composes with `81`-run plurality voting to lift `HasRandCCCost` to
     `HasRandDTDepth` for arbitrary output types `α` with `d * log₂ m ≤ 8748 * c`, paired with
     the `randCC_lifting_upper_bound` converse.
3. **Optimal Bounded-Error Query Direct Sum (`Corollary 3`, `corollary3_bb19_tight_query_direct_sum`):**
   - Resolves Drucker's bounded-error randomized query direct-sum question on `encFcn`: builds the
     `k`-tuple evaluation tree (`evalTupleDT`), combines `Theorem 1`, `53`-fold tuple
     amplification, and `Theorem 2` (`81504000`), establishing matching upper and lower bounds
     `R_{1/3}(encFcn^k) = Θ(k * log k * R_{1/3}(encFcn))` across `2 ≤ k` with
     `20 * k < 2 ^ ((log₂ N) ^ (1 / 3))`.
4. **Uniform-Gadget Communication Direct Sum (`Corollary 4`, `corollary4_bb19_comm_direct_sum`):**
   - Fixes a single uniform gadget size `M := 2 ^ 24 * 144 * N ^ 4` (`m = M ^ 5`) independent of
     `k`, proves `2 ^ ⌊(log₂ N) ^ (1 / 3)⌋ ≤ N` and `2 ^ ((log₂ N) ^ (1 / 3)) ≤ N`, so that
     `2 ^ 24 * 144 * (k * N) ^ 2 ≤ M` uniformly across the full `k` range, establishing
     `R_{1/3}^{cc}(F^k) = Θ(k * log k * R_{1/3}^{cc}(F))` via `gpw_bpp_lifting_poly`.

## References

- Eric Blais and Joshua Brody (2019), *Optimal Separation and Strong Direct Sum for Randomized
  Query Complexity*, *34th Computational Complexity Conference (CCC 2019)*, LIPIcs Vol. 137,
  pp. 29:1–29:17, `https://doi.org/10.4230/LIPIcs.CCC.2019.29`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2020), *Query-to-communication lifting for
  BPP*, *SIAM J. Comput.* 49(4):FOCS17-441–FOCS17-461, `doi:10.1137/17m115339x`.
-/

set_option autoImplicit false

namespace PNP.BB19DirectSumQueryAndCommCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.QueryTFNP (QueryDT)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.GGKSResolutionLifting (indAssign)
open PNP.DeterministicQueryLiftingCore (dtDepth DetCommProtocol liftedFn)
open PNP.RandomizedQueryAndCommCore (FinDist RandDT HasRandDTDepth seqDT seqDT_eval
  seqDT_depth_le RandCommProtocol HasRandCCCost randCC_lifting_upper_bound)
open PNP.GPWRandomizedRectSimulationCore (gpw_randomized_query_to_comm_lifting)
open PNP.BB19ResilientPtrSeparationCore (genQueries dtQueries dtQueries_le_dtDepth
  RandDT.avgQueries HasAvgRandDT finDist_expect_add finDistPi finDistPi_expect_apply
  finDistPi_mem_support finDistVec iidList_entry_length iidList_entry_mem iidList_fail_tail_bound
  bb19SideLen bb19CellBits bb19CodeBits bb19InputLen encFcn theorem1_bounded_error_separation)
open PNP.BB19AbortMinimaxDirectSumCore (vecFn flatVec theorem2_strong_direct_sum)

/-! ## Section 1: Polymorphic Plurality Amplification (`81`-Run GPW & `53`-Run Tuple) -/

/-- Sequentially run a list of decision trees returning `α`, collecting all leaf values in order. -/
def collectDT {n : Nat} {α : Type} : List (QueryDT (Fin n) Bool α) → QueryDT (Fin n) Bool (List α)
  | [] => .leaf []
  | t :: ts => seqDT t fun a => seqDT (collectDT ts) fun rest => .leaf (a :: rest)

/-- Exact evaluation semantics of `collectDT`: maps each tree in `ts` to its evaluation on `z`. -/
theorem collectDT_eval {n : Nat} {α : Type} :
    ∀ (ts : List (QueryDT (Fin n) Bool α)) (z : Assignment n),
      (collectDT ts).eval z = ts.map fun t => t.eval z
  | [], _ => rfl
  | t :: ts, z => by
      dsimp only [collectDT]
      rw [seqDT_eval, seqDT_eval, collectDT_eval ts z]
      rfl

/-- Worst-case depth bound for `collectDT`: at most `ts.length * d` when every tree has
depth `≤ d`. -/
theorem collectDT_depth_le {n : Nat} {α : Type} (d : Nat) :
    ∀ (ts : List (QueryDT (Fin n) Bool α)),
      (∀ t ∈ ts, dtDepth t ≤ d) → dtDepth (collectDT ts) ≤ ts.length * d
  | [], _ => by simp [collectDT, dtDepth]
  | t :: ts, h => by
      dsimp only [collectDT]
      have ht := h t List.mem_cons_self
      have hrest := collectDT_depth_le d ts fun s hs => h s (List.mem_cons_of_mem t hs)
      have hinner : ∀ a : α, dtDepth (seqDT (collectDT ts) fun rest => .leaf (a :: rest)) ≤
          ts.length * d := fun a => by
        have h1 := seqDT_depth_le 0 (collectDT ts) (fun rest => .leaf (a :: rest))
          (fun _ => Nat.le_refl 0)
        omega
      have hseq := seqDT_depth_le (ts.length * d) t _ hinner
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem seqDT_dtQueries {n : Nat} {α β : Type} :
    ∀ (t : QueryDT (Fin n) Bool α) (cont : α → QueryDT (Fin n) Bool β) (z : Assignment n),
      dtQueries (seqDT t cont) z = dtQueries t z + dtQueries (cont (t.eval z)) z
  | .leaf _, _, _ => by simp [seqDT, dtQueries, genQueries, QueryDT.eval]
  | .branch v k, cont, z => by
      dsimp only [seqDT, dtQueries, genQueries, QueryDT.eval]
      have hsub := seqDT_dtQueries (k (z v)) cont z
      dsimp only [dtQueries] at hsub
      omega

private theorem collectDT_dtQueries {n : Nat} {α : Type} :
    ∀ (ts : List (QueryDT (Fin n) Bool α)) (z : Assignment n),
      dtQueries (collectDT ts) z = (ts.map fun t => dtQueries t z).sum
  | [], _ => by simp [collectDT, dtQueries, genQueries]
  | t :: ts, z => by
      dsimp only [collectDT]
      rw [seqDT_dtQueries, seqDT_dtQueries, collectDT_dtQueries ts z, List.map_cons, List.sum_cons]
      simp [dtQueries, genQueries]

/-- Deterministic strict-majority selector on `List α`, returning the unique element appearing
more than `ls.length / 2` times if one exists and falling back to `dflt` otherwise. -/
def pluralityAlpha {α : Type} [DecidableEq α] (dflt : α) (ls : List α) : α :=
  (ls.find? fun a => decide (ls.length < 2 * ls.count a)).getD dflt

/-- Sequential plurality-vote decision tree over `ts : List (QueryDT (Fin n) Bool α)`. -/
def pluralityAlphaDT {n : Nat} {α : Type} [DecidableEq α] (dflt : α)
    (ts : List (QueryDT (Fin n) Bool α)) : QueryDT (Fin n) Bool α :=
  seqDT (collectDT ts) fun ls => .leaf (pluralityAlpha dflt ls)

/-- Evaluation semantics of `pluralityAlphaDT`. -/
theorem pluralityAlphaDT_eval {n : Nat} {α : Type} [DecidableEq α] (dflt : α)
    (ts : List (QueryDT (Fin n) Bool α)) (z : Assignment n) :
    (pluralityAlphaDT dflt ts).eval z = pluralityAlpha dflt (ts.map fun t => t.eval z) := by
  dsimp only [pluralityAlphaDT]
  rw [seqDT_eval, collectDT_eval]
  rfl

/-- Worst-case depth bound for `pluralityAlphaDT`. -/
theorem pluralityAlphaDT_depth_le {n : Nat} {α : Type} [DecidableEq α] (dflt : α) (d : Nat)
    (ts : List (QueryDT (Fin n) Bool α)) (h : ∀ t ∈ ts, dtDepth t ≤ d) :
    dtDepth (pluralityAlphaDT dflt ts) ≤ ts.length * d := by
  dsimp only [pluralityAlphaDT]
  have h1 := seqDT_depth_le 0 (collectDT ts) (fun ls => .leaf (pluralityAlpha dflt ls))
    (fun _ => Nat.le_refl 0)
  have h2 := collectDT_depth_le d ts h
  omega

private theorem pluralityAlphaDT_dtQueries {n : Nat} {α : Type} [DecidableEq α] (dflt : α)
    (ts : List (QueryDT (Fin n) Bool α)) (z : Assignment n) :
    dtQueries (pluralityAlphaDT dflt ts) z = (ts.map fun t => dtQueries t z).sum := by
  dsimp only [pluralityAlphaDT]
  rw [seqDT_dtQueries, collectDT_dtQueries]
  simp [dtQueries, genQueries]

private theorem list_count_add_filter_ne {α : Type} [DecidableEq α] (target : α) :
    ∀ ls : List α, ls.count target + (ls.filter fun a => decide (a ≠ target)).length = ls.length
  | [] => by simp
  | a :: rest => by
      have ih := list_count_add_filter_ne target rest
      rw [List.count_cons, List.filter_cons, List.length_cons]
      by_cases ha : a = target
      · have h1 : (a == target) = true := beq_iff_eq.mpr ha
        have h2 : decide (a ≠ target) = false := decide_eq_false (not_not.mpr ha)
        simp only [h1, ↓reduceIte, h2, Bool.false_eq_true]
        omega
      · have h1 : (a == target) = false := beq_false_of_ne ha
        have h2 : decide (a ≠ target) = true := decide_eq_true ha
        simp only [h1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, h2, List.length_cons]
        omega

private theorem list_count_le_filter_ne {α : Type} [DecidableEq α] {b target : α} (hne : b ≠ target) :
    ∀ ls : List α, ls.count b ≤ (ls.filter fun a => decide (a ≠ target)).length
  | [] => by simp
  | a :: rest => by
      have ih := list_count_le_filter_ne hne rest
      rw [List.count_cons, List.filter_cons]
      by_cases hab : a = b
      · subst hab
        have h1 : (a == a) = true := beq_self_eq_true a
        have h2 : decide (a ≠ target) = true := decide_eq_true hne
        simp only [h1, ↓reduceIte, h2, List.length_cons]
        omega
      · have h1 : (a == b) = false := beq_false_of_ne hab
        simp only [h1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases hat : a = target
        · have h2 : decide (a ≠ target) = false := decide_eq_false (not_not.mpr hat)
          simp only [h2, Bool.false_eq_true, ↓reduceIte]
          exact ih
        · have h2 : decide (a ≠ target) = true := decide_eq_true hat
          simp only [h2, ↓reduceIte, List.length_cons]
          omega

private theorem list_mem_of_count_pos {α : Type} [DecidableEq α] {x : α} :
    ∀ {ls : List α}, 0 < ls.count x → x ∈ ls
  | [], h => by simp at h
  | a :: rest, h => by
      simp only [List.count_cons] at h
      by_cases ha : a = x
      · subst ha; exact List.mem_cons_self
      · have hbeq : (a == x) = false := beq_false_of_ne ha
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        exact List.mem_cons_of_mem a (list_mem_of_count_pos h)

private theorem list_find?_eq_some_of_unique {α : Type} (p : α → Bool) (target : α) :
    ∀ ls : List α, target ∈ ls → p target = true →
      (∀ y ∈ ls, p y = true → y = target) → ls.find? p = some target
  | [], h, _, _ => False.elim (List.not_mem_nil h)
  | a :: rest, hmem, hpt, huniq => by
      dsimp only [List.find?]
      cases hpa : p a with
      | true => exact congrArg some (huniq a List.mem_cons_self hpa)
      | false =>
          rcases List.mem_cons.mp hmem with rfl | hrest
          · rw [hpa] at hpt; cases hpt
          · exact list_find?_eq_some_of_unique p target rest hrest hpt
              fun y hy => huniq y (List.mem_cons_of_mem a hy)

/-- If a list `ls` of length `2 * k + 1` has at most `k` entries different from `target`, then
`pluralityAlpha dflt ls = target`. -/
theorem pluralityAlpha_eq_of_strict_maj {α : Type} [DecidableEq α] (dflt target : α) (k : Nat)
    {ls : List α} (hlen : ls.length = 2 * k + 1)
    (hne : (ls.filter fun a => decide (a ≠ target)).length ≤ k) :
    pluralityAlpha dflt ls = target := by
  have hsum := list_count_add_filter_ne target ls
  have hcnt_t : k + 1 ≤ ls.count target := by omega
  have hmem : target ∈ ls := list_mem_of_count_pos (by omega)
  let p : α → Bool := fun a => decide (ls.length < 2 * ls.count a)
  have hpt : p target = true := decide_eq_true (by omega)
  have huniq : ∀ y ∈ ls, p y = true → y = target := fun y _ hpy => by
    by_contra hy_ne
    have hy_le := list_count_le_filter_ne hy_ne ls
    have hlt := decide_eq_true_eq.mp hpy
    omega
  dsimp only [pluralityAlpha]
  rw [list_find?_eq_some_of_unique p target ls hmem hpt huniq]
  rfl

private theorem iidList_expect_sum {α : Type} (D : FinDist α) (g : α → ℝ) :
    ∀ m : Nat, (FinDist.iidList m D).expect (fun ls => (ls.map g).sum) = (m : ℝ) * D.expect g
  | 0 => by simp [FinDist.iidList]
  | m + 1 => by
      dsimp only [FinDist.iidList]; rw [FinDist.expect_map, FinDist.expect_prod]
      have hinner : ∀ a : α, (FinDist.iidList m D).expect (fun b => ((a :: b).map g).sum) =
          g a + (m : ℝ) * D.expect g := fun a => by
        rw [show (fun b : List α => ((a :: b).map g).sum) = fun b => g a + (b.map g).sum from
              funext fun b => by simp [List.map_cons, List.sum_cons],
            finDist_expect_add, (FinDist.iidList m D).expect_const, iidList_expect_sum D g m]
      have hrew : D.expect (fun a => (FinDist.iidList m D).expect fun b => ((a :: b).map g).sum) =
          D.expect fun a => g a + (m : ℝ) * D.expect g := D.expect_congr fun e _ => hinner e.2
      rw [hrew, finDist_expect_add, D.expect_const]; push_cast; ring

private theorem filter_map_eval_len {n : Nat} {α : Type} [DecidableEq α]
    (z : Assignment n) (target : α) :
    ∀ ts : List (QueryDT (Fin n) Bool α),
      ((ts.map fun t => t.eval z).filter fun a => decide (a ≠ target)).length =
        (ts.filter fun t => decide (t.eval z ≠ target)).length
  | [] => rfl
  | t :: ts => by
      have ih := filter_map_eval_len z target ts
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      by_cases h : t.eval z = target
      · have h1 : decide (t.eval z ≠ target) = false := decide_eq_false (not_not.mpr h)
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · have h1 : decide (t.eval z ≠ target) = true := decide_eq_true h
        simp only [h1, ↓reduceIte, List.length_cons]
        exact congrArg Nat.succ ih

/-- **Generic Plurality Amplification (Worst-Case Depth):**
For any `[DecidableEq α] [Inhabited α]`, `f : Assignment n → α`, and `0 ≤ ε < 1 / 2`, repeating a
depth-`d` randomized tree `(2 * k + 1)` times and taking `pluralityAlphaDT default` gives depth
`≤ (2 * k + 1) * d` and worst-case error `≤ (4 * ε * (1 - ε)) ^ k`. -/
theorem randDT_plurality_amplify {n : Nat} {α : Type} [DecidableEq α] [Inhabited α]
    {f : Assignment n → α} {ε : ℝ} {d : Nat}
    (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2) (hdt : HasRandDTDepth f ε d) (k : Nat) :
    HasRandDTDepth f ((4 * ε * (1 - ε)) ^ k) ((2 * k + 1) * d) := by
  classical
  obtain ⟨T, hTdep, hTerr⟩ := hdt
  let Tpl : RandDT n α := (FinDist.iidList (2 * k + 1) T).map (pluralityAlphaDT (default : α))
  refine ⟨Tpl, ?_, fun z => ?_⟩
  · refine RandDT.depth_le_of_all Tpl _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hlen := iidList_entry_length T (2 * k + 1) e₀ he₀
    have hmem : ∀ t ∈ e₀.2, dtDepth t ≤ d := fun t ht => by
      obtain ⟨w, hw⟩ := iidList_entry_mem T (2 * k + 1) e₀ he₀ t ht
      exact Nat.le_trans (T.dtDepth_le_depth (w, t) hw) hTdep
    rw [← hlen]
    exact pluralityAlphaDT_depth_le (default : α) d e₀.2 hmem
  · dsimp only [RandDT.fnErrProb, Tpl]; rw [FinDist.expect_map]
    let fail : QueryDT (Fin n) Bool α → Bool := fun t => decide (t.eval z ≠ f z)
    have hprob : T.prob fail ≤ ε := by
      have hrew : T.prob fail = T.fnErrProb f z := by
        dsimp only [FinDist.prob, RandDT.fnErrProb, fail]
        exact T.expect_congr fun e _ => by by_cases h : e.2.eval z = f z <;> simp [h]
      rw [hrew]; exact hTerr z
    refine le_trans (FinDist.expect_le_expect _ fun e he => ?_)
      (iidList_fail_tail_bound T fail hε0 hεhalf hprob k)
    have hlen := iidList_entry_length T (2 * k + 1) e he
    by_cases hfail : k + 1 ≤ (e.2.filter fail).length
    · simp only [hfail, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hfail, ↓reduceIte]
      have hmaj : (pluralityAlphaDT (default : α) e.2).eval z = f z := by
        rw [pluralityAlphaDT_eval]
        refine pluralityAlpha_eq_of_strict_maj (default : α) (f z) k
          (by rw [List.length_map, hlen]) ?_
        rw [filter_map_eval_len]
        exact Nat.le_of_lt_succ (Nat.lt_of_not_ge hfail)
      simp [hmaj]

/-- **Generic Plurality Amplification (Average Query Complexity):**
For any `[DecidableEq α] [Inhabited α]`, `f : Assignment n → α`, and `0 ≤ ε < 1 / 2`, repeating an
average-`q` randomized tree `(2 * k + 1)` times and taking `pluralityAlphaDT default` preserves
average query complexity up to `(2 * k + 1) * q` with error `≤ (4 * ε * (1 - ε)) ^ k`. -/
theorem hasAvgRandDT_plurality_amplify {n : Nat} {α : Type} [DecidableEq α] [Inhabited α]
    {f : Assignment n → α} {ε q : ℝ}
    (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2) (havg : HasAvgRandDT f ε q) (k : Nat) :
    HasAvgRandDT f ((4 * ε * (1 - ε)) ^ k) (((2 * k + 1 : Nat) : ℝ) * q) := by
  classical
  obtain ⟨T, hTerr, hTavg⟩ := havg
  let Tpl : RandDT n α := (FinDist.iidList (2 * k + 1) T).map (pluralityAlphaDT (default : α))
  refine ⟨Tpl, fun z => ?_, fun z => ?_⟩
  · dsimp only [RandDT.fnErrProb, Tpl]; rw [FinDist.expect_map]
    let fail : QueryDT (Fin n) Bool α → Bool := fun t => decide (t.eval z ≠ f z)
    have hprob : T.prob fail ≤ ε := by
      have hrew : T.prob fail = T.fnErrProb f z := by
        dsimp only [FinDist.prob, RandDT.fnErrProb, fail]
        exact T.expect_congr fun e _ => by by_cases h : e.2.eval z = f z <;> simp [h]
      rw [hrew]; exact hTerr z
    refine le_trans (FinDist.expect_le_expect _ fun e he => ?_)
      (iidList_fail_tail_bound T fail hε0 hεhalf hprob k)
    have hlen := iidList_entry_length T (2 * k + 1) e he
    by_cases hfail : k + 1 ≤ (e.2.filter fail).length
    · simp only [hfail, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hfail, ↓reduceIte]
      have hmaj : (pluralityAlphaDT (default : α) e.2).eval z = f z := by
        rw [pluralityAlphaDT_eval]
        refine pluralityAlpha_eq_of_strict_maj (default : α) (f z) k
          (by rw [List.length_map, hlen]) ?_
        rw [filter_map_eval_len]
        exact Nat.le_of_lt_succ (Nat.lt_of_not_ge hfail)
      simp [hmaj]
  · dsimp only [RandDT.avgQueries, PNP.BB19ResilientPtrSeparationCore.GenRandDT.avgQueries, Tpl]
    rw [FinDist.expect_map]
    have hcongr : (FinDist.iidList (2 * k + 1) T).expect
          (fun ls => (dtQueries (pluralityAlphaDT (default : α) ls) z : ℝ)) =
        (FinDist.iidList (2 * k + 1) T).expect
          (fun ls => (ls.map fun t => (dtQueries t z : ℝ)).sum) := by
      refine (FinDist.iidList (2 * k + 1) T).expect_congr fun e _ => ?_
      rw [pluralityAlphaDT_dtQueries]
      have hcast : ∀ L : List (QueryDT (Fin n) Bool α),
          ((L.map fun t => dtQueries t z).sum : ℝ) = (L.map fun t => (dtQueries t z : ℝ)).sum :=
        fun L => by
          induction L with
          | nil => simp
          | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      exact hcast e.2
    rw [hcongr, iidList_expect_sum T (fun t => (dtQueries t z : ℝ)) (2 * k + 1)]
    exact mul_le_mul_of_nonneg_left (hTavg z) (Nat.cast_nonneg _)

/-- Concrete `81`-run plurality error reduction from `5 / 12` to `1 / 3` (`(35 / 36) ^ 40 ≤ 1 / 3`). -/
theorem randDT_plurality_amplify_to_third {n d : Nat} {α : Type} [DecidableEq α] [Inhabited α]
    {f : Assignment n → α} (hdt : HasRandDTDepth f (5 / 12) d) :
    HasRandDTDepth f (1 / 3) (81 * d) := by
  have hamp := randDT_plurality_amplify (by norm_num : (0 : ℝ) ≤ 5 / 12)
    (by norm_num : (5 / 12 : ℝ) < 1 / 2) hdt 40
  obtain ⟨T, hdep, herr⟩ := hamp
  refine ⟨T, by simpa using hdep, fun z => le_trans (herr z) ?_⟩
  have hbase : (4 * (5 / 12 : ℝ) * (1 - 5 / 12)) = 35 / 36 := by norm_num
  have h8 : (35 / 36 : ℝ) ^ 8 ≤ 4 / 5 := by norm_num
  have h5 : (4 / 5 : ℝ) ^ 5 ≤ 1 / 3 := by norm_num
  rw [hbase]
  calc (35 / 36 : ℝ) ^ 40 = ((35 / 36 : ℝ) ^ 8) ^ 5 := by rw [← pow_mul]
    _ ≤ (4 / 5 : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) h8 5
    _ ≤ 1 / 3 := h5

/-- Concrete `53`-run plurality error reduction from `1 / 3` to `1 / 20` on average query complexity
(`(8 / 9) ^ 26 ≤ 1 / 20`). -/
theorem hasAvgRandDT_plurality_amplify_to_twentieth {n : Nat} {α : Type} [DecidableEq α] [Inhabited α]
    {f : Assignment n → α} {q : ℝ} (havg : HasAvgRandDT f (1 / 3) q) :
    HasAvgRandDT f (1 / 20) (53 * q) := by
  have hamp := hasAvgRandDT_plurality_amplify (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1 / 2) havg 26
  obtain ⟨T, herr, hq⟩ := hamp
  refine ⟨T, fun z => le_trans (herr z) ?_, fun z => le_trans (hq z) ?_⟩
  · have hbase : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 8 / 9 := by norm_num
    have h6 : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
    have h24 : ((8 / 9 : ℝ) ^ 6) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) h6 4
    have hnum : (1 / 2 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ 2 ≤ 1 / 20 := by norm_num
    rw [hbase]
    calc (8 / 9 : ℝ) ^ 26 = (8 / 9 : ℝ) ^ 24 * (8 / 9 : ℝ) ^ 2 := by rw [← pow_add]
      _ = ((8 / 9 : ℝ) ^ 6) ^ 4 * (8 / 9 : ℝ) ^ 2 := by rw [← pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h24 (by norm_num)
      _ ≤ 1 / 20 := hnum
  · norm_num

/-! ## Section 2: Polymorphic Göös–Pitassi–Watson `BPP` Lifting (`α`-Valued) -/

private theorem log2_pow5_le_six_log2 {M : Nat} (hM : 256 ≤ M) :
    Nat.log 2 (M ^ 5) ≤ 6 * Nat.log 2 M := by
  have hlog8 : 8 ≤ Nat.log 2 M := by
    by_contra hlt
    have hle : Nat.log 2 M + 1 ≤ 8 := by omega
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
    have h256 : 2 ^ 8 = 256 := by decide
    omega
  have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hlt5 : M ^ 5 < (2 ^ (Nat.log 2 M + 1)) ^ 5 := Nat.pow_lt_pow_left hlt (by decide)
  rw [← Nat.pow_mul] at hlt5
  have hlog5 : Nat.log 2 (M ^ 5) < (Nat.log 2 M + 1) * 5 := by
    by_contra hge
    have hle : (Nat.log 2 M + 1) * 5 ≤ Nat.log 2 (M ^ 5) := by omega
    have hm5pos : 0 < M ^ 5 := Nat.pow_pos (by omega)
    have hpow := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle).trans
      (Nat.pow_log_le_self 2 (by omega))
    omega
  omega

/-- **Polymorphic GPW Error-Preserving `BPP` Lifting Theorem (`gpw_bpp_lifting_poly`):**
For any `1 ≤ n`, polynomial gadget `m = M ^ 5` with `2 ^ 24 * 144 * n ^ 2 ≤ M`, and any finite
output type `[DecidableEq α] [Inhabited α]`, every cost-`c` public-coin communication protocol
computing `liftedFn f (M ^ 5)` with error `≤ 1 / 3` yields a randomized decision tree for `f`
with error `≤ 1 / 3` and depth `d` satisfying `d * log₂ M ≤ 1458 * c` and
`d * log₂ (M ^ 5) ≤ 8748 * c`. -/
theorem gpw_bpp_lifting_poly {n M c : Nat} {α : Type} [DecidableEq α] [Inhabited α]
    (hn : 1 ≤ n) (hM : 2 ^ 24 * 144 * n ^ 2 ≤ M) {f : Assignment n → α}
    (hcc : HasRandCCCost (liftedFn f (M ^ 5)) (1 / 3) c) :
    ∃ d : Nat, HasRandDTDepth f (1 / 3) d ∧
      (c = 0 → d = 0) ∧
      d * Nat.log 2 M ≤ 1458 * c ∧
      d * Nat.log 2 (M ^ 5) ≤ 8748 * c := by
  have hM12 : 2 ^ 24 * n ^ 2 * 12 ^ 2 ≤ M := by
    have : 2 ^ 24 * n ^ 2 * 12 ^ 2 = 2 ^ 24 * 144 * n ^ 2 := by ring
    omega
  obtain ⟨d0, hdt0, h0, hdep0⟩ :=
    gpw_randomized_query_to_comm_lifting (D := 12) hn (by decide) hM12 hcc
  have hdt512 : HasRandDTDepth f (5 / 12) d0 := by
    have heq : (1 / 3 : ℝ) + 1 / (12 : Nat) = 5 / 12 := by norm_num
    rwa [heq] at hdt0
  have hamp := randDT_plurality_amplify_to_third hdt512
  have hclog72 : Nat.clog 2 (6 * 12) = 7 := by decide
  rw [hclog72] at hdep0
  have hM256 : 256 ≤ M := by
    have : 1 ≤ n ^ 2 := Nat.pow_pos hn
    nlinarith
  have hlog5 := log2_pow5_le_six_log2 hM256
  by_cases hc0 : c = 0
  · have hd0 : d0 = 0 := h0 hc0
    refine ⟨0, by simpa [hd0] using hamp, fun _ => rfl, by simp, by simp⟩
  · have hmulM : (81 * d0) * Nat.log 2 M ≤ 1458 * c := by
      have h1 : 4 * c + 2 * 7 ≤ 18 * c := by omega
      calc (81 * d0) * Nat.log 2 M = 81 * (d0 * Nat.log 2 M) := by ring
        _ ≤ 81 * (4 * c + 2 * 7) := Nat.mul_le_mul_left 81 hdep0
        _ ≤ 81 * (18 * c) := Nat.mul_le_mul_left 81 h1
        _ = 1458 * c := by ring
    have hmul5 : (81 * d0) * Nat.log 2 (M ^ 5) ≤ 8748 * c := by
      calc (81 * d0) * Nat.log 2 (M ^ 5)
          ≤ (81 * d0) * (6 * Nat.log 2 M) := Nat.mul_le_mul_left _ hlog5
        _ = 6 * ((81 * d0) * Nat.log 2 M) := by ring
        _ ≤ 6 * (1458 * c) := Nat.mul_le_mul_left 6 hmulM
        _ = 8748 * c := by ring
    exact ⟨81 * d0, hamp, fun hc => False.elim (hc0 hc), hmulM, hmul5⟩

/-- **Polymorphic Two-Sided GPW `BPP` Lifting Tightness (`gpw_bpp_lifting_poly_tight`):**
Pairs `randCC_lifting_upper_bound` with `gpw_bpp_lifting_poly` for arbitrary
`[DecidableEq α] [Inhabited α]`, establishing `R_{1/3}^{cc}(f ∘ Ind_m^n) = Θ(R_{1/3}^{dt}(f) · log m)`
for every `m = M ^ 5` with `2 ^ 24 * 144 * n ^ 2 ≤ M`. -/
theorem gpw_bpp_lifting_poly_tight {n M : Nat} {α : Type} [DecidableEq α] [Inhabited α]
    (hn : 1 ≤ n) (hM : 2 ^ 24 * 144 * n ^ 2 ≤ M) (f : Assignment n → α) :
    (∀ d : Nat, HasRandDTDepth f (1 / 3) d →
      HasRandCCCost (liftedFn f (M ^ 5)) (1 / 3) (d * (Nat.log 2 (M ^ 5) + 2)) ∧
      d * (Nat.log 2 (M ^ 5) + 2) ≤ 2 * (d * Nat.log 2 (M ^ 5))) ∧
    (∀ c : Nat, HasRandCCCost (liftedFn f (M ^ 5)) (1 / 3) c →
      ∃ d : Nat, HasRandDTDepth f (1 / 3) d ∧
        (c = 0 → d = 0) ∧
        d * Nat.log 2 M ≤ 1458 * c ∧
        d * Nat.log 2 (M ^ 5) ≤ 8748 * c) := by
  have hm : 0 < M ^ 5 := Nat.pow_pos (by have : 1 ≤ n ^ 2 := Nat.pow_pos hn; nlinarith)
  have hlog_ge2 : 2 ≤ Nat.log 2 (M ^ 5) := by
    by_contra hlt
    have hle : Nat.log 2 (M ^ 5) + 1 ≤ 2 := by omega
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M ^ 5)).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
    have hM4 : 4 ≤ M := by have : 1 ≤ n ^ 2 := Nat.pow_pos hn; nlinarith
    have hM5 : 4 ≤ M ^ 5 := Nat.le_trans hM4 (Nat.le_self_pow (by decide) M)
    have h22 : 2 ^ 2 = 4 := by decide
    omega
  refine ⟨fun d hdt => ⟨(randCC_lifting_upper_bound hm hdt).2, ?_⟩,
    fun c hcc => gpw_bpp_lifting_poly hn hM hcc⟩
  calc d * (Nat.log 2 (M ^ 5) + 2)
      ≤ d * (Nat.log 2 (M ^ 5) + Nat.log 2 (M ^ 5)) :=
        Nat.mul_le_mul_left d (Nat.add_le_add_left hlog_ge2 _)
    _ = 2 * (d * Nat.log 2 (M ^ 5)) := by ring

/-! ## Section 3: `Corollary 3` — Tight Randomized Query Direct Sum on `EncFcn` -/

/-- Relabel query coordinates of a single-instance tree `t : QueryDT (Fin n) Bool α` into the
`i`-th coordinate block of `Assignment (k * n)` via `finProdFinEquiv`. -/
def shiftQueryDT (n k : Nat) {α : Type} (i : Fin k) :
    QueryDT (Fin n) Bool α → QueryDT (Fin (k * n)) Bool α
  | .leaf a => .leaf a
  | .branch v cont => .branch (finProdFinEquiv (i, v)) fun b => shiftQueryDT n k i (cont b)

private theorem shiftQueryDT_eval {n k : Nat} {α : Type} (i : Fin k)
    (t : QueryDT (Fin n) Bool α) (z : Assignment (k * n)) :
    (shiftQueryDT n k i t).eval z = t.eval (fun j => z (finProdFinEquiv (i, j))) := by
  induction t with
  | leaf _ => rfl
  | branch v cont ih =>
      dsimp only [shiftQueryDT, QueryDT.eval]
      exact ih (z (finProdFinEquiv (i, v)))

private theorem shiftQueryDT_depth_le {n k : Nat} {α : Type} (i : Fin k) :
    ∀ t : QueryDT (Fin n) Bool α, dtDepth (shiftQueryDT n k i t) ≤ dtDepth t
  | .leaf _ => Nat.le_refl 0
  | .branch _ cont => by
      dsimp only [shiftQueryDT, dtDepth]
      have hF := shiftQueryDT_depth_le i (cont false)
      have hT := shiftQueryDT_depth_le i (cont true)
      omega

private def evalTupleAux (n k : Nat) {α : Type} (ts : Fin k → QueryDT (Fin n) Bool α) :
    (m : Nat) → m ≤ k → (Fin k → α) → QueryDT (Fin (k * n)) Bool (Fin k → α)
  | 0, _, acc => .leaf acc
  | m + 1, hm, acc =>
      seqDT (shiftQueryDT n k ⟨m, hm⟩ (ts ⟨m, hm⟩)) fun a =>
        evalTupleAux n k ts m (Nat.le_of_lt hm) (Function.update acc ⟨m, hm⟩ a)

private theorem evalTupleAux_eval {n k : Nat} {α : Type} (ts : Fin k → QueryDT (Fin n) Bool α) :
    ∀ (m : Nat) (hm : m ≤ k) (acc : Fin k → α) (z : Assignment (k * n)) (i : Fin k),
      (evalTupleAux n k ts m hm acc).eval z i =
        if i.val < m then (ts i).eval (fun j => z (finProdFinEquiv (i, j))) else acc i
  | 0, _, acc, z, i => by simp [evalTupleAux, QueryDT.eval]
  | m + 1, hm, acc, z, i => by
      dsimp only [evalTupleAux]
      rw [seqDT_eval, evalTupleAux_eval ts m (Nat.le_of_lt hm) _ z i, shiftQueryDT_eval]
      by_cases hilt : i.val < m
      · have hne : i ≠ ⟨m, hm⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
        have hilt1 : i.val < m + 1 := by omega
        simp [hilt, hilt1]
      · by_cases hieq : i = ⟨m, hm⟩
        · subst hieq; simp
        · have hne_val : i.val ≠ m := fun hv => hieq (Fin.ext hv)
          have hn1 : ¬ (i.val < m + 1) := by omega
          simp [hilt, hn1, Function.update_of_ne hieq]

private theorem evalTupleAux_depth_le {n k d : Nat} {α : Type}
    (ts : Fin k → QueryDT (Fin n) Bool α) (hts : ∀ i, dtDepth (ts i) ≤ d) :
    ∀ (m : Nat) (hm : m ≤ k) (acc : Fin k → α),
      dtDepth (evalTupleAux n k ts m hm acc) ≤ m * d
  | 0, _, _ => by simp [evalTupleAux, dtDepth]
  | m + 1, hm, acc => by
      dsimp only [evalTupleAux]
      have hsub : ∀ a : α, dtDepth (evalTupleAux n k ts m (Nat.le_of_lt hm)
            (Function.update acc ⟨m, hm⟩ a)) ≤ m * d :=
        fun a => evalTupleAux_depth_le ts hts m (Nat.le_of_lt hm) _
      have hseq := seqDT_depth_le (m * d) (shiftQueryDT n k ⟨m, hm⟩ (ts ⟨m, hm⟩)) _ hsub
      have hs := Nat.le_trans (shiftQueryDT_depth_le ⟨m, hm⟩ (ts ⟨m, hm⟩)) (hts ⟨m, hm⟩)
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Combine `k` single-coordinate decision trees into a single tree computing `Fin k → α`
on `Assignment (k * n)`. -/
def evalTupleDT {n k : Nat} {α : Type} (dflt : α)
    (ts : Fin k → QueryDT (Fin n) Bool α) : QueryDT (Fin (k * n)) Bool (Fin k → α) :=
  evalTupleAux n k ts k (Nat.le_refl k) (fun _ => dflt)

/-- Exact evaluation of `evalTupleDT`: evaluates `ts i` on the `i`-th input block for every `i`. -/
theorem evalTupleDT_eval {n k : Nat} {α : Type} (dflt : α)
    (ts : Fin k → QueryDT (Fin n) Bool α) (z : Assignment (k * n)) :
    (evalTupleDT dflt ts).eval z = fun i => (ts i).eval (fun j => z (finProdFinEquiv (i, j))) := by
  funext i
  dsimp only [evalTupleDT]
  rw [evalTupleAux_eval ts k (Nat.le_refl k) _ z i]
  simp [i.isLt]

/-- Worst-case depth bound for `evalTupleDT`: at most `k * d` when each `ts i` has depth `≤ d`. -/
theorem evalTupleDT_depth_le {n k d : Nat} {α : Type} (dflt : α)
    (ts : Fin k → QueryDT (Fin n) Bool α) (hts : ∀ i, dtDepth (ts i) ≤ d) :
    dtDepth (evalTupleDT dflt ts) ≤ k * d :=
  evalTupleAux_depth_le ts hts k (Nat.le_refl k) (fun _ => dflt)

/-- Union-bound tuple upper bound: if `HasRandDTDepth f ε₀ d`, then evaluating `k` independent
copies of `T` on the `k` input blocks computes `vecFn f k` with depth `≤ k * d` and error
`≤ k * ε₀`. -/
theorem randDT_vecFn_upper_bound {n k d : Nat} {α : Type} [Inhabited α]
    {f : Assignment n → α} {ε₀ : ℝ} (hdt : HasRandDTDepth f ε₀ d) :
    HasRandDTDepth (vecFn f k) ((k : ℝ) * ε₀) (k * d) := by
  classical
  let _ : Inhabited (QueryDT (Fin n) Bool α) := ⟨.leaf default⟩
  obtain ⟨T, hTdep, hTerr⟩ := hdt
  let Tvec : RandDT (k * n) (Fin k → α) :=
    (finDistVec k T).map (evalTupleDT (default : α))
  refine ⟨Tvec, ?_, fun z => ?_⟩
  · refine RandDT.depth_le_of_all Tvec _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    refine evalTupleDT_depth_le (default : α) e₀.2 fun i => ?_
    obtain ⟨w, hw⟩ := finDistPi_mem_support (fun _ : Fin k => T) e₀ he₀ i
    exact Nat.le_trans (T.dtDepth_le_depth (w, e₀.2 i) hw) hTdep
  · dsimp only [RandDT.fnErrProb, Tvec]
    rw [FinDist.expect_map]
    have hpt : ∀ ts : Fin k → QueryDT (Fin n) Bool α,
        (if (evalTupleDT (default : α) ts).eval z = vecFn f k z then (0 : ℝ) else 1) ≤
          ∑ i : Fin k, if (ts i).eval (fun j => z (finProdFinEquiv (i, j))) =
              f (fun j => z (finProdFinEquiv (i, j))) then (0 : ℝ) else 1 := fun ts => by
      by_cases hall : ∀ i : Fin k,
          (ts i).eval (fun j => z (finProdFinEquiv (i, j))) =
            f (fun j => z (finProdFinEquiv (i, j)))
      · have heq : (evalTupleDT (default : α) ts).eval z = vecFn f k z := by
          rw [evalTupleDT_eval]; funext i; exact hall i
        simp only [eq_true heq, ↓reduceIte]
        exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have h1 : (1 : ℝ) ≤ ∑ i : Fin k,
            if (ts i).eval (fun j => z (finProdFinEquiv (i, j))) =
                f (fun j => z (finProdFinEquiv (i, j))) then (0 : ℝ) else 1 := by
          have hmem : i₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i₀
          have hle := Finset.single_le_sum (f := fun i : Fin k =>
              if (ts i).eval (fun j => z (finProdFinEquiv (i, j))) =
                  f (fun j => z (finProdFinEquiv (i, j))) then (0 : ℝ) else 1)
            (fun i _ => by split_ifs <;> norm_num) hmem
          simpa [hi₀] using hle
        by_cases heq : (evalTupleDT (default : α) ts).eval z = vecFn f k z
        · simp only [eq_true heq, ↓reduceIte]; linarith
        · simp only [eq_false heq, ↓reduceIte]; exact h1
    refine le_trans (FinDist.expect_le_expect
      (g := fun ts => ∑ i : Fin k,
        if (ts i).eval (fun j => z (finProdFinEquiv (i, j))) =
            f (fun j => z (finProdFinEquiv (i, j))) then (0 : ℝ) else 1)
      _ fun e _ => ?_) ?_
    · have h := hpt e.2
      by_cases hc : (evalTupleDT (default : α) e.2).eval z = vecFn f k z
      · simpa [hc] using h
      · simpa [hc] using h
    rw [FinDist.expect_finset_sum]
    have hcoord : ∀ i : Fin k, (finDistVec k T).expect (fun ts =>
          if (ts i).eval (fun j => z (finProdFinEquiv (i, j))) =
              f (fun j => z (finProdFinEquiv (i, j))) then (0 : ℝ) else 1) ≤ ε₀ := fun i => by
      dsimp only [finDistVec]
      rw [finDistPi_expect_apply (fun _ : Fin k => T) i
        (fun t => if t.eval (fun j => z (finProdFinEquiv (i, j))) =
            f (fun j => z (finProdFinEquiv (i, j))) then (0 : ℝ) else 1)]
      exact hTerr (fun j => z (finProdFinEquiv (i, j)))
    calc ∑ i : Fin k, (finDistVec k T).expect (fun ts =>
            if (ts i).eval (fun j => z (finProdFinEquiv (i, j))) =
                f (fun j => z (finProdFinEquiv (i, j))) then (0 : ℝ) else 1)
        ≤ ∑ _i : Fin k, ε₀ := Finset.sum_le_sum fun i _ => hcoord i
      _ = (k : ℝ) * ε₀ := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem bb19_ceil_log_3_2_upper (k : Nat) (hk : 2 ≤ k) (m : Nat) :
    ((3 * m * Nat.ceil (Real.logb (3 / 2) (3 * (k : ℝ))) + 3 * m : Nat) : ℝ) ≤
      24 * (m : ℝ) * Real.logb 2 (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2k_ge1 : 1 ≤ Real.logb 2 (k : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hk_pos, Real.rpow_one]; exact hk2_r
  have h3k_le_k3 : 3 * (k : ℝ) ≤ (k : ℝ) ^ (3 : Nat) := by
    have : 2 ≤ k := hk
    have hnat : 3 * k ≤ k ^ 3 := by
      rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
      · decide
      · calc 3 * k ≤ k * k := Nat.mul_le_mul_right k hk3
          _ = k ^ 2 * 1 := by ring
          _ ≤ k ^ 2 * k := Nat.mul_le_mul_left _ (by omega)
          _ = k ^ 3 := by ring
    exact_mod_cast hnat
  have hlog2_3k : Real.logb 2 (3 * (k : ℝ)) ≤ 3 * Real.logb 2 (k : ℝ) := by
    have hle := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
      (pow_pos hk_pos 3)).mpr h3k_le_k3
    have hpow : Real.logb 2 ((k : ℝ) ^ (3 : Nat)) = 3 * Real.logb 2 (k : ℝ) := by
      rw [Real.logb_pow]; norm_num
    linarith
  have hlog32_le : Real.logb (3 / 2) (3 * (k : ℝ)) ≤ 2 * Real.logb 2 (3 * (k : ℝ)) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    calc 3 * (k : ℝ) = (2 : ℝ) ^ Real.logb 2 (3 * (k : ℝ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ ((3 / 2 : ℝ) ^ (2 : Nat)) ^ Real.logb 2 (3 * (k : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num)
            (Real.logb_nonneg (by norm_num) (by linarith))
      _ = (3 / 2 : ℝ) ^ (2 * Real.logb 2 (3 * (k : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have hceil_lt := Nat.ceil_lt_add_one
    (Real.logb_nonneg (by norm_num) (by linarith : (1 : ℝ) ≤ 3 * (k : ℝ)) :
      0 ≤ Real.logb (3 / 2) (3 * (k : ℝ)))
  have hceil_le : (Nat.ceil (Real.logb (3 / 2) (3 * (k : ℝ))) : ℝ) ≤ 7 * Real.logb 2 (k : ℝ) := by
    linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hcast : ((3 * m * Nat.ceil (Real.logb (3 / 2) (3 * (k : ℝ))) + 3 * m : Nat) : ℝ) =
      3 * (m : ℝ) * (Nat.ceil (Real.logb (3 / 2) (3 * (k : ℝ))) : ℝ) + 3 * (m : ℝ) := by
    push_cast; ring
  rw [hcast]
  nlinarith

/-- **Corollary 3 (Tight Bounded-Error Randomized Query Direct Sum on `EncFcn`, Drucker '12 OP2):**
For every `ℓ ≥ 2` (`m = bb19SideLen ℓ`, `C = bb19CodeBits ℓ`, `N = bb19InputLen ℓ`) and every
`k ≥ 2` with `20 * k < 2 ^ ((log₂ N) ^ (1 / 3))`:
1. **Single-instance upper bound:** `R_{1/3}(encFcn ℓ) ≤ 12 * C * m`.
2. **Tuple upper bound:** `(encFcn ℓ)^k` admits a depth-`k * C * (3 * m * ⌈log_{3/2}(3k)⌉ + 3 * m)`
   (`≤ 24 * k * C * m * log₂ k`) randomized decision tree with error `≤ 1 / 3`.
3. **Tuple lower bound (expected & worst-case):** Every `1 / 3`-error randomized decision tree for
   `(encFcn ℓ)^k` of average cost `q` (resp. worst-case depth `d`) satisfies
   `C * m * k * log₂ k ≤ 23015425536000 * q` and
   `12 * C * m * k * log₂ k ≤ 276185106432000 * q` (and identically for `d`). -/
theorem corollary3_bb19_tight_query_direct_sum (ℓ : Nat) (hℓ : 2 ≤ ℓ) {k : Nat} (hk : 2 ≤ k)
    (hk_ub : 20 * (k : ℝ) < (2 : ℝ) ^ ((Real.logb 2 (bb19InputLen ℓ : ℝ)) ^ (1 / 3 : ℝ))) :
    let f := encFcn ℓ hℓ
    let m := bb19SideLen ℓ
    let C := bb19CodeBits ℓ
    HasRandDTDepth f (1 / 3) (12 * C * m) ∧
    (let d_ub := k * (C * (3 * m * Nat.ceil (Real.logb (3 / 2) (3 * (k : ℝ))) + 3 * m))
     HasRandDTDepth (vecFn f k) (1 / 3) d_ub ∧
     (d_ub : ℝ) ≤ 24 * ((k * C * m : Nat) : ℝ) * Real.logb 2 (k : ℝ)) ∧
    (∀ q : ℝ, HasAvgRandDT (vecFn f k) (1 / 3) q →
      ((C * m * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) ≤ 23015425536000 * q ∧
      ((12 * C * m * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) ≤ 276185106432000 * q) ∧
    (∀ d : Nat, HasRandDTDepth (vecFn f k) (1 / 3) d →
      ((C * m * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) ≤ 23015425536000 * (d : ℝ) ∧
      ((12 * C * m * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) ≤ 276185106432000 * (d : ℝ)) := by
  have ht1 := theorem1_bounded_error_separation ℓ hℓ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε0_pos : (0 : ℝ) < 1 / (3 * (k : ℝ)) := by positivity
  have hε0_le : 1 / (3 * (k : ℝ)) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hsingle := (ht1.2.1 hε0_pos hε0_le).1
  have h1div : 1 / (1 / (3 * (k : ℝ))) = 3 * (k : ℝ) := by field_simp [ne_of_gt hk_pos]
  rw [h1div] at hsingle
  have hvec_ub := randDT_vecFn_upper_bound (k := k) hsingle
  have hkerr : (k : ℝ) * (1 / (3 * (k : ℝ))) = 1 / 3 := by field_simp [ne_of_gt hk_pos]
  rw [hkerr] at hvec_ub
  have havg_lb : ∀ q : ℝ, HasAvgRandDT (vecFn (encFcn ℓ hℓ) k) (1 / 3) q →
      ((bb19CodeBits ℓ * bb19SideLen ℓ * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) ≤
        23015425536000 * q ∧
      ((12 * bb19CodeBits ℓ * bb19SideLen ℓ * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) ≤
        276185106432000 * q := by
    intro q havg
    have hamp := hasAvgRandDT_plurality_amplify_to_twentieth havg
    have hds := theorem2_strong_direct_sum hk (encFcn ℓ hℓ) (by norm_num) (by norm_num) hamp
    have heps_eq : (1 / 20 : ℝ) / (k : ℝ) = 1 / (20 * (k : ℝ)) := by ring
    have heps_lb : (2 : ℝ) ^ (-(Real.logb 2 (bb19InputLen ℓ : ℝ)) ^ (1 / 3 : ℝ)) <
        1 / (20 * (k : ℝ)) := by
      have hp_pos : (0 : ℝ) < (2 : ℝ) ^ ((Real.logb 2 (bb19InputLen ℓ : ℝ)) ^ (1 / 3 : ℝ)) := by
        positivity
      rw [Real.rpow_neg (by norm_num), ← one_div, div_lt_div_iff₀ hp_pos (by positivity)]
      linarith
    have heps_le : (1 / 20 : ℝ) / (k : ℝ) ≤ 1 / 3 := by
      rw [heps_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h1lb := ht1.2.2 (heps_eq ▸ heps_lb) heps_le hds
    rw [heps_eq, one_div_one_div] at h1lb
    have hlog_ge : Real.logb 2 (k : ℝ) ≤ Real.logb 2 (20 * (k : ℝ)) :=
      (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hk_pos (by positivity)).mpr (by linarith)
    have hCm_nn : 0 ≤ ((bb19CodeBits ℓ * bb19SideLen ℓ : Nat) : ℝ) := Nat.cast_nonneg _
    have hstep1 := mul_le_mul_of_nonneg_left hlog_ge hCm_nn
    have hstep2 := le_trans hstep1 h1lb
    have hmul_k := mul_le_mul_of_nonneg_right hstep2 (le_of_lt hk_pos)
    have hcast_lhs : ((bb19CodeBits ℓ * bb19SideLen ℓ * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) =
        ((bb19CodeBits ℓ * bb19SideLen ℓ : Nat) : ℝ) * Real.logb 2 (k : ℝ) * (k : ℝ) := by
      push_cast; ring
    have hmul_rhs : 5328 * (81504000 * (53 * q) / (k : ℝ)) * (k : ℝ) = 23015425536000 * q := by
      field_simp [ne_of_gt hk_pos]; ring
    have hmain : ((bb19CodeBits ℓ * bb19SideLen ℓ * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) ≤
        23015425536000 * q := by
      rw [hcast_lhs]; exact le_trans hmul_k (le_of_eq hmul_rhs)
    refine ⟨hmain, ?_⟩
    have h12 := mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℝ) ≤ 12)
    have hcast12 : ((12 * bb19CodeBits ℓ * bb19SideLen ℓ * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) =
        12 * (((bb19CodeBits ℓ * bb19SideLen ℓ * k : Nat) : ℝ) * Real.logb 2 (k : ℝ)) := by
      push_cast; ring
    rw [hcast12]
    linarith
  refine ⟨ht1.1, ⟨hvec_ub, ?_⟩, havg_lb, fun d hd => havg_lb (d : ℝ)
    (PNP.BB19ResilientPtrSeparationCore.hasRandDTDepth_to_avg hd)⟩
  have hcel := bb19_ceil_log_3_2_upper k hk (bb19SideLen ℓ)
  have hCk_nn : 0 ≤ ((k * bb19CodeBits ℓ : Nat) : ℝ) := Nat.cast_nonneg _
  have hcast_d : ((k * (bb19CodeBits ℓ * (3 * bb19SideLen ℓ *
        Nat.ceil (Real.logb (3 / 2) (3 * (k : ℝ))) + 3 * bb19SideLen ℓ)) : Nat) : ℝ) =
      ((k * bb19CodeBits ℓ : Nat) : ℝ) *
        ((3 * bb19SideLen ℓ * Nat.ceil (Real.logb (3 / 2) (3 * (k : ℝ))) +
          3 * bb19SideLen ℓ : Nat) : ℝ) := by
    push_cast; ring
  rw [hcast_d]
  calc ((k * bb19CodeBits ℓ : Nat) : ℝ) *
        ((3 * bb19SideLen ℓ * Nat.ceil (Real.logb (3 / 2) (3 * (k : ℝ))) +
          3 * bb19SideLen ℓ : Nat) : ℝ)
      ≤ ((k * bb19CodeBits ℓ : Nat) : ℝ) * (24 * (bb19SideLen ℓ : ℝ) * Real.logb 2 (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hcel hCk_nn
    _ = 24 * ((k * bb19CodeBits ℓ * bb19SideLen ℓ : Nat) : ℝ) * Real.logb 2 (k : ℝ) := by
        push_cast; ring

/-! ## Section 4: `Corollary 4` — Uniform-Gadget Communication Direct Sum (`[BB19-COR4-KCATCH]`) -/

/-- `k`-fold Cartesian power of a two-party communication function `F : X → Y → α`. -/
def commVecFn {X Y α : Type} (F : X → Y → α) (k : Nat) :
    (Fin k → X) → (Fin k → Y) → (Fin k → α) :=
  fun x y i => F (x i) (y i)

/-- Map Alice and Bob inputs through `hx` and `hy` before running `DetCommProtocol X₁ Y₁ α`. -/
def mapInputsProtocol {X₁ Y₁ X₂ Y₂ α : Type} (hx : X₂ → X₁) (hy : Y₂ → Y₁) :
    DetCommProtocol X₁ Y₁ α → DetCommProtocol X₂ Y₂ α
  | .leaf out => .leaf out
  | .alice g l r => .alice (g ∘ hx) (mapInputsProtocol hx hy l) (mapInputsProtocol hx hy r)
  | .bob h l r => .bob (h ∘ hy) (mapInputsProtocol hx hy l) (mapInputsProtocol hx hy r)

private theorem mapInputsProtocol_eval {X₁ Y₁ X₂ Y₂ α : Type}
    (hx : X₂ → X₁) (hy : Y₂ → Y₁) :
    ∀ (π : DetCommProtocol X₁ Y₁ α) (x : X₂) (y : Y₂),
      (mapInputsProtocol hx hy π).eval x y = π.eval (hx x) (hy y)
  | .leaf _, _, _ => rfl
  | .alice g l r, x, y => by
      dsimp only [mapInputsProtocol, DetCommProtocol.eval, Function.comp_apply]
      rw [mapInputsProtocol_eval hx hy l, mapInputsProtocol_eval hx hy r]
  | .bob h l r, x, y => by
      dsimp only [mapInputsProtocol, DetCommProtocol.eval, Function.comp_apply]
      rw [mapInputsProtocol_eval hx hy l, mapInputsProtocol_eval hx hy r]

private theorem mapInputsProtocol_ccCost {X₁ Y₁ X₂ Y₂ α : Type}
    (hx : X₂ → X₁) (hy : Y₂ → Y₁) :
    ∀ π : DetCommProtocol X₁ Y₁ α, (mapInputsProtocol hx hy π).ccCost = π.ccCost
  | .leaf _ => rfl
  | .alice _ l r => by
      dsimp only [mapInputsProtocol, DetCommProtocol.ccCost]
      rw [mapInputsProtocol_ccCost hx hy l, mapInputsProtocol_ccCost hx hy r]
  | .bob _ l r => by
      dsimp only [mapInputsProtocol, DetCommProtocol.ccCost]
      rw [mapInputsProtocol_ccCost hx hy l, mapInputsProtocol_ccCost hx hy r]

private theorem hasRandCCCost_of_pullback {X₁ Y₁ X₂ Y₂ α : Type}
    {F₁ : X₁ → Y₁ → α} {F₂ : X₂ → Y₂ → α} (hx : X₂ → X₁) (hy : Y₂ → Y₁)
    (hrel : ∀ x y, F₂ x y = F₁ (hx x) (hy y)) {ε : ℝ} {c : Nat}
    (hcc : HasRandCCCost F₁ ε c) : HasRandCCCost F₂ ε c := by
  classical
  obtain ⟨P, hPc, hPe⟩ := hcc
  let P' : RandCommProtocol X₂ Y₂ α := P.map (mapInputsProtocol hx hy)
  refine ⟨P', RandCommProtocol.cost_le_of_all P' c fun e he => ?_, fun x y => ?_⟩
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    rw [mapInputsProtocol_ccCost]
    exact Nat.le_trans (P.ccCost_le_cost e₀ he₀) hPc
  · dsimp only [RandCommProtocol.fnErrProb, P']
    rw [FinDist.expect_map]
    refine le_trans (le_of_eq ?_) (hPe (hx x) (hy y))
    refine P.expect_congr fun e _ => ?_
    rw [mapInputsProtocol_eval, hrel x y]

private def flattenX {k N m : Nat} (x : Fin k → XDom N m) : XDom (k * N) m :=
  fun p => x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

private def unflattenX {k N m : Nat} (x : XDom (k * N) m) : Fin k → XDom N m :=
  fun i j => x (finProdFinEquiv (i, j))

private def flattenY {k N m : Nat} (y : Fin k → YDom N m) : YDom (k * N) m :=
  fun p => y (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

private def unflattenY {k N m : Nat} (y : YDom (k * N) m) : Fin k → YDom N m :=
  fun i j => y (finProdFinEquiv (i, j))

private theorem commVecFn_lifted_eq_lifted_vecFn {N k m : Nat} {α : Type}
    (f : Assignment N → α) (x : Fin k → XDom N m) (y : Fin k → YDom N m) :
    commVecFn (liftedFn f m) k x y = liftedFn (vecFn f k) m (flattenX x) (flattenY y) := by
  funext i
  dsimp only [commVecFn, liftedFn, vecFn, indAssign, flattenX, flattenY,
    PNP.GGKSResolutionLifting.indexGadget]
  simp only [Equiv.symm_apply_apply]
  rfl

private theorem lifted_vecFn_eq_commVecFn_lifted {N k m : Nat} {α : Type}
    (f : Assignment N → α) (x : XDom (k * N) m) (y : YDom (k * N) m) :
    liftedFn (vecFn f k) m x y = commVecFn (liftedFn f m) k (unflattenX x) (unflattenY y) := by
  funext i
  rfl

/-- Elementary bound `2 ^ ⌊(Nat.log 2 N) ^ (1 / 3)⌋ ≤ N` for every `N ≥ 2` (`[BB19-COR4-KCATCH]`). -/
theorem two_pow_floor_cbrt_log_le_self {N : Nat} (hN : 2 ≤ N) :
    2 ^ Nat.floor ((Nat.log 2 N : ℝ) ^ (1 / 3 : ℝ)) ≤ N := by
  have hlog1 : 1 ≤ Nat.log 2 N := by
    have h := Nat.log_mono_right (b := 2) hN
    have h2 : Nat.log 2 2 = 1 := by decide
    omega
  have hlog_ge1 : (1 : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hlog1
  have hrpow : (Nat.log 2 N : ℝ) ^ (1 / 3 : ℝ) ≤ (Nat.log 2 N : ℝ) := by
    calc (Nat.log 2 N : ℝ) ^ (1 / 3 : ℝ)
        ≤ (Nat.log 2 N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
      _ = (Nat.log 2 N : ℝ) := Real.rpow_one _
  have hfl : Nat.floor ((Nat.log 2 N : ℝ) ^ (1 / 3 : ℝ)) ≤ Nat.log 2 N := by
    have h1 := Nat.floor_mono hrpow
    rwa [Nat.floor_natCast] at h1
  exact le_trans (Nat.pow_le_pow_right (by decide) hfl) (Nat.pow_log_le_self 2 (by omega))

/-- Real-exponential cube-root bound `2 ^ ((Real.logb 2 N) ^ (1 / 3)) ≤ N` for every `N ≥ 2`. -/
theorem bb19_rpow_cbrt_log_le_self {N : Nat} (hN : 2 ≤ N) :
    (2 : ℝ) ^ ((Real.logb 2 (N : ℝ)) ^ (1 / 3 : ℝ)) ≤ (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_ge1 : 1 ≤ Real.logb 2 (N : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hN_pos, Real.rpow_one]; exact hN2
  have hrpow : (Real.logb 2 (N : ℝ)) ^ (1 / 3 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc (Real.logb 2 (N : ℝ)) ^ (1 / 3 : ℝ)
        ≤ (Real.logb 2 (N : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
      _ = Real.logb 2 (N : ℝ) := Real.rpow_one _
  calc (2 : ℝ) ^ ((Real.logb 2 (N : ℝ)) ^ (1 / 3 : ℝ))
      ≤ (2 : ℝ) ^ Real.logb 2 (N : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hrpow
    _ = (N : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hN_pos

/-- Uniform gadget feasibility (`[BB19-COR4-KCATCH]`): fixing the single `k`-independent gadget
parameter `M := 2 ^ 24 * 144 * N ^ 4` satisfies `2 ^ 24 * 144 * (k * N) ^ 2 ≤ M` for every
`k ≤ N`. -/
theorem bb19_uniform_M_fits_k {k N : Nat} (hk : k ≤ N) :
    2 ^ 24 * 144 * (k * N) ^ 2 ≤ 2 ^ 24 * 144 * N ^ 4 := by
  have hsq : (k * N) ^ 2 ≤ N ^ 4 := by
    have hk2 : k ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hk 2
    calc (k * N) ^ 2 = k ^ 2 * N ^ 2 := by ring
      _ ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul_right _ hk2
      _ = N ^ 4 := by ring
  exact Nat.mul_le_mul_left _ hsq

private theorem bb19_inputLen_ge (ℓ : Nat) (hℓ : 2 ≤ ℓ) : 1215 ≤ bb19InputLen ℓ := by
  have hm : 3 ≤ bb19SideLen ℓ := by
    dsimp only [bb19SideLen]
    have h4 : 4 ≤ 2 ^ ℓ := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hℓ)
    omega
  have hc : 9 ≤ bb19CellBits ℓ := by
    dsimp only [bb19CellBits]
    nlinarith
  have hcode : 135 ≤ bb19CodeBits ℓ := by
    dsimp only [bb19CodeBits]; omega
  dsimp only [bb19InputLen]
  nlinarith

private theorem bb19_log_uniform_gadget_bounds (ℓ : Nat) (hℓ : 2 ≤ ℓ) :
    let N := bb19InputLen ℓ
    let M := 2 ^ 24 * 144 * N ^ 4
    20 * Nat.log 2 N ≤ Nat.log 2 (M ^ 5) ∧ Nat.log 2 (M ^ 5) ≤ 38 * Nat.log 2 N := by
  intro N M
  have hN1215 : 1215 ≤ N := bb19_inputLen_ge ℓ hℓ
  have hNpos : 0 < N := by omega
  have hlog10 : 10 ≤ Nat.log 2 N := by
    have h := Nat.log_mono_right (b := 2) (by omega : 1024 ≤ N)
    have h1024 : Nat.log 2 1024 = 10 := by decide
    omega
  have hM_lo : 2 ^ (31 + 4 * Nat.log 2 N) ≤ M := by
    have hpow_le : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hN4 : 2 ^ (4 * Nat.log 2 N) ≤ N ^ 4 := by
      rw [Nat.mul_comm, Nat.pow_mul]
      exact Nat.pow_le_pow_left hpow_le 4
    have hcoeff : 2 ^ 31 ≤ 2 ^ 24 * 144 := by decide
    calc 2 ^ (31 + 4 * Nat.log 2 N) = 2 ^ 31 * 2 ^ (4 * Nat.log 2 N) := Nat.pow_add _ _ _
      _ ≤ (2 ^ 24 * 144) * N ^ 4 := Nat.mul_le_mul hcoeff hN4
      _ = M := rfl
  have hM5_lo : 2 ^ (155 + 20 * Nat.log 2 N) ≤ M ^ 5 := by
    have hpow := Nat.pow_le_pow_left hM_lo 5
    rw [← Nat.pow_mul] at hpow
    rwa [show (31 + 4 * Nat.log 2 N) * 5 = 155 + 20 * Nat.log 2 N by ring] at hpow
  have hlog_lo : 155 + 20 * Nat.log 2 N ≤ Nat.log 2 (M ^ 5) :=
    Nat.le_log_of_pow_le (by decide) hM5_lo
  have hM_hi : M < 2 ^ (36 + 4 * Nat.log 2 N) := by
    have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
    have hN4 : N ^ 4 < 2 ^ (4 * Nat.log 2 N + 4) := by
      have hp := Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0)
      rw [← Nat.pow_mul] at hp
      rwa [show (Nat.log 2 N + 1) * 4 = 4 * Nat.log 2 N + 4 by ring] at hp
    have hcoeff : 2 ^ 24 * 144 ≤ 2 ^ 32 := by decide
    calc M = (2 ^ 24 * 144) * N ^ 4 := rfl
      _ < 2 ^ 32 * 2 ^ (4 * Nat.log 2 N + 4) :=
          Nat.mul_lt_mul_of_le_of_lt' hcoeff hN4 (by positivity)
      _ = 2 ^ (36 + 4 * Nat.log 2 N) := by
          rw [← Nat.pow_add]; congr 1; omega
  have hM5_hi : M ^ 5 < 2 ^ (180 + 20 * Nat.log 2 N) := by
    have hp := Nat.pow_lt_pow_left hM_hi (by decide : 5 ≠ 0)
    rw [← Nat.pow_mul] at hp
    rwa [show (36 + 4 * Nat.log 2 N) * 5 = 180 + 20 * Nat.log 2 N by ring] at hp
  have hlog_hi : Nat.log 2 (M ^ 5) < 180 + 20 * Nat.log 2 N :=
    Nat.log_lt_of_lt_pow (by positivity) hM5_hi
  omega

/-- **Corollary 4 (Uniform-Gadget Randomized Communication Direct Sum, FKNN '95 OP2,
`[BB19-COR4-KCATCH]`):**
Fix `ℓ ≥ 2` (`m_grid = bb19SideLen ℓ`, `C = bb19CodeBits ℓ`, `N = bb19InputLen ℓ`) and the
**single `k`-independent gadget size** `M := 2 ^ 24 * 144 * N ^ 4`, `m := M ^ 5`,
`F := liftedFn (encFcn ℓ hℓ) m`:
1. **Gadget log scale:** `20 * log₂ N ≤ log₂ m ≤ 38 * log₂ N`.
2. **Single-instance lifting equivalence:** `R_{1/3}^{cc}(F) = Θ(R_{1/3}^{dt}(encFcn ℓ) · log₂ m)`
   via `gpw_bpp_lifting_poly_tight` (`HasRandCCCost F (1/3) (12 * C * m_grid * (log₂ m + 2))` and
   `HasRandCCCost F (1/3) c₀ → ∃ d₀, HasRandDTDepth (encFcn ℓ) (1/3) d₀ ∧ d₀ * log₂ m ≤ 8748 * c₀`).
3. **Uniform `k`-fold upper bound:** For all `k ≥ 2` with `20 * k < 2 ^ ((log₂ N) ^ (1 / 3))`,
   `commVecFn F k` admits a `1/3`-error randomized communication protocol of cost
   `k * C * (3 * m_grid * ⌈log_{3/2}(3k)⌉ + 3 * m_grid) * (log₂ m + 2)`
   (`≤ 24 * k * C * m_grid * log₂ k * (log₂ m + 2)`).
4. **Uniform `k`-fold lower bound:** Every `1/3`-error randomized communication protocol for
   `commVecFn F k` of cost `c` satisfies
   `C * m_grid * k * log₂ k * log₂ m ≤ 201338942588928000 * c`
   (using the single fixed gadget `M` uniformly for all `k` in range). -/
theorem corollary4_bb19_comm_direct_sum (ℓ : Nat) (hℓ : 2 ≤ ℓ) :
    let f := encFcn ℓ hℓ
    let m_grid := bb19SideLen ℓ
    let C := bb19CodeBits ℓ
    let N := bb19InputLen ℓ
    let M := 2 ^ 24 * 144 * N ^ 4
    let m := M ^ 5
    let F := liftedFn f m
    (20 * Nat.log 2 N ≤ Nat.log 2 m ∧ Nat.log 2 m ≤ 38 * Nat.log 2 N) ∧
    (HasRandCCCost F (1 / 3) (12 * C * m_grid * (Nat.log 2 m + 2)) ∧
      (∀ d₀ : Nat, HasRandDTDepth f (1 / 3) d₀ →
        HasRandCCCost F (1 / 3) (d₀ * (Nat.log 2 m + 2)) ∧
        d₀ * (Nat.log 2 m + 2) ≤ 2 * (d₀ * Nat.log 2 m)) ∧
      (∀ c₀ : Nat, HasRandCCCost F (1 / 3) c₀ →
        ∃ d₀ : Nat, HasRandDTDepth f (1 / 3) d₀ ∧
          (c₀ = 0 → d₀ = 0) ∧ d₀ * Nat.log 2 m ≤ 8748 * c₀)) ∧
    (∀ {k : Nat}, 2 ≤ k →
      20 * (k : ℝ) < (2 : ℝ) ^ ((Real.logb 2 (N : ℝ)) ^ (1 / 3 : ℝ)) →
      (let d_ub := k * (C * (3 * m_grid * Nat.ceil (Real.logb (3 / 2) (3 * (k : ℝ))) + 3 * m_grid))
       HasRandCCCost (commVecFn F k) (1 / 3) (d_ub * (Nat.log 2 m + 2)) ∧
       ((d_ub * (Nat.log 2 m + 2) : Nat) : ℝ) ≤
         24 * ((k * C * m_grid : Nat) : ℝ) * Real.logb 2 (k : ℝ) * ((Nat.log 2 m + 2 : Nat) : ℝ)) ∧
      (∀ c : Nat, HasRandCCCost (commVecFn F k) (1 / 3) c →
        ((C * m_grid * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) * (Nat.log 2 m : ℝ) ≤
          201338942588928000 * (c : ℝ))) := by
  intro f m_grid C N M m F
  have hN1215 : 1215 ≤ N := bb19_inputLen_ge ℓ hℓ
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hM_single : 2 ^ 24 * 144 * N ^ 2 ≤ M := by
    have h1 : 1 ≤ N ^ 2 := Nat.pow_pos hN1
    have hsq : N ^ 2 ≤ N ^ 4 := by
      calc N ^ 2 = N ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul_left _ h1
        _ = N ^ 4 := by ring
    exact Nat.mul_le_mul_left _ hsq
  have htight := gpw_bpp_lifting_poly_tight hN1 hM_single f
  have ht1 := (theorem1_bounded_error_separation ℓ hℓ).1
  refine ⟨bb19_log_uniform_gadget_bounds ℓ hℓ, ⟨(htight.1 _ ht1).1, htight.1, fun c₀ hc₀ => ?_⟩, ?_⟩
  · obtain ⟨d₀, hd₀, h0, _, hm5⟩ := htight.2 c₀ hc₀
    exact ⟨d₀, hd₀, h0, hm5⟩
  · intro k hk hk_ub
    have hcor3 := corollary3_bb19_tight_query_direct_sum ℓ hℓ hk hk_ub
    let d_ub := k * (C * (3 * m_grid * Nat.ceil (Real.logb (3 / 2) (3 * (k : ℝ))) + 3 * m_grid))
    have hle_N : k ≤ N := by
      have hrp := bb19_rpow_cbrt_log_le_self hN2
      have hlt : (20 : ℝ) * (k : ℝ) < (N : ℝ) := lt_of_lt_of_le hk_ub hrp
      have hnat : 20 * k < N := by exact_mod_cast hlt
      omega
    have hkN1 : 1 ≤ k * N := Nat.mul_pos (by omega) hN1
    have hM_vec : 2 ^ 24 * 144 * (k * N) ^ 2 ≤ M := bb19_uniform_M_fits_k hle_N
    have hm_pos : 0 < m := Nat.pow_pos (by have : 1 ≤ N ^ 4 := Nat.pow_pos hN1; dsimp only [M]; positivity)
    have hcc_ub_vec : HasRandCCCost (liftedFn (vecFn f k) m) (1 / 3) (d_ub * (Nat.log 2 m + 2)) :=
      (randCC_lifting_upper_bound hm_pos hcor3.2.1.1).2
    have hcc_ub_comm : HasRandCCCost (commVecFn F k) (1 / 3) (d_ub * (Nat.log 2 m + 2)) :=
      hasRandCCCost_of_pullback flattenX flattenY
        (fun x y => commVecFn_lifted_eq_lifted_vecFn f x y) hcc_ub_vec
    have hdub_r : ((d_ub * (Nat.log 2 m + 2) : Nat) : ℝ) ≤
        24 * ((k * C * m_grid : Nat) : ℝ) * Real.logb 2 (k : ℝ) * ((Nat.log 2 m + 2 : Nat) : ℝ) := by
      have h1 := hcor3.2.1.2
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (Nat.log 2 m + 2))
      rwa [show ((d_ub * (Nat.log 2 m + 2) : Nat) : ℝ) =
        (d_ub : ℝ) * ((Nat.log 2 m + 2 : Nat) : ℝ) by push_cast; rfl]
    refine ⟨⟨hcc_ub_comm, hdub_r⟩, fun c hc => ?_⟩
    have hc_vec : HasRandCCCost (liftedFn (vecFn f k) m) (1 / 3) c :=
      hasRandCCCost_of_pullback unflattenX unflattenY
        (fun x y => lifted_vecFn_eq_commVecFn_lifted f x y) hc
    obtain ⟨d, hd, _, _, hm5⟩ := gpw_bpp_lifting_poly hkN1 hM_vec hc_vec
    have hdt_lb := (hcor3.2.2.2 d hd).1
    have hmul := mul_le_mul_of_nonneg_right hdt_lb (Nat.cast_nonneg (Nat.log 2 m))
    have hm5_r : ((d * Nat.log 2 m : Nat) : ℝ) ≤ ((8748 * c : Nat) : ℝ) := by exact_mod_cast hm5
    have hrhs1 : 23015425536000 * (d : ℝ) * (Nat.log 2 m : ℝ) ≤ 23015425536000 * (8748 * (c : ℝ)) := by
      have : (d : ℝ) * (Nat.log 2 m : ℝ) ≤ 8748 * (c : ℝ) := by
        simpa [Nat.cast_mul] using hm5_r
      linarith
    have hrhs2 : 23015425536000 * (8748 * (c : ℝ)) = 201338942588928000 * (c : ℝ) := by ring
    exact le_trans hmul (le_trans hrhs1 (le_of_eq hrhs2))

end PNP.BB19DirectSumQueryAndCommCore

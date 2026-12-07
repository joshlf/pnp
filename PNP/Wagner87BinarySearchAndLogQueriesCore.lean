/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Wagner87ParallelQueryAndTheta2Core
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Zip
import Mathlib.Data.Finset.Card

/-!
# Wagner's `Θ₂^P` Four-Way Collapse: Tree Parallelization, Census Binary Search & Mind Changes

This module formalizes **Flagship Theorem 1** — Klaus W. Wagner's four-way characterization of
`Θ₂^P` (Theorems 2.1–3.4 of Wagner 1987, *Theor. Comput. Sci.* **51**(1–2):53–80,
`doi:10.1016/0304-3975(87)90049-1`, together with Hemachandra 1987 and Beigel 1991):

`P^{NP_{||}} = P^{NP[O(log n)]} = OddMax(NP) = BH_{poly}(NP)`.

## Main Results

1. **Adaptive Tree Parallelization (`parallelizeAdaptiveTree`, `adaptiveLog_subset_parallel`):**
   - Enumerates all `2^k - 1` binary answer histories of length `< k` (`allBitHistories k`),
     submits all `2^k - 1` tree-node queries in one parallel round, and replays the exact
     adaptive query path (`replayAdaptiveTree_eq_runSteps`).
   - Proves both the logarithmic-query inclusion `P^{NP[O(log n)]} ⊆ P^{NP_{||}}`
     (`adaptiveLog_subset_parallel`) and the sharp fixed-`k` inclusion
     `P^{NP[k]} ⊆ P^{NP_{||}[2^k - 1]}` (`adaptive_k_subset_parallel_pow2_sub_1`), compiling
     the full query generator and tree-replay post-processor into concrete `PolyClocked` machines.
2. **Hemachandra–Wagner Census Binary Search (`censusBinarySearch`, `parallel_subset_adaptiveLog`):**
   - Formalizes the executable binary search `censusBinarySearch` over `{0, ..., m}` converging
     in `Nat.clog 2 (m + 1)` adaptive queries (`censusBinarySearch_exact_count`).
   - Constructs concrete `InNP` verifiers for the census oracle `censusOracle A` ("at least `t`
     of `q₁, ..., q_m` belong to `A`") and final verification oracle `finalOracle M A` ("there
     exist `c` distinct YES-queries with witnesses whose indicator vector makes `M.post` accept"),
     proving `finalOracle_eq_eval_at_census` at the true census count `c*` and obtaining
     `P^{NP_{||}} ⊆ P^{NP[O(log n)]}` (`parallel_subset_adaptiveLog`).
3. **Alternating Mind-Change Chains & Four-Way Collapse (`mindChangeMax`,
   `theta2_four_way_characterization`):**
   - Defines strictly increasing alternating chains `∅ = S₀ ⊂ S₁ ⊂ ⋯ ⊂ S_r ⊆ Y` where
     `post(x, S_j)` strictly alternates (`IsAltChain`), proves the alternating-chain parity
     identity `post(x, Y) = xor (post(x, ∅)) (mindChangeMax % 2 == 1)`
     (`post_eq_xor_mindChangeMax_odd`), and builds a concrete `InNP` verifier for
     `mindChangeOracle M A`.
   - Proves `P^{NP_{||}} ⊆ OddMax(NP)` (`parallel_subset_oddMaxNP`),
     `OddMax(NP) ⊆ BH_{poly}(NP)` via downward-monotone suffix closure
     (`oddMaxNP_subset_polyMindChangeNP`), and `BH_{poly}(NP) ⊆ P^{NP_{||}}`
     (`polyMindChangeNP_subset_parallel`), uniting all four characterizations in
     `theta2_four_way_characterization`.

## Prior Art Credit

The four-way equivalence `P^{NP_{||}} = P^{NP[O(log n)]} = OddMax(NP) = BH_{poly}(NP)` is due
to Klaus W. Wagner (1987), Lane A. Hemachandra (1987), and Richard Beigel (1987/1991).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Wagner87BinarySearchAndLogQueriesCore

open PNP.Wagner87ParallelQueryAndTheta2Core

/-! ## Section 1: Additional `PolyClocked` List & Pair Helpers -/

/-- Exact evaluation lemma for `PolyClocked.natAdd`. -/
@[simp] theorem natAdd_eval (x : Val) :
    PolyClocked.natAdd.eval x = natToVal (valToNat x.fst + valToNat x.snd) := rfl

/-- Exact evaluation lemma for `PolyClocked.natMul`. -/
@[simp] theorem natMul_eval (x : Val) :
    PolyClocked.natMul.eval x = natToVal (valToNat x.fst * valToNat x.snd) := rfl

/-- Exact evaluation lemma for `PolyClocked.natOdd`. -/
@[simp] theorem natOdd_eval (a : Val) :
    PolyClocked.natOdd.eval a = .bit (decide (valToNat a % 2 = 1)) := rfl

/-- Exact evaluation lemma for `PolyClocked.natClog2`. -/
@[simp] theorem natClog2_eval (n : Val) :
    PolyClocked.natClog2.eval n = natToVal (Nat.clog 2 (valToNat n)) := rfl

/-- Exact evaluation lemma for `PolyClocked.natCountTrue`. -/
@[simp] theorem natCountTrue_eval (bs : Val) :
    PolyClocked.natCountTrue.eval bs = natToVal ((valToWord bs).count true) := rfl

/-- Exact evaluation lemma for `PolyClocked.natRange`. -/
@[simp] theorem natRange_eval (k : Val) :
    PolyClocked.natRange.eval k = listToVal ((List.range (valToNat k)).map natToVal) := rfl

/-- Exact evaluation lemma for `PolyClocked.replicateVal`. -/
@[simp] theorem replicateVal_eval (x : Val) :
    PolyClocked.replicateVal.eval x = listToVal (List.replicate (valToNat x.fst) x.snd) := rfl

/-- Exact evaluation lemma for `PolyClocked.listRev`. -/
@[simp] theorem listRev_eval (xs : Val) :
    PolyClocked.listRev.eval xs = listToVal (valToList xs).reverse := rfl

/-- Exact evaluation lemma for `PolyClocked.listConcat`. -/
@[simp] theorem listConcat_eval (xss : Val) :
    PolyClocked.listConcat.eval xss = listToVal ((valToList xss).flatMap valToList) := rfl

/-- Exact evaluation lemma for `PolyClocked.listTake`. -/
@[simp] theorem listTake_eval (x : Val) :
    PolyClocked.listTake.eval x = listToVal ((valToList x.snd).take (valToNat x.fst)) := rfl

/-- Exact evaluation lemma for `PolyClocked.listMap`. -/
@[simp] theorem listMap_eval (f : PolyClocked) (x : Val) :
    (PolyClocked.listMap f).eval x =
      listToVal ((valToList x.fst).map (fun h => f.eval (.pair h x.snd))) := rfl

/-- Exact evaluation lemma for `PolyClocked.listAny`. -/
@[simp] theorem listAny_eval (p : PolyClocked) (x : Val) :
    (PolyClocked.listAny p).eval x =
      .bit ((valToList x.fst).any (fun h => (p.eval (.pair h x.snd)).toBool)) := rfl

/-- Exact evaluation lemma for `PolyClocked.listAll`. -/
@[simp] theorem listAll_eval (p : PolyClocked) (x : Val) :
    (PolyClocked.listAll p).eval x =
      .bit ((valToList x.fst).all (fun h => (p.eval (.pair h x.snd)).toBool)) := rfl

/-- `PolyClocked` unary minimum: maps `(a, b)` to `natToVal (min (valToNat a) (valToNat b))`. -/
def natMinProg : PolyClocked :=
  (PolyClocked.cond PolyClocked.natLe
    (PolyClocked.comp PolyClocked.listLenUnary PolyClocked.fst)
    (PolyClocked.comp PolyClocked.listLenUnary PolyClocked.snd)).ofEq
    (fun x => natToVal (min (valToNat x.fst) (valToNat x.snd))) (fun x => by
      simp only [PolyClocked.cond_eval, PolyClocked.natLe_eval, PolyClocked.comp_eval,
        PolyClocked.listLenUnary_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
        Val.toBool_bit, valToList_length]
      by_cases h : valToNat x.fst ≤ valToNat x.snd
      · simp [h, Nat.min_eq_left h]
      · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)])

/-- Exact evaluation lemma for `natMinProg`. -/
@[simp] theorem natMinProg_eval (x : Val) :
    natMinProg.eval x = natToVal (min (valToNat x.fst) (valToNat x.snd)) := rfl

/-- `PolyClocked` list zip: maps `(xs, ys)` to
`listToVal ((valToList xs).zip (valToList ys) |>.map (fun p => Val.pair p.1 p.2))`. -/
def listZipProg : PolyClocked :=
  -- Maintains `(revZipped, remY)` while folding over `xs`.
  let step := PolyClocked.cond
    (PolyClocked.comp PolyClocked.isPair (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc))
    (PolyClocked.mkPair
      (PolyClocked.mkPair
        (PolyClocked.mkPair PolyClocked.fst
          (PolyClocked.comp PolyClocked.fst
            (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc)))
        (PolyClocked.comp PolyClocked.fst PolyClocked.foldAcc))
      (PolyClocked.comp PolyClocked.snd (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc)))
    PolyClocked.foldAcc
  let raw := PolyClocked.of_fold
    (PolyClocked.mkPair (PolyClocked.const .nil) PolyClocked.id) step 3 1 (fun x pref hpref => by
      have hinv : ∀ (l : List Val) (accL rem : Val),
          (l.foldl (fun acc h => step.eval (.pair h (.pair acc x.snd)))
            (.pair accL rem)).size ≤
            (l.map (fun v => v.size + 2)).sum + accL.size + rem.size + 1 := by
        intro l; induction l with
        | nil => intro accL rem; simp [Val.size]
        | cons h t ih =>
          intro accL rem
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          cases rem with
          | nil =>
            have hs : step.eval (.pair h (.pair (.pair accL .nil) x.snd)) = .pair accL .nil := rfl
            rw [hs]; have := ih accL .nil; omega
          | bit b =>
            have hs : step.eval (.pair h (.pair (.pair accL (.bit b)) x.snd)) =
                .pair accL (.bit b) := rfl
            rw [hs]; have := ih accL (.bit b); omega
          | pair u v =>
            have hs : step.eval (.pair h (.pair (.pair accL (.pair u v)) x.snd)) =
                .pair (.pair (.pair h u) accL) v := rfl
            rw [hs]
            have h1 := ih (.pair (.pair h u) accL) v
            simp only [Val.size] at h1 ⊢; omega
      have h0 : (PolyClocked.mkPair (PolyClocked.const .nil) PolyClocked.id).eval x.snd =
          .pair .nil x.snd := rfl
      rw [h0]
      have h1 := hinv pref .nil x.snd
      have hsum2 : (pref.map (fun v => v.size + 2)).sum ≤
          2 * (pref.map (fun v => v.size + 1)).sum := by
        clear hinv h1 hpref
        induction pref with
        | nil => simp
        | cons h t ih => simp only [List.map_cons, List.sum_cons]; omega
      have h2 := PolyClocked.sum_size_le_of_prefix hpref
      have h3 := valToList_sum_size_lt x.fst
      have h4 := x.fst_size_le
      have h5 := x.snd_size_le
      simp only [Val.size, pow_one] at h1 ⊢
      omega)
  (PolyClocked.comp PolyClocked.listRev (PolyClocked.comp PolyClocked.fst raw)).ofEq
    (fun x => listToVal (((valToList x.fst).zip (valToList x.snd)).map
      (fun p => Val.pair p.1 p.2))) (fun x => by
      simp only [PolyClocked.comp_eval, listRev_eval, PolyClocked.fst_eval, raw,
        PolyClocked.of_fold]
      rw [PolyClocked.foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (accL : List Val) (rem : Val),
          (l.foldl (fun acc h => step.eval (.pair h (.pair acc x.snd)))
            (.pair (listToVal accL) rem)).fst =
            listToVal (((l.zip (valToList rem)).map (fun p => Val.pair p.1 p.2)).reverse ++ accL) := by
        intro l; induction l with
        | nil => intro accL rem; simp
        | cons h t ih =>
          intro accL rem
          simp only [List.foldl_cons]
          cases rem with
          | nil =>
            have hs : step.eval (.pair h (.pair (.pair (listToVal accL) .nil) x.snd)) =
                .pair (listToVal accL) .nil := rfl
            rw [hs, ih accL .nil]; simp [valToList]
          | bit b =>
            have hs : step.eval (.pair h (.pair (.pair (listToVal accL) (.bit b)) x.snd)) =
                .pair (listToVal accL) (.bit b) := rfl
            rw [hs, ih accL (.bit b)]; simp [valToList]
          | pair u v =>
            have hs : step.eval (.pair h (.pair (.pair (listToVal accL) (.pair u v)) x.snd)) =
                .pair (listToVal (.pair h u :: accL)) v := rfl
            rw [hs, ih (.pair h u :: accL) v]
            simp [valToList, List.zip_cons_cons, List.reverse_cons, List.append_assoc]
      have h0 : (PolyClocked.mkPair (PolyClocked.const .nil) PolyClocked.id).eval x.snd =
          .pair (listToVal []) x.snd := rfl
      rw [h0, hrec (valToList x.fst) [] x.snd, List.append_nil, valToList_listToVal,
        List.reverse_reverse])

/-- Exact evaluation lemma for `listZipProg`. -/
@[simp] theorem listZipProg_eval (x : Val) :
    listZipProg.eval x =
      listToVal (((valToList x.fst).zip (valToList x.snd)).map (fun p => Val.pair p.1 p.2)) := rfl

/-- Associative Boolean lookup in a `(Val × Bool)` table encoded as `List Val` of `pair key (bit b)`. -/
def lookupValBool (key : Val) : List Val → Bool
  | [] => false
  | entry :: rest => if entry.fst = key then entry.snd.toBool else lookupValBool key rest

/-- `PolyClocked` associative Boolean lookup: maps `(table, key)` to
`Val.bit (lookupValBool key (valToList table))`. -/
def listLookupBoolProg : PolyClocked :=
  -- Fold over `table.reverse` so the earliest match wins!
  let step := PolyClocked.cond
    (PolyClocked.eqVal (PolyClocked.comp PolyClocked.fst PolyClocked.fst) PolyClocked.foldEnv)
    (PolyClocked.cond (PolyClocked.comp PolyClocked.snd PolyClocked.fst)
      (PolyClocked.const (.bit true)) (PolyClocked.const (.bit false)))
    PolyClocked.foldAcc
  let raw := PolyClocked.of_fold (PolyClocked.const (.bit false)) step 1 0 (fun x pref _ => by
    have hstep : ∀ (h : Val) (b : Bool),
        step.eval (.pair h (.pair (.bit b) x.snd)) =
          .bit (if h.fst = x.snd then h.snd.toBool else b) := by
      intro h b
      simp only [step, PolyClocked.cond_eval, PolyClocked.eqVal_eval,
        PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
        PolyClocked.foldEnv_eval, PolyClocked.foldAcc_eval, PolyClocked.const_eval,
        Val.fst_pair, Val.toBool_bit]
      by_cases heq : h.fst = x.snd
      · simp only [heq, decide_true, ↓reduceIte]
        by_cases hb : h.snd.toBool = true
        · simp [hb]
        · have hbf : h.snd.toBool = false := Bool.eq_false_iff.mpr hb
          simp [hbf]
      · simp [heq]
    have hbit : ∀ (l : List Val) (b : Bool),
        (l.foldl (fun acc h => step.eval (.pair h (.pair acc x.snd))) (.bit b)).size = 1 := by
      intro l; induction l with
      | nil => intro b; rfl
      | cons h t ih =>
        intro b
        simp only [List.foldl_cons, hstep]
        exact ih _
    simpa [PolyClocked.const_eval] using le_of_eq (hbit pref false))
  (PolyClocked.comp raw (PolyClocked.mkPair (PolyClocked.comp PolyClocked.listRev PolyClocked.fst)
    PolyClocked.snd)).ofEq
    (fun x => .bit (lookupValBool x.snd (valToList x.fst))) (fun x => by
      simp only [PolyClocked.comp_eval, PolyClocked.mkPair_eval, listRev_eval,
        PolyClocked.fst_eval, PolyClocked.snd_eval, raw, PolyClocked.of_fold,
        PolyClocked.const_eval, Val.fst_pair, Val.snd_pair]
      rw [PolyClocked.foldVal_eq_foldl, valToList_listToVal]
      have hstep : ∀ (h : Val) (b : Bool),
          step.eval (.pair h (.pair (.bit b) x.snd)) =
            .bit (if h.fst = x.snd then h.snd.toBool else b) := by
        intro h b
        simp only [step, PolyClocked.cond_eval, PolyClocked.eqVal_eval,
          PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
          PolyClocked.foldEnv_eval, PolyClocked.foldAcc_eval, PolyClocked.const_eval,
          Val.fst_pair, Val.toBool_bit]
        by_cases heq : h.fst = x.snd
        · simp only [heq, decide_true, ↓reduceIte]
          by_cases hb : h.snd.toBool = true
          · simp [hb]
          · have hbf : h.snd.toBool = false := Bool.eq_false_iff.mpr hb
            simp [hbf]
        · simp [heq]
      have hrec : ∀ (l : List Val),
          l.reverse.foldl (fun acc h => step.eval (.pair h (.pair acc x.snd))) (.bit false) =
            .bit (lookupValBool x.snd l) := by
        intro l; induction l with
        | nil => rfl
        | cons h t ih =>
          simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
            ih, hstep, lookupValBool]
      exact hrec (valToList x.fst))

/-- Exact evaluation lemma for `listLookupBoolProg`. -/
@[simp] theorem listLookupBoolProg_eval (x : Val) :
    listLookupBoolProg.eval x = .bit (lookupValBool x.snd (valToList x.fst)) := rfl

/-- Key lookup lemma: on a zipped table `(keys.zip vals)` where `keys` has no duplicates and
`vals.length = keys.length`, looking up `keys[i]` recovers `vals[i]`. -/
theorem lookupValBool_zip_map {keys : List Val} {f : Val → Bool} {k : Val}
    (hNodup : keys.Nodup) (hk : k ∈ keys) :
    lookupValBool k ((keys.zip ((keys.map f).map Val.bit)).map (fun p => Val.pair p.1 p.2)) =
      f k := by
  induction keys with
  | nil => cases hk
  | cons a t ih =>
    simp only [List.nodup_cons] at hNodup
    simp only [List.map_cons, List.zip_cons_cons, lookupValBool, Val.fst_pair, Val.snd_pair,
      Val.toBool_bit]
    rcases List.mem_cons.mp hk with rfl | ht
    · simp
    · have hne : a ≠ k := fun h => hNodup.1 (h ▸ ht)
      simp only [hne, ↓reduceIte]
      exact ih hNodup.2 ht

/-! ## Section 2: Adaptive Tree Parallelization (`P^{NP[O(log n)]} ⊆ P^{NP_{||}}`) -/

/-- All binary words of exact length `d`, enumerated deterministically (`2^d` words). -/
def bitHistoriesOfLen : ℕ → List Word
  | 0 => [[]]
  | d + 1 => (bitHistoriesOfLen d).flatMap (fun h => [h ++ [false], h ++ [true]])

/-- Exact count of `bitHistoriesOfLen d`: `2 ^ d`. -/
@[simp] theorem bitHistoriesOfLen_length : ∀ d : ℕ, (bitHistoriesOfLen d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    simp only [bitHistoriesOfLen, List.length_flatMap, List.length_cons, List.length_nil]
    have hsum : ((bitHistoriesOfLen d).map (fun _ => 2)).sum =
        (bitHistoriesOfLen d).length * 2 := by
      induction bitHistoriesOfLen d with
      | nil => simp
      | cons _ t ih => simp [ih, Nat.succ_mul]; omega
    rw [hsum, bitHistoriesOfLen_length d, pow_succ]

/-- Membership characterization for `bitHistoriesOfLen d`: `h ∈ bitHistoriesOfLen d ↔ h.length = d`. -/
theorem mem_bitHistoriesOfLen : ∀ (d : ℕ) (h : Word),
    h ∈ bitHistoriesOfLen d ↔ h.length = d := by
  intro d; induction d with
  | zero =>
    intro h; simp [bitHistoriesOfLen, List.length_eq_zero_iff]
  | succ d ih =>
    intro h
    simp only [bitHistoriesOfLen, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨w, hw, rfl | rfl⟩ <;> simp [(ih w).mp hw]
    · intro hlen
      have hne : h ≠ [] := by intro he; rw [he] at hlen; simp at hlen
      have hsplit : h = h.dropLast ++ [h.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hdl : h.dropLast.length = d := by simp [hlen]
      refine ⟨h.dropLast, (ih h.dropLast).mpr hdl, ?_⟩
      cases hb : h.getLast hne
      · left; rw [← hb]; exact hsplit
      · right; rw [← hb]; exact hsplit

/-- `bitHistoriesOfLen d` contains no duplicate histories. -/
theorem bitHistoriesOfLen_nodup : ∀ d : ℕ, (bitHistoriesOfLen d).Nodup
  | 0 => by simp [bitHistoriesOfLen]
  | d + 1 => by
    unfold bitHistoriesOfLen
    rw [List.nodup_flatMap]
    refine ⟨fun h _ => by simp, ?_⟩
    exact (bitHistoriesOfLen_nodup d).pairwise_of_forall_ne fun h₁ _ h₂ _ hne => by
      intro x hx₁ hx₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with heq | heq
      · exact hne (List.append_cancel_right heq)
      · have := List.append_inj_right' heq rfl; cases this
      · have := List.append_inj_right' heq rfl; cases this
      · exact hne (List.append_cancel_right heq)

/-- All binary histories of length strictly less than `k` (`2^k - 1` nodes of the full binary
adaptive query tree of depth `k`). -/
def allBitHistories : ℕ → List Word
  | 0 => []
  | k + 1 => allBitHistories k ++ bitHistoriesOfLen k

/-- Exact tree-node count: `(allBitHistories k).length = 2 ^ k - 1`. -/
@[simp] theorem allBitHistories_length : ∀ k : ℕ, (allBitHistories k).length = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
    simp only [allBitHistories, List.length_append, allBitHistories_length k,
      bitHistoriesOfLen_length k]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [pow_succ]; omega

/-- Membership characterization: `h ∈ allBitHistories k ↔ h.length < k`. -/
theorem mem_allBitHistories : ∀ (k : ℕ) (h : Word), h ∈ allBitHistories k ↔ h.length < k
  | 0, h => by simp [allBitHistories]
  | k + 1, h => by
    simp only [allBitHistories, List.mem_append, mem_allBitHistories k, mem_bitHistoriesOfLen k]
    omega

/-- `allBitHistories k` has no duplicate histories. -/
theorem allBitHistories_nodup : ∀ k : ℕ, (allBitHistories k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    unfold allBitHistories
    rw [List.nodup_append]
    refine ⟨allBitHistories_nodup k, bitHistoriesOfLen_nodup k, fun h₁ h₁m h₂ h₂m heq => ?_⟩
    subst heq
    have hlt := (mem_allBitHistories k h₁).mp h₁m
    have heqLen := (mem_bitHistoriesOfLen k h₁).mp h₂m
    omega

/-- Concrete executable parallel query generator for adaptive tree parallelization:
evaluates `nextQ x h` on every history `h ∈ allBitHistories k` (`2^k - 1` queries). -/
def parallelizeAdaptiveTreeQueries (nextQ : Val → Word → Val) (x : Val) (k : ℕ) : List Val :=
  (allBitHistories k).map (fun h => nextQ x h)

/-- Executable adaptive path replay from a parallel `(history, answer)` table. -/
def replayAdaptiveTree (table : List Val) : ℕ → Word
  | 0 => []
  | j + 1 =>
    let hist := replayAdaptiveTree table j
    let ans := lookupValBool (wordToVal hist) table
    hist ++ [ans]

/-- Top-level executable parallelized adaptive evaluator (`parallelizeAdaptiveTree`):
given the `2^k - 1` parallel oracle answers `ans`, replays the exact `k`-step adaptive path and
applies `finish`. -/
def parallelizeAdaptiveTree (finish : Val → Word → Bool) (x : Val) (k : ℕ) (ans : Word) : Bool :=
  let table := ((allBitHistories k).map wordToVal).zip (ans.map Val.bit) |>.map
    (fun p => Val.pair p.1 p.2)
  finish x (replayAdaptiveTree table k)

/-- Helper: `wordToVal` is injective on `Word`. -/
theorem wordToVal_injective : Function.Injective wordToVal := by
  intro w₁ w₂ h
  have := congrArg valToWord h
  simpa using this

/-- **Exact Adaptive Replay Correctness (`replayAdaptiveTree_eq_runSteps`):**
when the parallel answer vector `ans` comes from querying oracle `A` on all `2^k - 1` nodes of
`allBitHistories k`, `replayAdaptiveTree` reproduces `M.runSteps A x j` identically for every
`j ≤ k`. -/
theorem replayAdaptiveTree_eq_runSteps (M : AdaptiveQueryMachine) (A : Val → Bool) (x : Val)
    (k : ℕ) :
    let qs := parallelizeAdaptiveTreeQueries (fun x h => M.nextQuery.eval (.pair x (wordToVal h))) x k
    let table := ((allBitHistories k).map wordToVal).zip ((qs.map A).map Val.bit) |>.map
      (fun p => Val.pair p.1 p.2)
    ∀ j : ℕ, j ≤ k → replayAdaptiveTree table j = M.runSteps A x j := by
  intro qs table j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [replayAdaptiveTree, AdaptiveQueryMachine.runSteps]
    rw [ih (by omega)]
    congr 1; congr 1
    have hNodup : ((allBitHistories k).map wordToVal).Nodup :=
      (allBitHistories_nodup k).map wordToVal_injective
    have hMem : wordToVal (M.runSteps A x j) ∈ (allBitHistories k).map wordToVal :=
      List.mem_map.mpr ⟨M.runSteps A x j, (mem_allBitHistories k _).mpr (by simp; omega), rfl⟩
    have hqs : qs.map A = ((allBitHistories k).map wordToVal).map
        (fun hv => A (M.nextQuery.eval (.pair x hv))) := by
      simp [qs, parallelizeAdaptiveTreeQueries, List.map_map, Function.comp_def]
    have htable : table = (((allBitHistories k).map wordToVal).zip
        ((((allBitHistories k).map wordToVal).map
          (fun hv => A (M.nextQuery.eval (.pair x hv)))).map Val.bit)).map
        (fun p => Val.pair p.1 p.2) := by
      simp [table, hqs]
    rw [htable, lookupValBool_zip_map hNodup hMem]

/-- Exponential-of-ceiling-log bound: `2 ^ Nat.clog 2 m ≤ 2 * m` for all `m ≥ 1`. -/
theorem pow_clog2_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  by_cases h1 : m ≤ 1
  · have : m = 1 := by omega
    subst this; simp
  · have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by omega) (by omega)
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := Nat.pow_pred_clog_lt_self (by omega) (by omega)
    have heq : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega, pow_succ']
    omega

/-- Key polynomial bound for logarithmic-query tree size:
`2 ^ (c * Nat.clog 2 (n + 2) + c) ≤ 2 ^ (3 * c) * (n + 1) ^ c`. -/
theorem pow_log_bound_le_poly (c n : ℕ) :
    2 ^ (c * Nat.clog 2 (n + 2) + c) ≤ 2 ^ (3 * c) * (n + 1) ^ c := by
  have h1 : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) := pow_clog2_le (by omega)
  have h2 : 2 * (n + 2) ≤ 4 * (n + 1) := by omega
  calc
    2 ^ (c * Nat.clog 2 (n + 2) + c)
        = (2 ^ Nat.clog 2 (n + 2)) ^ c * 2 ^ c := by
          rw [pow_add, Nat.mul_comm c, pow_mul]
    _ ≤ (4 * (n + 1)) ^ c * 2 ^ c :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_trans h1 h2) c)
    _ = (2 ^ 2) ^ c * (n + 1) ^ c * 2 ^ c := by rw [Nat.mul_pow]; rfl
    _ = 2 ^ (2 * c + c) * (n + 1) ^ c := by rw [← pow_mul, pow_add]; ring
    _ = 2 ^ (3 * c) * (n + 1) ^ c := by rw [show 2 * c + c = 3 * c by omega]

/-- Helper: one level-expansion step for `allBitHistories` in `PolyClocked`:
maps a frontier list of histories `frontier` to `frontier.flatMap (fun h => [h ++ [false], h ++ [true]])`. -/
def expandFrontierProg : PolyClocked :=
  let appendBit (b : Bool) : PolyClocked :=
    PolyClocked.comp PolyClocked.listAppend
      (PolyClocked.mkPair PolyClocked.fst (PolyClocked.const (.pair (.bit b) .nil)))
  let twoChildren : PolyClocked :=
    PolyClocked.mkPair (appendBit false)
      (PolyClocked.mkPair (appendBit true) (PolyClocked.const .nil))
  (PolyClocked.comp PolyClocked.listConcat
    (PolyClocked.comp (PolyClocked.listMap twoChildren)
      (PolyClocked.mkPair PolyClocked.id (PolyClocked.const .nil)))).ofEq
    (fun frontier => listToVal ((valToList frontier).flatMap (fun h =>
      [listToVal (valToList h ++ [.bit false]), listToVal (valToList h ++ [.bit true])])))
    (fun frontier => by
      simp only [PolyClocked.comp_eval, listConcat_eval, listMap_eval, PolyClocked.mkPair_eval,
        PolyClocked.id_eval, PolyClocked.const_eval, Val.fst_pair, Val.snd_pair,
        valToList_listToVal, List.flatMap_map]
      congr 1; apply List.flatMap_congr; intro h _
      have ha : ∀ b : Bool,
          PolyClocked.listAppend.eval (.pair h (.pair (.bit b) .nil)) =
            listToVal (valToList h ++ [.bit b]) := by
        intro b
        simp only [PolyClocked.listAppend, PolyClocked.comp_eval, PolyClocked.mkPair_eval,
          listRev_eval, PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.listRevAppend,
          PolyClocked.of_fold, PolyClocked.id_eval, Val.fst_pair, Val.snd_pair]
        rw [PolyClocked.foldVal_eq_foldl, valToList_listToVal]
        have hfn : (fun a u => (PolyClocked.mkPair PolyClocked.fst PolyClocked.foldAcc).eval
            (.pair u (.pair a (.pair (.bit b) .nil)))) = (fun a u => Val.pair u a) := by
          funext a u; simp
        rw [hfn]
        have h1 : Val.pair (.bit b) .nil = listToVal [.bit b] := rfl
        rw [h1, PolyClocked.foldl_pair_listToVal, List.reverse_reverse]
      simp [twoChildren, appendBit, ha, valToList])

/-- Exact semantics of `expandFrontierProg` on `bitHistoriesOfLen d`. -/
theorem expandFrontierProg_bitHistoriesOfLen (d : ℕ) :
    expandFrontierProg.eval (listToVal ((bitHistoriesOfLen d).map wordToVal)) =
      listToVal ((bitHistoriesOfLen (d + 1)).map wordToVal) := by
  simp only [expandFrontierProg, PolyClocked.ofEq_eval, valToList_listToVal,
    bitHistoriesOfLen, List.flatMap_map, List.map_flatMap]
  congr 1; apply List.flatMap_congr; intro h _
  simp [wordToVal, List.map_append]

/-- Size bound for `listToVal ((bitHistoriesOfLen d).map wordToVal)`. -/
theorem bitHistoriesOfLen_val_size_le (d : ℕ) :
    (listToVal ((bitHistoriesOfLen d).map wordToVal)).size ≤ 2 ^ d * (2 * d + 2) + 1 := by
  have hall : ∀ v ∈ (bitHistoriesOfLen d).map wordToVal, v.size ≤ 2 * d + 1 := by
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨h, hh, rfl⟩
    rw [wordToVal_size, (mem_bitHistoriesOfLen d h).mp hh]
  have h1 := listToVal_size_le_of_all hall
  simpa [List.length_map, bitHistoriesOfLen_length] using h1

/-- Size bound for `listToVal ((allBitHistories d).map wordToVal)`. -/
theorem allBitHistories_val_size_le (d : ℕ) :
    (listToVal ((allBitHistories d).map wordToVal)).size ≤ 2 ^ d * (2 * d + 2) + 1 := by
  have hall : ∀ v ∈ (allBitHistories d).map wordToVal, v.size ≤ 2 * d + 1 := by
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨h, hh, rfl⟩
    rw [wordToVal_size]
    have hlt := (mem_allBitHistories d h).mp hh
    omega
  have h1 := listToVal_size_le_of_all hall
  simp only [List.length_map, allBitHistories_length] at h1
  rw [show 2 * d + 1 + 1 = 2 * d + 2 by omega] at h1
  have hle : (2 ^ d - 1) * (2 * d + 2) ≤ 2 ^ d * (2 * d + 2) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  omega

/-- Guarded `PolyClocked` generator of `allBitHistories`: on `Val.pair kVal maxF`, folds `kVal`
steps expanding `(all, frontier)` whenever `frontier.length ≤ valToNat maxF`. Always stays
within polynomial size in `|x|`, and produces exact `allBitHistories k` whenever `2 ^ k ≤ maxF`. -/
def allBitHistoriesGuardedProg : PolyClocked :=
  let frontierArg := PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc
  let allArg := PolyClocked.comp PolyClocked.fst PolyClocked.foldAcc
  let canExpand := PolyClocked.comp PolyClocked.natLe
    (PolyClocked.mkPair (PolyClocked.comp PolyClocked.listLenUnary frontierArg) PolyClocked.foldEnv)
  let nextPair := PolyClocked.mkPair
    (PolyClocked.comp PolyClocked.listAppend (PolyClocked.mkPair allArg frontierArg))
    (PolyClocked.comp expandFrontierProg frontierArg)
  let step := PolyClocked.cond canExpand nextPair PolyClocked.foldAcc
  let initVal : Val := .pair .nil (.pair .nil .nil)
  let loop := PolyClocked.of_fold (PolyClocked.const initVal) step 16 3 (fun x pref hpref => by
    -- Track exact `(allBitHistories d, bitHistoriesOfLen d)` with invariant `2 ^ d ≤ 2 * valToNat x.snd + 1`.
    have hrec : ∀ (l : List Val) (d : ℕ),
        2 ^ d ≤ 2 * valToNat x.snd + 1 →
        ∃ d' : ℕ, d' ≤ d + l.length ∧ 2 ^ d' ≤ 2 * valToNat x.snd + 1 ∧
          l.foldl (fun acc h => step.eval (.pair h (.pair acc x.snd)))
            (.pair (listToVal ((allBitHistories d).map wordToVal))
              (listToVal ((bitHistoriesOfLen d).map wordToVal))) =
            .pair (listToVal ((allBitHistories d').map wordToVal))
              (listToVal ((bitHistoriesOfLen d').map wordToVal)) := by
      intro l; induction l with
      | nil => intro d hd; exact ⟨d, le_rfl, hd, rfl⟩
      | cons h t ih =>
        intro d hd
        simp only [List.foldl_cons, List.length_cons]
        by_cases hle : 2 ^ d ≤ valToNat x.snd
        · have hcond : canExpand.eval (.pair h (.pair (.pair
              (listToVal ((allBitHistories d).map wordToVal))
              (listToVal ((bitHistoriesOfLen d).map wordToVal))) x.snd)) = .bit true := by
            simp [canExpand, frontierArg, valToList_listToVal, bitHistoriesOfLen_length, hle]
          have hs : step.eval (.pair h (.pair (.pair
              (listToVal ((allBitHistories d).map wordToVal))
              (listToVal ((bitHistoriesOfLen d).map wordToVal))) x.snd)) =
              .pair (listToVal ((allBitHistories (d + 1)).map wordToVal))
                (listToVal ((bitHistoriesOfLen (d + 1)).map wordToVal)) := by
            simp only [step, PolyClocked.cond_eval, hcond, Val.toBool_bit, ↓reduceIte,
              nextPair, allArg, frontierArg, PolyClocked.mkPair_eval, PolyClocked.comp_eval,
              PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.foldAcc_eval,
              Val.fst_pair, Val.snd_pair, PolyClocked.listAppend_eval,
              expandFrontierProg_bitHistoriesOfLen]
            simp [allBitHistories, List.map_append]
          rw [hs]
          have hd1 : 2 ^ (d + 1) ≤ 2 * valToNat x.snd + 1 := by rw [pow_succ']; omega
          obtain ⟨d', hd'le, hd'pow, hEq⟩ := ih (d + 1) hd1
          exact ⟨d', by omega, hd'pow, hEq⟩
        · have hcond : canExpand.eval (.pair h (.pair (.pair
              (listToVal ((allBitHistories d).map wordToVal))
              (listToVal ((bitHistoriesOfLen d).map wordToVal))) x.snd)) = .bit false := by
            simp [canExpand, frontierArg, valToList_listToVal, bitHistoriesOfLen_length, hle]
          have hs : step.eval (.pair h (.pair (.pair
              (listToVal ((allBitHistories d).map wordToVal))
              (listToVal ((bitHistoriesOfLen d).map wordToVal))) x.snd)) =
              .pair (listToVal ((allBitHistories d).map wordToVal))
                (listToVal ((bitHistoriesOfLen d).map wordToVal)) := by
            simp [step, hcond]
          rw [hs]
          obtain ⟨d', hd'le, hd'pow, hEq⟩ := ih d hd
          exact ⟨d', by omega, hd'pow, hEq⟩
    have h0 : (PolyClocked.const initVal).eval x.snd =
        .pair (listToVal ((allBitHistories 0).map wordToVal))
          (listToVal ((bitHistoriesOfLen 0).map wordToVal)) := rfl
    rw [h0]
    obtain ⟨d', hd'le, hd'pow, hEq⟩ := hrec pref 0 (by simp)
    rw [hEq]
    have hs1 := allBitHistories_val_size_le d'
    have hs2 := bitHistoriesOfLen_val_size_le d'
    have hpl : pref.length ≤ x.size := by
      have h1 := List.IsPrefix.length_le hpref
      rw [valToList_length] at h1
      have h2 := valToNat_lt_size x.fst; have h3 := x.fst_size_le; omega
    have hsnd : valToNat x.snd ≤ x.size := by
      have h1 := valToNat_lt_size x.snd; have h2 := x.snd_size_le; omega
    have hd'x : d' ≤ x.size := by omega
    have hpowx : 2 ^ d' ≤ 2 * x.size + 1 := by omega
    simp only [Val.size]
    have hmul : 2 ^ d' * (2 * d' + 2) ≤ (2 * x.size + 1) * (2 * x.size + 2) :=
      Nat.mul_le_mul hpowx (by omega)
    nlinarith)
  PolyClocked.comp PolyClocked.fst loop

/-- Exact semantics of `allBitHistoriesGuardedProg` whenever `2 ^ k ≤ maxF`. -/
theorem allBitHistoriesGuardedProg_eval {k maxF : ℕ} (hCap : 2 ^ k ≤ maxF) :
    allBitHistoriesGuardedProg.eval (.pair (natToVal k) (natToVal maxF)) =
      listToVal ((allBitHistories k).map wordToVal) := by
  unfold allBitHistoriesGuardedProg
  simp only [PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.of_fold,
    PolyClocked.const_eval, Val.fst_pair, Val.snd_pair]
  rw [PolyClocked.foldVal_eq_foldl]
  let frontierArg := PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc
  let allArg := PolyClocked.comp PolyClocked.fst PolyClocked.foldAcc
  let canExpand := PolyClocked.comp PolyClocked.natLe
    (PolyClocked.mkPair (PolyClocked.comp PolyClocked.listLenUnary frontierArg) PolyClocked.foldEnv)
  let nextPair := PolyClocked.mkPair
    (PolyClocked.comp PolyClocked.listAppend (PolyClocked.mkPair allArg frontierArg))
    (PolyClocked.comp expandFrontierProg frontierArg)
  let step := PolyClocked.cond canExpand nextPair PolyClocked.foldAcc
  have hrec : ∀ (l : List Val) (d : ℕ),
      2 ^ (d + l.length) ≤ maxF →
      l.foldl (fun acc h => step.eval (.pair h (.pair acc (natToVal maxF))))
        (.pair (listToVal ((allBitHistories d).map wordToVal))
          (listToVal ((bitHistoriesOfLen d).map wordToVal))) =
        .pair (listToVal ((allBitHistories (d + l.length)).map wordToVal))
          (listToVal ((bitHistoriesOfLen (d + l.length)).map wordToVal)) := by
    intro l; induction l with
    | nil => intro d _; simp
    | cons h t ih =>
      intro d hle
      simp only [List.foldl_cons, List.length_cons] at hle ⊢
      have hdle : 2 ^ d ≤ maxF := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hle
      have hcond : canExpand.eval (.pair h (.pair (.pair
          (listToVal ((allBitHistories d).map wordToVal))
          (listToVal ((bitHistoriesOfLen d).map wordToVal))) (natToVal maxF))) = .bit true := by
        simp [canExpand, frontierArg, valToList_listToVal, bitHistoriesOfLen_length, hdle]
      have hs : step.eval (.pair h (.pair (.pair
          (listToVal ((allBitHistories d).map wordToVal))
          (listToVal ((bitHistoriesOfLen d).map wordToVal))) (natToVal maxF))) =
          .pair (listToVal ((allBitHistories (d + 1)).map wordToVal))
            (listToVal ((bitHistoriesOfLen (d + 1)).map wordToVal)) := by
        simp only [step, PolyClocked.cond_eval, hcond, Val.toBool_bit, ↓reduceIte,
          nextPair, allArg, frontierArg, PolyClocked.mkPair_eval, PolyClocked.comp_eval,
          PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.foldAcc_eval,
          Val.fst_pair, Val.snd_pair, PolyClocked.listAppend_eval,
          expandFrontierProg_bitHistoriesOfLen]
        simp [allBitHistories, List.map_append]
      rw [hs, ih (d + 1) (by convert hle using 2; omega)]
      congr 1 <;> (congr 1; congr 1; congr 1; omega)
  have hlen : (valToList (natToVal k)).length = k := by rw [valToList_length, valToNat_natToVal]
  have h0 : Val.pair .nil (.pair .nil .nil) =
      .pair (listToVal ((allBitHistories 0).map wordToVal))
        (listToVal ((bitHistoriesOfLen 0).map wordToVal)) := rfl
  change (List.foldl (fun a h => step.eval (.pair h (.pair a (natToVal maxF))))
    (Val.pair .nil (.pair .nil .nil)) (valToList (natToVal k))).fst = _
  rw [h0, hrec (valToList (natToVal k)) 0 (by simpa [hlen] using hCap), Val.fst_pair,
    Nat.zero_add, hlen]

/-- Concrete `PolyClocked` adaptive path replay: maps `(kVal, table)` to
`wordToVal (replayAdaptiveTree (valToList table) (valToNat kVal))`. -/
def replayAdaptiveTreeProg : PolyClocked :=
  let nextBit := PolyClocked.comp listLookupBoolProg
    (PolyClocked.mkPair PolyClocked.foldEnv PolyClocked.foldAcc)
  let step := PolyClocked.comp PolyClocked.listAppend
    (PolyClocked.mkPair PolyClocked.foldAcc (PolyClocked.mkPair nextBit (PolyClocked.const .nil)))
  (PolyClocked.of_fold (PolyClocked.const .nil) step 2 1 (fun x pref hpref => by
    have hrec : ∀ (l : List Val) (w : Word),
        ∃ w' : Word, w'.length = w.length + l.length ∧
          l.foldl (fun acc h => step.eval (.pair h (.pair acc x.snd))) (wordToVal w) =
            wordToVal w' := by
      intro l; induction l with
      | nil => intro w; exact ⟨w, rfl, rfl⟩
      | cons h t ih =>
        intro w
        simp only [List.foldl_cons, List.length_cons]
        have hs : step.eval (.pair h (.pair (wordToVal w) x.snd)) =
            wordToVal (w ++ [lookupValBool (wordToVal w) (valToList x.snd)]) := by
          simp only [step, nextBit, PolyClocked.comp_eval, PolyClocked.mkPair_eval,
            PolyClocked.foldAcc_eval, PolyClocked.foldEnv_eval, PolyClocked.const_eval,
            listLookupBoolProg_eval, Val.fst_pair, Val.snd_pair, wordToVal]
          have h1 : Val.pair (.bit (lookupValBool (listToVal (w.map Val.bit)) (valToList x.snd)))
              .nil = listToVal [.bit (lookupValBool (listToVal (w.map Val.bit)) (valToList x.snd))] :=
            rfl
          rw [h1, PolyClocked.listAppend_eval, List.map_append]; rfl
        rw [hs]
        obtain ⟨w', hlen', hEq⟩ := ih (w ++ [lookupValBool (wordToVal w) (valToList x.snd)])
        exact ⟨w', by simp at hlen'; omega, hEq⟩
    have h0 : (PolyClocked.const .nil).eval x.snd = wordToVal [] := rfl
    rw [h0]
    obtain ⟨w', hlen', hEq⟩ := hrec pref []
    rw [hEq, wordToVal_size]
    have hpl : pref.length ≤ x.size := by
      have h1 := List.IsPrefix.length_le hpref
      rw [valToList_length] at h1
      have h2 := valToNat_lt_size x.fst; have h3 := x.fst_size_le; omega
    simp only [List.length_nil, Nat.zero_add, pow_one] at hlen' ⊢
    omega)).ofEq
    (fun x => wordToVal (replayAdaptiveTree (valToList x.snd) (valToNat x.fst))) (fun x => by
      simp only [PolyClocked.of_fold, PolyClocked.const_eval]
      rw [PolyClocked.foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (j : ℕ),
          l.foldl (fun acc h => step.eval (.pair h (.pair acc x.snd)))
            (wordToVal (replayAdaptiveTree (valToList x.snd) j)) =
            wordToVal (replayAdaptiveTree (valToList x.snd) (j + l.length)) := by
        intro l; induction l with
        | nil => intro j; simp
        | cons h t ih =>
          intro j
          simp only [List.foldl_cons, List.length_cons]
          have hs : step.eval (.pair h (.pair
              (wordToVal (replayAdaptiveTree (valToList x.snd) j)) x.snd)) =
              wordToVal (replayAdaptiveTree (valToList x.snd) (j + 1)) := by
            simp only [step, nextBit, PolyClocked.comp_eval, PolyClocked.mkPair_eval,
              PolyClocked.foldAcc_eval, PolyClocked.foldEnv_eval, PolyClocked.const_eval,
              listLookupBoolProg_eval, Val.fst_pair, Val.snd_pair, replayAdaptiveTree, wordToVal]
            have h1 : Val.pair (.bit (lookupValBool
                (listToVal ((replayAdaptiveTree (valToList x.snd) j).map Val.bit))
                (valToList x.snd))) .nil =
                listToVal [.bit (lookupValBool
                  (listToVal ((replayAdaptiveTree (valToList x.snd) j).map Val.bit))
                  (valToList x.snd))] := rfl
            rw [h1, PolyClocked.listAppend_eval, List.map_append]; rfl
          rw [hs, ih (j + 1)]
          congr 1; congr 1; omega
      have h0 : wordToVal (replayAdaptiveTree (valToList x.snd) 0) = Val.nil := rfl
      rw [← h0, hrec (valToList x.fst) 0, Nat.zero_add, valToList_length])

/-- Exact evaluation lemma for `replayAdaptiveTreeProg`. -/
@[simp] theorem replayAdaptiveTreeProg_eval (x : Val) :
    replayAdaptiveTreeProg.eval x =
      wordToVal (replayAdaptiveTree (valToList x.snd) (valToNat x.fst)) := rfl

/-- Generic `PolyClocked` parallelizer compiling any `AdaptiveQueryMachine` `M` whose query count
satisfies `2 ^ M.numQueries x ≤ cCap * (x.size + 1) ^ dCap` into a `ParallelQueryMachine` making
exact `2 ^ M.numQueries x - 1` parallel queries. -/
def parallelizeAdaptiveMachine (M : AdaptiveQueryMachine) (cCap dCap : ℕ) :
    ParallelQueryMachine where
  genQueries :=
    let hists := PolyClocked.comp allBitHistoriesGuardedProg
      (PolyClocked.mkPair M.boundProg (PolyClocked.polyBoundUnary cCap dCap))
    PolyClocked.comp
      (PolyClocked.listMap (PolyClocked.comp M.nextQuery
        (PolyClocked.mkPair PolyClocked.snd PolyClocked.fst)))
      (PolyClocked.mkPair hists PolyClocked.id)
  post :=
    let xArg := PolyClocked.fst
    let ansArg := PolyClocked.snd
    let kArg := PolyClocked.comp M.boundProg xArg
    let hists := PolyClocked.comp allBitHistoriesGuardedProg
      (PolyClocked.mkPair kArg (PolyClocked.comp (PolyClocked.polyBoundUnary cCap dCap) xArg))
    let table := PolyClocked.comp listZipProg (PolyClocked.mkPair hists ansArg)
    let finalHist := PolyClocked.comp replayAdaptiveTreeProg (PolyClocked.mkPair kArg table)
    PolyClocked.comp M.finish (PolyClocked.mkPair xArg finalHist)

/-- Exact query-count and correctness theorem for `parallelizeAdaptiveMachine`. -/
theorem parallelizeAdaptiveMachine_spec (M : AdaptiveQueryMachine) (cCap dCap : ℕ)
    (hCap : ∀ x : Val, 2 ^ M.numQueries x ≤ cCap * (x.size + 1) ^ dCap)
    (A : Val → Bool) (x : Val) :
    ((parallelizeAdaptiveMachine M cCap dCap).queries x).length = 2 ^ M.numQueries x - 1 ∧
      (parallelizeAdaptiveMachine M cCap dCap).eval A x = M.eval A x := by
  set k := M.numQueries x
  have hk_nat : valToNat (M.boundProg.eval x) = k := rfl
  have hcanon : allBitHistoriesGuardedProg.eval
      (.pair (M.boundProg.eval x) (natToVal (cCap * (x.size + 1) ^ dCap))) =
      listToVal ((allBitHistories k).map wordToVal) := by
    have hstep_eq : ∀ (a b : Val), valToNat a = valToNat b →
        allBitHistoriesGuardedProg.eval (.pair a (natToVal (cCap * (x.size + 1) ^ dCap))) =
        allBitHistoriesGuardedProg.eval (.pair b (natToVal (cCap * (x.size + 1) ^ dCap))) := by
      intro a b hab
      unfold allBitHistoriesGuardedProg
      simp only [PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.of_fold,
        PolyClocked.const_eval, Val.fst_pair, Val.snd_pair]
      rw [PolyClocked.foldVal_eq_foldl, PolyClocked.foldVal_eq_foldl]
      have hign : ∀ (l₁ l₂ : List Val) (acc : Val) (f : Val → Val),
          l₁.length = l₂.length →
          l₁.foldl (fun acc _ => f acc) acc = l₂.foldl (fun acc _ => f acc) acc := by
        intro l₁; induction l₁ with
        | nil =>
          intro l₂ acc f hl; cases l₂ with
          | nil => rfl
          | cons _ _ => simp at hl
        | cons _ t₁ ih =>
          intro l₂ acc f hl; cases l₂ with
          | nil => simp at hl
          | cons _ t₂ => exact ih t₂ (f acc) f (by simpa using hl)
      have hlen : (valToList a).length = (valToList b).length := by
        rw [valToList_length, valToList_length, hab]
      congr 1
      have hstep_const : ∀ (h₁ h₂ acc : Val),
          (PolyClocked.cond
            (PolyClocked.comp PolyClocked.natLe
              (PolyClocked.mkPair
                (PolyClocked.comp PolyClocked.listLenUnary
                  (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc))
                PolyClocked.foldEnv))
            (PolyClocked.mkPair
              (PolyClocked.comp PolyClocked.listAppend
                (PolyClocked.mkPair
                  (PolyClocked.comp PolyClocked.fst PolyClocked.foldAcc)
                  (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc)))
              (PolyClocked.comp expandFrontierProg
                (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc)))
            PolyClocked.foldAcc).eval (.pair h₁ (.pair acc (natToVal (cCap * (x.size + 1) ^ dCap)))) =
          (PolyClocked.cond
            (PolyClocked.comp PolyClocked.natLe
              (PolyClocked.mkPair
                (PolyClocked.comp PolyClocked.listLenUnary
                  (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc))
                PolyClocked.foldEnv))
            (PolyClocked.mkPair
              (PolyClocked.comp PolyClocked.listAppend
                (PolyClocked.mkPair
                  (PolyClocked.comp PolyClocked.fst PolyClocked.foldAcc)
                  (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc)))
              (PolyClocked.comp expandFrontierProg
                (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc)))
            PolyClocked.foldAcc).eval (.pair h₂ (.pair acc (natToVal (cCap * (x.size + 1) ^ dCap)))) := by
        intro h₁ h₂ acc; simp
      exact hign (valToList a) (valToList b) _ (fun acc =>
        (PolyClocked.cond
          (PolyClocked.comp PolyClocked.natLe
            (PolyClocked.mkPair
              (PolyClocked.comp PolyClocked.listLenUnary
                (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc))
              PolyClocked.foldEnv))
          (PolyClocked.mkPair
            (PolyClocked.comp PolyClocked.listAppend
              (PolyClocked.mkPair
                (PolyClocked.comp PolyClocked.fst PolyClocked.foldAcc)
                (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc)))
            (PolyClocked.comp expandFrontierProg
              (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc)))
          PolyClocked.foldAcc).eval (.pair .nil (.pair acc (natToVal (cCap * (x.size + 1) ^ dCap))))) hlen
    rw [hstep_eq (M.boundProg.eval x) (natToVal k) (by simp [hk_nat])]
    exact allBitHistoriesGuardedProg_eval (hCap x)
  have hqs : (parallelizeAdaptiveMachine M cCap dCap).queries x =
      parallelizeAdaptiveTreeQueries (fun x h => M.nextQuery.eval (.pair x (wordToVal h))) x k := by
    simp only [ParallelQueryMachine.queries, parallelizeAdaptiveMachine, PolyClocked.comp_eval,
      listMap_eval, PolyClocked.mkPair_eval, PolyClocked.id_eval, PolyClocked.polyBoundUnary_eval,
      hcanon, Val.fst_pair, Val.snd_pair, valToList_listToVal, List.map_map]
    rfl
  refine ⟨by rw [hqs]; simp [parallelizeAdaptiveTreeQueries], ?_⟩
  rw [ParallelQueryMachine.eval, hqs]
  simp only [parallelizeAdaptiveMachine, PolyClocked.evalBool,
    PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
    PolyClocked.polyBoundUnary_eval, hcanon, listZipProg_eval, replayAdaptiveTreeProg_eval,
    Val.fst_pair, Val.snd_pair, valToList_listToVal, hk_nat]
  have hword : valToList (wordToVal
      ((parallelizeAdaptiveTreeQueries (fun x h => M.nextQuery.eval (.pair x (wordToVal h))) x k).map A)) =
      ((parallelizeAdaptiveTreeQueries (fun x h => M.nextQuery.eval (.pair x (wordToVal h))) x k).map A).map
        Val.bit := by
    simp [wordToVal]
  rw [hword]
  have hrep := replayAdaptiveTree_eq_runSteps M A x k k le_rfl
  rw [hrep]
  rfl

/-- **Flagship Direction 1 (`adaptiveLog_subset_parallel`):**
`P^{NP[O(log n)]} ⊆ P^{NP_{||}}` via parallel enumeration of all `2^{O(log n)} = poly(n)`
adaptive query-tree nodes and exact path replay. -/
theorem adaptiveLog_subset_parallel {L : Val → Bool} (hL : InPLogNP L) : InPParallelNP L := by
  rcases hL with ⟨c, A, hA, M, hBound, hEval⟩
  refine ⟨A, hA, parallelizeAdaptiveMachine M (2 ^ (3 * c)) c, fun x => ?_⟩
  have hCap : ∀ y : Val, 2 ^ M.numQueries y ≤ 2 ^ (3 * c) * (y.size + 1) ^ c := fun y =>
    le_trans (Nat.pow_le_pow_right (by omega) (hBound y)) (pow_log_bound_le_poly c y.size)
  rw [(parallelizeAdaptiveMachine_spec M (2 ^ (3 * c)) c hCap A x).2, hEval x]

/-- **Fixed-`k` Adaptive-to-Parallel Simulation (`adaptive_k_subset_parallel_pow2_sub_1`):**
Every `k`-query adaptive `NP` machine is simulated by a parallel `NP` machine making at most
`2 ^ k - 1` parallel queries. -/
theorem adaptive_k_subset_parallel_pow2_sub_1 {k : ℕ} {L : Val → Bool}
    (hL : InPAdaptiveNP (fun _ => k) L) :
    InPParallelNPBounded (fun _ => 2 ^ k - 1) L := by
  rcases hL with ⟨A, hA, M, hBound, hEval⟩
  refine ⟨A, hA, parallelizeAdaptiveMachine M (2 ^ k) 0, fun x => ?_, fun x => ?_⟩
  · have hCap : ∀ y : Val, 2 ^ M.numQueries y ≤ 2 ^ k * (y.size + 1) ^ 0 := fun y => by
      simpa using Nat.pow_le_pow_right (by omega) (hBound y)
    rw [(parallelizeAdaptiveMachine_spec M (2 ^ k) 0 hCap A x).1]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (hBound x)) 1
  · have hCap : ∀ y : Val, 2 ^ M.numQueries y ≤ 2 ^ k * (y.size + 1) ^ 0 := fun y => by
      simpa using Nat.pow_le_pow_right (by omega) (hBound y)
    rw [(parallelizeAdaptiveMachine_spec M (2 ^ k) 0 hCap A x).2, hEval x]

/-! ## Section 3: Hemachandra–Wagner Census Binary Search (`P^{NP_{||}} ⊆ P^{NP[O(log n)]}`) -/

/-- Executable Hemachandra–Wagner census binary search: given a monotone threshold oracle
`oracle : ℕ → Bool`, half-open bracket `[lo, hi)` with `oracle lo = true` and `oracle hi = false`,
and step budget `steps`, narrows the bracket by halving `steps` times and returns `lo`. -/
def censusBinarySearch (oracle : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | lo, _hi, 0 => lo
  | lo, hi, steps + 1 =>
    let mid := (lo + hi) / 2
    if oracle mid then censusBinarySearch oracle mid hi steps
    else censusBinarySearch oracle lo mid steps

/-- Exact convergence theorem for `censusBinarySearch`: if `oracle` satisfies `oracle lo = true`,
`oracle hi = false`, and `hi - lo ≤ 2 ^ steps`, then `res := censusBinarySearch oracle lo hi steps`
satisfies `lo ≤ res < hi`, `oracle res = true`, and `oracle (res + 1) = false`. -/
theorem censusBinarySearch_spec (oracle : ℕ → Bool) :
    ∀ (steps lo hi : ℕ),
      lo ≤ hi → oracle lo = true → oracle hi = false → hi - lo ≤ 2 ^ steps →
      let res := censusBinarySearch oracle lo hi steps
      lo ≤ res ∧ res < hi ∧ oracle res = true ∧ oracle (res + 1) = false := by
  intro steps; induction steps with
  | zero =>
    intro lo hi hle hlo hhi hdiff
    have hlt : lo < hi := by
      by_contra hge
      have heq : lo = hi := by omega
      rw [heq, hhi] at hlo; cases hlo
    have hhi_eq : hi = lo + 1 := by simp at hdiff; omega
    simp only [censusBinarySearch]
    exact ⟨le_rfl, hlt, hlo, hhi_eq ▸ hhi⟩
  | succ steps ih =>
    intro lo hi hle hlo hhi hdiff
    have hlt : lo < hi := by
      by_contra hge
      have heq : lo = hi := by omega
      rw [heq, hhi] at hlo; cases hlo
    let mid := (lo + hi) / 2
    have hdiff_l : mid - lo ≤ 2 ^ steps := by rw [pow_succ'] at hdiff; dsimp only [mid]; omega
    have hdiff_r : hi - mid ≤ 2 ^ steps := by rw [pow_succ'] at hdiff; dsimp only [mid]; omega
    simp only [censusBinarySearch]
    cases hmid : oracle mid with
    | true =>
      simp only [↓reduceIte]
      have hrec := ih mid hi (by dsimp only [mid]; omega) hmid hhi hdiff_r
      exact ⟨by dsimp only [mid] at hrec; omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := ih lo mid (by dsimp only [mid]; omega) hlo hmid hdiff_l
      exact ⟨hrec.1, by dsimp only [mid] at hrec; omega, hrec.2.2.1, hrec.2.2.2⟩

/-- Exact census recovery: for any `c ≤ m` and threshold oracle `oracle t = decide (t ≤ c)`,
`censusBinarySearch oracle 0 (m + 1) (Nat.clog 2 (m + 1)) = c`. -/
theorem censusBinarySearch_exact_count {m c : ℕ} (hc : c ≤ m) :
    censusBinarySearch (fun t => decide (t ≤ c)) 0 (m + 1) (Nat.clog 2 (m + 1)) = c := by
  have hpow : m + 1 - 0 ≤ 2 ^ Nat.clog 2 (m + 1) := by
    simpa using Nat.le_pow_clog (by omega : 1 < 2) (m + 1)
  have hspec := censusBinarySearch_spec (fun t => decide (t ≤ c)) (Nat.clog 2 (m + 1)) 0 (m + 1)
    (by omega) (by simp) (by simp; omega) hpow
  have h1 : censusBinarySearch (fun t => decide (t ≤ c)) 0 (m + 1) (Nat.clog 2 (m + 1)) ≤ c := by
    simpa [decide_eq_true_eq] using hspec.2.2.1
  have h2 : ¬ (censusBinarySearch (fun t => decide (t ≤ c)) 0 (m + 1) (Nat.clog 2 (m + 1)) + 1 ≤ c) := by
    simpa [decide_eq_false_iff_not] using hspec.2.2.2
  omega

/-- Replay the binary search interval `(lo, hi)` from a Boolean answer history `hist`. -/
def binSearchState : ℕ → ℕ → Word → ℕ × ℕ
  | lo, hi, [] => (lo, hi)
  | lo, hi, b :: bs =>
    let mid := (lo + hi) / 2
    if b then binSearchState mid hi bs else binSearchState lo mid bs

/-- Appending one answer bit advances `binSearchState` by one midpoint halving. -/
theorem binSearchState_append_singleton (lo hi : ℕ) (hist : Word) (b : Bool) :
    binSearchState lo hi (hist ++ [b]) =
      let p := binSearchState lo hi hist
      let mid := (p.1 + p.2) / 2
      if b then (mid, p.2) else (p.1, mid) := by
  induction hist generalizing lo hi with
  | nil => simp [binSearchState]
  | cons a t ih =>
    simp only [List.cons_append, binSearchState]
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ih _ _

/-- `PolyClocked` binary-search state replay: maps `Val.pair (wordToVal hist) (Val.pair lo hi)`
to `Val.pair (natToVal lo') (natToVal hi')` where `(lo', hi') = binSearchState lo hi hist`. -/
def binSearchStateProg : PolyClocked :=
  let loArg := PolyClocked.comp PolyClocked.fst PolyClocked.foldAcc
  let hiArg := PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc
  let midArg := PolyClocked.comp PolyClocked.natHalf
    (PolyClocked.comp PolyClocked.natAdd (PolyClocked.mkPair loArg hiArg))
  let step := PolyClocked.cond PolyClocked.fst
    (PolyClocked.mkPair midArg hiArg)
    (PolyClocked.mkPair loArg midArg)
  let initPair := PolyClocked.mkPair
    (PolyClocked.comp PolyClocked.listLenUnary PolyClocked.fst)
    (PolyClocked.comp PolyClocked.listLenUnary PolyClocked.snd)
  (PolyClocked.of_fold initPair step 4 1 (fun x pref _ => by
    have hrec : ∀ (l : List Val) (lo hi : ℕ),
        l.foldl (fun acc h => step.eval (.pair h (.pair acc x.snd)))
          (.pair (natToVal lo) (natToVal hi)) =
          .pair (natToVal (binSearchState lo hi (l.map Val.toBool)).1)
            (natToVal (binSearchState lo hi (l.map Val.toBool)).2) := by
      intro l; induction l with
      | nil => intro lo hi; rfl
      | cons h t ih =>
        intro lo hi
        simp only [List.foldl_cons, List.map_cons, binSearchState]
        cases hb : h.toBool with
        | true =>
          have hs : step.eval (.pair h (.pair (.pair (natToVal lo) (natToVal hi)) x.snd)) =
              .pair (natToVal ((lo + hi) / 2)) (natToVal hi) := by
            simp [step, loArg, hiArg, midArg, hb]
          rw [hs, ih ((lo + hi) / 2) hi]; simp
        | false =>
          have hs : step.eval (.pair h (.pair (.pair (natToVal lo) (natToVal hi)) x.snd)) =
              .pair (natToVal lo) (natToVal ((lo + hi) / 2)) := by
            simp [step, loArg, hiArg, midArg, hb]
          rw [hs, ih lo ((lo + hi) / 2)]; simp
    have hbound : ∀ (w : Word) (lo hi : ℕ),
        (binSearchState lo hi w).1 ≤ max lo hi ∧ (binSearchState lo hi w).2 ≤ max lo hi := by
      intro w; induction w with
      | nil => intro lo hi; exact ⟨le_max_left _ _, le_max_right _ _⟩
      | cons b t ih =>
        intro lo hi
        simp only [binSearchState]
        cases b with
        | true =>
          have h1 := ih ((lo + hi) / 2) hi
          have hm : max ((lo + hi) / 2) hi ≤ max lo hi := by omega
          exact ⟨le_trans h1.1 hm, le_trans h1.2 hm⟩
        | false =>
          have h1 := ih lo ((lo + hi) / 2)
          have hm : max lo ((lo + hi) / 2) ≤ max lo hi := by omega
          exact ⟨le_trans h1.1 hm, le_trans h1.2 hm⟩
    have h0 : initPair.eval x.snd =
        .pair (natToVal (valToNat x.snd.fst)) (natToVal (valToNat x.snd.snd)) := by
      simp [initPair, valToList_length]
    rw [h0, hrec pref (valToNat x.snd.fst) (valToNat x.snd.snd)]
    have hb := hbound (pref.map Val.toBool) (valToNat x.snd.fst) (valToNat x.snd.snd)
    have h1 := valToNat_lt_size x.snd.fst
    have h2 := valToNat_lt_size x.snd.snd
    have h3 := x.snd.fst_size_le
    have h4 := x.snd.snd_size_le
    have h5 := x.snd_size_le
    simp only [Val.size, natToVal_size, pow_one]; omega)).ofEq
    (fun x =>
      let p := binSearchState (valToNat x.snd.fst) (valToNat x.snd.snd) (valToWord x.fst)
      .pair (natToVal p.1) (natToVal p.2)) (fun x => by
      simp only [PolyClocked.of_fold]
      rw [PolyClocked.foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (lo hi : ℕ),
          l.foldl (fun acc h => step.eval (.pair h (.pair acc x.snd)))
            (.pair (natToVal lo) (natToVal hi)) =
            .pair (natToVal (binSearchState lo hi (l.map Val.toBool)).1)
              (natToVal (binSearchState lo hi (l.map Val.toBool)).2) := by
        intro l; induction l with
        | nil => intro lo hi; rfl
        | cons h t ih =>
          intro lo hi
          simp only [List.foldl_cons, List.map_cons, binSearchState]
          cases hb : h.toBool with
          | true =>
            have hs : step.eval (.pair h (.pair (.pair (natToVal lo) (natToVal hi)) x.snd)) =
                .pair (natToVal ((lo + hi) / 2)) (natToVal hi) := by
              simp [step, loArg, hiArg, midArg, hb]
            rw [hs, ih ((lo + hi) / 2) hi]; simp
          | false =>
            have hs : step.eval (.pair h (.pair (.pair (natToVal lo) (natToVal hi)) x.snd)) =
                .pair (natToVal lo) (natToVal ((lo + hi) / 2)) := by
              simp [step, loArg, hiArg, midArg, hb]
            rw [hs, ih lo ((lo + hi) / 2)]; simp
      have h0 : initPair.eval x.snd =
          .pair (natToVal (valToNat x.snd.fst)) (natToVal (valToNat x.snd.snd)) := by
        simp [initPair, valToList_length]
      rw [h0, hrec (valToList x.fst) (valToNat x.snd.fst) (valToNat x.snd.snd)]; rfl)

/-- Exact evaluation lemma for `binSearchStateProg`. -/
@[simp] theorem binSearchStateProg_eval (x : Val) :
    binSearchStateProg.eval x =
      let p := binSearchState (valToNat x.snd.fst) (valToNat x.snd.snd) (valToWord x.fst)
      .pair (natToVal p.1) (natToVal p.2) := rfl

/-- Indicator bit-vector of length `m` for an index list `S : List ℕ`. -/
def indicatorWord (m : ℕ) (S : List ℕ) : Word :=
  (List.range m).map (fun i => decide (i ∈ S))

/-- Executable strict-monotonicity check for a list of natural numbers bounded by `m`. -/
def checkStrictIncBound (m : ℕ) : Option ℕ → List ℕ → Bool
  | _, [] => true
  | none, i :: rest => decide (i < m) && checkStrictIncBound m (some i) rest
  | some prev, i :: rest => decide (prev < i && i < m) && checkStrictIncBound m (some i) rest

/-- Equivalence between `checkStrictIncBound m none S = true` and pairwise strict monotonicity
with all entries strictly below `m`. -/
theorem checkStrictIncBound_iff (m : ℕ) (S : List ℕ) :
    checkStrictIncBound m none S = true ↔ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < m := by
  have hgen : ∀ (prev : ℕ) (l : List ℕ),
      checkStrictIncBound m (some prev) l = true ↔
        l.Pairwise (· < ·) ∧ (∀ i ∈ l, prev < i ∧ i < m) := by
    intro prev l
    induction l generalizing prev with
    | nil => simp [checkStrictIncBound]
    | cons a t ih =>
      simp only [checkStrictIncBound, Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons,
        List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨hpa, ham⟩, hpw, hall⟩
        exact ⟨⟨fun b hb => (hall b hb).1, hpw⟩, ⟨hpa, ham⟩,
          fun b hb => ⟨lt_trans hpa (hall b hb).1, (hall b hb).2⟩⟩
      · rintro ⟨⟨hlt, hpw⟩, ⟨hpa, ham⟩, hall⟩
        exact ⟨⟨hpa, ham⟩, hpw, fun b hb => ⟨hlt b hb, (hall b hb).2⟩⟩
  cases S with
  | nil => simp [checkStrictIncBound]
  | cons a t =>
    simp only [checkStrictIncBound, Bool.and_eq_true, decide_eq_true_eq, hgen, List.pairwise_cons,
      List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨ham, hpw, hall⟩
      exact ⟨⟨fun b hb => (hall b hb).1, hpw⟩, ham, fun b hb => (hall b hb).2⟩
    · rintro ⟨⟨hlt, hpw⟩, ham, hall⟩
      exact ⟨ham, hpw, fun b hb => ⟨hlt b hb, hall b hb⟩⟩

/-- Every pairwise strictly-increasing list has no duplicates. -/
theorem nodup_of_pairwise_lt {S : List ℕ} (h : S.Pairwise (· < ·)) : S.Nodup :=
  h.imp (fun hlt => ne_of_lt hlt)

/-- The number of `true` entries in `qs.map A` equals the cardinality of the finset of YES
indices in `{0, ..., qs.length - 1}`. -/
theorem count_map_eq_card_filter (qs : List Val) (A : Val → Bool) :
    (qs.map A).count true =
      ((List.range qs.length).toFinset.filter (fun i => A (qs.getD i .nil) = true)).card := by
  have h1 : (qs.map A).count true =
      ((List.range qs.length).filter (fun i => A (qs.getD i .nil) = true)).length := by
    induction qs with
    | nil => simp
    | cons q t ih =>
      simp only [List.map_cons, List.count_cons, List.length_cons, List.range_succ_eq_map,
        List.filter_cons, List.filter_map, List.length_map]
      have h0 : (q :: t).getD 0 .nil = q := rfl
      have hcomp : ((fun i => decide (A ((q :: t).getD i .nil) = true)) ∘ Nat.succ) =
          (fun i => decide (A (t.getD i .nil) = true)) := by
        funext i; rfl
      simp only [h0, beq_iff_eq]
      cases hAq : A q with
      | true =>
        simp only [decide_true, ↓reduceIte, List.length_cons, List.length_map, hcomp]
        have : ((List.range t.length).filter (fun i => decide (A (t.getD i .nil) = true))).length =
            (t.map A).count true := by simpa using ih.symm
        omega
      | false =>
        simp only [Bool.false_eq_true, decide_false, ↓reduceIte, Nat.add_zero, List.length_map, hcomp]
        simpa using ih
  rw [h1]
  have hnd : ((List.range qs.length).filter (fun i => A (qs.getD i .nil) = true)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext i; simp

/-- Any strictly-increasing list `S` of YES indices has length at most `(qs.map A).count true`. -/
theorem length_le_count_of_strictInc {qs : List Val} {A : Val → Bool} {S : List ℕ}
    (hInc : S.Pairwise (· < ·))
    (hYes : ∀ i ∈ S, i < qs.length ∧ A (qs.getD i .nil) = true) :
    S.length ≤ (qs.map A).count true := by
  rw [count_map_eq_card_filter, ← List.toFinset_card_of_nodup (nodup_of_pairwise_lt hInc)]
  apply Finset.card_le_card
  intro i hi
  rw [List.mem_toFinset] at hi
  obtain ⟨hlt, hA⟩ := hYes i hi
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_range]
  exact ⟨hlt, hA⟩

/-- **Key Exactness Lemma (`indicatorWord_eq_of_same_count`):**
if `S` is a strictly-increasing list of YES indices of length equal to the TRUE census count
`(qs.map A).count true`, then `indicatorWord qs.length S` equals the exact oracle answer vector
`qs.map A`. -/
theorem indicatorWord_eq_of_same_count {qs : List Val} {A : Val → Bool} {S : List ℕ}
    (hInc : S.Pairwise (· < ·))
    (hYes : ∀ i ∈ S, i < qs.length ∧ A (qs.getD i .nil) = true)
    (hCard : S.length = (qs.map A).count true) :
    indicatorWord qs.length S = qs.map A := by
  let Y : Finset ℕ := (List.range qs.length).toFinset.filter (fun i => A (qs.getD i .nil) = true)
  have hSub : S.toFinset ⊆ Y := by
    intro i hi
    rw [List.mem_toFinset] at hi
    obtain ⟨hlt, hA⟩ := hYes i hi
    simp only [Y, Finset.mem_filter, List.mem_toFinset, List.mem_range]
    exact ⟨hlt, hA⟩
  have hCardEq : Y.card ≤ S.toFinset.card := by
    rw [List.toFinset_card_of_nodup (nodup_of_pairwise_lt hInc), hCard, count_map_eq_card_filter]
  have hEqFin : S.toFinset = Y := Finset.eq_of_subset_of_card_le hSub hCardEq
  apply List.ext_getElem
  · simp [indicatorWord]
  · intro i hi₁ hi₂
    simp only [indicatorWord, List.getElem_map, List.getElem_range]
    have hlt : i < qs.length := by simpa using hi₂
    have hgetD : qs.getD i .nil = qs[i] := by simp [List.getD, hlt]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    have hmem : i ∈ S ↔ i ∈ Y := by rw [← List.mem_toFinset, hEqFin]
    rw [hmem]
    simp [Y, List.mem_range, hlt, hgetD]

/-- `PolyClocked` strict-monotonicity & upper-bound checker for a list of `(idx, witness)` pairs:
maps `(pairList, mVal)` to `bit (checkStrictIncBound (valToNat mVal) none (idxs))`. -/
def checkStrictIncPairsProg : PolyClocked :=
  -- Acc is `(okBit, hasPrevBit, prevIdxUnary)`.
  let okA := PolyClocked.comp PolyClocked.fst PolyClocked.foldAcc
  let restA := PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc
  let hasPrevA := PolyClocked.comp PolyClocked.fst restA
  let prevA := PolyClocked.comp PolyClocked.snd restA
  let idxH := PolyClocked.comp PolyClocked.fst PolyClocked.fst
  let ltBound := PolyClocked.comp PolyClocked.natLt (PolyClocked.mkPair idxH PolyClocked.foldEnv)
  let gtPrev := PolyClocked.comp PolyClocked.natLt (PolyClocked.mkPair prevA idxH)
  let okStep := PolyClocked.andB okA
    (PolyClocked.cond hasPrevA (PolyClocked.andB gtPrev ltBound) ltBound)
  let nextAcc := PolyClocked.mkPair okStep
    (PolyClocked.mkPair (PolyClocked.const (.bit true))
      (PolyClocked.comp PolyClocked.listLenUnary idxH))
  let initVal : Val := .pair (.bit true) (.pair (.bit false) .nil)
  let raw := PolyClocked.of_fold (PolyClocked.const initVal) nextAcc 5 1 (fun x pref hpref => by
    have hrec : ∀ (l : List Val) (ok hasP : Bool) (prev : ℕ),
        (∀ u ∈ l, valToNat u.fst ≤ x.size) →
        (l.foldl (fun acc h => nextAcc.eval (.pair h (.pair acc x.snd)))
          (.pair (.bit ok) (.pair (.bit hasP) (natToVal prev)))).size ≤
          max (2 * prev + 1) (2 * x.size + 1) + 4 := by
      intro l; induction l with
      | nil => intro ok hasP prev _; simp [Val.size, natToVal_size]; omega
      | cons h t ih =>
        intro ok hasP prev hl
        simp only [List.foldl_cons]
        have hs : nextAcc.eval (.pair h (.pair (.pair (.bit ok) (.pair (.bit hasP) (natToVal prev))) x.snd)) =
            .pair (.bit (ok && (if hasP then decide (prev < valToNat h.fst) &&
              decide (valToNat h.fst < valToNat x.snd) else decide (valToNat h.fst < valToNat x.snd))))
              (.pair (.bit true) (natToVal (valToNat h.fst))) := by
          simp only [nextAcc, okStep, okA, restA, hasPrevA, prevA, idxH, ltBound, gtPrev,
            PolyClocked.mkPair_eval, PolyClocked.andB_eval, PolyClocked.cond_eval,
            PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
            PolyClocked.foldAcc_eval, PolyClocked.foldEnv_eval, PolyClocked.const_eval,
            PolyClocked.natLt_eval, PolyClocked.listLenUnary_eval, Val.fst_pair, Val.snd_pair,
            Val.toBool_bit, valToNat_natToVal, valToList_length]
          cases hasP <;> (simp; try congr!)
        rw [hs]
        have hh : valToNat h.fst ≤ x.size := hl h (List.mem_cons_self ..)
        have h1 := ih
          (ok && (if hasP then decide (prev < valToNat h.fst) &&
            decide (valToNat h.fst < valToNat x.snd) else decide (valToNat h.fst < valToNat x.snd)))
          true (valToNat h.fst) (fun u hu => hl u (List.mem_cons_of_mem h hu))
        omega
    have h0 : (PolyClocked.const initVal).eval x.snd =
        .pair (.bit true) (.pair (.bit false) (natToVal 0)) := rfl
    rw [h0]
    have hpl : ∀ u ∈ pref, valToNat u.fst ≤ x.size := by
      intro u hu
      have hmem : u ∈ valToList x.fst := List.IsPrefix.subset hpref hu
      have hsz := size_lt_of_mem_valToList hmem
      have hvn := valToNat_lt_size u.fst
      have hf1 := u.fst_size_le
      have hx1 := x.fst_size_le
      omega
    have h1 := hrec pref true false 0 hpl
    simp only [pow_one] at h1 ⊢; omega)
  (PolyClocked.comp PolyClocked.fst raw).ofEq
    (fun x => .bit (checkStrictIncBound (valToNat x.snd) none
      ((valToList x.fst).map (fun p => valToNat p.fst)))) (fun x => by
      simp only [PolyClocked.comp_eval, PolyClocked.fst_eval, raw, PolyClocked.of_fold,
        PolyClocked.const_eval]
      rw [PolyClocked.foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (ok hasP : Bool) (prev : ℕ),
          (l.foldl (fun acc h => nextAcc.eval (.pair h (.pair acc x.snd)))
            (.pair (.bit ok) (.pair (.bit hasP) (natToVal prev)))).fst =
            .bit (ok && checkStrictIncBound (valToNat x.snd)
              (if hasP then some prev else none) (l.map (fun p => valToNat p.fst))) := by
        intro l; induction l with
        | nil => intro ok hasP prev; cases hasP <;> simp [checkStrictIncBound]
        | cons h t ih =>
          intro ok hasP prev
          simp only [List.foldl_cons, List.map_cons]
          have hs : nextAcc.eval (.pair h (.pair (.pair (.bit ok) (.pair (.bit hasP) (natToVal prev))) x.snd)) =
              .pair (.bit (ok && (if hasP then decide (prev < valToNat h.fst) &&
                decide (valToNat h.fst < valToNat x.snd) else decide (valToNat h.fst < valToNat x.snd))))
                (.pair (.bit true) (natToVal (valToNat h.fst))) := by
            simp only [nextAcc, okStep, okA, restA, hasPrevA, prevA, idxH, ltBound, gtPrev,
              PolyClocked.mkPair_eval, PolyClocked.andB_eval, PolyClocked.cond_eval,
              PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
              PolyClocked.foldAcc_eval, PolyClocked.foldEnv_eval, PolyClocked.const_eval,
              PolyClocked.natLt_eval, PolyClocked.listLenUnary_eval, Val.fst_pair, Val.snd_pair,
              Val.toBool_bit, valToNat_natToVal, valToList_length]
            cases hasP <;> (simp; try congr!)
          rw [hs, ih _ true (valToNat h.fst)]
          cases hasP <;> simp [checkStrictIncBound, Bool.and_assoc]
      have h0 : initVal = .pair (.bit true) (.pair (.bit false) (natToVal 0)) := rfl
      rw [h0, hrec (valToList x.fst) true false 0]; simp)

/-- Exact evaluation lemma for `checkStrictIncPairsProg`. -/
@[simp] theorem checkStrictIncPairsProg_eval (x : Val) :
    checkStrictIncPairsProg.eval x =
      .bit (checkStrictIncBound (valToNat x.snd) none
        ((valToList x.fst).map (fun p => valToNat p.fst))) := rfl

/-- `PolyClocked` indicator-word builder: maps `(mVal, pairList)` to
`wordToVal (indicatorWord (valToNat mVal) ((valToList pairList).map (fun p => valToNat p.fst)))`. -/
def indicatorWordFromPairsProg : PolyClocked :=
  let hasIdx := PolyClocked.comp
    (PolyClocked.listAny (PolyClocked.eqVal
      (PolyClocked.comp PolyClocked.listLenUnary (PolyClocked.comp PolyClocked.fst PolyClocked.fst))
      PolyClocked.snd))
    (PolyClocked.mkPair PolyClocked.snd PolyClocked.fst)
  (PolyClocked.comp (PolyClocked.listMap hasIdx)
    (PolyClocked.mkPair (PolyClocked.comp PolyClocked.natRange PolyClocked.fst)
      PolyClocked.snd)).ofEq
    (fun x => wordToVal (indicatorWord (valToNat x.fst)
      ((valToList x.snd).map (fun p => valToNat p.fst)))) (fun x => by
      simp only [PolyClocked.comp_eval, listMap_eval, PolyClocked.mkPair_eval, natRange_eval,
        PolyClocked.fst_eval, PolyClocked.snd_eval, Val.fst_pair, Val.snd_pair,
        valToList_listToVal, List.map_map, wordToVal, indicatorWord]
      congr 1; apply List.map_congr_left; intro i _
      simp only [Function.comp_apply, hasIdx, PolyClocked.comp_eval, listAny_eval,
        PolyClocked.mkPair_eval, PolyClocked.snd_eval, PolyClocked.fst_eval, Val.fst_pair,
        Val.snd_pair, PolyClocked.eqVal_eval, PolyClocked.listLenUnary_eval, valToList_length]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Val.toBool_bit, decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨p, hp, heq⟩
        exact ⟨p, hp, natToVal_injective heq⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩)

/-- Exact evaluation lemma for `indicatorWordFromPairsProg`. -/
@[simp] theorem indicatorWordFromPairsProg_eval (x : Val) :
    indicatorWordFromPairsProg.eval x =
      wordToVal (indicatorWord (valToNat x.fst)
        ((valToList x.snd).map (fun p => valToNat p.fst))) := rfl

/-- Hemachandra–Wagner census oracle `Census(A)`: given `Val.pair Q tVal`, returns `true` iff at
least `valToNat tVal` queries in `valToList Q` belong to `A`. -/
def censusOracle (A : Val → Bool) : Val → Bool
  | .pair Q tVal => decide (valToNat tVal ≤ ((valToList Q).map A).count true)
  | _ => false

/-- Helper: given a list `qs` and oracle `A`, the strictly-increasing list of all YES indices. -/
def yesIndices (A : Val → Bool) (qs : List Val) : List ℕ :=
  (List.range qs.length).filter (fun i => A (qs.getD i .nil))

/-- `yesIndices A qs` is strictly increasing. -/
theorem yesIndices_pairwise_lt (A : Val → Bool) (qs : List Val) :
    (yesIndices A qs).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- Every element of `yesIndices A qs` is a valid YES index in `qs`. -/
theorem mem_yesIndices {A : Val → Bool} {qs : List Val} {i : ℕ} (hi : i ∈ yesIndices A qs) :
    i < qs.length ∧ A (qs.getD i .nil) = true := by
  simp only [yesIndices, List.mem_filter, List.mem_range] at hi
  exact hi

/-- Exact length of `yesIndices A qs`: equals `(qs.map A).count true`. -/
theorem yesIndices_length (A : Val → Bool) (qs : List Val) :
    (yesIndices A qs).length = (qs.map A).count true := by
  rw [count_map_eq_card_filter]
  have hnd : (yesIndices A qs).Nodup := nodup_of_pairwise_lt (yesIndices_pairwise_lt A qs)
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext i; simp [yesIndices]

/-- Witness-list verification helper in `PolyClocked`: checks that every `(idx, w)` in `wList`
satisfies `w.size ≤ V.cw * (Q[idx].size + 1) ^ V.dw` and `V.verify (Q[idx], w) = true`. -/
def verifyIndexedWitnessesProg (V : NPVerifier) : PolyClocked :=
  let qElem := PolyClocked.comp PolyClocked.listNth
    (PolyClocked.mkPair (PolyClocked.comp PolyClocked.fst PolyClocked.fst) PolyClocked.snd)
  let wElem := PolyClocked.comp PolyClocked.snd PolyClocked.fst
  let checkSz := PolyClocked.comp PolyClocked.natLe
    (PolyClocked.mkPair (PolyClocked.comp PolyClocked.sizeUnary wElem)
      (PolyClocked.comp (PolyClocked.polyBoundUnary V.cw V.dw) qElem))
  let checkOne := PolyClocked.andB checkSz
    (PolyClocked.comp V.verify (PolyClocked.mkPair qElem wElem))
  PolyClocked.listAll checkOne

/-- Exact specification of `verifyIndexedWitnessesProg V` on `(wList, Q)`. -/
theorem verifyIndexedWitnessesProg_iff (V : NPVerifier) (wList Q : Val) :
    (verifyIndexedWitnessesProg V).evalBool (.pair wList Q) = true ↔
      ∀ p ∈ valToList wList,
        p.snd.size ≤ V.cw * (((valToList Q).getD (valToNat p.fst) .nil).size + 1) ^ V.dw ∧
        V.verify.evalBool (.pair ((valToList Q).getD (valToNat p.fst) .nil) p.snd) = true := by
  have hnth : ∀ (i : Val) (q : Val),
      PolyClocked.listNth.eval (.pair i q) = (valToList q).getD (valToNat i) .nil := by
    intro i q
    simp only [PolyClocked.listNth, PolyClocked.comp_eval, PolyClocked.fst_eval,
      PolyClocked.listDropRaw, PolyClocked.of_fold, PolyClocked.id_eval, Val.fst_pair, Val.snd_pair]
    rw [PolyClocked.foldVal_eq_foldl]
    have hfn : (fun a h => (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc).eval
        (.pair h (.pair a q))) = (fun a _ => a.snd) := by
      funext a h; simp
    rw [hfn]
    have hgen : ∀ (l : List Val) (v : Val),
        (l.foldl (fun a _ => a.snd) v).fst = (valToList v).getD l.length .nil := by
      intro l; induction l with
      | nil =>
        intro v; cases v <;> simp [valToList, Val.fst]
      | cons _ t ih =>
        intro v; simp only [List.foldl_cons, List.length_cons]
        rw [ih v.snd]
        cases v with
        | nil => simp [valToList, Val.snd]
        | bit _ => simp [valToList, Val.snd]
        | pair a b => simp [valToList, Val.snd]
    rw [hgen, valToList_length]
  simp only [verifyIndexedWitnessesProg, PolyClocked.evalBool, listAll_eval, Val.fst_pair,
    Val.snd_pair, Val.toBool_bit, List.all_eq_true]
  refine forall₂_congr (fun p _ => ?_)
  simp only [PolyClocked.andB_eval, PolyClocked.comp_eval, PolyClocked.mkPair_eval,
    PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.natLe_eval, PolyClocked.sizeUnary_eval,
    PolyClocked.polyBoundUnary_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit,
    Bool.and_eq_true, valToNat_natToVal, decide_eq_true_eq, hnth]

/-- Helper: building a concrete witness list of `(natToVal i, w_i)` pairs for any list of valid
YES indices `S`, with explicit polynomial size bound. -/
theorem exists_witness_list_for_indices {A : Val → Bool} {V : NPVerifier}
    (hV : ∀ x, A x = true ↔ V.accepts x)
    (Q : Val) (S : List ℕ)
    (hS : ∀ i ∈ S, i < (valToList Q).length ∧ A ((valToList Q).getD i .nil) = true) :
    ∃ W : Val,
      valToNat W = S.length ∧
      ((valToList W).map (fun p => valToNat p.fst)) = S ∧
      (verifyIndexedWitnessesProg V).evalBool (.pair W Q) = true ∧
      W.size ≤ S.length * (2 * Q.size + V.cw * (Q.size + 1) ^ V.dw + 4) + 1 := by
  have hbuild : ∀ (l : List ℕ), (∀ i ∈ l, i < (valToList Q).length ∧ A ((valToList Q).getD i .nil) = true) →
      ∃ wl : List Val,
        wl.length = l.length ∧
        wl.map (fun p => valToNat p.fst) = l ∧
        (∀ p ∈ wl,
          p.snd.size ≤ V.cw * (((valToList Q).getD (valToNat p.fst) .nil).size + 1) ^ V.dw ∧
          V.verify.evalBool (.pair ((valToList Q).getD (valToNat p.fst) .nil) p.snd) = true ∧
          p.size ≤ 2 * Q.size + V.cw * (Q.size + 1) ^ V.dw + 3) := by
    intro l; induction l with
    | nil => intro _; exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
    | cons i t ih =>
      intro hl
      obtain ⟨hlt, hAi⟩ := hl i (List.mem_cons_self ..)
      obtain ⟨w, hwSz, hwAcc⟩ := (hV _).mp hAi
      obtain ⟨wt, hlen, hmap, hall⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem i hj))
      refine ⟨Val.pair (natToVal i) w :: wt, by simp [hlen], by simp [hmap], fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hpt
      · simp only [Val.fst_pair, Val.snd_pair, valToNat_natToVal]
        have hqSz : ((valToList Q).getD i .nil).size ≤ Q.size := by
          have hmem : (valToList Q).getD i .nil ∈ valToList Q := by
            simp [List.getD, hlt]
          exact le_of_lt (size_lt_of_mem_valToList hmem)
        have hiSz : i < Q.size := by
          rw [valToList_length] at hlt; exact lt_trans hlt (valToNat_lt_size Q)
        have hpow : (((valToList Q).getD i .nil).size + 1) ^ V.dw ≤ (Q.size + 1) ^ V.dw :=
          Nat.pow_le_pow_left (by omega) V.dw
        have hwQ : w.size ≤ V.cw * (Q.size + 1) ^ V.dw :=
          le_trans hwSz (Nat.mul_le_mul_left _ hpow)
        exact ⟨hwSz, hwAcc, by simp [Val.size, natToVal_size]; omega⟩
      · exact hall p hpt
  obtain ⟨wl, hlen, hmap, hall⟩ := hbuild S hS
  refine ⟨listToVal wl, ?_, ?_, ?_, ?_⟩
  · rw [← valToList_length, valToList_listToVal, hlen]
  · rw [valToList_listToVal, hmap]
  · rw [verifyIndexedWitnessesProg_iff, valToList_listToVal]
    exact fun p hp => ⟨(hall p hp).1, (hall p hp).2.1⟩
  · have hsz := listToVal_size_le_of_all (fun p hp => (hall p hp).2.2)
    rw [hlen] at hsz; exact hsz

/-- **Census Oracle Membership in `NP` (`inNP_censusOracle`):**
if `A ∈ InNP`, then `censusOracle A ∈ InNP` with an explicit `PolyClocked` verifier. -/
theorem inNP_censusOracle {A : Val → Bool} (hA : InNP A) : InNP (censusOracle A) := by
  rcases hA with ⟨V, hV⟩
  let qArg := PolyClocked.comp PolyClocked.fst PolyClocked.fst
  let tArg := PolyClocked.comp PolyClocked.snd PolyClocked.fst
  let wArg := PolyClocked.snd
  let checkPair := PolyClocked.comp PolyClocked.isPair PolyClocked.fst
  let checkLen := PolyClocked.eqVal (PolyClocked.comp PolyClocked.listLenUnary wArg)
    (PolyClocked.comp PolyClocked.listLenUnary tArg)
  let checkInc := PolyClocked.comp checkStrictIncPairsProg
    (PolyClocked.mkPair wArg (PolyClocked.comp PolyClocked.listLenUnary qArg))
  let checkWit := PolyClocked.comp (verifyIndexedWitnessesProg V)
    (PolyClocked.mkPair wArg qArg)
  let ver := PolyClocked.andB checkPair
    (PolyClocked.andB checkLen (PolyClocked.andB checkInc checkWit))
  refine ⟨⟨ver, V.cw + 8, V.dw + 2⟩, fun x => ?_⟩
  cases x with
  | nil =>
    simp [censusOracle, NPVerifier.accepts, ver, checkPair, PolyClocked.evalBool, Val.isPair]
  | bit b =>
    simp [censusOracle, NPVerifier.accepts, ver, checkPair, PolyClocked.evalBool, Val.isPair]
  | pair Q tVal =>
    simp only [censusOracle, NPVerifier.accepts, decide_eq_true_eq]
    constructor
    · intro hle
      let S := (yesIndices A (valToList Q)).take (valToNat tVal)
      have hSlen : S.length = valToNat tVal := by
        simp [S, yesIndices_length, Nat.min_eq_left hle]
      have hSinc : S.Pairwise (· < ·) := (yesIndices_pairwise_lt A (valToList Q)).take
      have hSyes : ∀ i ∈ S, i < (valToList Q).length ∧ A ((valToList Q).getD i .nil) = true :=
        fun i hi => mem_yesIndices (List.mem_of_mem_take hi)
      obtain ⟨W, hWlen, hWmap, hWver, hWsz⟩ := exists_witness_list_for_indices hV Q S hSyes
      refine ⟨W, ?_, ?_⟩
      · have hQsz : Q.size ≤ (Val.pair Q tVal).size := by simp [Val.size]; omega
        have htSz : valToNat tVal ≤ (Val.pair Q tVal).size := by
          have := valToNat_lt_size tVal; simp [Val.size]; omega
        set N := (Val.pair Q tVal).size + 1
        have hN : 1 ≤ N := by omega
        have h1 : S.length ≤ N := by rw [hSlen]; omega
        have h2 : 2 * Q.size + V.cw * (Q.size + 1) ^ V.dw + 4 ≤
            (V.cw + 6) * N ^ (V.dw + 1) := by
          have hpow : (Q.size + 1) ^ V.dw ≤ N ^ (V.dw + 1) :=
            le_trans (Nat.pow_le_pow_left (by omega) V.dw) (pow_le_pow_of_le hN (by omega))
          have hNpow : N ≤ N ^ (V.dw + 1) := by
            simpa [pow_one] using pow_le_pow_of_le hN (by omega : 1 ≤ V.dw + 1)
          have h1pow : 1 ≤ N ^ (V.dw + 1) := Nat.one_le_pow _ N hN
          have hmul : V.cw * (Q.size + 1) ^ V.dw ≤ V.cw * N ^ (V.dw + 1) :=
            Nat.mul_le_mul_left _ hpow
          have hexp : (V.cw + 6) * N ^ (V.dw + 1) =
              V.cw * N ^ (V.dw + 1) + 6 * N ^ (V.dw + 1) := by ring
          omega
        have hprod : S.length * (2 * Q.size + V.cw * (Q.size + 1) ^ V.dw + 4) ≤
            (V.cw + 6) * N ^ (V.dw + 2) := by
          calc
            S.length * (2 * Q.size + V.cw * (Q.size + 1) ^ V.dw + 4)
                ≤ N * ((V.cw + 6) * N ^ (V.dw + 1)) := Nat.mul_le_mul h1 h2
            _ = (V.cw + 6) * N ^ (V.dw + 2) := by rw [pow_succ]; ring
        have h1pow2 : 1 ≤ N ^ (V.dw + 2) := Nat.one_le_pow _ N hN
        have hexp2 : (V.cw + 8) * N ^ (V.dw + 2) =
            (V.cw + 6) * N ^ (V.dw + 2) + 2 * N ^ (V.dw + 2) := by ring
        omega
      · simp only [ver, checkPair, checkLen, checkInc, checkWit, qArg, tArg, wArg,
          PolyClocked.evalBool, PolyClocked.andB_eval, PolyClocked.comp_eval,
          PolyClocked.isPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
          PolyClocked.eqVal_eval, PolyClocked.listLenUnary_eval, PolyClocked.mkPair_eval,
          checkStrictIncPairsProg_eval, Val.fst_pair, Val.snd_pair, Val.isPair, Val.toBool_bit,
          Bool.and_eq_true, valToList_length, valToNat_natToVal, decide_eq_true_eq, true_and]
        refine ⟨?_, ?_, ?_⟩
        · rw [hWlen, hSlen]
        · rw [hWmap, checkStrictIncBound_iff]
          exact ⟨hSinc, fun i hi => by simpa [valToList_length] using (hSyes i hi).1⟩
        · exact hWver
    · rintro ⟨W, _, hAcc⟩
      simp only [ver, checkPair, checkLen, checkInc, checkWit, qArg, tArg, wArg,
        PolyClocked.evalBool, PolyClocked.andB_eval, PolyClocked.comp_eval,
        PolyClocked.isPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
        PolyClocked.eqVal_eval, PolyClocked.listLenUnary_eval, PolyClocked.mkPair_eval,
        checkStrictIncPairsProg_eval, Val.fst_pair, Val.snd_pair, Val.isPair, Val.toBool_bit,
        Bool.and_eq_true, valToList_length, valToNat_natToVal, decide_eq_true_eq, true_and] at hAcc
      rcases hAcc with ⟨hLenEq, hIncB, hWit⟩
      have hLen : (valToList W).length = valToNat tVal := by
        rw [valToList_length]; exact natToVal_injective hLenEq
      let S := (valToList W).map (fun p => valToNat p.fst)
      have hIncSpec := (checkStrictIncBound_iff (valToList Q).length S).mp (by
        simpa [S, valToList_length] using hIncB)
      have hWitSpec := (verifyIndexedWitnessesProg_iff V W Q).mp hWit
      have hYes : ∀ i ∈ S, i < (valToList Q).length ∧ A ((valToList Q).getD i .nil) = true := by
        intro i hi
        refine ⟨hIncSpec.2 i hi, ?_⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
        obtain ⟨hwSz, hwAcc⟩ := hWitSpec p hp
        exact (hV _).mpr ⟨p.snd, hwSz, hwAcc⟩
      have hCard := length_le_count_of_strictInc hIncSpec.1 hYes
      simpa [S, hLen] using hCard

/-- Final verification oracle `Final(M, A)` for Hemachandra–Wagner census binary search:
on `Val.pair x cVal`, returns `true` iff there exists a strictly-increasing list `S` of
`valToNat cVal` YES indices of `M.queries x` whose indicator bit-vector causes `M.post` to accept. -/
noncomputable def finalOracle (M : ParallelQueryMachine) (A : Val → Bool) : Val → Bool
  | .pair x cVal =>
    @decide (∃ S : List ℕ, S.Pairwise (· < ·) ∧
      (∀ i ∈ S, i < (M.queries x).length ∧ A ((M.queries x).getD i .nil) = true) ∧
      S.length = valToNat cVal ∧
      M.post.evalBool (.pair x (wordToVal (indicatorWord (M.queries x).length S))) = true)
      (Classical.propDecidable _)
  | _ => false

/-- **Final Oracle Exactness at the True Census Count (`finalOracle_eq_eval_at_census`):**
when `c* = ((M.queries x).map A).count true`, `finalOracle M A (x, c*) = M.eval A x`. -/
theorem finalOracle_eq_eval_at_census (M : ParallelQueryMachine) (A : Val → Bool) (x : Val) :
    finalOracle M A (.pair x (natToVal (((M.queries x).map A).count true))) = M.eval A x := by
  apply Bool.eq_iff_iff.mpr
  simp only [finalOracle, decide_eq_true_eq, valToNat_natToVal]
  constructor
  · rintro ⟨S, hInc, hYes, hLen, hPost⟩
    have hVec := indicatorWord_eq_of_same_count hInc hYes hLen
    rw [hVec] at hPost
    exact hPost
  · intro hEval
    refine ⟨yesIndices A (M.queries x), yesIndices_pairwise_lt A (M.queries x),
      fun i hi => mem_yesIndices hi, yesIndices_length A (M.queries x), ?_⟩
    have hVec := indicatorWord_eq_of_same_count (yesIndices_pairwise_lt A (M.queries x))
      (fun i hi => mem_yesIndices hi) (yesIndices_length A (M.queries x))
    rw [hVec]
    exact hEval

/-- **Final Verification Oracle Membership in `NP` (`inNP_finalOracle`):**
if `A ∈ InNP`, then `finalOracle M A ∈ InNP` with an explicit `PolyClocked` verifier. -/
theorem inNP_finalOracle (M : ParallelQueryMachine) {A : Val → Bool} (hA : InNP A) :
    InNP (finalOracle M A) := by
  rcases hA with ⟨V, hV⟩
  let xArg := PolyClocked.comp PolyClocked.fst PolyClocked.fst
  let cArg := PolyClocked.comp PolyClocked.snd PolyClocked.fst
  let wArg := PolyClocked.snd
  let qArg := PolyClocked.comp M.genQueries xArg
  let mArg := PolyClocked.comp PolyClocked.listLenUnary qArg
  let checkPair := PolyClocked.comp PolyClocked.isPair PolyClocked.fst
  let checkLen := PolyClocked.eqVal (PolyClocked.comp PolyClocked.listLenUnary wArg)
    (PolyClocked.comp PolyClocked.listLenUnary cArg)
  let checkInc := PolyClocked.comp checkStrictIncPairsProg (PolyClocked.mkPair wArg mArg)
  let checkWit := PolyClocked.comp (verifyIndexedWitnessesProg V) (PolyClocked.mkPair wArg qArg)
  let vecArg := PolyClocked.comp indicatorWordFromPairsProg (PolyClocked.mkPair mArg wArg)
  let checkPost := PolyClocked.comp M.post (PolyClocked.mkPair xArg vecArg)
  let ver := PolyClocked.andB checkPair
    (PolyClocked.andB checkLen
      (PolyClocked.andB checkInc (PolyClocked.andB checkWit checkPost)))
  let cQ := M.genQueries.c + 1
  let dQ := max M.genQueries.d 1
  let cW := cQ * (2 * cQ + V.cw * (cQ + 1) ^ V.dw + 5) + 1
  let dW := dQ + dQ * max V.dw 1
  refine ⟨⟨ver, cW, dW⟩, fun inp => ?_⟩
  cases inp with
  | nil =>
    simp [finalOracle, NPVerifier.accepts, ver, checkPair, PolyClocked.evalBool, Val.isPair]
  | bit b =>
    simp [finalOracle, NPVerifier.accepts, ver, checkPair, PolyClocked.evalBool, Val.isPair]
  | pair x cVal =>
    simp only [finalOracle, NPVerifier.accepts, decide_eq_true_eq]
    constructor
    · rintro ⟨S, hInc, hYes, hLen, hPost⟩
      obtain ⟨W, hWlen, hWmap, hWver, hWsz⟩ :=
        exists_witness_list_for_indices hV (M.genQueries.eval x) S hYes
      refine ⟨W, ?_, ?_⟩
      · let N := (Val.pair x cVal).size + 1
        have hN : 1 ≤ N := by omega
        have hxN : x.size + 1 ≤ N := by dsimp only [N]; simp [Val.size]; omega
        have hQsz : (M.genQueries.eval x).size ≤ cQ * N ^ dQ := by
          have h1 := M.genQueries.eval_size_le x
          exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxN dQ))
        have hSlen_le : S.length ≤ cQ * N ^ dQ := by
          have h1 : S.length ≤ (M.queries x).length :=
            le_trans (length_le_count_of_strictInc hInc hYes) (by
              have := List.count_le_length (a := true) (l := (M.queries x).map A)
              simpa using this)
          have h2 := M.queries_length_le x
          exact le_trans (le_trans h1 h2) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxN dQ))
        have hQpow : ((M.genQueries.eval x).size + 1) ^ V.dw ≤
            (cQ + 1) ^ V.dw * N ^ (dQ * max V.dw 1) := by
          calc
            ((M.genQueries.eval x).size + 1) ^ V.dw
                ≤ (cQ * N ^ dQ + 1) ^ V.dw := Nat.pow_le_pow_left (by omega) V.dw
            _ ≤ (cQ + 1) ^ V.dw * N ^ (dQ * V.dw) := poly_comp_pow_le hN
            _ ≤ (cQ + 1) ^ V.dw * N ^ (dQ * max V.dw 1) :=
                Nat.mul_le_mul_left _ (pow_le_pow_of_le hN
                  (Nat.mul_le_mul_left dQ (le_max_left _ _)))
        have h1ND : 1 ≤ N ^ (dQ * max V.dw 1) := Nat.one_le_pow _ N hN
        have hNdQ : N ^ dQ ≤ N ^ (dQ * max V.dw 1) :=
          pow_le_pow_of_le hN (Nat.le_mul_of_pos_right dQ (by omega))
        have hfactor : 2 * (M.genQueries.eval x).size +
            V.cw * ((M.genQueries.eval x).size + 1) ^ V.dw + 4 ≤
            (2 * cQ + V.cw * (cQ + 1) ^ V.dw + 5) * N ^ (dQ * max V.dw 1) := by
          have h2Q : 2 * (M.genQueries.eval x).size ≤ 2 * cQ * N ^ (dQ * max V.dw 1) := by
            have := Nat.mul_le_mul_left 2 hQsz
            have := Nat.mul_le_mul_left (2 * cQ) hNdQ
            linarith
          have hVterm : V.cw * ((M.genQueries.eval x).size + 1) ^ V.dw ≤
              V.cw * (cQ + 1) ^ V.dw * N ^ (dQ * max V.dw 1) := by
            have := Nat.mul_le_mul_left V.cw hQpow; linarith
          have hexp : (2 * cQ + V.cw * (cQ + 1) ^ V.dw + 5) * N ^ (dQ * max V.dw 1) =
              2 * cQ * N ^ (dQ * max V.dw 1) + V.cw * (cQ + 1) ^ V.dw * N ^ (dQ * max V.dw 1) +
              5 * N ^ (dQ * max V.dw 1) := by ring
          omega
        have hprod : S.length * (2 * (M.genQueries.eval x).size +
            V.cw * ((M.genQueries.eval x).size + 1) ^ V.dw + 4) ≤
            cQ * (2 * cQ + V.cw * (cQ + 1) ^ V.dw + 5) * N ^ dW := by
          calc
            S.length * (2 * (M.genQueries.eval x).size +
                V.cw * ((M.genQueries.eval x).size + 1) ^ V.dw + 4)
                ≤ (cQ * N ^ dQ) * ((2 * cQ + V.cw * (cQ + 1) ^ V.dw + 5) * N ^ (dQ * max V.dw 1)) :=
                  Nat.mul_le_mul hSlen_le hfactor
            _ = cQ * (2 * cQ + V.cw * (cQ + 1) ^ V.dw + 5) * N ^ dW := by
                  dsimp only [dW]; rw [pow_add]; ring
        have h1W : 1 ≤ N ^ dW := Nat.one_le_pow dW N hN
        have hcWexp : cW * N ^ dW =
            cQ * (2 * cQ + V.cw * (cQ + 1) ^ V.dw + 5) * N ^ dW + N ^ dW := by
          dsimp only [cW]; ring
        dsimp only [N] at hcWexp h1W hprod
        omega
      · simp only [ver, checkPair, checkLen, checkInc, checkWit, checkPost, vecArg, mArg, qArg,
          xArg, cArg, wArg, PolyClocked.evalBool, PolyClocked.andB_eval, PolyClocked.comp_eval,
          PolyClocked.isPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
          PolyClocked.eqVal_eval, PolyClocked.listLenUnary_eval, PolyClocked.mkPair_eval,
          checkStrictIncPairsProg_eval, indicatorWordFromPairsProg_eval, Val.fst_pair,
          Val.snd_pair, Val.isPair, Val.toBool_bit, Bool.and_eq_true, valToList_length,
          valToNat_natToVal, decide_eq_true_eq, true_and]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hWlen, hLen]
        · rw [hWmap, checkStrictIncBound_iff]
          exact ⟨hInc, fun i hi => by
            simpa [ParallelQueryMachine.queries, valToList_length] using (hYes i hi).1⟩
        · exact hWver
        · rw [hWmap]
          simpa [PolyClocked.evalBool, ParallelQueryMachine.queries, valToList_length] using hPost
    · rintro ⟨W, _, hAcc⟩
      simp only [ver, checkPair, checkLen, checkInc, checkWit, checkPost, vecArg, mArg, qArg,
        xArg, cArg, wArg, PolyClocked.evalBool, PolyClocked.andB_eval, PolyClocked.comp_eval,
        PolyClocked.isPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
        PolyClocked.eqVal_eval, PolyClocked.listLenUnary_eval, PolyClocked.mkPair_eval,
        checkStrictIncPairsProg_eval, indicatorWordFromPairsProg_eval, Val.fst_pair,
        Val.snd_pair, Val.isPair, Val.toBool_bit, Bool.and_eq_true, valToList_length,
        valToNat_natToVal, decide_eq_true_eq, true_and] at hAcc
      rcases hAcc with ⟨hLenEq, hIncB, hWit, hPost⟩
      let S := (valToList W).map (fun p => valToNat p.fst)
      have hIncSpec := (checkStrictIncBound_iff (M.queries x).length S).mp (by
        simpa [ParallelQueryMachine.queries, valToList_length] using hIncB)
      have hWitSpec := (verifyIndexedWitnessesProg_iff V W (M.genQueries.eval x)).mp hWit
      refine ⟨S, hIncSpec.1, ?_, ?_, ?_⟩
      · intro i hi
        refine ⟨hIncSpec.2 i hi, ?_⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
        obtain ⟨hwSz, hwAcc⟩ := hWitSpec p hp
        exact (hV _).mpr ⟨p.snd, hwSz, hwAcc⟩
      · simp only [S, List.length_map, valToList_length]
        exact natToVal_injective hLenEq
      · simpa [PolyClocked.evalBool, ParallelQueryMachine.queries, valToList_length, S] using hPost

/-- Logarithmic bound for `Nat.clog 2` of a polynomial:
`Nat.clog 2 (c * (n + 1) ^ d + 1) + 1 ≤ (d + c + 3) * Nat.clog 2 (n + 2) + (d + c + 3)`. -/
theorem clog2_poly_le_linear_clog2 (c d n : ℕ) :
    Nat.clog 2 (c * (n + 1) ^ d + 1) + 1 ≤
      (d + c + 3) * Nat.clog 2 (n + 2) + (d + c + 3) := by
  have hL : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by omega : 1 < 2) (n + 2)
  have h1 : c + 1 ≤ 2 ^ (c + 1) := by
    have := Nat.lt_two_pow_self (n := c + 1); omega
  have hbound : c * (n + 1) ^ d + 1 ≤ 2 ^ (d * Nat.clog 2 (n + 2) + (c + 1)) := by
    have hpow1 : (n + 1) ^ d ≤ (2 ^ Nat.clog 2 (n + 2)) ^ d :=
      Nat.pow_le_pow_left (by omega) d
    have hpow2 : (2 ^ Nat.clog 2 (n + 2)) ^ d = 2 ^ (d * Nat.clog 2 (n + 2)) := by
      rw [← pow_mul, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (d * Nat.clog 2 (n + 2)) := Nat.one_le_pow _ 2 (by omega)
    calc
      c * (n + 1) ^ d + 1 ≤ c * 2 ^ (d * Nat.clog 2 (n + 2)) + 2 ^ (d * Nat.clog 2 (n + 2)) := by
        rw [← hpow2]; exact Nat.add_le_add (Nat.mul_le_mul_left c hpow1) (hpow2.symm ▸ hpos)
      _ = (c + 1) * 2 ^ (d * Nat.clog 2 (n + 2)) := by ring
      _ ≤ 2 ^ (c + 1) * 2 ^ (d * Nat.clog 2 (n + 2)) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (d * Nat.clog 2 (n + 2) + (c + 1)) := by rw [pow_add]; ring
  have hclog : Nat.clog 2 (c * (n + 1) ^ d + 1) ≤ d * Nat.clog 2 (n + 2) + (c + 1) :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hbound
  have hmul : d * Nat.clog 2 (n + 2) ≤ (d + c + 3) * Nat.clog 2 (n + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Helper: adaptive binary-search transcript of length `j ≤ steps` tracks `censusBinarySearch`. -/
theorem binSearchState_runSteps_eq (oracle : ℕ → Bool) (lo hi : ℕ) :
    ∀ (steps : ℕ) (run : ℕ → Word),
      run 0 = [] →
      (∀ j : ℕ, j < steps →
        let p := binSearchState lo hi (run j)
        run (j + 1) = run j ++ [oracle ((p.1 + p.2) / 2)]) →
      (binSearchState lo hi (run steps)).1 = censusBinarySearch oracle lo hi steps := by
  intro steps; induction steps generalizing lo hi with
  | zero =>
    intro run h0 _; rw [h0]; rfl
  | succ steps ih =>
    intro run h0 hstep
    have h1 : run 1 = [oracle ((lo + hi) / 2)] := by
      simpa [h0, binSearchState] using hstep 0 (by omega)
    let run' : ℕ → Word := fun j => (run (j + 1)).tail
    have hrun' : ∀ j : ℕ, j ≤ steps → run (j + 1) = oracle ((lo + hi) / 2) :: run' j := by
      intro j hj
      induction j with
      | zero => simp [run', h1]
      | succ j ihj =>
        have hprev := ihj (by omega)
        have hnxt := hstep (j + 1) (by omega)
        simp only [run'] at hprev ⊢
        rw [hnxt, hprev, List.cons_append, List.tail_cons]
    have h0' : run' 0 = [] := by simp [run', h1]
    set mid := (lo + hi) / 2
    simp only [censusBinarySearch]
    cases hb : oracle mid with
    | true =>
      simp only [↓reduceIte]
      have hst : ∀ j : ℕ, j < steps →
          let p := binSearchState mid hi (run' j)
          run' (j + 1) = run' j ++ [oracle ((p.1 + p.2) / 2)] := by
        intro j hj
        have hnxt := hstep (j + 1) (by omega)
        have hprev := hrun' j (by omega)
        have hnext := hrun' (j + 1) (by omega)
        rw [hprev] at hnxt
        simp only [binSearchState, mid, hb, ↓reduceIte, List.cons_append] at hnxt
        rw [hnxt] at hnext
        exact (List.cons.inj hnext).2.symm
      rw [hrun' steps le_rfl]
      simp only [binSearchState, mid, hb, ↓reduceIte]
      exact ih mid hi run' h0' hst
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hst : ∀ j : ℕ, j < steps →
          let p := binSearchState lo mid (run' j)
          run' (j + 1) = run' j ++ [oracle ((p.1 + p.2) / 2)] := by
        intro j hj
        have hnxt := hstep (j + 1) (by omega)
        have hprev := hrun' j (by omega)
        have hnext := hrun' (j + 1) (by omega)
        rw [hprev] at hnxt
        simp only [binSearchState, mid, hb, Bool.false_eq_true, ↓reduceIte,
          List.cons_append] at hnxt
        rw [hnxt] at hnext
        exact (List.cons.inj hnext).2.symm
      rw [hrun' steps le_rfl]
      simp only [binSearchState, mid, hb, Bool.false_eq_true, ↓reduceIte]
      exact ih lo mid run' h0' hst

/-- **Flagship Direction 2 (`parallel_subset_adaptiveLog` — Hemachandra–Wagner Census Binary
Search):** `P^{NP_{||}} ⊆ P^{NP[O(log n)]}` using `⌈log₂(m + 1)⌉` adaptive census queries plus
one final verification query to the combined `NP` oracle `censusOracle A ⊕ finalOracle M A`. -/
theorem parallel_subset_adaptiveLog {L : Val → Bool} (hL : InPParallelNP L) : InPLogNP L := by
  rcases hL with ⟨A, hA, M, hM⟩
  let mProg := PolyClocked.comp PolyClocked.listLenUnary M.genQueries
  let stepsProg := PolyClocked.comp PolyClocked.natClog2 (PolyClocked.natSucc mProg)
  let boundProg := PolyClocked.natSucc stepsProg
  let xArg := PolyClocked.fst
  let histArg := PolyClocked.snd
  let qArg := PolyClocked.comp M.genQueries xArg
  let mArg := PolyClocked.comp PolyClocked.listLenUnary qArg
  let stepsArg := PolyClocked.comp PolyClocked.natClog2 (PolyClocked.natSucc mArg)
  let bsState := PolyClocked.comp binSearchStateProg
    (PolyClocked.mkPair histArg (PolyClocked.mkPair (PolyClocked.const .nil)
      (PolyClocked.natSucc mArg)))
  let loArg := PolyClocked.comp PolyClocked.fst bsState
  let hiArg := PolyClocked.comp PolyClocked.snd bsState
  let midArg := PolyClocked.comp PolyClocked.natHalf
    (PolyClocked.comp PolyClocked.natAdd (PolyClocked.mkPair loArg hiArg))
  let censusQ := PolyClocked.mkPair (PolyClocked.const (.bit false))
    (PolyClocked.mkPair qArg midArg)
  let finalQ := PolyClocked.mkPair (PolyClocked.const (.bit true))
    (PolyClocked.mkPair xArg loArg)
  let inSearch := PolyClocked.comp PolyClocked.natLt
    (PolyClocked.mkPair (PolyClocked.comp PolyClocked.listLenUnary histArg) stepsArg)
  let nextQ := PolyClocked.cond inSearch censusQ finalQ
  let finishProg := PolyClocked.comp PolyClocked.fst (PolyClocked.comp PolyClocked.listRev histArg)
  let AM : AdaptiveQueryMachine := ⟨boundProg, nextQ, finishProg⟩
  let cQ := M.genQueries.c + 1
  let dQ := max M.genQueries.d 1
  refine ⟨dQ + cQ + 3, disjointUnion (censusOracle A) (finalOracle M A),
    inNP_disjointUnion (inNP_censusOracle hA) (inNP_finalOracle M hA), AM, ?_, ?_⟩
  · intro x
    have hnum : AM.numQueries x = Nat.clog 2 ((M.queries x).length + 1) + 1 := by
      simp [AM, AdaptiveQueryMachine.numQueries, boundProg, stepsProg, mProg,
        ParallelQueryMachine.queries, valToList_length, valToNat]
    rw [hnum]
    have hml : (M.queries x).length ≤ cQ * (x.size + 1) ^ dQ := M.queries_length_le x
    have hmono : Nat.clog 2 ((M.queries x).length + 1) ≤
        Nat.clog 2 (cQ * (x.size + 1) ^ dQ + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have hlog := clog2_poly_le_linear_clog2 cQ dQ x.size
    dsimp only; omega
  · intro x
    let m := (M.queries x).length
    let steps := Nat.clog 2 (m + 1)
    let cStar := ((M.queries x).map A).count true
    let oracle : ℕ → Bool := fun t => decide (t ≤ cStar)
    let comb := disjointUnion (censusOracle A) (finalOracle M A)
    have hm_eq : valToNat (M.genQueries.eval x) = m := by
      rw [← valToList_length]; rfl
    have hnum : AM.numQueries x = steps + 1 := by
      simp [AM, AdaptiveQueryMachine.numQueries, boundProg, stepsProg, mProg, steps, m,
        ParallelQueryMachine.queries, valToList_length, valToNat]
    have hstep : ∀ j : ℕ, j < steps →
        let p := binSearchState 0 (m + 1) (AM.runSteps comb x j)
        AM.runSteps comb x (j + 1) = AM.runSteps comb x j ++ [oracle ((p.1 + p.2) / 2)] := by
      intro j hj
      simp only [AdaptiveQueryMachine.runSteps]
      congr 1; congr 1
      have hlen : (AM.runSteps comb x j).length = j := AM.runSteps_length comb x j
      have hin : inSearch.eval (.pair x (wordToVal (AM.runSteps comb x j))) = .bit true := by
        simp [inSearch, xArg, histArg, stepsArg, mArg, qArg, wordToVal, valToList_length,
          hm_eq, steps, hlen, hj, valToNat]
      have hq : AM.nextQuery.eval (.pair x (wordToVal (AM.runSteps comb x j))) =
          .pair (.bit false) (.pair (M.genQueries.eval x)
            (natToVal (((binSearchState 0 (m + 1) (AM.runSteps comb x j)).1 +
              (binSearchState 0 (m + 1) (AM.runSteps comb x j)).2) / 2))) := by
        simp only [AM, nextQ, PolyClocked.cond_eval, hin, Val.toBool_bit, ↓reduceIte,
          censusQ, qArg, midArg, loArg, hiArg, bsState, histArg, mArg, xArg,
          PolyClocked.mkPair_eval, PolyClocked.const_eval, PolyClocked.comp_eval,
          PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.natHalf_eval, natAdd_eval,
          binSearchStateProg_eval, PolyClocked.listLenUnary_eval, PolyClocked.natSucc_eval,
          Val.fst_pair, Val.snd_pair, valToWord_wordToVal, valToNat, valToNat_natToVal,
          valToList_length, hm_eq]
      rw [hq]
      simp [comb, disjointUnion, censusOracle, oracle, cStar, ParallelQueryMachine.queries]
      rfl
    have hlo : (binSearchState 0 (m + 1) (AM.runSteps comb x steps)).1 = cStar := by
      rw [binSearchState_runSteps_eq oracle 0 (m + 1) steps (AM.runSteps comb x) rfl hstep]
      have hcLe : cStar ≤ m := by
        have := List.count_le_length (a := true) (l := (M.queries x).map A)
        simpa [cStar, m] using this
      exact censusBinarySearch_exact_count hcLe
    have hfinIn : inSearch.eval (.pair x (wordToVal (AM.runSteps comb x steps))) = .bit false := by
      simp [inSearch, xArg, histArg, stepsArg, mArg, qArg, wordToVal, valToList_length,
        hm_eq, steps, valToNat]
    have hfinQ : AM.nextQuery.eval (.pair x (wordToVal (AM.runSteps comb x steps))) =
        .pair (.bit true) (.pair x (natToVal cStar)) := by
      simp only [AM, nextQ, PolyClocked.cond_eval, hfinIn, Val.toBool_bit, Bool.false_eq_true,
        ↓reduceIte, finalQ, xArg, loArg, bsState, histArg, mArg, qArg, PolyClocked.mkPair_eval,
        PolyClocked.const_eval, PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
        binSearchStateProg_eval, PolyClocked.listLenUnary_eval, PolyClocked.natSucc_eval,
        Val.fst_pair, Val.snd_pair, valToWord_wordToVal, valToNat, valToNat_natToVal,
        valToList_length, hm_eq, hlo]
    have hlast : AM.runSteps comb x (steps + 1) =
        AM.runSteps comb x steps ++ [M.eval A x] := by
      simp only [AdaptiveQueryMachine.runSteps, hfinQ, comb, disjointUnion]
      rw [finalOracle_eq_eval_at_census M A x]
    rw [AdaptiveQueryMachine.eval, hnum, hlast]
    simp only [AM, finishProg, histArg, PolyClocked.evalBool,
      PolyClocked.comp_eval, PolyClocked.fst_eval, listRev_eval, PolyClocked.snd_eval,
      Val.snd_pair, wordToVal, valToList_listToVal, List.map_append, List.map_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append, listToVal,
      Val.fst_pair, Val.toBool_bit]
    exact hM x

/-! ## Section 4: Alternating Mind-Change Chains, `BH_{poly}`, `OddMax(NP)`, and Four-Way Collapse

Every parallel `NP` computation `M^A(x)` with `m` queries `q_1, ..., q_m` has a canonical
alternating mind-change count `mc(x) ∈ {0, ..., m}`: the maximum length `r` of a strictly
increasing chain of bit-vectors `0^m = v_0 ⊂ v_1 ⊂ ⋯ ⊂ v_r ⊆ y_A(x)` along which `M.post(x, ·)`
flips its truth value at every step.

1. `M^A(x) = xor (M.post(x, 0^m)) (mc(x) % 2 == 1)`.
2. Testing `mc(x) ≥ t` (`mindChangeOracle M A`) lies in `NP`, because a polynomial-size witness
   provides the chain `(v_0, ..., v_t)` together with `A`-witnesses for the `1`-bits of `v_t`.
3. Shifting by `1` when `M.post(x, 0^m) = true` yields a downward-monotone `NP` predicate
   `shiftedMindChangeOracle M A` whose `altDiff` and `oddMax` both equal `M^A(x)`.
4. Conversely, `OddMax(NP)` is simulated in one parallel round of `NP` queries via `oddMaxWordProg`,
   closing Wagner's (1987) four-way collapse `P^{NP_{||}} = P^{NP[O(log n)]} = BH_{poly} = OddMax(NP)`.
-/

/-- Coordinatewise inclusion `u ⊆ v` between equal-length Boolean answer vectors. -/
def bitVecSub (u v : List Bool) : Prop :=
  u.length = v.length ∧ ∀ i : ℕ, i < u.length → u.getD i false = true → v.getD i false = true

/-- Strict coordinatewise inclusion `u ⊂ v` between equal-length Boolean answer vectors. -/
def bitVecStrictSub (u v : List Bool) : Prop :=
  bitVecSub u v ∧ u ≠ v

/-- Reflexivity of `bitVecSub`. -/
theorem bitVecSub_refl (u : List Bool) : bitVecSub u u :=
  ⟨rfl, fun _ _ h => h⟩

/-- Transitivity of `bitVecSub`. -/
theorem bitVecSub_trans {u v w : List Bool} (h1 : bitVecSub u v) (h2 : bitVecSub v w) :
    bitVecSub u w :=
  ⟨h1.1.trans h2.1, fun i hi hu => h2.2 i (h1.1 ▸ hi) (h1.2 i hi hu)⟩

/-- All-`false` vector is below any same-length bit-vector. -/
theorem bitVecSub_replicate_false (v : List Bool) :
    bitVecSub (List.replicate v.length false) v := by
  refine ⟨List.length_replicate, fun i hi h => ?_⟩
  have hi' : i < v.length := by simpa using hi
  simp [List.getD, hi'] at h

/-- Helper: Hamming weight `u.count true` equals the cardinality of the `Finset` of `true` indices. -/
theorem count_true_eq_card_filter (u : List Bool) :
    u.count true = ((Finset.range u.length).filter (fun i => u.getD i false = true)).card := by
  induction u with
  | nil => simp
  | cons b t ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    have hsplit : ((Finset.range (t.length + 1)).filter
        (fun i => (b :: t).getD i false = true)).card =
        (if b = true then 1 else 0) +
        ((Finset.range t.length).filter (fun i => t.getD i false = true)).card := by
      have himg : (Finset.range (t.length + 1)).filter (fun i => (b :: t).getD i false = true) =
          (if b = true then {0} else ∅) ∪
          ((Finset.range t.length).filter (fun i => t.getD i false = true)).image (· + 1) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        cases i with
        | zero =>
          cases b <;> simp [List.getD]
        | succ j =>
          cases b <;> simp [List.getD]
      rw [himg, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Nat.succ_injective]
      · cases b <;> simp
      · cases b <;> simp
    rw [hsplit, ih]
    cases b <;> simp [Nat.add_comm]

/-- Monotonicity of Hamming weight under `bitVecSub`. -/
theorem count_true_le_of_bitVecSub {u v : List Bool} (h : bitVecSub u v) :
    u.count true ≤ v.count true := by
  rw [count_true_eq_card_filter, count_true_eq_card_filter]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨h.1 ▸ hi.1, h.2 i hi.1 hi.2⟩

/-- Strict monotonicity of Hamming weight under `bitVecStrictSub`. -/
theorem count_true_lt_of_bitVecStrictSub {u v : List Bool} (h : bitVecStrictSub u v) :
    u.count true < v.count true := by
  rw [count_true_eq_card_filter, count_true_eq_card_filter]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨h.1.1 ▸ hi.1, h.1.2 i hi.1 hi.2⟩
  · intro heq
    apply h.2
    apply List.ext_getElem h.1.1
    intro i hi1 hi2
    have hmem : i ∈ (Finset.range u.length).filter (fun j => u.getD j false = true) ↔
        i ∈ (Finset.range v.length).filter (fun j => v.getD j false = true) := by
      rw [heq]
    simp only [Finset.mem_filter, Finset.mem_range, hi1, hi2, true_and] at hmem
    simp only [List.getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
      Option.getD_some] at hmem
    exact Bool.eq_iff_iff.mpr hmem

/-- `IsAltChain f y chain`: `chain` is a nonempty strictly increasing chain of bit-vectors of
length `y.length`, starting at `0^{|y|}`, bounded above by `y`, such that `f` flips at every step. -/
def IsAltChain (f : List Bool → Bool) (y : List Bool) (chain : List (List Bool)) : Prop :=
  1 ≤ chain.length ∧
  chain.headD [] = List.replicate y.length false ∧
  (∀ u ∈ chain, bitVecSub u y) ∧
  (∀ i : ℕ, i + 1 < chain.length →
    bitVecStrictSub (chain.getD i []) (chain.getD (i + 1) []) ∧
    f (chain.getD i []) ≠ f (chain.getD (i + 1) []))

/-- Trivial zero-mind-change chain `[0^{|y|}]` always satisfies `IsAltChain`. -/
theorem isAltChain_singleton (f : List Bool → Bool) (y : List Bool) :
    IsAltChain f y [List.replicate y.length false] := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact bitVecSub_replicate_false y
  · intro i hi; simp at hi

/-- Along any alternating chain, index `k` has Hamming weight at least `k`. -/
theorem altChain_index_le_count {f : List Bool → Bool} {y : List Bool} {chain : List (List Bool)}
    (hc : IsAltChain f y chain) :
    ∀ k : ℕ, k < chain.length → k ≤ (chain.getD k []).count true := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hstep := (hc.2.2.2 k hk).1
    have hlt := count_true_lt_of_bitVecStrictSub hstep
    omega

/-- Any alternating chain bounded by `y` has at most `y.count true` (hence `y.length`) mind-changes. -/
theorem altChain_length_le_count {f : List Bool → Bool} {y : List Bool} {chain : List (List Bool)}
    (hc : IsAltChain f y chain) :
    chain.length - 1 ≤ y.count true := by
  have hpos := hc.1
  have hlast_lt : chain.length - 1 < chain.length := by omega
  have h1 := altChain_index_le_count hc (chain.length - 1) hlast_lt
  have hmem : chain.getD (chain.length - 1) [] ∈ chain := by
    simp [List.getD, hlast_lt]
  have hsub := hc.2.2.1 _ hmem
  exact le_trans h1 (count_true_le_of_bitVecSub hsub)

/-- Parity invariant along an alternating chain:
`f (chain[k]) = xor (f 0^{|y|}) (decide (k % 2 = 1))`. -/
theorem altChain_parity {f : List Bool → Bool} {y : List Bool} {chain : List (List Bool)}
    (hc : IsAltChain f y chain) :
    ∀ k : ℕ, k < chain.length →
      f (chain.getD k []) = xor (f (List.replicate y.length false)) (decide (k % 2 = 1)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : chain.getD 0 [] = chain.headD [] := by
      cases chain with
      | nil => simp at hk
      | cons a l => rfl
    rw [h0, hc.2.1]
    simp
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hne := (hc.2.2.2 k hk).2
    have hflip : f (chain.getD (k + 1) []) = !(f (chain.getD k [])) := by
      cases h1 : f (chain.getD k []) <;> cases h2 : f (chain.getD (k + 1) []) <;> simp_all
    rw [hflip, hprev]
    rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
    · have hk1 : (k + 1) % 2 = 1 := by omega
      cases f (List.replicate y.length false) <;> simp [hev, hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      cases f (List.replicate y.length false) <;> simp [hodd, hk1]

/-- Taking a nonempty prefix of an alternating chain preserves `IsAltChain`. -/
theorem isAltChain_take {f : List Bool → Bool} {y : List Bool} {chain : List (List Bool)}
    (hc : IsAltChain f y chain) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ chain.length) :
    IsAltChain f y (chain.take n) := by
  have hlen : (chain.take n).length = n := List.length_take_of_le hn2
  refine ⟨by omega, ?_, ?_, ?_⟩
  · cases chain with
    | nil => simp at hn2; omega
    | cons a l =>
      cases n with
      | zero => omega
      | succ m => simpa using hc.2.1
  · intro u hu
    exact hc.2.2.1 u (List.mem_of_mem_take hu)
  · intro i hi
    have hi' : i + 1 < n := by omega
    have h1 : (chain.take n).getD i [] = chain.getD i [] := by
      simp [List.getD, hlen, show i < n by omega, show i < chain.length by omega]
    have h2 : (chain.take n).getD (i + 1) [] = chain.getD (i + 1) [] := by
      simp [List.getD, hlen, hi', show i + 1 < chain.length by omega]
    rw [h1, h2]
    exact hc.2.2.2 i (by omega)

/-- Mind-change threshold predicate `hasMindChange f y t`: `true` iff there exists an alternating
chain for `f` below `y` with `t` mind-changes (`chain.length = t + 1`). -/
noncomputable def hasMindChange (f : List Bool → Bool) (y : List Bool) (t : ℕ) : Bool :=
  @decide (∃ chain : List (List Bool), IsAltChain f y chain ∧ chain.length = t + 1)
    (Classical.propDecidable _)

/-- Zero mind-changes are always achievable. -/
theorem hasMindChange_zero (f : List Bool → Bool) (y : List Bool) :
    hasMindChange f y 0 = true := by
  simp only [hasMindChange, decide_eq_true_eq]
  exact ⟨[List.replicate y.length false], isAltChain_singleton f y, rfl⟩

/-- `hasMindChange f y t = true` implies `t ≤ y.count true ≤ y.length`. -/
theorem hasMindChange_le_length {f : List Bool → Bool} {y : List Bool} {t : ℕ}
    (h : hasMindChange f y t = true) : t ≤ y.length := by
  simp only [hasMindChange, decide_eq_true_eq] at h
  rcases h with ⟨chain, hc, hlen⟩
  have h1 := altChain_length_le_count hc
  have h2 := List.count_le_length (a := true) (l := y)
  omega

/-- Downward monotonicity (antitonicity) of `hasMindChange`. -/
theorem hasMindChange_antitone {f : List Bool → Bool} {y : List Bool} {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (h : hasMindChange f y t₂ = true) :
    hasMindChange f y t₁ = true := by
  simp only [hasMindChange, decide_eq_true_eq] at h ⊢
  rcases h with ⟨chain, hc, hlen⟩
  refine ⟨chain.take (t₁ + 1), isAltChain_take hc (by omega) (by omega), ?_⟩
  rw [List.length_take_of_le (by omega)]

/-- Maximum number of mind-changes below `y`: `mindChangeMax f y ∈ {0, ..., y.length}`. -/
noncomputable def mindChangeMax (f : List Bool → Bool) (y : List Bool) : ℕ :=
  maxTrue (hasMindChange f y) y.length

/-- `mindChangeMax f y` is always achieved by some alternating chain. -/
theorem hasMindChange_mindChangeMax (f : List Bool → Bool) (y : List Bool) :
    hasMindChange f y (mindChangeMax f y) = true := by
  unfold mindChangeMax
  by_cases h0 : maxTrue (hasMindChange f y) y.length = 0
  · rw [h0]; exact hasMindChange_zero f y
  · exact maxTrue_spec_true (hasMindChange f y) y.length (by omega)

/-- **Beigel–Wagner Mind-Change Parity Theorem (`post_eq_xor_mindChangeMax_odd`):**
for any Boolean function `f` and bit-vector `y`,
`f y = xor (f 0^{|y|}) (decide (mindChangeMax f y % 2 = 1))`. -/
theorem post_eq_xor_mindChangeMax_odd (f : List Bool → Bool) (y : List Bool) :
    f y = xor (f (List.replicate y.length false)) (decide (mindChangeMax f y % 2 = 1)) := by
  set r := mindChangeMax f y
  have hr : hasMindChange f y r = true := hasMindChange_mindChangeMax f y
  simp only [hasMindChange, decide_eq_true_eq] at hr
  rcases hr with ⟨chain, hc, hlen⟩
  have hlast_lt : r < chain.length := by omega
  have hpar := altChain_parity hc r hlast_lt
  by_cases heq : f (chain.getD r []) = f y
  · rw [← heq, hpar]
  · exfalso
    have hlast_mem : chain.getD r [] ∈ chain := by simp [List.getD, hlast_lt]
    have hsub : bitVecSub (chain.getD r []) y := hc.2.2.1 _ hlast_mem
    have hne : chain.getD r [] ≠ y := fun h => heq (congrArg f h)
    have hstrict : bitVecStrictSub (chain.getD r []) y := ⟨hsub, hne⟩
    have hext : IsAltChain f y (chain ++ [y]) := by
      refine ⟨by simp, ?_, ?_, ?_⟩
      · cases chain with
        | nil => simp at hlen
        | cons a l => simpa using hc.2.1
      · intro u hu
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | hu
        · exact hc.2.2.1 u hu
        · rw [hu]; exact bitVecSub_refl y
      · intro i hi
        have hlenApp : (chain ++ [y]).length = r + 2 := by simp [hlen]
        by_cases hlt : i + 1 < r + 1
        · have h1 : (chain ++ [y]).getD i [] = chain.getD i [] := by
            simp [List.getD, hlen, hlenApp, show i < r + 1 by omega, show i < r + 2 by omega,
              List.getElem_append_left]
          have h2 : (chain ++ [y]).getD (i + 1) [] = chain.getD (i + 1) [] := by
            simp [List.getD, hlen, hlenApp, hlt, show i + 1 < r + 2 by omega,
              List.getElem_append_left]
          rw [h1, h2]
          exact hc.2.2.2 i (by omega)
        · have hir : i = r := by omega
          subst hir
          have h1 : (chain ++ [y]).getD r [] = chain.getD r [] := by
            simp [List.getD, hlen, hlenApp, List.getElem_append_left]
          have h2 : (chain ++ [y]).getD (r + 1) [] = y := by
            simp [List.getD, hlen, hlenApp, List.getElem_append_right]
          rw [h1, h2]
          exact ⟨hstrict, heq⟩
    have hr1 : hasMindChange f y (r + 1) = true := by
      simp only [hasMindChange, decide_eq_true_eq]
      exact ⟨chain ++ [y], hext, by simp [hlen]⟩
    have hr1_le : r + 1 ≤ y.length := hasMindChange_le_length hr1
    have hmax := maxTrue_spec_maximal (hasMindChange f y) y.length (r + 1)
      (by dsimp only [r, mindChangeMax]; omega) hr1_le
    rw [hr1] at hmax
    exact Bool.noConfusion hmax

/-- Shifted downward-monotone mind-change predicate: shifts by `1` when `f 0^{|y|} = true` so that
`oddMax (hasShiftedMindChange f y) (y.length + 1) = f y` unconditionally. -/
noncomputable def hasShiftedMindChange (f : List Bool → Bool) (y : List Bool) (k : ℕ) : Bool :=
  if f (List.replicate y.length false) = false then hasMindChange f y k
  else if k = 0 then true else hasMindChange f y (k - 1)

/-- Downward monotonicity of `hasShiftedMindChange`. -/
theorem hasShiftedMindChange_antitone {f : List Bool → Bool} {y : List Bool} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : hasShiftedMindChange f y k₂ = true) :
    hasShiftedMindChange f y k₁ = true := by
  unfold hasShiftedMindChange at h ⊢
  by_cases h0 : f (List.replicate y.length false) = false
  · simp only [h0, ↓reduceIte] at h ⊢
    exact hasMindChange_antitone hle h
  · simp only [h0, ↓reduceIte] at h ⊢
    by_cases hk1 : k₁ = 0
    · simp [hk1]
    · have hk2 : k₂ ≠ 0 := by omega
      simp only [hk1, hk2, ↓reduceIte] at h ⊢
      exact hasMindChange_antitone (by omega) h

/-- Exact evaluation of `oddMax` and `altDiff` on `hasShiftedMindChange`. -/
theorem oddMax_hasShiftedMindChange (f : List Bool → Bool) (y : List Bool) :
    oddMax (hasShiftedMindChange f y) (y.length + 1) = f y := by
  set r := mindChangeMax f y
  have hr_le : r ≤ y.length := maxTrue_le (hasMindChange f y) y.length
  have hr_true : hasMindChange f y r = true := hasMindChange_mindChangeMax f y
  have hr_gt : ∀ k : ℕ, r < k → hasMindChange f y k = false := by
    intro k hk
    by_cases hkl : k ≤ y.length
    · exact maxTrue_spec_maximal (hasMindChange f y) y.length k hk hkl
    · cases hm : hasMindChange f y k with
      | false => rfl
      | true => exfalso; have := hasMindChange_le_length hm; omega
  rw [post_eq_xor_mindChangeMax_odd f y]
  unfold oddMax
  cases hz : f (List.replicate y.length false) with
  | false =>
    have hmt : maxTrue (hasShiftedMindChange f y) (y.length + 1) = r := by
      apply maxTrue_eq_of_antitone (by omega)
      · intro k _ hkr
        simp only [hasShiftedMindChange, hz, ↓reduceIte]
        exact hasMindChange_antitone hkr hr_true
      · intro k hkr _
        simp only [hasShiftedMindChange, hz, ↓reduceIte]
        exact hr_gt k hkr
    rw [hmt]
    simp [r]
  | true =>
    have hmt : maxTrue (hasShiftedMindChange f y) (y.length + 1) = r + 1 := by
      apply maxTrue_eq_of_antitone (by omega)
      · intro k hk1 hkr
        simp only [hasShiftedMindChange, hz, Bool.true_eq_false, ↓reduceIte,
          show k ≠ 0 by omega]
        exact hasMindChange_antitone (by omega) hr_true
      · intro k hkr _
        simp only [hasShiftedMindChange, hz, Bool.true_eq_false, ↓reduceIte,
          show k ≠ 0 by omega]
        exact hr_gt (k - 1) (by omega)
    rw [hmt]
    rcases Nat.mod_two_eq_zero_or_one r with hev | hodd
    · have : (r + 1) % 2 = 1 := by omega
      simp [r, hev, this]
    · have : (r + 1) % 2 = 0 := by omega
      simp [r, hodd, this]

/-- Evaluation simp lemma for `PolyClocked.listMap`. -/
@[simp] theorem poly_listMap_eval (f : PolyClocked) (x : Val) :
    (PolyClocked.listMap f).eval x =
      listToVal ((valToList x.fst).map (fun h => f.eval (.pair h x.snd))) := rfl

/-- Evaluation simp lemma for `PolyClocked.listAll`. -/
@[simp] theorem poly_listAll_eval (p : PolyClocked) (x : Val) :
    (PolyClocked.listAll p).eval x =
      .bit ((valToList x.fst).all (fun h => (p.eval (.pair h x.snd)).toBool)) := rfl

/-- Evaluation simp lemma for `PolyClocked.natOdd`. -/
@[simp] theorem poly_natOdd_eval (a : Val) :
    PolyClocked.natOdd.eval a = .bit (decide (valToNat a % 2 = 1)) := rfl

/-- Evaluation simp lemma for `PolyClocked.natRange`. -/
@[simp] theorem poly_natRange_eval (k : Val) :
    PolyClocked.natRange.eval k = listToVal ((List.range (valToNat k)).map natToVal) := rfl

/-- Evaluation simp lemma for `PolyClocked.replicateVal`. -/
@[simp] theorem poly_replicateVal_eval (x : Val) :
    PolyClocked.replicateVal.eval x = listToVal (List.replicate (valToNat x.fst) x.snd) := rfl

/-- `PolyClocked` word normalizer: maps `v` to `wordToVal (valToWord v)`. -/
def normalizeWordProg : PolyClocked :=
  (PolyClocked.comp
    (PolyClocked.listMap (PolyClocked.cond PolyClocked.fst
      (PolyClocked.const (.bit true)) (PolyClocked.const (.bit false))))
    (PolyClocked.mkPair PolyClocked.id (PolyClocked.const .nil))).ofEq
    (fun v => wordToVal (valToWord v)) (fun v => by
      simp only [PolyClocked.comp_eval, poly_listMap_eval, PolyClocked.mkPair_eval,
        PolyClocked.id_eval, PolyClocked.const_eval, Val.fst_pair, Val.snd_pair,
        wordToVal, valToWord, List.map_map]
      congr 1; apply List.map_congr_left
      intro u _; simp only [Function.comp_apply, PolyClocked.cond_eval, PolyClocked.fst_eval,
        PolyClocked.const_eval, Val.fst_pair]
      by_cases hb : u.toBool = true <;> simp [hb])

/-- Exact evaluation lemma for `normalizeWordProg`. -/
@[simp] theorem normalizeWordProg_eval (v : Val) :
    normalizeWordProg.eval v = wordToVal (valToWord v) := rfl

/-- `PolyClocked` coordinatewise bit-vector inclusion checker:
maps `(.pair u v)` to `Val.bit true` iff `bitVecSub (valToWord u) (valToWord v)`. -/
def bitVecSubProg : PolyClocked :=
  let lenEq := PolyClocked.eqVal
    (PolyClocked.comp PolyClocked.listLenUnary PolyClocked.fst)
    (PolyClocked.comp PolyClocked.listLenUnary PolyClocked.snd)
  let zipped := listZipProg
  let stepOk := PolyClocked.orB
    (PolyClocked.notB (PolyClocked.comp PolyClocked.fst PolyClocked.fst))
    (PolyClocked.comp PolyClocked.snd PolyClocked.fst)
  let allOk := PolyClocked.comp (PolyClocked.listAll stepOk)
    (PolyClocked.mkPair zipped (PolyClocked.const .nil))
  PolyClocked.andB lenEq allOk

/-- Exact correctness specification for `bitVecSubProg`. -/
theorem bitVecSubProg_iff (u v : Val) :
    bitVecSubProg.evalBool (.pair u v) = true ↔ bitVecSub (valToWord u) (valToWord v) := by
  simp only [bitVecSubProg, PolyClocked.evalBool, PolyClocked.andB_eval, PolyClocked.eqVal_eval,
    PolyClocked.comp_eval, PolyClocked.listLenUnary_eval, PolyClocked.fst_eval,
    PolyClocked.snd_eval, poly_listAll_eval, PolyClocked.mkPair_eval,
    PolyClocked.const_eval, listZipProg_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit,
    valToList_listToVal, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hlen, hall⟩
    have hlen' : (valToList u).length = (valToList v).length :=
      natToVal_injective (of_decide_eq_true hlen)
    refine ⟨by simp [valToWord, hlen'], fun i hi hu => ?_⟩
    have hi1 : i < (valToList u).length := by simpa [valToWord] using hi
    have hi2 : i < (valToList v).length := hlen' ▸ hi1
    have hmem : Val.pair ((valToList u)[i]) ((valToList v)[i]) ∈
        ((valToList u).zip (valToList v)).map (fun p => Val.pair p.1 p.2) := by
      rw [List.mem_map]
      refine ⟨((valToList u)[i], (valToList v)[i]), ?_, rfl⟩
      have hidx : i < ((valToList u).zip (valToList v)).length := by simp [hi1, hi2]
      have hget : ((valToList u).zip (valToList v))[i] = ((valToList u)[i], (valToList v)[i]) := by
        simp
      rw [← hget]
      exact List.getElem_mem hidx
    have hok := hall _ hmem
    simp only [PolyClocked.orB_eval, PolyClocked.notB_eval, PolyClocked.comp_eval,
      PolyClocked.fst_eval, PolyClocked.snd_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit,
      Bool.or_eq_true, Bool.not_eq_true'] at hok
    have hu' : ((valToList u)[i]).toBool = true := by
      simpa [valToWord, List.getD, hi1] using hu
    rcases hok with hf | ht
    · rw [hu'] at hf; exact Bool.noConfusion hf
    · simpa [valToWord, List.getD, hi2] using ht
  · rintro ⟨hlen, hsub⟩
    have hlen' : (valToList u).length = (valToList v).length := by
      simpa [valToWord] using hlen
    refine ⟨decide_eq_true (by rw [hlen']), fun p hp => ?_⟩
    rw [List.mem_map] at hp
    rcases hp with ⟨⟨a, b⟩, hab, rfl⟩
    rw [List.mem_iff_getElem] at hab
    rcases hab with ⟨i, hi, habEq⟩
    have hi1 : i < (valToList u).length := by simp only [List.length_zip] at hi; omega
    have hi2 : i < (valToList v).length := hlen' ▸ hi1
    simp only [List.getElem_zip, Prod.mk.injEq] at habEq
    rcases habEq with ⟨rfl, rfl⟩
    simp only [PolyClocked.orB_eval, PolyClocked.notB_eval,
      PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.snd_eval, Val.fst_pair,
      Val.snd_pair, Val.toBool_bit, Bool.or_eq_true, Bool.not_eq_true']
    cases hu : ((valToList u)[i]).toBool with
    | false => left; rfl
    | true =>
      right
      have := hsub i (by simpa [valToWord] using hi1) (by simpa [valToWord, List.getD, hi1] using hu)
      simpa [valToWord, List.getD, hi2] using this

/-- `PolyClocked` alternating-chain step verifier for a parallel query machine `M`:
on `(.pair chainVal (.pair x mVal))`, folds over `valToList chainVal` checking that every element
is a canonical bit-vector of length `valToNat mVal`, consecutive elements satisfy strict inclusion
`bitVecStrictSub`, and `M.post` flips on every consecutive pair. Returns `(.pair okBit lastVec)`. -/
def checkAltChainFoldProg (M : ParallelQueryMachine) : PolyClocked :=
  -- Acc is `(okBit, hasPrevBit, prevVec)`.
  let okA := PolyClocked.comp PolyClocked.fst PolyClocked.foldAcc
  let restA := PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc
  let hasPrevA := PolyClocked.comp PolyClocked.fst restA
  let prevA := PolyClocked.comp PolyClocked.snd restA
  let xEnv := PolyClocked.comp PolyClocked.fst PolyClocked.foldEnv
  let mEnv := PolyClocked.comp PolyClocked.snd PolyClocked.foldEnv
  let hArg := PolyClocked.fst
  let hNorm := PolyClocked.eqVal hArg (PolyClocked.comp normalizeWordProg hArg)
  let hLen := PolyClocked.eqVal (PolyClocked.comp PolyClocked.listLenUnary hArg)
    (PolyClocked.comp PolyClocked.listLenUnary mEnv)
  let hSub := PolyClocked.comp bitVecSubProg (PolyClocked.mkPair prevA hArg)
  let hNe := PolyClocked.notB (PolyClocked.eqVal prevA hArg)
  let hFlip := PolyClocked.xorB
    (PolyClocked.comp M.post (PolyClocked.mkPair xEnv prevA))
    (PolyClocked.comp M.post (PolyClocked.mkPair xEnv hArg))
  let prevCheck := PolyClocked.cond hasPrevA
    (PolyClocked.andB hSub (PolyClocked.andB hNe hFlip))
    (PolyClocked.const (.bit true))
  let okStep := PolyClocked.andB okA (PolyClocked.andB hNorm (PolyClocked.andB hLen prevCheck))
  let nextAcc := PolyClocked.mkPair okStep (PolyClocked.mkPair (PolyClocked.const (.bit true)) hArg)
  let initVal : Val := .pair (.bit true) (.pair (.bit false) .nil)
  let raw := PolyClocked.of_fold (PolyClocked.const initVal) nextAcc 8 1 (fun inp pref hpref => by
    have hrec : ∀ (l : List Val) (ok hasP : Bool) (prev : Val),
        prev.size ≤ inp.size → (∀ u ∈ l, u.size ≤ inp.size) →
        (l.foldl (fun acc h => nextAcc.eval (.pair h (.pair acc inp.snd)))
          (.pair (.bit ok) (.pair (.bit hasP) prev))).size ≤ inp.size + 6 := by
      intro l; induction l with
      | nil => intro ok hasP prev hp _; simp [Val.size]; omega
      | cons h t ih =>
        intro ok hasP prev hp hl
        simp only [List.foldl_cons]
        have hs : nextAcc.eval (.pair h (.pair (.pair (.bit ok) (.pair (.bit hasP) prev)) inp.snd)) =
            .pair (.bit (okStep.evalBool
              (.pair h (.pair (.pair (.bit ok) (.pair (.bit hasP) prev)) inp.snd))))
              (.pair (.bit true) h) := by
          simp only [nextAcc, PolyClocked.mkPair_eval, PolyClocked.const_eval, PolyClocked.fst_eval,
            Val.fst_pair]
          congr 1
          simp only [okStep, PolyClocked.evalBool, PolyClocked.andB_eval, Val.toBool_bit]
        rw [hs]
        exact ih _ true h (hl h (List.mem_cons_self ..))
          (fun u hu => hl u (List.mem_cons_of_mem h hu))
    have h0 : (PolyClocked.const initVal).eval inp.snd =
        .pair (.bit true) (.pair (.bit false) .nil) := rfl
    rw [h0]
    have hpl : ∀ u ∈ pref, u.size ≤ inp.size := by
      intro u hu
      have hmem : u ∈ valToList inp.fst := List.IsPrefix.subset hpref hu
      have hsz := size_lt_of_mem_valToList hmem
      have hf1 := inp.fst_size_le
      omega
    have h1 := hrec pref true false .nil (by simp [Val.size]; have := Val.size_pos inp; omega) hpl
    simp only [pow_one] at h1 ⊢; omega)
  PolyClocked.mkPair (PolyClocked.comp PolyClocked.fst raw)
    (PolyClocked.comp PolyClocked.snd (PolyClocked.comp PolyClocked.snd raw))

/-- Pure step-predicate equivalent of `checkAltChainFoldProg M`. -/
def checkAltChainList (M : ParallelQueryMachine) (x : Val) (m : ℕ) :
    Bool → Val → List Val → Bool × Val
  | _, prev, [] => (true, prev)
  | hasPrev, prev, h :: t =>
    let stepOk :=
      decide (h = wordToVal (valToWord h)) &&
      decide ((valToList h).length = m) &&
      (if hasPrev then
        bitVecSubProg.evalBool (.pair prev h) &&
        !decide (prev = h) &&
        xor (M.post.evalBool (.pair x prev)) (M.post.evalBool (.pair x h))
      else true)
    let res := checkAltChainList M x m true h t
    (stepOk && res.1, res.2)

/-- Pure step function for `checkAltChainFoldProg M`. -/
def checkAltStepVal (M : ParallelQueryMachine) (x : Val) (m : ℕ) (acc h : Val) : Val :=
  let okA := acc.fst.toBool
  let hasPrevA := acc.snd.fst.toBool
  let prevA := acc.snd.snd
  let hNorm := decide (h = wordToVal (valToWord h))
  let hLen := decide ((valToList h).length = m)
  let prevOk := if hasPrevA then
      bitVecSubProg.evalBool (.pair prevA h) &&
      !decide (prevA = h) &&
      xor (M.post.evalBool (.pair x prevA)) (M.post.evalBool (.pair x h))
    else true
  .pair (.bit (okA && (hNorm && (hLen && prevOk)))) (.pair (.bit true) h)

/-- Exact evaluation lemma relating `checkAltChainFoldProg M` to `checkAltChainList M`. -/
theorem checkAltChainFoldProg_eval (M : ParallelQueryMachine) (chainVal x mVal : Val) :
    (checkAltChainFoldProg M).eval (.pair chainVal (.pair x mVal)) =
      let res := checkAltChainList M x (valToNat mVal) false .nil (valToList chainVal)
      .pair (.bit res.1) res.2 := by
  dsimp only [checkAltChainFoldProg]
  simp only [PolyClocked.mkPair_eval, PolyClocked.comp_eval, PolyClocked.fst_eval,
    PolyClocked.snd_eval, PolyClocked.of_fold, PolyClocked.const_eval, Val.fst_pair, Val.snd_pair]
  rw [PolyClocked.foldVal_eq_foldl]
  have hrec : ∀ (l : List Val) (ok hasP : Bool) (prev : Val),
      let final := l.foldl (checkAltStepVal M x (valToNat mVal))
        (.pair (.bit ok) (.pair (.bit hasP) prev))
      final.fst = .bit (ok && (checkAltChainList M x (valToNat mVal) hasP prev l).1) ∧
      final.snd.snd = (checkAltChainList M x (valToNat mVal) hasP prev l).2 := by
    intro l; induction l with
    | nil =>
      intro ok hasP prev
      simp [checkAltChainList]
    | cons h t ih =>
      intro ok hasP prev
      simp only [List.foldl_cons, checkAltChainList]
      have hstepEq : checkAltStepVal M x (valToNat mVal) (.pair (.bit ok) (.pair (.bit hasP) prev)) h =
          .pair (.bit (ok && (decide (h = wordToVal (valToWord h)) &&
            (decide ((valToList h).length = valToNat mVal) &&
              (if hasP then
                bitVecSubProg.evalBool (.pair prev h) && !decide (prev = h) &&
                  xor (M.post.evalBool (.pair x prev)) (M.post.evalBool (.pair x h))
              else true)))))
            (.pair (.bit true) h) := by
        cases ok <;> cases hasP <;> rfl
      rw [hstepEq]
      have hstep := ih
        (ok && (decide (h = wordToVal (valToWord h)) &&
          (decide ((valToList h).length = valToNat mVal) &&
            (if hasP then
              bitVecSubProg.evalBool (.pair prev h) && !decide (prev = h) &&
                xor (M.post.evalBool (.pair x prev)) (M.post.evalBool (.pair x h))
            else true))))
        true h
      refine ⟨?_, hstep.2⟩
      rw [hstep.1]
      congr 1
      cases hasP <;> simp [Bool.and_assoc]
  have hfold_eq : ∀ (l : List Val) (init : Val),
      l.foldl (fun acc h =>
        ((PolyClocked.mkPair
          (PolyClocked.andB (PolyClocked.comp PolyClocked.fst PolyClocked.foldAcc)
            (PolyClocked.andB (PolyClocked.eqVal PolyClocked.fst
                (PolyClocked.comp normalizeWordProg PolyClocked.fst))
              (PolyClocked.andB (PolyClocked.eqVal
                  (PolyClocked.comp PolyClocked.listLenUnary PolyClocked.fst)
                  (PolyClocked.comp PolyClocked.listLenUnary
                    (PolyClocked.comp PolyClocked.snd PolyClocked.foldEnv)))
                (PolyClocked.cond (PolyClocked.comp PolyClocked.fst
                    (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc))
                  (PolyClocked.andB (PolyClocked.comp bitVecSubProg
                      (PolyClocked.mkPair (PolyClocked.comp PolyClocked.snd
                        (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc)) PolyClocked.fst))
                    (PolyClocked.andB (PolyClocked.notB (PolyClocked.eqVal
                        (PolyClocked.comp PolyClocked.snd
                          (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc)) PolyClocked.fst))
                      (PolyClocked.xorB
                        (PolyClocked.comp M.post (PolyClocked.mkPair
                          (PolyClocked.comp PolyClocked.fst PolyClocked.foldEnv)
                          (PolyClocked.comp PolyClocked.snd
                            (PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc))))
                        (PolyClocked.comp M.post (PolyClocked.mkPair
                          (PolyClocked.comp PolyClocked.fst PolyClocked.foldEnv) PolyClocked.fst)))))
                  (PolyClocked.const (.bit true))))))
          (PolyClocked.mkPair (PolyClocked.const (.bit true)) PolyClocked.fst)).eval
          (.pair h (.pair acc (.pair x mVal))))) init =
      l.foldl (checkAltStepVal M x (valToNat mVal)) init := by
    intro l init
    congr 1; funext acc h
    have hlenEq : decide (natToVal (valToList h).length = natToVal (valToList mVal).length) =
        decide ((valToList h).length = valToNat mVal) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, valToList_length]
      exact ⟨natToVal_injective, fun hh => by rw [hh]⟩
    simp only [checkAltStepVal, PolyClocked.mkPair_eval, PolyClocked.andB_eval,
      PolyClocked.eqVal_eval, PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
      PolyClocked.foldAcc_eval, PolyClocked.foldEnv_eval, PolyClocked.listLenUnary_eval,
      PolyClocked.cond_eval, PolyClocked.notB_eval, PolyClocked.xorB_eval, PolyClocked.const_eval,
      normalizeWordProg_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit, hlenEq]
    congr 1; congr 1; congr 1; congr 1; congr 1
    by_cases hp : acc.snd.fst.toBool = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true hp)]
      simp only [PolyClocked.evalBool, Val.toBool_bit, Bool.and_assoc]
      congr!
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp), ite_eq_right_of_eq_false _ _ (eq_false hp)]
      rfl
  rw [hfold_eq]
  have h0 := hrec (valToList chainVal) true false .nil
  simp only [Bool.true_and] at h0
  rw [h0.1, h0.2]

/-- Characterizing `checkAltChainList`: the `.2` component of a nonempty list is its last element,
and `.1 = true` holds iff all elements are normalized words of length `m` and consecutive pairs
strictly increase and flip `M.post`. -/
theorem checkAltChainList_iff (M : ParallelQueryMachine) (x : Val) (m : ℕ) :
    ∀ (l : List Val) (hasP : Bool) (prev : Val),
      (hasP = true → prev = wordToVal (valToWord prev)) →
      ((checkAltChainList M x m hasP prev l).1 = true ↔
        (∀ u ∈ l, u = wordToVal (valToWord u) ∧ (valToList u).length = m) ∧
        (hasP = true → ∀ h0, l.head? = some h0 →
          bitVecStrictSub (valToWord prev) (valToWord h0) ∧
          M.post.evalBool (.pair x prev) ≠ M.post.evalBool (.pair x h0)) ∧
        (∀ i : ℕ, i + 1 < l.length →
          bitVecStrictSub (valToWord (l.getD i .nil)) (valToWord (l.getD (i + 1) .nil)) ∧
          M.post.evalBool (.pair x (l.getD i .nil)) ≠
            M.post.evalBool (.pair x (l.getD (i + 1) .nil)))) ∧
      (∀ (hne : l ≠ []), (checkAltChainList M x m hasP prev l).2 = l.getLast hne) := by
  intro l
  induction l with
  | nil =>
    intro hasP prev _
    refine ⟨⟨fun _ => ⟨fun _ h => by simp at h, fun _ _ h => by simp at h,
      fun _ h => by simp at h⟩, fun _ => rfl⟩, fun hne => absurd rfl hne⟩
  | cons h t ih =>
    intro hasP prev hPrevNorm
    refine ⟨?_, ?_⟩
    · simp only [checkAltChainList, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨⟨hNorm, hLen⟩, hPrev⟩, hTail⟩
        have hNorm' : h = wordToVal (valToWord h) := decide_eq_true_eq.mp hNorm
        have hLen' : (valToList h).length = m := decide_eq_true_eq.mp hLen
        have iht := (ih true h (fun _ => hNorm')).1.mp hTail
        rcases iht with ⟨hAllT, hLinkT, hStepsT⟩
        refine ⟨?_, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact ⟨hNorm', hLen'⟩
          · exact hAllT u hu'
        · intro hp h0 hh0
          simp only [List.head?_cons, Option.some.injEq] at hh0
          subst hh0
          simp only [hp, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at hPrev
          rcases hPrev with ⟨⟨hSub, hNe⟩, hFlip⟩
          have hSub' := (bitVecSubProg_iff prev h).mp hSub
          have hNeW : valToWord prev ≠ valToWord h := fun heq => by
            apply hNe
            rw [hPrevNorm hp, heq, ← hNorm']
          have hFlip' : M.post.evalBool (.pair x prev) ≠ M.post.evalBool (.pair x h) := by
            cases h1 : M.post.evalBool (.pair x prev) <;> cases h2 : M.post.evalBool (.pair x h) <;>
              simp [h1, h2] at hFlip ⊢
          exact ⟨⟨hSub', hNeW⟩, hFlip'⟩
        · intro i hi
          cases i with
          | zero =>
            cases t with
            | nil => simp at hi
            | cons h1 t1 =>
              exact hLinkT rfl h1 rfl
          | succ j =>
            exact hStepsT j (by simp at hi; omega)
      · rintro ⟨hAll, hPrev, hSteps⟩
        have hh := hAll h (List.mem_cons_self ..)
        have iht := (ih true h (fun _ => hh.1)).1.mpr
          ⟨fun u hu => hAll u (List.mem_cons_of_mem h hu), ?_, ?_⟩
        · refine ⟨⟨⟨decide_eq_true hh.1, decide_eq_true hh.2⟩, ?_⟩, iht⟩
          cases hasP with
          | false => rfl
          | true =>
            obtain ⟨⟨hSub, hNeW⟩, hFlip⟩ := hPrev rfl h rfl
            simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not]
            refine ⟨⟨(bitVecSubProg_iff prev h).mpr hSub, fun heq => hNeW (congrArg valToWord heq)⟩, ?_⟩
            cases h1 : M.post.evalBool (.pair x prev) <;> cases h2 : M.post.evalBool (.pair x h) <;>
              simp [h1, h2] at hFlip ⊢
        · intro _ h1 hh1
          cases t with
          | nil => simp at hh1
          | cons a l' =>
            simp only [List.head?_cons, Option.some.injEq] at hh1
            subst hh1
            exact hSteps 0 (by simp)
        · intro j hj
          exact hSteps (j + 1) (by simp; omega)
    · intro hne
      cases t with
      | nil => simp [checkAltChainList]
      | cons a l' =>
        simp only [checkAltChainList]
        rw [List.getLast_cons (List.cons_ne_nil a l')]
        have hstep : ∀ (v : Val), (checkAltChainList M x m true v (a :: l')).2 =
            (a :: l').getLast (List.cons_ne_nil a l') := by
          intro v
          clear ih hPrevNorm hne
          induction l' generalizing a v with
          | nil => simp [checkAltChainList]
          | cons b l'' ihl =>
            simp only [checkAltChainList]
            rw [List.getLast_cons (List.cons_ne_nil b l'')]
            exact ihl b a
        exact hstep h

/-- Helper: transitivity along an increasing chain shows every element is `bitVecSub` the last. -/
theorem bitVecSub_last_of_chain {l : List (List Bool)}
    (hSteps : ∀ i : ℕ, i + 1 < l.length → bitVecStrictSub (l.getD i []) (l.getD (i + 1) []))
    (hne : l ≠ []) :
    ∀ k : ℕ, k < l.length → bitVecSub (l.getD k []) (l.getLast hne) := by
  have hrev : ∀ d : ℕ, ∀ k : ℕ, k + d = l.length - 1 → k < l.length →
      bitVecSub (l.getD k []) (l.getLast hne) := by
    intro d
    induction d with
    | zero =>
      intro k hk hlt
      have hlast : l.getD k [] = l.getLast hne := by
        rw [List.getLast_eq_getElem]
        have hkeq : k = l.length - 1 := by omega
        subst hkeq
        simp [List.getD, hlt]
      rw [hlast]
      exact bitVecSub_refl _
    | succ d ih =>
      intro k hk hlt
      have hlt1 : k + 1 < l.length := by omega
      have h1 := (hSteps k hlt1).1
      have h2 := ih (k + 1) (by omega) hlt1
      exact bitVecSub_trans h1 h2
  intro k hlt
  exact hrev (l.length - 1 - k) k (by omega) hlt

/-- Helper: `indicatorWord m ((List.range m).filter (fun i => v.getD i false))` reproduces any
bit-vector `v` of length `m`. -/
theorem indicatorWord_filter_eq {v : List Bool} {m : ℕ} (hlen : v.length = m) :
    indicatorWord m ((List.range m).filter (fun i => v.getD i false)) = v := by
  apply List.ext_getElem
  · simp [indicatorWord, hlen]
  · intro i hi1 hi2
    have him : i < m := by simpa [indicatorWord] using hi1
    simp only [indicatorWord, List.getElem_map, List.getElem_range]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.mem_filter, List.mem_range, him, true_and, List.getD,
      List.getElem?_eq_getElem hi2, Option.getD_some]

/-- Helper: size bound for `wordToVal v`. -/
theorem wordToVal_size (v : List Bool) : (wordToVal v).size = 2 * v.length + 1 := by
  induction v with
  | nil => rfl
  | cons b t ih => simp [wordToVal, listToVal, Val.size] at ih ⊢; omega

/-- Helper: size bound for `listToVal (chain.map wordToVal)` when every vector has length `m`. -/
theorem chainVal_size_le (chain : List (List Bool)) (m : ℕ)
    (hlen : ∀ u ∈ chain, u.length = m) :
    (listToVal (chain.map wordToVal)).size ≤ chain.length * (2 * m + 2) + 1 := by
  induction chain with
  | nil => simp [listToVal, Val.size]
  | cons u t ih =>
    have hu : u.length = m := hlen u (List.mem_cons_self ..)
    have ht := ih (fun v hv => hlen v (List.mem_cons_of_mem u hv))
    simp only [List.map_cons, listToVal, Val.size, List.length_cons, wordToVal_size, hu]
    have hmul : (t.length + 1) * (2 * m + 2) = t.length * (2 * m + 2) + (2 * m + 2) := by ring
    omega

/-- **Mind-Change Threshold Oracle (`mindChangeOracle M A`):**
on `Val.pair x tVal`, returns `true` iff the parallel computation `M^A(x)` admits an alternating
mind-change chain of length `valToNat tVal + 1` (i.e., `valToNat tVal` mind-changes). -/
noncomputable def mindChangeOracle (M : ParallelQueryMachine) (A : Val → Bool) : Val → Bool
  | .pair x tVal =>
    hasMindChange (fun v => M.post.evalBool (.pair x (wordToVal v)))
      ((M.queries x).map A) (valToNat tVal)
  | _ => false

/-- **Mind-Change Oracle Membership in `NP` (`inNP_mindChangeOracle`):**
if `A ∈ InNP`, then `mindChangeOracle M A ∈ InNP`. -/
theorem inNP_mindChangeOracle (M : ParallelQueryMachine) {A : Val → Bool} (hA : InNP A) :
    InNP (mindChangeOracle M A) := by
  rcases hA with ⟨V, hV⟩
  -- Input: `((x, tVal), (chainVal, W))`.
  let xArg := PolyClocked.comp PolyClocked.fst PolyClocked.fst
  let tArg := PolyClocked.comp PolyClocked.snd PolyClocked.fst
  let chainArg := PolyClocked.comp PolyClocked.fst PolyClocked.snd
  let wArg := PolyClocked.comp PolyClocked.snd PolyClocked.snd
  let qArg := PolyClocked.comp M.genQueries xArg
  let mArg := PolyClocked.comp PolyClocked.listLenUnary qArg
  let checkPair := PolyClocked.andB (PolyClocked.comp PolyClocked.isPair PolyClocked.fst)
    (PolyClocked.comp PolyClocked.isPair PolyClocked.snd)
  let checkLen := PolyClocked.eqVal (PolyClocked.comp PolyClocked.listLenUnary chainArg)
    (PolyClocked.natSucc (PolyClocked.comp PolyClocked.listLenUnary tArg))
  let zerosArg := PolyClocked.comp PolyClocked.replicateVal
    (PolyClocked.mkPair mArg (PolyClocked.const (.bit false)))
  let checkHead := PolyClocked.eqVal (PolyClocked.comp PolyClocked.fst chainArg) zerosArg
  let foldRes := PolyClocked.comp (checkAltChainFoldProg M)
    (PolyClocked.mkPair chainArg (PolyClocked.mkPair xArg mArg))
  let checkFold := PolyClocked.comp PolyClocked.fst foldRes
  let lastVec := PolyClocked.comp PolyClocked.snd foldRes
  let topVec := PolyClocked.comp indicatorWordFromPairsProg (PolyClocked.mkPair mArg wArg)
  let checkTop := PolyClocked.comp bitVecSubProg (PolyClocked.mkPair lastVec topVec)
  let checkWit := PolyClocked.comp (verifyIndexedWitnessesProg V) (PolyClocked.mkPair wArg qArg)
  let ver := PolyClocked.andB checkPair
    (PolyClocked.andB checkLen
      (PolyClocked.andB checkHead
        (PolyClocked.andB checkFold (PolyClocked.andB checkTop checkWit))))
  let cQ := M.genQueries.c + 1
  let dQ := max M.genQueries.d 1
  let cChain := (cQ + 1) * (2 * cQ + 2) + 2
  let cWit := cQ * (2 * cQ + V.cw * (cQ + 1) ^ V.dw + 5) + 1
  let cW := cChain + cWit + 2
  let dW := dQ + dQ + dQ * max V.dw 1
  refine ⟨⟨ver, cW, dW⟩, fun inp => ?_⟩
  cases inp with
  | nil =>
    simp [mindChangeOracle, NPVerifier.accepts, ver, checkPair, PolyClocked.evalBool, Val.isPair]
  | bit b =>
    simp [mindChangeOracle, NPVerifier.accepts, ver, checkPair, PolyClocked.evalBool, Val.isPair]
  | pair x tVal =>
    simp only [mindChangeOracle, hasMindChange, NPVerifier.accepts, decide_eq_true_eq]
    let m := (M.queries x).length
    let y := (M.queries x).map A
    have hmy : y.length = m := by simp [y, m]
    constructor
    · rintro ⟨chain, hc, hclen⟩
      have htle : valToNat tVal ≤ m := by
        have h1 := altChain_length_le_count hc
        have h2 := List.count_le_length (a := true) (l := y)
        dsimp only [y, m] at h1 h2 hmy ⊢
        omega
      let chainVal := listToVal (chain.map wordToVal)
      have hne : chain ≠ [] := by intro h; simp [h] at hclen
      let last := chain.getLast hne
      have hlast_mem : last ∈ chain := List.getLast_mem hne
      have hlast_sub : bitVecSub last y := hc.2.2.1 last hlast_mem
      have hlast_len : last.length = m := hlast_sub.1.trans hmy
      let S := (List.range m).filter (fun i => last.getD i false)
      have hSyes : ∀ i ∈ S, i < (M.genQueries.eval x |> valToList).length ∧
          A ((M.genQueries.eval x |> valToList).getD i .nil) = true := by
        intro i hi
        simp only [S, List.mem_filter, List.mem_range] at hi
        refine ⟨hi.1, ?_⟩
        have hyi := hlast_sub.2 i (hlast_len ▸ hi.1) hi.2
        have hqlt : i < (M.queries x).length := hi.1
        simp only [y, List.getD, List.getElem?_map, List.getElem?_eq_getElem hqlt,
          Option.map_some, Option.getD_some] at hyi
        have hgetD : (valToList (M.genQueries.eval x)).getD i .nil = (M.queries x)[i] := by
          have hiq : i < (valToList (M.genQueries.eval x)).length := hi.1
          simp only [List.getD, ParallelQueryMachine.queries]
          rw [List.getElem?_eq_getElem hiq]
          rfl
        rw [hgetD]; exact hyi
      obtain ⟨W, hWlen, hWmap, hWver, hWsz⟩ :=
        exists_witness_list_for_indices hV (M.genQueries.eval x) S hSyes
      refine ⟨.pair chainVal W, ?_, ?_⟩
      · -- Witness size bound: `chainVal.size + W.size + 1 ≤ cW * ((x, tVal).size + 1) ^ dW`.
        let N := (Val.pair x tVal).size + 1
        have hN : 1 ≤ N := by omega
        have hxN : x.size + 1 ≤ N := by dsimp only [N]; simp [Val.size]; omega
        have hQsz : (M.genQueries.eval x).size ≤ cQ * N ^ dQ :=
          le_trans (M.genQueries.eval_size_le x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxN dQ))
        have hm_le : m ≤ cQ * N ^ dQ :=
          le_trans (M.queries_length_le x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxN dQ))
        have hChainSz : chainVal.size ≤ cChain * N ^ (dQ + dQ) := by
          have h1 := chainVal_size_le chain m (fun u hu => (hc.2.2.1 u hu).1.trans hmy)
          have hcl : chain.length ≤ (cQ + 1) * N ^ dQ := by
            have h1d : 1 ≤ N ^ dQ := Nat.one_le_pow dQ N hN
            have : (cQ + 1) * N ^ dQ = cQ * N ^ dQ + N ^ dQ := by ring
            omega
          have h2m : 2 * m + 2 ≤ (2 * cQ + 2) * N ^ dQ := by
            have h1d : 1 ≤ N ^ dQ := Nat.one_le_pow dQ N hN
            have h2m0 : 2 * m ≤ 2 * cQ * N ^ dQ := by
              have := Nat.mul_le_mul_left 2 hm_le; linarith
            have : (2 * cQ + 2) * N ^ dQ = 2 * cQ * N ^ dQ + 2 * N ^ dQ := by ring
            omega
          have hprod : chain.length * (2 * m + 2) ≤ (cQ + 1) * (2 * cQ + 2) * N ^ (dQ + dQ) := by
            calc
              chain.length * (2 * m + 2)
                  ≤ ((cQ + 1) * N ^ dQ) * ((2 * cQ + 2) * N ^ dQ) := Nat.mul_le_mul hcl h2m
              _ = (cQ + 1) * (2 * cQ + 2) * N ^ (dQ + dQ) := by rw [pow_add]; ring
          have h1dd : 1 ≤ N ^ (dQ + dQ) := Nat.one_le_pow _ N hN
          have hexp : cChain * N ^ (dQ + dQ) =
              (cQ + 1) * (2 * cQ + 2) * N ^ (dQ + dQ) + 2 * N ^ (dQ + dQ) := by
            dsimp only [cChain]; ring
          dsimp only [chainVal]
          omega
        have hSlen : S.length ≤ cQ * N ^ dQ := by
          have h1 : S.length ≤ m := by
            dsimp only [S]
            exact le_trans (List.length_filter_le _ _) (by simp)
          omega
        have hQpow : ((M.genQueries.eval x).size + 1) ^ V.dw ≤
            (cQ + 1) ^ V.dw * N ^ (dQ * max V.dw 1) := by
          calc
            ((M.genQueries.eval x).size + 1) ^ V.dw
                ≤ (cQ * N ^ dQ + 1) ^ V.dw := Nat.pow_le_pow_left (by omega) V.dw
            _ ≤ (cQ + 1) ^ V.dw * N ^ (dQ * V.dw) := poly_comp_pow_le hN
            _ ≤ (cQ + 1) ^ V.dw * N ^ (dQ * max V.dw 1) :=
                Nat.mul_le_mul_left _ (pow_le_pow_of_le hN
                  (Nat.mul_le_mul_left dQ (le_max_left _ _)))
        have h1ND : 1 ≤ N ^ (dQ * max V.dw 1) := Nat.one_le_pow _ N hN
        have hNdQ : N ^ dQ ≤ N ^ (dQ * max V.dw 1) :=
          pow_le_pow_of_le hN (Nat.le_mul_of_pos_right dQ (by omega))
        have hfactor : 2 * (M.genQueries.eval x).size +
            V.cw * ((M.genQueries.eval x).size + 1) ^ V.dw + 4 ≤
            (2 * cQ + V.cw * (cQ + 1) ^ V.dw + 5) * N ^ (dQ * max V.dw 1) := by
          have h2Q : 2 * (M.genQueries.eval x).size ≤ 2 * cQ * N ^ (dQ * max V.dw 1) := by
            have := Nat.mul_le_mul_left 2 hQsz
            have := Nat.mul_le_mul_left (2 * cQ) hNdQ
            linarith
          have hVterm : V.cw * ((M.genQueries.eval x).size + 1) ^ V.dw ≤
              V.cw * (cQ + 1) ^ V.dw * N ^ (dQ * max V.dw 1) := by
            have := Nat.mul_le_mul_left V.cw hQpow; linarith
          have hexp : (2 * cQ + V.cw * (cQ + 1) ^ V.dw + 5) * N ^ (dQ * max V.dw 1) =
              2 * cQ * N ^ (dQ * max V.dw 1) + V.cw * (cQ + 1) ^ V.dw * N ^ (dQ * max V.dw 1) +
              5 * N ^ (dQ * max V.dw 1) := by ring
          omega
        have hWbound : W.size ≤ cWit * N ^ (dQ + dQ * max V.dw 1) := by
          have hprod : S.length * (2 * (M.genQueries.eval x).size +
              V.cw * ((M.genQueries.eval x).size + 1) ^ V.dw + 4) ≤
              cQ * (2 * cQ + V.cw * (cQ + 1) ^ V.dw + 5) * N ^ (dQ + dQ * max V.dw 1) := by
            calc
              S.length * (2 * (M.genQueries.eval x).size +
                  V.cw * ((M.genQueries.eval x).size + 1) ^ V.dw + 4)
                  ≤ (cQ * N ^ dQ) *
                      ((2 * cQ + V.cw * (cQ + 1) ^ V.dw + 5) * N ^ (dQ * max V.dw 1)) :=
                    Nat.mul_le_mul hSlen hfactor
              _ = cQ * (2 * cQ + V.cw * (cQ + 1) ^ V.dw + 5) * N ^ (dQ + dQ * max V.dw 1) := by
                    rw [pow_add]; ring
          have h1d2 : 1 ≤ N ^ (dQ + dQ * max V.dw 1) := Nat.one_le_pow _ N hN
          have hexp : cWit * N ^ (dQ + dQ * max V.dw 1) =
              cQ * (2 * cQ + V.cw * (cQ + 1) ^ V.dw + 5) * N ^ (dQ + dQ * max V.dw 1) +
              N ^ (dQ + dQ * max V.dw 1) := by dsimp only [cWit]; ring
          omega
        have hdd_le : N ^ (dQ + dQ) ≤ N ^ dW := pow_le_pow_of_le hN (by dsimp only [dW]; omega)
        have hdw_le : N ^ (dQ + dQ * max V.dw 1) ≤ N ^ dW :=
          pow_le_pow_of_le hN (by dsimp only [dW]; omega)
        have h1W : 1 ≤ N ^ dW := Nat.one_le_pow dW N hN
        have hC2 : chainVal.size ≤ cChain * N ^ dW :=
          le_trans hChainSz (Nat.mul_le_mul_left cChain hdd_le)
        have hW2 : W.size ≤ cWit * N ^ dW :=
          le_trans hWbound (Nat.mul_le_mul_left cWit hdw_le)
        have hcWexp : cW * N ^ dW = cChain * N ^ dW + cWit * N ^ dW + 2 * N ^ dW := by
          dsimp only [cW]; ring
        have hsum : (Val.pair chainVal W).size = chainVal.size + W.size + 1 := rfl
        rw [hsum]
        dsimp only [N] at hC2 hW2 h1W hcWexp
        omega
      · -- Verification passes on `(.pair chainVal W)`.
        have hfoldSpec := checkAltChainList_iff M x m (chain.map wordToVal) false .nil
          (fun h => absurd h Bool.false_ne_true)
        have hfoldOk : (checkAltChainList M x m false .nil (chain.map wordToVal)).1 = true := by
          apply hfoldSpec.1.mpr
          refine ⟨?_, fun h => absurd h Bool.false_ne_true, ?_⟩
          · intro u hu
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
            refine ⟨by rw [valToWord_wordToVal], ?_⟩
            simpa [wordToVal] using (hc.2.2.1 v hv).1.trans hmy
          · intro i hi
            have hi' : i + 1 < chain.length := by simpa using hi
            have h1 : (chain.map wordToVal).getD i .nil = wordToVal (chain.getD i []) := by
              simp [List.getD, show i < chain.length by omega]
            have h2 : (chain.map wordToVal).getD (i + 1) .nil =
                wordToVal (chain.getD (i + 1) []) := by
              simp [List.getD, hi']
            rw [h1, h2, valToWord_wordToVal, valToWord_wordToVal]
            exact hc.2.2.2 i hi'
        have hfoldLast : (checkAltChainList M x m false .nil (chain.map wordToVal)).2 =
            wordToVal last := by
          have hmapNe : chain.map wordToVal ≠ [] := by intro h; exact hne (List.map_eq_nil_iff.mp h)
          rw [hfoldSpec.2 hmapNe, List.getLast_map]
        have hHeadEq : chainVal.fst = listToVal (List.replicate m (.bit false)) := by
          cases chain with
          | nil => exact absurd rfl hne
          | cons u t =>
            have hu : u = List.replicate m false := by simpa [hmy] using hc.2.1
            simp [chainVal, listToVal, hu, wordToVal, List.map_replicate]
        simp only [ver, checkPair, checkLen, checkHead, checkFold, checkTop, checkWit, foldRes,
          lastVec, topVec, zerosArg, mArg, qArg, xArg, tArg, chainArg, wArg, chainVal,
          PolyClocked.evalBool, PolyClocked.andB_eval, PolyClocked.comp_eval,
          PolyClocked.isPair_eval, PolyClocked.eqVal_eval, PolyClocked.listLenUnary_eval,
          PolyClocked.natSucc_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
          PolyClocked.mkPair_eval, PolyClocked.const_eval, poly_replicateVal_eval,
          checkAltChainFoldProg_eval, indicatorWordFromPairsProg_eval, Val.fst_pair, Val.snd_pair,
          Val.isPair, Val.toBool_bit, Bool.and_eq_true, valToList_listToVal, valToList_length,
          valToNat_natToVal, List.length_map, decide_eq_true_eq, true_and]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hclen]; rfl
        · simpa [chainVal, m, ParallelQueryMachine.queries, valToList_length] using hHeadEq
        · simpa [m, ParallelQueryMachine.queries, valToList_length] using hfoldOk
        · have hlast' : (checkAltChainList M x (valToNat (M.genQueries.eval x)) false .nil
              (chain.map wordToVal)).2 = wordToVal last := by
            simpa [m, ParallelQueryMachine.queries, valToList_length] using hfoldLast
          rw [hlast', hWmap, show valToNat (M.genQueries.eval x) = m from by
            rw [← valToList_length]; rfl, indicatorWord_filter_eq hlast_len]
          exact (bitVecSubProg_iff _ _).mpr (by rw [valToWord_wordToVal]; exact bitVecSub_refl last)
        · exact hWver
    · rintro ⟨wit, _, hAcc⟩
      cases wit with
      | nil =>
        simp [ver, checkPair, PolyClocked.evalBool, Val.isPair] at hAcc
      | bit b =>
        simp [ver, checkPair, PolyClocked.evalBool, Val.isPair] at hAcc
      | pair chainVal W =>
        simp only [ver, checkPair, checkLen, checkHead, checkFold, checkTop, checkWit, foldRes,
          lastVec, topVec, zerosArg, mArg, qArg, xArg, tArg, chainArg, wArg,
          PolyClocked.evalBool, PolyClocked.andB_eval, PolyClocked.comp_eval,
          PolyClocked.isPair_eval, PolyClocked.eqVal_eval, PolyClocked.listLenUnary_eval,
          PolyClocked.natSucc_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
          PolyClocked.mkPair_eval, PolyClocked.const_eval, poly_replicateVal_eval,
          checkAltChainFoldProg_eval, indicatorWordFromPairsProg_eval, Val.fst_pair, Val.snd_pair,
          Val.isPair, Val.toBool_bit, Bool.and_eq_true, valToList_length, valToNat_natToVal,
          decide_eq_true_eq, true_and] at hAcc
        rcases hAcc with ⟨hLenEq, hHeadEq, hFoldOk, hTopSub, hWit⟩
        have hmq : valToNat (M.genQueries.eval x) = m := by rw [← valToList_length]; rfl
        have hCLen : (valToList chainVal).length = valToNat tVal + 1 := by
          rw [valToList_length]
          exact natToVal_injective hLenEq
        have hCNe : valToList chainVal ≠ [] := by intro h; simp [h] at hCLen
        have hFoldSpec := checkAltChainList_iff M x m (valToList chainVal) false .nil
          (fun h => absurd h Bool.false_ne_true)
        have hFoldProps := hFoldSpec.1.mp (by simpa [hmq] using hFoldOk)
        have hFoldLast := hFoldSpec.2 hCNe
        let chain : List (List Bool) := (valToList chainVal).map valToWord
        have hChainLen : chain.length = valToNat tVal + 1 := by simp [chain, hCLen]
        have hChainNe : chain ≠ [] := by intro h; simp [h] at hChainLen
        have hSteps : ∀ i : ℕ, i + 1 < chain.length →
            bitVecStrictSub (chain.getD i []) (chain.getD (i + 1) []) ∧
            M.post.evalBool (.pair x (wordToVal (chain.getD i []))) ≠
              M.post.evalBool (.pair x (wordToVal (chain.getD (i + 1) []))) := by
          intro i hi
          have hi' : i + 1 < (valToList chainVal).length := by simpa [chain] using hi
          have h1 : chain.getD i [] = valToWord ((valToList chainVal).getD i .nil) := by
            simp [chain, List.getD, show i < (valToList chainVal).length by omega]
          have h2 : chain.getD (i + 1) [] = valToWord ((valToList chainVal).getD (i + 1) .nil) := by
            simp [chain, List.getD, hi']
          have hNorm1 : (valToList chainVal).getD i .nil =
              wordToVal (valToWord ((valToList chainVal).getD i .nil)) := by
            have hmem : (valToList chainVal).getD i .nil ∈ valToList chainVal := by
              simp [List.getD, show i < (valToList chainVal).length by omega]
            exact (hFoldProps.1 _ hmem).1
          have hNorm2 : (valToList chainVal).getD (i + 1) .nil =
              wordToVal (valToWord ((valToList chainVal).getD (i + 1) .nil)) := by
            have hmem : (valToList chainVal).getD (i + 1) .nil ∈ valToList chainVal := by
              simp [List.getD, hi']
            exact (hFoldProps.1 _ hmem).1
          rw [h1, h2, ← hNorm1, ← hNorm2]
          exact hFoldProps.2.2 i hi'
        have hLastSubTop : bitVecSub (chain.getLast hChainNe)
            (indicatorWord m ((valToList W).map (fun p => valToNat p.fst))) := by
          have hsub := (bitVecSubProg_iff _ _).mp hTopSub
          rw [hmq] at hsub
          rw [hFoldLast, valToWord_wordToVal] at hsub
          simpa [chain, List.getLast_map] using hsub
        have hTopSubY : bitVecSub (indicatorWord m ((valToList W).map (fun p => valToNat p.fst))) y := by
          have hWitSpec := (verifyIndexedWitnessesProg_iff V W (M.genQueries.eval x)).mp hWit
          refine ⟨by simp [indicatorWord, hmy], fun i hi hmem => ?_⟩
          have him : i < m := by simpa [indicatorWord] using hi
          have hiIn : i ∈ (valToList W).map (fun p => valToNat p.fst) := by
            simpa [indicatorWord, List.getD, him] using hmem
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hiIn
          obtain ⟨hwSz, hwAcc⟩ := hWitSpec p hp
          have hAtrue : A ((M.queries x).getD (valToNat p.fst) .nil) = true :=
            (hV _).mpr ⟨p.snd, hwSz, hwAcc⟩
          simp only [y, List.getD, List.getElem?_map, List.getElem?_eq_getElem him,
            Option.map_some, Option.getD_some]
          simpa [List.getD, List.getElem?_eq_getElem him] using hAtrue
        have hLastSubY : bitVecSub (chain.getLast hChainNe) y :=
          bitVecSub_trans hLastSubTop hTopSubY
        refine ⟨chain, ⟨by omega, ?_, ?_, hSteps⟩, hChainLen⟩
        · cases hcv : chainVal with
          | nil => rw [hcv] at hCNe; simp [valToList] at hCNe
          | bit b => rw [hcv] at hCNe; simp [valToList] at hCNe
          | pair h0 t0 =>
            rw [hcv] at hHeadEq
            simp only [Val.fst_pair] at hHeadEq
            have hhead : chain.headD [] = valToWord h0 := by simp [chain, hcv, valToList]
            rw [hhead, hHeadEq, hmy, hmq]
            have hrep : listToVal (List.replicate m (.bit false)) =
                wordToVal (List.replicate m false) := by
              simp [wordToVal, List.map_replicate]
            rw [hrep, valToWord_wordToVal]
        · intro u hu
          rw [List.mem_iff_getElem] at hu
          rcases hu with ⟨k, hk, rfl⟩
          have hget : chain[k] = chain.getD k [] := by simp [List.getD, hk]
          rw [hget]
          exact bitVecSub_trans
            (bitVecSub_last_of_chain (fun i hi => (hSteps i hi).1) hChainNe k hk) hLastSubY

/-- Shifted downward-monotone mind-change oracle `shiftedMindChangeOracle M A`:
on `Val.pair x kVal`, evaluates `hasShiftedMindChange (M.post x) y (valToNat kVal)`. -/
noncomputable def shiftedMindChangeOracle (M : ParallelQueryMachine) (A : Val → Bool) : Val → Bool
  | .pair x kVal =>
    hasShiftedMindChange (fun v => M.post.evalBool (.pair x (wordToVal v)))
      ((M.queries x).map A) (valToNat kVal)
  | _ => false

/-- **Shifted Mind-Change Oracle Membership in `NP` (`inNP_shiftedMindChangeOracle`):**
reduces via a single `PolyClocked` program to `disjointUnion (fun _ => true) (mindChangeOracle M A)`. -/
theorem inNP_shiftedMindChangeOracle (M : ParallelQueryMachine) {A : Val → Bool} (hA : InNP A) :
    InNP (shiftedMindChangeOracle M A) := by
  have hTrue : InNP (fun _ => true) :=
    ⟨⟨PolyClocked.const (.bit true), 1, 0⟩, fun x => by
      simp [NPVerifier.accepts, PolyClocked.evalBool]
      exact ⟨.nil, by simp [Val.size]⟩⟩
  have hUnion : InNP (disjointUnion (fun _ => true) (mindChangeOracle M A)) :=
    inNP_disjointUnion hTrue (inNP_mindChangeOracle M hA)
  apply inNP_closed_polyReduces _ hUnion
  let xArg := PolyClocked.fst
  let kArg := PolyClocked.snd
  let mArg := PolyClocked.comp PolyClocked.listLenUnary (PolyClocked.comp M.genQueries xArg)
  let zerosArg := PolyClocked.comp PolyClocked.replicateVal
    (PolyClocked.mkPair mArg (PolyClocked.const (.bit false)))
  let z0 := PolyClocked.comp M.post (PolyClocked.mkPair xArg zerosArg)
  let kIsZero := PolyClocked.eqVal (PolyClocked.comp PolyClocked.listLenUnary kArg)
    (PolyClocked.const .nil)
  let kPred := PolyClocked.comp PolyClocked.natSub
    (PolyClocked.mkPair kArg (PolyClocked.const (natToVal 1)))
  let onPair := PolyClocked.cond z0
    (PolyClocked.cond kIsZero
      (PolyClocked.mkPair (PolyClocked.const (.bit false)) (PolyClocked.const .nil))
      (PolyClocked.mkPair (PolyClocked.const (.bit true)) (PolyClocked.mkPair xArg kPred)))
    (PolyClocked.mkPair (PolyClocked.const (.bit true)) (PolyClocked.mkPair xArg kArg))
  let red := PolyClocked.cond PolyClocked.isPair onPair
    (PolyClocked.mkPair (PolyClocked.const (.bit true)) (PolyClocked.const .nil))
  refine ⟨red, fun inp => ?_⟩
  cases inp with
  | nil =>
    simp [shiftedMindChangeOracle, red, disjointUnion, mindChangeOracle, Val.isPair]
  | bit b =>
    simp [shiftedMindChangeOracle, red, disjointUnion, mindChangeOracle, Val.isPair]
  | pair x kVal =>
    have hrep : listToVal (List.replicate (M.queries x).length (.bit false)) =
        wordToVal (List.replicate ((M.queries x).map A).length false) := by
      simp [wordToVal, List.map_replicate]
    simp only [shiftedMindChangeOracle, hasShiftedMindChange, red, onPair, z0, kIsZero, kPred,
      zerosArg, mArg, xArg, kArg, PolyClocked.cond_eval, PolyClocked.isPair_eval,
      PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.const_eval,
      PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.listLenUnary_eval,
      poly_replicateVal_eval, PolyClocked.eqVal_eval, PolyClocked.natSub_eval,
      Val.isPair, Val.fst_pair, Val.snd_pair, Val.toBool_bit, valToList_length,
      valToNat_natToVal, ↓reduceIte]
    have hz : (M.post.eval (.pair x (listToVal (List.replicate (M.queries x).length (.bit false))))).toBool =
        M.post.evalBool (.pair x (wordToVal (List.replicate ((M.queries x).map A).length false))) := by
      rw [hrep]; rfl
    rw [show valToNat (M.genQueries.eval x) = (M.queries x).length from by
      rw [← valToList_length]; rfl]
    rw [hz]
    by_cases h0 : M.post.evalBool (.pair x (wordToVal (List.replicate ((M.queries x).map A).length false))) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      simp only [h0, Bool.true_eq_false, ↓reduceIte]
      by_cases hk : valToNat kVal = 0
      · have hkn : decide (natToVal (valToNat kVal) = .nil) = true := by rw [hk]; rfl
        rw [ite_eq_left_of_eq_true _ _ (eq_true hkn)]
        simp [hk, disjointUnion]
      · have hkn : decide (natToVal (valToNat kVal) = .nil) ≠ true := by
          intro h
          have heq : natToVal (valToNat kVal) = .nil := of_decide_eq_true h
          have hv : valToNat (natToVal (valToNat kVal)) = valToNat .nil := congrArg valToNat heq
          rw [valToNat_natToVal] at hv
          exact hk hv
        rw [ite_eq_right_of_eq_false _ _ (eq_false hkn)]
        simp only [hk, ↓reduceIte, disjointUnion, mindChangeOracle, valToNat_natToVal]
    · have h0f : M.post.evalBool (.pair x (wordToVal (List.replicate ((M.queries x).map A).length false))) = false :=
        Bool.eq_false_iff.mpr h0
      rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      simp only [h0f, ↓reduceIte, disjointUnion, mindChangeOracle]

/-- **Parallel `NP` Queries Collapse into `BH_{poly}(NP)` (`parallel_subset_polyMindChangeNP`):**
every `L ∈ P^{NP_{||}}` lies in `InMindChangePolyNP L`. -/
theorem parallel_subset_polyMindChangeNP {L : Val → Bool} (hL : InPParallelNP L) :
    InMindChangePolyNP L := by
  rcases hL with ⟨A, hA, M, hM⟩
  refine ⟨shiftedMindChangeOracle M A, inNP_shiftedMindChangeOracle M hA,
    PolyClocked.natSucc (PolyClocked.comp PolyClocked.listLenUnary M.genQueries), ?_, ?_⟩
  · intro x k _ hk
    simp only [shiftedMindChangeOracle, valToNat_natToVal] at hk ⊢
    exact hasShiftedMindChange_antitone (by omega) hk
  · intro x
    rw [← hM x, altDiff_eq_oddMax]
    have hlen : valToNat ((PolyClocked.natSucc
        (PolyClocked.comp PolyClocked.listLenUnary M.genQueries)).eval x) =
        ((M.queries x).map A).length + 1 := by
      simp [ParallelQueryMachine.queries, valToList_length, valToNat]
    rw [hlen]
    simp only [shiftedMindChangeOracle, valToNat_natToVal, ParallelQueryMachine.eval]
    exact (oddMax_hasShiftedMindChange (fun v => M.post.evalBool (.pair x (wordToVal v)))
      ((M.queries x).map A)).symm

/-- **`BH_{poly}(NP) ⊆ OddMax(NP)` (`polyMindChangeNP_subset_oddMaxNP`):**
immediate from `altDiff_eq_oddMax`. -/
theorem polyMindChangeNP_subset_oddMaxNP {L : Val → Bool} (hL : InMindChangePolyNP L) :
    InOddMaxNP L := by
  rcases hL with ⟨A, hA, lenProg, _, hEq⟩
  refine ⟨A, hA, lenProg, fun x => ?_⟩
  rw [hEq x, altDiff_eq_oddMax]

/-- `PolyClocked` odd-maximum evaluator on a list of answer bits `[b_1, ..., b_m]`:
maps `wordToVal bs` to `Val.bit (oddMax (fun k => bs.getD (k - 1) false) bs.length)`. -/
def oddMaxWordProg : PolyClocked :=
  -- Acc is `(stepIdx, bestIdx)`.
  let stepA := PolyClocked.comp PolyClocked.fst PolyClocked.foldAcc
  let bestA := PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc
  let nextStep := PolyClocked.natSucc stepA
  let nextBest := PolyClocked.cond PolyClocked.fst nextStep bestA
  let nextAcc := PolyClocked.mkPair nextStep nextBest
  let initVal : Val := .pair .nil .nil
  let raw := PolyClocked.of_fold (PolyClocked.const initVal) nextAcc 6 1 (fun inp pref hpref => by
    have hrec : ∀ (l : List Val) (s b : ℕ), b ≤ s →
        let res := l.foldl (fun acc h => nextAcc.eval (.pair h (.pair acc inp.snd)))
          (.pair (natToVal s) (natToVal b))
        ∃ b', b' ≤ s + l.length ∧ res = .pair (natToVal (s + l.length)) (natToVal b') := by
      intro l; induction l with
      | nil => intro s b hbs; exact ⟨b, by omega, rfl⟩
      | cons h t ih =>
        intro s b hbs
        simp only [List.foldl_cons, List.length_cons]
        have hs : nextAcc.eval (.pair h (.pair (.pair (natToVal s) (natToVal b)) inp.snd)) =
            .pair (natToVal (s + 1)) (natToVal (if h.toBool then s + 1 else b)) := by
          simp only [nextAcc, nextStep, nextBest, stepA, bestA, PolyClocked.mkPair_eval,
            PolyClocked.natSucc_eval, PolyClocked.cond_eval, PolyClocked.comp_eval,
            PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.foldAcc_eval,
            Val.fst_pair, Val.snd_pair, valToNat_natToVal]
          by_cases hb : h.toBool = true <;> simp [hb, natToVal]
        rw [hs]
        obtain ⟨b', hb', hres⟩ := ih (s + 1) (if h.toBool then s + 1 else b) (by split_ifs <;> omega)
        exact ⟨b', by omega, by simpa [Nat.add_assoc, Nat.add_comm 1] using hres⟩
    have h0 : (PolyClocked.const initVal).eval inp.snd = .pair (natToVal 0) (natToVal 0) := rfl
    rw [h0]
    obtain ⟨b', hb', hres⟩ := hrec pref 0 0 le_rfl
    rw [hres]
    have hplen : pref.length ≤ inp.size := by
      have h1 : pref.length ≤ (valToList inp.fst).length := List.IsPrefix.length_le hpref
      have h2 : (valToList inp.fst).length ≤ inp.fst.size := by
        rw [valToList_length]; exact Nat.le_of_lt (valToNat_lt_size _)
      have h3 := inp.fst_size_le
      omega
    simp only [Val.size, natToVal_size, pow_one]
    omega)
  (PolyClocked.comp PolyClocked.natOdd
    (PolyClocked.comp PolyClocked.snd
      (PolyClocked.comp raw (PolyClocked.mkPair PolyClocked.id (PolyClocked.const .nil))))).ofEq
    (fun w => .bit (oddMax (fun k => (valToWord w).getD (k - 1) false) (valToWord w).length))
    (fun w => by
      simp only [PolyClocked.comp_eval, poly_natOdd_eval, PolyClocked.snd_eval,
        PolyClocked.mkPair_eval, PolyClocked.id_eval, PolyClocked.const_eval, raw,
        PolyClocked.of_fold, PolyClocked.const_eval, Val.fst_pair, Val.snd_pair]
      rw [PolyClocked.foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (P : ℕ → Bool) (s : ℕ),
          (∀ i : ℕ, i < l.length → P (s + i + 1) = (l.getD i .nil).toBool) →
          l.foldl (fun acc h => nextAcc.eval (.pair h (.pair acc .nil)))
            (.pair (natToVal s) (natToVal (maxTrue P s))) =
            .pair (natToVal (s + l.length)) (natToVal (maxTrue P (s + l.length))) := by
        intro l; induction l with
        | nil =>
          intro P s _; simp
        | cons h t ih =>
          intro P s hP
          simp only [List.foldl_cons, List.length_cons]
          have hP0 : P (s + 1) = h.toBool := by simpa [List.getD] using hP 0 (by simp)
          have hstep : nextAcc.eval
              (.pair h (.pair (.pair (natToVal s) (natToVal (maxTrue P s))) .nil)) =
              .pair (natToVal (s + 1)) (natToVal (maxTrue P (s + 1))) := by
            simp only [nextAcc, nextStep, nextBest, stepA, bestA, PolyClocked.mkPair_eval,
              PolyClocked.natSucc_eval, PolyClocked.cond_eval, PolyClocked.comp_eval,
              PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.foldAcc_eval,
              Val.fst_pair, Val.snd_pair, valToNat_natToVal, maxTrue, hP0]
            by_cases hb : h.toBool = true <;> simp [hb, natToVal]
          rw [hstep]
          have htail : ∀ i : ℕ, i < t.length → P (s + 1 + i + 1) = (t.getD i .nil).toBool := by
            intro i hi
            have h1 := hP (i + 1) (by simp; omega)
            have h2 : s + 1 + i + 1 = s + (i + 1) + 1 := by omega
            simpa [h2, List.getD] using h1
          have hres := ih P (s + 1) htail
          have hlen : s + 1 + t.length = s + (t.length + 1) := by omega
          simpa [hlen] using hres
      let P : ℕ → Bool := fun k => (valToWord w).getD (k - 1) false
      have h0 : initVal = .pair (natToVal 0) (natToVal (maxTrue P 0)) := rfl
      rw [h0]
      have hP : ∀ i : ℕ, i < (valToList w).length →
          P (0 + i + 1) = ((valToList w).getD i .nil).toBool := by
        intro i hi
        simp [P, valToWord, List.getD, hi]
      rw [hrec (valToList w) P 0 hP]
      simp only [Val.snd_pair, Nat.zero_add, valToNat_natToVal]
      simp [oddMax, P, valToWord])

/-- **`OddMax(NP) ⊆ P^{NP_{||}}` (`oddMaxNP_subset_parallel`):**
evaluating `oddMax (A (x, ·)) m` takes `m` parallel queries `(x, 1), ..., (x, m)` to `A`. -/
theorem oddMaxNP_subset_parallel {L : Val → Bool} (hL : InOddMaxNP L) :
    InPParallelNP L := by
  rcases hL with ⟨A, hA, boundProg, hEq⟩
  let genQ := PolyClocked.comp
    (PolyClocked.listMap (PolyClocked.mkPair PolyClocked.snd
      (PolyClocked.natSucc PolyClocked.fst)))
    (PolyClocked.mkPair (PolyClocked.comp PolyClocked.natRange boundProg) PolyClocked.id)
  let postP := PolyClocked.comp oddMaxWordProg PolyClocked.snd
  refine ⟨A, hA, ⟨genQ, postP⟩, fun x => ?_⟩
  rw [hEq x]
  have hQ : (ParallelQueryMachine.mk genQ postP).queries x =
      (List.range (valToNat (boundProg.eval x))).map (fun j => Val.pair x (natToVal (j + 1))) := by
    simp only [ParallelQueryMachine.queries, genQ, PolyClocked.comp_eval, PolyClocked.mkPair_eval,
      PolyClocked.id_eval, poly_natRange_eval]
    rw [poly_listMap_eval]
    simp only [Val.fst_pair, Val.snd_pair, valToList_listToVal, List.map_map]
    apply List.map_congr_left
    intro j _
    simp [PolyClocked.mkPair_eval, PolyClocked.snd_eval, PolyClocked.natSucc_eval,
      PolyClocked.fst_eval, valToNat_natToVal, natToVal]
  simp only [ParallelQueryMachine.eval, postP, PolyClocked.evalBool, PolyClocked.comp_eval,
    PolyClocked.snd_eval, Val.snd_pair, Val.toBool_bit, hQ]
  rw [show oddMaxWordProg.eval (wordToVal (((List.range (valToNat (boundProg.eval x))).map
      (fun j => Val.pair x (natToVal (j + 1)))).map A)) =
      .bit (oddMax (fun k => (valToWord (wordToVal (((List.range (valToNat (boundProg.eval x))).map
        (fun j => Val.pair x (natToVal (j + 1)))).map A))).getD (k - 1) false)
        (valToWord (wordToVal (((List.range (valToNat (boundProg.eval x))).map
          (fun j => Val.pair x (natToVal (j + 1)))).map A))).length) from rfl]
  simp only [Val.toBool_bit, valToWord_wordToVal, List.length_map, List.length_range]
  unfold oddMax
  have hmax : ∀ n : ℕ, n ≤ valToNat (boundProg.eval x) →
      maxTrue (fun k => A (.pair x (natToVal k))) n =
      maxTrue (fun k => (((List.range (valToNat (boundProg.eval x))).map
        (fun j => Val.pair x (natToVal (j + 1)))).map A).getD (k - 1) false) n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      unfold maxTrue
      have hget : (((List.range (valToNat (boundProg.eval x))).map
          (fun j => Val.pair x (natToVal (j + 1)))).map A).getD n false =
          A (.pair x (natToVal (n + 1))) := by
        simp [List.getD, show n < valToNat (boundProg.eval x) by omega]
      simp only [Nat.add_sub_cancel, hget]
      rw [ih (by omega)]
  rw [hmax _ le_rfl]

/-- **`P^{NP_{||}} ⊆ OddMax(NP)` (`parallel_subset_oddMaxNP`).** -/
theorem parallel_subset_oddMaxNP {L : Val → Bool} (hL : InPParallelNP L) :
    InOddMaxNP L :=
  polyMindChangeNP_subset_oddMaxNP (parallel_subset_polyMindChangeNP hL)

/-- **`OddMax(NP) ⊆ BH_{poly}(NP)` (`oddMaxNP_subset_polyMindChangeNP`).** -/
theorem oddMaxNP_subset_polyMindChangeNP {L : Val → Bool} (hL : InOddMaxNP L) :
    InMindChangePolyNP L :=
  parallel_subset_polyMindChangeNP (oddMaxNP_subset_parallel hL)

/-- **`BH_{poly}(NP) ⊆ P^{NP_{||}}` (`polyMindChangeNP_subset_parallel`).** -/
theorem polyMindChangeNP_subset_parallel {L : Val → Bool} (hL : InMindChangePolyNP L) :
    InPParallelNP L :=
  oddMaxNP_subset_parallel (polyMindChangeNP_subset_oddMaxNP hL)

/-- Every fixed Boolean-hierarchy level `BH_k(NP)` sits inside `BH_{poly}(NP)` (and hence `Θ₂^P`). -/
theorem inBHK_subset_inMindChangePolyNP {k : ℕ} {L : Val → Bool} (hL : InBHK k L) :
    InMindChangePolyNP L := by
  rcases hL with ⟨A, hNP, hMono, hEq⟩
  -- Pack `A 1, ..., A k` into a single `NP` language `B (.pair x (natToVal i)) = A i x`.
  have hPack : ∀ m : ℕ, m ≤ k →
      ∃ B : Val → Bool, InNP B ∧ B .nil = false ∧
        ∀ x i, 1 ≤ i → i ≤ m → B (.pair x (natToVal i)) = A i x := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => false, ⟨⟨PolyClocked.const (.bit false), 1, 0⟩, fun _ => by
        simp [NPVerifier.accepts, PolyClocked.evalBool]⟩, rfl, fun _ _ h1 h2 => by omega⟩
    | succ m ih =>
      intro hmk
      obtain ⟨Bprev, hBprev, hBprevNil, hBspec⟩ := ih (by omega)
      have hAm : InNP (A (m + 1)) := hNP (m + 1) (by omega) hmk
      let B : Val → Bool := fun inp =>
        match inp with
        | .pair x iVal =>
          if valToNat iVal = m + 1 then A (m + 1) x else Bprev (.pair x iVal)
        | _ => false
      have hB_inNP : InNP B := by
        apply inNP_closed_polyReduces _ (inNP_disjointUnion hAm hBprev)
        let isTop := PolyClocked.eqVal
          (PolyClocked.comp PolyClocked.listLenUnary PolyClocked.snd)
          (PolyClocked.const (natToVal (m + 1)))
        let onPair := PolyClocked.cond isTop
          (PolyClocked.mkPair (PolyClocked.const (.bit false)) PolyClocked.fst)
          (PolyClocked.mkPair (PolyClocked.const (.bit true)) PolyClocked.id)
        let red := PolyClocked.cond PolyClocked.isPair onPair
          (PolyClocked.mkPair (PolyClocked.const (.bit true)) (PolyClocked.const .nil))
        refine ⟨red, fun inp => ?_⟩
        cases inp with
        | nil =>
          simp [B, red, disjointUnion, Val.isPair, hBprevNil]
        | bit b =>
          simp [B, red, disjointUnion, Val.isPair, hBprevNil]
        | pair x iVal =>
          simp only [B, red, onPair, isTop, PolyClocked.cond_eval, PolyClocked.isPair_eval,
            PolyClocked.eqVal_eval, PolyClocked.comp_eval, PolyClocked.listLenUnary_eval,
            PolyClocked.snd_eval, PolyClocked.const_eval, PolyClocked.mkPair_eval,
            PolyClocked.fst_eval, PolyClocked.id_eval, Val.isPair, Val.fst_pair, Val.snd_pair,
            Val.toBool_bit, valToList_length, ↓reduceIte]
          by_cases htop : valToNat iVal = m + 1
          · simp [htop, disjointUnion]
          · have hne : natToVal (valToNat iVal) ≠ natToVal (m + 1) :=
              fun h => htop (natToVal_injective h)
            simp [htop, hne, disjointUnion]
      refine ⟨B, hB_inNP, rfl, fun x i h1 him => ?_⟩
      simp only [B, valToNat_natToVal]
      by_cases htop : i = m + 1
      · subst htop; simp
      · simp only [htop, ↓reduceIte]
        exact hBspec x i h1 (by omega)
  obtain ⟨B, hBNP, _, hBspec⟩ := hPack k le_rfl
  -- Restrict `B` to `1 ≤ i ≤ k` so downward monotonicity holds for all `i ≥ 1`.
  let B' : Val → Bool := fun inp =>
    match inp with
    | .pair x iVal =>
      if 1 ≤ valToNat iVal ∧ valToNat iVal ≤ k then B (.pair x iVal) else false
    | _ => false
  have hB'_inNP : InNP B' := by
    have hFalse : InNP (fun _ => false) :=
      ⟨⟨PolyClocked.const (.bit false), 1, 0⟩, fun _ => by
        simp [NPVerifier.accepts, PolyClocked.evalBool]⟩
    apply inNP_closed_polyReduces _ (inNP_disjointUnion hBNP hFalse)
    let iLen := PolyClocked.comp PolyClocked.listLenUnary PolyClocked.snd
    let inRange := PolyClocked.andB
      (PolyClocked.comp PolyClocked.natLe (PolyClocked.mkPair (PolyClocked.const (natToVal 1)) iLen))
      (PolyClocked.comp PolyClocked.natLe (PolyClocked.mkPair iLen (PolyClocked.const (natToVal k))))
    let red := PolyClocked.cond (PolyClocked.andB PolyClocked.isPair inRange)
      (PolyClocked.mkPair (PolyClocked.const (.bit false)) PolyClocked.id)
      (PolyClocked.mkPair (PolyClocked.const (.bit true)) (PolyClocked.const .nil))
    refine ⟨red, fun inp => ?_⟩
    cases inp with
    | nil => simp [B', red, disjointUnion, Val.isPair]
    | bit b => simp [B', red, disjointUnion, Val.isPair]
    | pair x iVal =>
      simp only [B', red, inRange, iLen, PolyClocked.cond_eval, PolyClocked.andB_eval,
        PolyClocked.isPair_eval, PolyClocked.comp_eval, PolyClocked.natLe_eval,
        PolyClocked.mkPair_eval, PolyClocked.const_eval, PolyClocked.listLenUnary_eval,
        PolyClocked.snd_eval, PolyClocked.id_eval, Val.isPair, Val.fst_pair, Val.snd_pair,
        Val.toBool_bit, valToList_length, valToNat_natToVal, Bool.true_and]
      by_cases h1 : 1 ≤ valToNat iVal ∧ valToNat iVal ≤ k
      · simp [h1.1, h1.2, disjointUnion]
      · have hcond : (decide (1 ≤ valToNat iVal) && decide (valToNat iVal ≤ k)) = false := by
          cases hd1 : decide (1 ≤ valToNat iVal) <;> cases hd2 : decide (valToNat iVal ≤ k)
          · rfl
          · rfl
          · rfl
          · exfalso; exact h1 ⟨of_decide_eq_true hd1, of_decide_eq_true hd2⟩
        simp [h1, hcond, disjointUnion]
  refine ⟨B', hB'_inNP, PolyClocked.const (natToVal k), ?_, ?_⟩
  · intro x i hi1 hsucc
    simp only [B', valToNat_natToVal] at hsucc ⊢
    split_ifs at hsucc with hrg
    · have hi_le : i ≤ k := by omega
      have h1 : B (.pair x (natToVal (i + 1))) = A (i + 1) x := hBspec x (i + 1) (by omega) hrg.2
      have h2 : B (.pair x (natToVal i)) = A i x := hBspec x i hi1 hi_le
      rw [h1] at hsucc
      simp only [hi1, hi_le, and_self, ↓reduceIte, h2]
      exact hMono i hi1 (by omega) x hsucc
  · intro x
    rw [hEq x]
    simp only [PolyClocked.const_eval, valToNat_natToVal]
    have hagree : ∀ m : ℕ, m ≤ k →
        altDiff (fun i => A i x) m = altDiff (fun i => B' (.pair x (natToVal i))) m := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hmk
        unfold altDiff
        have hstep : B' (.pair x (natToVal (m + 1))) = A (m + 1) x := by
          simp [B', valToNat_natToVal, hmk, hBspec x (m + 1) (by omega) hmk]
        rw [hstep, ih (by omega)]
    exact hagree k le_rfl

/-- **Flagship Theorem 1: Wagner (1987) Four-Way Collapse of `Θ₂^P` (`theta2_four_way_characterization`):**
for every language `L : Val → Bool`,
`P^{NP_{||}} = P^{NP[O(log n)]} = BH_{poly}(NP) = OddMax(NP)`. -/
theorem theta2_four_way_characterization (L : Val → Bool) :
    (InPParallelNP L ↔ InPLogNP L) ∧
    (InPParallelNP L ↔ InMindChangePolyNP L) ∧
    (InPParallelNP L ↔ InOddMaxNP L) :=
  ⟨⟨parallel_subset_adaptiveLog, adaptiveLog_subset_parallel⟩,
   ⟨parallel_subset_polyMindChangeNP, polyMindChangeNP_subset_parallel⟩,
   ⟨parallel_subset_oddMaxNP, oddMaxNP_subset_parallel⟩⟩

end PNP.Wagner87BinarySearchAndLogQueriesCore




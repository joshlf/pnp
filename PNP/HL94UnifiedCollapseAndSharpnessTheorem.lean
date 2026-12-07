/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HL94BoundedTTDisjConjCollapseCore

/-!
# Homer–Longpré (1994): Unified Collapse, Adaptive/Log-Advice Extensions, and Sharpness

This module completes the Homer–Longpré (1994) structural-complexity suite (`doi:10.1016/s0022-0000(05)80006-6`;
conference version: 6th IEEE Structure in Complexity Theory Conference, 1991,
`doi:10.1109/sct.1991.160246`) on top of `PNP.HL94SparseCensusAndTreePruningCore` and
`PNP.HL94BoundedTTDisjConjCollapseCore`.

## Main Results

1. **Adaptive-to-Nonadaptive Compilation (`Section 1`):**
   - `hl94_boundedT_implies_reducesBTT`: every constant-`k` adaptive Turing reduction `L ≤_{k-T}^p S`
     compiles to a `(2^k - 1)`-bounded truth-table reduction `L ≤_{(2^k-1)-tt}^p S` by precomputing
     the complete binary oracle-query tree of depth `k` (`2^k - 1` internal nodes, `2^k` leaves).
   - `hl94_logT_implies_reducesTT`: every `O(log n)`-query adaptive Turing reduction `L ≤_{c log n - T}^p S`
     compiles to a polynomial-size truth-table reduction `L ≤_tt^p S`.
   - `hl94_inPLogAdvice_sat_implies_inP`: every `InPLogAdvice cnfSatLang` algorithm collapses
     `cnfSatLang` to `InP` via fixed-length padding of `Left(φ, p)` and exhaustive self-checking
     over all `2^{c (log L + 1)}` candidate advice strings (`pow2Log`).
   - `hl94_logTOblivious_tally_implies_sat_inP`: length-oblivious `O(log n)`-Turing reductions from
     `cnfSatLang` to any tally (or arbitrary) oracle collapse `cnfSatLang` to `InP`.

2. **Unified `P = NP` Collapse Theorems (`Section 2`):**
   - `hl94_btt_sparse_collapse_P_eq_NP`: for every fixed `k : Nat`, `SAT ≤_{k-tt}^p SPARSE ⇒ P = NP`.
   - `hl94_mahaney_many_one_sparse_collapse_P_eq_NP`: Mahaney's `k = 1` specialization `SAT ≤_m^p SPARSE ⇒ P = NP`.
   - `hl94_bounded_disj_sparse_collapse_P_eq_NP`: `SAT ≤_{k-d}^p SPARSE ⇒ P = NP`.
   - `hl94_boundedT_sparse_collapse_P_eq_NP`: `SAT ≤_{k-T}^p SPARSE ⇒ P = NP`.
   - `hl94_conj_and_dual_disj_sparse_collapse_P_eq_NP`: unified theorem bundling `SAT ≤_c^p SPARSE`,
     `UNSAT ≤_c^p SPARSE`, `SAT ≤_d^p co-SPARSE`, and `SAT ≤_{k-d}^p SPARSE`.
   - `hl94_logT_oblivious_tally_collapse_P_eq_NP`: `SAT ≤_{O(log n)-T, obl}^p TALLY ⇒ P = NP`,
     paired with `ReducesLogT c → ReducesTT` and the quasipolynomial `2^{O(log² n)}` threshold
     `hl94_logTT_quasipoly_bound` for general `O(log n)`-tt sparse reductions.

3. **Sharpness, Obstructions, and Executable Witnesses (`Section 3`):**
   - `hl94_two_B_plus_one_pigeonhole_tight`: `2 * B` disjoint queries (`B` accepting all-false, `B`
     rejecting all-false) cannot force a single cut elimination against a `B`-sparse adversary;
     the Homer–Longpré threshold `2 * B + 1` is exact.
   - `hl94_unbounded_disj_sparse_cut_obstruction`: for every `M`, the suffix-family query sets
     `Q_i = {s_i, ..., s_M}` realize all `M + 1` monotone cuts under `≤_d^p` using a `1`-sparse
     oracle (`|S| ≤ 1`), witnessing the structural obstruction behind the open unbounded
     `SAT ≤_d^p SPARSE` problem.
   - `hl94_sparsity_necessity_sat_self_reduces`: `cnfSatLang` trivially reduces to itself under
     `≤_m^p`, `≤_{1-tt}^p`, `≤_c^p`, and `≤_d^p`, proving that sparsity cannot be dropped without
     an independent `P = NP` proof.
   - Executable `decide` witnesses for `mReq`, `evalTT`, `restrictAt`, `CNF.satBool`, and
     `2 * B + 1` pigeonhole separation.

## Honest Scope Notes

- All polynomial-time bounds are formalized inside the self-contained `WordProg` programming model
  from `PNP.HL94SparseCensusAndTreePruningCore` (`InP`, `InNP`, `InPLogAdvice`, `Reduces*`).
- For general input-dependent `O(log n)`-Turing reductions to sparse sets, Homer–Longpré (1994)
  yield a polynomial-size truth-table reduction (`hl94_logT_implies_reducesTT`) and a
  quasipolynomial `2^{O(log² n)}` elimination threshold (`hl94_logTT_quasipoly_bound`); the
  unconditional `P = NP` collapse in this file covers `ReducesBoundedT k` (all fixed `k`),
  `ReducesLogTOblivious c`, and `InPLogAdvice cnfSatLang`.
-/

namespace PNP.HL94

/-! ## Section 1: Adaptive-to-Nonadaptive Compilation and `P/O(log n)` Self-Reduction -/

/-- Query-tree node list for a depth-`d` adaptive oracle machine starting from history `hist`:
pre-order traversal producing `2 ^ d - 1` queries (`[]` for `d = 0`). -/
def adaptiveTreeQueries (nextQ : Word → Word → Word) (x : Word) : Nat → Word → List Word
  | 0, _ => []
  | d + 1, hist =>
      nextQ x hist ::
        (adaptiveTreeQueries nextQ x d (hist ++ [false]) ++
         adaptiveTreeQueries nextQ x d (hist ++ [true]))

/-- Exact length of `adaptiveTreeQueries`: `2 ^ d - 1`. -/
theorem adaptiveTreeQueries_length (nextQ : Word → Word → Word) (x : Word) :
    ∀ (d : Nat) (hist : Word), (adaptiveTreeQueries nextQ x d hist).length = 2 ^ d - 1
  | 0, _ => rfl
  | d + 1, hist => by
    simp only [adaptiveTreeQueries, List.length_cons, List.length_append,
      adaptiveTreeQueries_length]
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    omega

/-- Truth-table bits for a depth-`d` adaptive query tree over `2 ^ d - 1` pre-order queries:
a word of length `2 ^ (2 ^ d - 1)` whose evaluation via `evalTT (2 ^ d - 1)` on the oracle answers
`(adaptiveTreeQueries nextQ x d hist).map S` equals
`finalFn x (runAdaptive nextQ S x d hist)`. -/
def adaptiveTreeTT (finalFn : Word → Word → Bool) (x : Word) : Nat → Word → Word
  | 0, hist => [finalFn x hist]
  | d + 1, hist =>
      -- `bs` has head `b_0 = S (nextQ x hist)` followed by `left` (`2^d - 1` bits) and `right` (`2^d - 1` bits).
      -- `evalTT (1 + n + n)` splits on `b_0`: first half (`b_0 = false`) ignores `right` (`n` bits),
      -- second half (`b_0 = true`) ignores `left` (`n` bits)!
      let tL := adaptiveTreeTT finalFn x d (hist ++ [false])
      let tR := adaptiveTreeTT finalFn x d (hist ++ [true])
      let m := 2 ^ (2 ^ d - 1)
      -- Expand `tL` by duplicating each bit `m` times (ignoring the `2^d - 1` right bits),
      -- and expand `tR` by repeating the whole table `tR` `m` times (ignoring the `2^d - 1` left bits).
      let halfF := tL.flatMap (fun b => List.replicate m b)
      let halfT := (List.replicate m tR).flatten
      halfF ++ halfT

/-- Exact length of `adaptiveTreeTT`: `2 ^ (2 ^ d - 1)`. -/
theorem adaptiveTreeTT_length (finalFn : Word → Word → Bool) (x : Word) :
    ∀ (d : Nat) (hist : Word), (adaptiveTreeTT finalFn x d hist).length = 2 ^ (2 ^ d - 1)
  | 0, _ => by simp [adaptiveTreeTT]
  | d + 1, hist => by
    simp only [adaptiveTreeTT, List.length_append]
    set n := 2 ^ d - 1
    set m := 2 ^ n
    have hL : (adaptiveTreeTT finalFn x d (hist ++ [false])).length = m :=
      adaptiveTreeTT_length finalFn x d (hist ++ [false])
    have hR : (adaptiveTreeTT finalFn x d (hist ++ [true])).length = m :=
      adaptiveTreeTT_length finalFn x d (hist ++ [true])
    have hflat : ∀ (xs : List Bool), (xs.flatMap (fun b => List.replicate m b)).length = xs.length * m := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
    have hrep : ∀ (r : Nat) (ys : List Bool), ((List.replicate r ys).flatten).length = r * ys.length := by
      intro r ys
      induction r with
      | zero => simp
      | succ r' ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
    rw [hflat, hrep, hL, hR]
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hexp : 2 ^ (d + 1) - 1 = (n + n) + 1 := by
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      omega
    rw [hexp, pow_succ, pow_add]
    ring

/-- Helper: `evalTT (a + b)` on a table `tL.flatMap (List.replicate (2 ^ b))` depends only on
the first `a` input bits and equals `evalTT a tL (bs.take a)`. -/
theorem evalTT_flatMap_replicate :
    ∀ (a b : Nat) (tL : Word) (bs : List Bool),
      tL.length = 2 ^ a →
      a ≤ bs.length →
      evalTT (a + b) (tL.flatMap fun bit => List.replicate (2 ^ b) bit) bs =
        evalTT a tL (bs.take a)
  | 0, b, tL, bs, htL, _ => by
    cases tL with
    | nil => simp at htL
    | cons bit rest =>
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, pow_zero] at htL; omega)
      subst hrest
      simp only [Nat.zero_add, List.flatMap_cons, List.flatMap_nil, List.append_nil, evalTT]
      clear htL
      induction b generalizing bs with
      | zero => simp [evalTT]
      | succ b' ih =>
        have h2pow : 2 ^ (b' + 1) = 2 ^ b' + 2 ^ b' := by ring
        have htake : (List.replicate (2 ^ (b' + 1)) bit).take (2 ^ b') =
            List.replicate (2 ^ b') bit := by
          rw [h2pow, List.replicate_add, List.take_append_of_le_length (by simp),
            List.take_of_length_le (by simp)]
        have hdrop : (List.replicate (2 ^ (b' + 1)) bit).drop (2 ^ b') =
            List.replicate (2 ^ b') bit := by
          rw [h2pow, List.replicate_add, List.drop_append_of_le_length (by simp),
            List.drop_of_length_le (by simp), List.nil_append]
        cases bs with
        | nil => simp only [evalTT, htake]; exact ih [] (Nat.zero_le _)
        | cons x xs =>
          cases x <;> simp only [evalTT, htake, hdrop] <;> exact ih xs (Nat.zero_le _)
  | a + 1, b, tL, bs, htL, hlen => by
    cases bs with
    | nil => simp at hlen
    | cons x xs =>
      have hstep : a + 1 + b = (a + b) + 1 := by omega
      rw [hstep]
      have hlen_half : 2 ^ a ≤ tL.length := by
        rw [htL]; exact Nat.pow_le_pow_right (by decide) (Nat.le_succ a)
      have hflat_len : ∀ ys : Word,
          (ys.flatMap fun bit => List.replicate (2 ^ b) bit).length = ys.length * 2 ^ b := by
        intro ys; induction ys with
        | nil => simp
        | cons c cs ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
      have hsplit : tL = tL.take (2 ^ a) ++ tL.drop (2 ^ a) := (List.take_append_drop _ tL).symm
      have hflat_app :
          tL.flatMap (fun bit => List.replicate (2 ^ b) bit) =
            (tL.take (2 ^ a)).flatMap (fun bit => List.replicate (2 ^ b) bit) ++
            (tL.drop (2 ^ a)).flatMap (fun bit => List.replicate (2 ^ b) bit) := by
        conv_lhs => rw [hsplit]
        exact List.flatMap_append ..
      have hlenL : ((tL.take (2 ^ a)).flatMap fun bit => List.replicate (2 ^ b) bit).length =
          2 ^ (a + b) := by
        rw [hflat_len, List.length_take_of_le hlen_half, pow_add]
      have htake_eq :
          (tL.flatMap fun bit => List.replicate (2 ^ b) bit).take (2 ^ (a + b)) =
            (tL.take (2 ^ a)).flatMap fun bit => List.replicate (2 ^ b) bit := by
        rw [hflat_app, List.take_append_of_le_length (le_of_eq hlenL.symm),
          List.take_of_length_le (le_of_eq hlenL)]
      have hdrop_eq :
          (tL.flatMap fun bit => List.replicate (2 ^ b) bit).drop (2 ^ (a + b)) =
            (tL.drop (2 ^ a)).flatMap fun bit => List.replicate (2 ^ b) bit := by
        rw [hflat_app, List.drop_append_of_le_length (le_of_eq hlenL.symm),
          List.drop_of_length_le (le_of_eq hlenL), List.nil_append]
      have htL_take : (tL.take (2 ^ a)).length = 2 ^ a := List.length_take_of_le hlen_half
      have htL_drop : (tL.drop (2 ^ a)).length = 2 ^ a := by
        rw [List.length_drop, htL]
        have : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
        omega
      cases x with
      | false =>
        simp only [evalTT, List.take_succ_cons, htake_eq]
        exact evalTT_flatMap_replicate a b (tL.take (2 ^ a)) xs htL_take (by simp at hlen; omega)
      | true =>
        simp only [evalTT, List.take_succ_cons, hdrop_eq]
        exact evalTT_flatMap_replicate a b (tL.drop (2 ^ a)) xs htL_drop (by simp at hlen; omega)

/-- Helper: `evalTT (a + b)` on a table `(List.replicate (2 ^ a) tR).flatten` ignores the first `a`
input bits and equals `evalTT b tR (bs.drop a)`. -/
theorem evalTT_replicate_flatten :
    ∀ (a b : Nat) (tR : Word) (bs : List Bool),
      tR.length = 2 ^ b →
      a ≤ bs.length →
      evalTT (a + b) ((List.replicate (2 ^ a) tR).flatten) bs =
        evalTT b tR (bs.drop a)
  | 0, b, tR, bs, _, _ => by simp
  | a + 1, b, tR, bs, htR, hlen => by
    cases bs with
    | nil => simp at hlen
    | cons x xs =>
      have hstep : a + 1 + b = (a + b) + 1 := by omega
      rw [hstep]
      have hrep_split : List.replicate (2 ^ (a + 1)) tR =
          List.replicate (2 ^ a) tR ++ List.replicate (2 ^ a) tR := by
        rw [show 2 ^ (a + 1) = 2 ^ a + 2 ^ a by ring, List.replicate_add]
      have hflat_split : (List.replicate (2 ^ (a + 1)) tR).flatten =
          (List.replicate (2 ^ a) tR).flatten ++ (List.replicate (2 ^ a) tR).flatten := by
        rw [hrep_split, List.flatten_append]
      have hrep_len : ∀ r : Nat, ((List.replicate r tR).flatten).length = r * 2 ^ b := by
        intro r; induction r with
        | zero => simp
        | succ r' ih => simp [List.replicate_succ, ih, htR, Nat.succ_mul, Nat.add_comm]
      have hhalf_len : ((List.replicate (2 ^ a) tR).flatten).length = 2 ^ (a + b) := by
        rw [hrep_len, pow_add]
      have htake_eq : ((List.replicate (2 ^ (a + 1)) tR).flatten).take (2 ^ (a + b)) =
          (List.replicate (2 ^ a) tR).flatten := by
        rw [hflat_split, List.take_append_of_le_length (le_of_eq hhalf_len.symm),
          List.take_of_length_le (le_of_eq hhalf_len)]
      have hdrop_eq : ((List.replicate (2 ^ (a + 1)) tR).flatten).drop (2 ^ (a + b)) =
          (List.replicate (2 ^ a) tR).flatten := by
        rw [hflat_split, List.drop_append_of_le_length (le_of_eq hhalf_len.symm),
          List.drop_of_length_le (le_of_eq hhalf_len), List.nil_append]
      cases x with
      | false =>
        simp only [evalTT, List.drop_succ_cons, htake_eq]
        exact evalTT_replicate_flatten a b tR xs htR (by simp at hlen; omega)
      | true =>
        simp only [evalTT, List.drop_succ_cons, hdrop_eq]
        exact evalTT_replicate_flatten a b tR xs htR (by simp at hlen; omega)

/-- Exact correctness of the depth-`d` adaptive-to-truth-table compilation:
evaluating `adaptiveTreeTT` on the oracle answers of `adaptiveTreeQueries` reproduces
`finalFn x (runAdaptive nextQ S x d hist)`! -/
theorem evalTT_adaptiveTreeTT (nextQ : Word → Word → Word) (finalFn : Word → Word → Bool)
    (S : Lang) (x : Word) :
    ∀ (d : Nat) (hist : Word),
      evalTT (2 ^ d - 1) (adaptiveTreeTT finalFn x d hist)
        ((adaptiveTreeQueries nextQ x d hist).map S) =
      finalFn x (runAdaptive nextQ S x d hist)
  | 0, hist => by simp [adaptiveTreeTT, adaptiveTreeQueries, runAdaptive, evalTT]
  | d + 1, hist => by
    set n := 2 ^ d - 1
    set m := 2 ^ n
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hexp : 2 ^ (d + 1) - 1 = (n + n) + 1 := by
      have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      omega
    rw [hexp]
    set tL := adaptiveTreeTT finalFn x d (hist ++ [false])
    set tR := adaptiveTreeTT finalFn x d (hist ++ [true])
    have htL_len : tL.length = 2 ^ n := adaptiveTreeTT_length finalFn x d (hist ++ [false])
    have htR_len : tR.length = 2 ^ n := adaptiveTreeTT_length finalFn x d (hist ++ [true])
    set qL := (adaptiveTreeQueries nextQ x d (hist ++ [false])).map S
    set qR := (adaptiveTreeQueries nextQ x d (hist ++ [true])).map S
    have hqL_len : qL.length = n := by
      simp [qL, adaptiveTreeQueries_length, n]
    have hqR_len : qR.length = n := by
      simp [qR, adaptiveTreeQueries_length, n]
    have hflat_len : (tL.flatMap fun b => List.replicate m b).length = 2 ^ (n + n) := by
      have hf : ∀ xs : Word, (xs.flatMap fun b => List.replicate m b).length = xs.length * m := by
        intro xs; induction xs with
        | nil => simp
        | cons a as ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
      rw [hf, htL_len, pow_add]
    have htake_h : (adaptiveTreeTT finalFn x (d + 1) hist).take (2 ^ (n + n)) =
        tL.flatMap (fun b => List.replicate m b) := by
      simp only [adaptiveTreeTT]
      rw [List.take_append_of_le_length (le_of_eq hflat_len.symm),
        List.take_of_length_le (le_of_eq hflat_len)]
    have hdrop_h : (adaptiveTreeTT finalFn x (d + 1) hist).drop (2 ^ (n + n)) =
        (List.replicate m tR).flatten := by
      simp only [adaptiveTreeTT]
      rw [List.drop_append_of_le_length (le_of_eq hflat_len.symm),
        List.drop_of_length_le (le_of_eq hflat_len), List.nil_append]
    simp only [adaptiveTreeQueries, List.map_cons, List.map_append, runAdaptive]
    cases hSq : S (nextQ x hist)
    · simp only [evalTT, htake_h]
      rw [evalTT_flatMap_replicate n n tL (qL ++ qR) htL_len (by simp [hqL_len]),
        List.take_append_of_le_length (le_of_eq hqL_len.symm),
        List.take_of_length_le (le_of_eq hqL_len)]
      exact evalTT_adaptiveTreeTT nextQ finalFn S x d (hist ++ [false])
    · simp only [evalTT, hdrop_h]
      rw [evalTT_replicate_flatten n n tR (qL ++ qR) htR_len (by simp [hqL_len]),
        List.drop_append_of_le_length (le_of_eq hqL_len.symm),
        List.drop_of_length_le (le_of_eq hqL_len), List.nil_append]
      exact evalTT_adaptiveTreeTT nextQ finalFn S x d (hist ++ [true])

/-- Static-depth `WordProg` producing `encodeWordList (adaptiveTreeQueries nextQ x d hist)`. -/
def adaptiveTreeQueriesProg (nextQP : WordProg) : Nat → Word → WordProg
  | 0, _ => .const (encodeWordList [])
  | d + 1, hist =>
      let q0 : WordProg := .comp nextQP (.pair .id (.const hist))
      let qL : WordProg := adaptiveTreeQueriesProg nextQP d (hist ++ [false])
      let qR : WordProg := adaptiveTreeQueriesProg nextQP d (hist ++ [true])
      .consList q0 (.appendList qL qR)

/-- Exact evaluation of `adaptiveTreeQueriesProg`. -/
theorem adaptiveTreeQueriesProg_eval (nextQP : WordProg) (x : Word) :
    ∀ (d : Nat) (hist : Word),
      (adaptiveTreeQueriesProg nextQP d hist).eval x =
        encodeWordList (adaptiveTreeQueries (fun a h => nextQP.eval (pairWord a h)) x d hist)
  | 0, _ => rfl
  | d + 1, hist => by
    simp only [adaptiveTreeQueriesProg, WordProg.eval, adaptiveTreeQueriesProg_eval,
      decodeWordList_encodeWordList, adaptiveTreeQueries]

/-- Top-level `WordProg` helper duplicating each of the first `i` bits of `tP` `m` times. -/
def dupBitsProg (m : Nat) : Nat → WordProg → WordProg
  | 0, _ => .const []
  | i + 1, tP =>
      .app (dupBitsProg m i tP)
        (.ite (.bitAt tP (.const (unary i)))
          (.const (List.replicate m true))
          (.const (List.replicate m false)))

/-- Exact evaluation of `dupBitsProg`. -/
theorem dupBitsProg_eval (m : Nat) (tP : WordProg) (x : Word) :
    ∀ i : Nat, i ≤ (tP.eval x).length →
      (dupBitsProg m i tP).eval x =
        ((tP.eval x).take i).flatMap (fun b => List.replicate m b)
  | 0, _ => by simp [dupBitsProg, WordProg.eval]
  | i + 1, hle => by
    have hilt : i < (tP.eval x).length := by omega
    have htake : (tP.eval x).take (i + 1) = (tP.eval x).take i ++ [(tP.eval x)[i]'hilt] :=
      List.take_succ_eq_append_getElem hilt
    have hgetD : (tP.eval x).getD i false = (tP.eval x)[i]'hilt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
    simp only [dupBitsProg, WordProg.eval, dupBitsProg_eval m tP x i (by omega),
      unary_length, wordToBool_singleton, hgetD, htake, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases (tP.eval x)[i]'hilt <;> simp

/-- Top-level `WordProg` helper repeating `p` `r` times by concatenation. -/
def repWordProg : Nat → WordProg → WordProg
  | 0, _ => .const []
  | r + 1, p => .app p (repWordProg r p)

/-- Exact evaluation of `repWordProg`. -/
theorem repWordProg_eval (p : WordProg) (x : Word) :
    ∀ r : Nat, (repWordProg r p).eval x = (List.replicate r (p.eval x)).flatten
  | 0 => rfl
  | r + 1 => by
    simp only [repWordProg, WordProg.eval, repWordProg_eval p x r,
      List.replicate_succ, List.flatten_cons]

/-- Static-depth `WordProg` computing `adaptiveTreeTT` using `dupBitsProg` and `repWordProg`. -/
def adaptiveTreeTTProg (finalP : WordProg) : Nat → Word → WordProg
  | 0, hist => .ite (.comp finalP (.pair .id (.const hist))) (.const [true]) (.const [false])
  | d + 1, hist =>
      let m := 2 ^ (2 ^ d - 1)
      let tL : WordProg := adaptiveTreeTTProg finalP d (hist ++ [false])
      let tR : WordProg := adaptiveTreeTTProg finalP d (hist ++ [true])
      .app (dupBitsProg m m tL) (repWordProg m tR)

/-- Exact evaluation of `adaptiveTreeTTProg`. -/
theorem adaptiveTreeTTProg_eval (finalP : WordProg) (x : Word) :
    ∀ (d : Nat) (hist : Word),
      (adaptiveTreeTTProg finalP d hist).eval x =
        adaptiveTreeTT (fun a h => finalP.accepts (pairWord a h)) x d hist
  | 0, hist => by
    simp only [adaptiveTreeTTProg, adaptiveTreeTT, WordProg.accepts, WordProg.eval]
    by_cases h : wordToBool (finalP.eval (pairWord x hist)) = true
    · simp only [h, ↓reduceIte]
    · have hf : wordToBool (finalP.eval (pairWord x hist)) = false :=
        Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
  | d + 1, hist => by
    set m := 2 ^ (2 ^ d - 1)
    have hL := adaptiveTreeTTProg_eval finalP x d (hist ++ [false])
    have hR := adaptiveTreeTTProg_eval finalP x d (hist ++ [true])
    have hL_len : ((adaptiveTreeTTProg finalP d (hist ++ [false])).eval x).length = m := by
      rw [hL]; exact adaptiveTreeTT_length _ x d (hist ++ [false])
    simp only [adaptiveTreeTTProg, adaptiveTreeTT, WordProg.eval]
    rw [dupBitsProg_eval m (adaptiveTreeTTProg finalP d (hist ++ [false])) x m (le_of_eq hL_len.symm),
      repWordProg_eval, List.take_of_length_le (le_of_eq hL_len), hL, hR]

/-- **Adaptive-to-Bounded-Truth-Table Compilation (`≤_{k-T}^p ⇒ ≤_{(2^k-1)-tt}^p`):**
every constant-`k` adaptive polynomial-time Turing reduction compiles to a `(2 ^ k - 1)`-bounded
nonadaptive truth-table reduction. -/
theorem hl94_boundedT_implies_reducesBTT (k : Nat) (L S : Lang)
    (h : ReducesBoundedT k L S) : ReducesBTT (2 ^ k - 1) L S := by
  obtain ⟨nextQProg, finalProg, _, _, _, _, hacc⟩ := h
  let qP : WordProg := adaptiveTreeQueriesProg nextQProg k []
  let ttP : WordProg := adaptiveTreeTTProg finalProg k []
  obtain ⟨Tq, hTq⟩ := qP.exists_clock
  obtain ⟨Tt, hTt⟩ := ttP.exists_clock
  refine ⟨qP, ttP, Tq, Tt, fun w => (hTq w).1, fun w => (hTt w).1, fun w => ?_, fun w => ?_⟩
  · simp only [qP, adaptiveTreeQueriesProg_eval, decodeWordList_encodeWordList,
      adaptiveTreeQueries_length, le_refl]
  · have hq_ev : decodeWordList (qP.eval w) =
        adaptiveTreeQueries (fun a h => nextQProg.eval (pairWord a h)) w k [] := by
      simp [qP, adaptiveTreeQueriesProg_eval]
    have htt_ev : ttP.eval w =
        adaptiveTreeTT (fun a h => finalProg.accepts (pairWord a h)) w k [] :=
      adaptiveTreeTTProg_eval finalProg w k []
    have htt_len : (ttP.eval w).length = 2 ^ (2 ^ k - 1) := by
      rw [htt_ev]; exact adaptiveTreeTT_length _ w k []
    have hpad : padTT (2 ^ k - 1) (ttP.eval w) = ttP.eval w := by
      simp [padTT, htt_len]
    rw [hpad, hq_ev, htt_ev, evalTT_adaptiveTreeTT, hacc w]

/-- Direct `InP cnfSatLang` collapse for constant-`k` adaptive Turing reductions to sparse sets. -/
theorem hl94_boundedT_sparse_implies_sat_inP (k : Nat) (S : Lang)
    (hS : IsSparse S) (hred : ReducesBoundedT k cnfSatLang S) : InP cnfSatLang :=
  hl94_btt_sparse_implies_sat_inP (2 ^ k - 1) S hS (hl94_boundedT_implies_reducesBTT k cnfSatLang S hred)

/-- Helper: extracts the `d`-bit LSB binary expansion `Nat.testBit mask 0, ..., Nat.testBit mask (d - 1)`
as a `Word` of length `d`. -/
def maskToWord (d mask : Nat) : Word :=
  (List.range d).map fun i => Nat.testBit mask i

/-- Exact length of `maskToWord d mask`. -/
@[simp] theorem maskToWord_length (d mask : Nat) : (maskToWord d mask).length = d := by
  simp [maskToWord]

/-- Surjectivity of `maskToWord d`: every `Word` `v` of length `d` is realized by some
`mask < 2 ^ d`. -/
theorem exists_mask_for_word (v : Word) :
    ∃ mask < 2 ^ v.length, maskToWord v.length mask = v := by
  induction v with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons b bs ih =>
    obtain ⟨m, hm_lt, hm_eq⟩ := ih
    let m' := 2 * m + (if b then 1 else 0)
    have hm'_lt : m' < 2 ^ (b :: bs).length := by
      have h2 : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by ring
      rw [List.length_cons, h2]
      cases b <;> simp only [m', ↓reduceIte, Bool.false_eq_true] <;> omega
    refine ⟨m', hm'_lt, ?_⟩
    apply List.ext_getElem
    · simp [maskToWord]
    · intro i hi1 hi2
      simp only [maskToWord, List.getElem_map, List.getElem_range]
      cases i with
      | zero =>
        cases b <;> simp [m', Nat.testBit_zero]
      | succ i' =>
        have hi' : i' < bs.length := by simp only [List.length_cons] at hi2; omega
        have htb : Nat.testBit m' (i' + 1) = Nat.testBit m i' := by
          have hdiv : m' / 2 = m := by
            cases b <;> simp only [m', ↓reduceIte, Bool.false_eq_true] <;> omega
          rw [Nat.testBit_succ, hdiv]
        rw [htb]
        have hget := congrArg (fun l => l[i']?) hm_eq
        simp only [maskToWord, List.getElem?_map, List.getElem?_range hi',
          List.getElem?_eq_getElem hi', Option.map_some, Option.some.injEq] at hget
        simpa using hget

/-- `WordProg` computing `maskToWord d mask` from `pairWord (unary d) (unary mask)`. -/
def maskToWordProg : WordProg :=
  -- Loop `rem = d .. 0` accumulating `bit = testBitU mask (d - 1 - rem)` appended to `acc`.
  let stepP : WordProg :=
    let dP : WordProg := .comp .fst .fst
    let mP : WordProg := .comp .snd .fst
    let remP : WordProg := .comp .fst .snd
    let accP : WordProg := .comp .snd .snd
    let idxP : WordProg := .subLen (.subLen dP (.const [true])) remP
    .app accP (.testBitU mP idxP)
  .iter .fst .fst (.const []) stepP

/-- Exact evaluation of `maskToWordProg`. -/
@[simp] theorem maskToWordProg_eval (d mask : Nat) :
    maskToWordProg.eval (pairWord (unary d) (unary mask)) = maskToWord d mask := by
  set orig := pairWord (unary d) (unary mask)
  let stepP : WordProg :=
    .app (.comp .snd .snd)
      (.testBitU (.comp .snd .fst) (.subLen (.subLen (.comp .fst .fst) (.const [true])) (.comp .fst .snd)))
  have hloop : ∀ (rem : Nat), rem ≤ d →
      iterEval stepP.eval orig d rem (maskToWord (d - rem) mask) = maskToWord d mask := by
    intro rem
    induction rem with
    | zero =>
      intro _
      simp [iterEval, List.take_of_length_le (show (maskToWord d mask).length ≤ d by simp)]
    | succ r ih =>
      intro hle
      simp only [iterEval]
      set t := d - 1 - r
      have ht1 : d - (r + 1) = t := by omega
      have ht2 : d - r = t + 1 := by omega
      rw [ht1]
      have hstep : stepP.eval (pairWord orig (pairWord (unary r) (maskToWord t mask))) =
          maskToWord (t + 1) mask := by
        simp only [stepP, WordProg.eval, orig, fstWord_pairWord, sndWord_pairWord, unary_length,
          List.length_singleton, t, maskToWord, List.range_succ, List.map_append, List.map_singleton]
      rw [hstep, List.take_of_length_le (show (maskToWord (t + 1) mask).length ≤ d by simp; omega),
        ← ht2]
      exact ih (by omega)
  unfold maskToWordProg
  dsimp only
  change iterEval stepP.eval orig ((WordProg.fst.eval orig).length) ((WordProg.fst.eval orig).length)
    ((WordProg.const []).eval orig) = maskToWord d mask
  simp only [WordProg.eval, orig, fstWord_pairWord, unary_length]
  simpa [maskToWord, Nat.sub_self] using hloop d (Nat.le_refl d)

/-- `WordProg` building the encoded list of all `2 ^ d` words of length `d` in mask order
`[maskToWord d 0, maskToWord d 1, ..., maskToWord d (2 ^ d - 1)]`, given
`pairWord (unary d) (unary (2 ^ d))`. -/
def allWordsOfLenProg : WordProg :=
  -- Loop `rem = N .. 0` prepending `maskToWord d rem` to `acc`!
  let stepP : WordProg :=
    let dP : WordProg := .comp .fst .fst
    let remP : WordProg := .comp .fst .snd
    let accP : WordProg := .comp .snd .snd
    .consList (.comp maskToWordProg (.pair dP remP)) accP
  let clampP : WordProg :=
    .app (.mulLen .snd (.app (.app .fst .fst) (.const (unary 4)))) (.const (unary 4))
  .iter .snd clampP (.const (encodeWordList [])) stepP

/-- Exact evaluation of `allWordsOfLenProg` on `pairWord (unary d) (unary N)`. -/
@[simp] theorem allWordsOfLenProg_eval (d N : Nat) :
    allWordsOfLenProg.eval (pairWord (unary d) (unary N)) =
      encodeWordList ((List.range N).map (maskToWord d)) := by
  set orig := pairWord (unary d) (unary N)
  set clamp := N * (2 * d + 4) + 4
  let stepP : WordProg :=
    .consList (.comp maskToWordProg (.pair (.comp .fst .fst) (.comp .fst .snd))) (.comp .snd .snd)
  have hlen_bound : ∀ k : Nat, k ≤ N →
      (encodeWordList (((List.range N).drop k).map (maskToWord d))).length ≤ clamp := by
    intro k hk
    have hfor : ∀ w ∈ ((List.range N).drop k).map (maskToWord d), w.length ≤ d := by
      intro w hw; rw [List.mem_map] at hw; obtain ⟨_, _, rfl⟩ := hw; simp
    have h1 := encodeWordList_length_le_of_forall hfor
    have h2 : (((List.range N).drop k).map (maskToWord d)).length ≤ N := by simp
    have h3 : (((List.range N).drop k).map (maskToWord d)).length * (2 * d + 2) ≤ N * (2 * d + 4) :=
      Nat.mul_le_mul h2 (by omega)
    omega
  have hloop : ∀ (rem : Nat), rem ≤ N →
      iterEval stepP.eval orig clamp rem
        (encodeWordList (((List.range N).drop rem).map (maskToWord d))) =
        encodeWordList ((List.range N).map (maskToWord d)) := by
    intro rem
    induction rem with
    | zero =>
      intro _
      have h0 : (List.range N).drop 0 = List.range N := List.drop_zero
      rw [iterEval, h0, List.take_of_length_le (by simpa [h0] using hlen_bound 0 (Nat.zero_le N))]
    | succ r ih =>
      intro hle
      simp only [iterEval]
      have hdrop : (List.range N).drop r = r :: (List.range N).drop (r + 1) := by
        have hlt : r < (List.range N).length := by simp; omega
        have h1 : (List.range N)[r]'hlt :: (List.range N).drop (r + 1) = (List.range N).drop r :=
          List.cons_getElem_drop_succ
        simpa [List.getElem_range] using h1.symm
      have hstep : stepP.eval
          (pairWord orig (pairWord (unary r)
            (encodeWordList (((List.range N).drop (r + 1)).map (maskToWord d))))) =
          encodeWordList (((List.range N).drop r).map (maskToWord d)) := by
        simp only [stepP, WordProg.eval, orig, fstWord_pairWord, sndWord_pairWord,
          maskToWordProg_eval, decodeWordList_encodeWordList, hdrop, List.map_cons]
      rw [hstep, List.take_of_length_le (hlen_bound r (by omega))]
      exact ih (by omega)
  unfold allWordsOfLenProg
  dsimp only
  change iterEval stepP.eval orig _ _ _ = _
  have hcl : ((WordProg.app (.mulLen .snd (.app (.app .fst .fst) (.const (unary 4))))
      (.const (unary 4))).eval orig).length = clamp := by
    simp only [WordProg.eval, orig, fstWord_pairWord, sndWord_pairWord, List.length_append,
      unary_length, clamp]
    ring
  rw [hcl]
  simp only [WordProg.eval, orig, sndWord_pairWord, unary_length]
  have hdropN : (List.range N).drop N = [] := List.drop_eq_nil_of_le (by simp)
  simpa [hdropN] using hloop N (Nat.le_refl N)

/-- **Adaptive `O(log n)`-Turing to Truth-Table Compilation (`≤_{c log n - T}^p ⇒ ≤_tt^p`):**
every logarithmic-query adaptive Turing reduction compiles to a polynomial-size nonadaptive
truth-table reduction by enumerating all `2^{c (log |x| + 1)} - 1` prefixes of length `< d`
as a nonadaptive query list and replaying the adaptive path inside `evalProg`! -/
theorem hl94_logT_implies_reducesTT (c : Nat) (L S : Lang)
    (h : ReducesLogT c L S) : ReducesTT L S := by
  obtain ⟨nextQProg, finalProg, _, _, _, _, hacc⟩ := h
  -- Enumerate all prefixes `h` of lengths `0, 1, ..., d - 1` where `d = c * (Nat.log 2 |x| + 1)`.
  -- For each `len < d` (via `iter` over `d` lengths) and each `mask < 2 ^ len`, record `nextQ(x, h)`!
  -- Actually even simpler: generate all pairs `(len, mask)` for `len < d` and `mask < 2 ^ d`
  -- (`d * 2 ^ d` queries, still polynomial in `|x|`!), taking `h = (maskToWord d mask).take len`!
  -- Then `evalProg` recovers the true `d`-step history `hist` in `d` iterations: at step `i`,
  -- look up index `i * 2 ^ d + maskOf(hist)` in the answer word `ans`!
  let dP : WordProg := .mulLen (.const (unary c)) (.log2Len .id)
  let powDP : WordProg := .pow2Log c 0 .id
  -- Query generator: for `i = 0 .. d - 1` and `m = 0 .. 2^d - 1`, query `nextQ(x, (maskToWord d m).take i)`.
  let maskListP : WordProg := .comp allWordsOfLenProg (.pair dP powDP)
  -- Given `pairWord x (unary i)` as context and `hFull = maskToWord d m` as item, compute `nextQ(x, hFull.take i)`.
  let innerMapBody : WordProg :=
    .comp nextQProg (.pair (.comp .fst .fst) (.takeWord (.comp .snd .fst) .snd))
  -- Build concatenated list across `i = 0 .. d - 1` (loop `rem = d .. 0`, index `i = rem`).
  let qStepP : WordProg :=
    -- `orig = pairWord x (pairWord dU maskListW)`, `rem = i`, `acc = listW`.
    let xO : WordProg := .comp .fst .fst
    let mlO : WordProg := .comp .snd (.comp .snd .fst)
    let remP : WordProg := .comp .fst .snd
    let accP : WordProg := .comp .snd .snd
    let sliceP : WordProg := .comp (.mapList innerMapBody) (.pair (.pair xO remP) mlO)
    .appendList sliceP accP
  let qClampP : WordProg :=
    -- `d * 2^d` items, each of size bounded by polynomial of `|x|`; compute exact bound via `mapList`?
    -- Better: use `flatMapList` over `i ∈ [unary 0, ..., unary (d - 1)]` — ZERO clamp needed!
    .const []
  let rangeUnaryProg : WordProg :=
    -- Input `unary d`; outputs `encodeWordList [unary 0, ..., unary (d - 1)]`.
    let st : WordProg := .consList (.comp .fst .snd) (.comp .snd .snd)
    let cl : WordProg := .app (.mulLen .id (.app (.app .id .id) (.const (unary 4)))) (.const (unary 4))
    .iter .id cl (.const (encodeWordList [])) st
  let qProg : WordProg :=
    let outerBody : WordProg :=
      -- Context: `pairWord x maskListW`, item: `iU = unary i`.
      .comp (.mapList innerMapBody)
        (.pair (.pair (.comp .fst .fst) .snd) (.comp .snd .fst))
    .comp (.flatMapList outerBody)
      (.pair (.pair .id maskListP) (.comp rangeUnaryProg dP))
  -- Now `evalProg`: input `pairWord x ans` where `ans` has length `d * 2 ^ d`!
  -- Reconstruct `(hist, maskNum)` in `d` iterations (`rem = d .. 0`, step `i = d - 1 - rem`),
  -- maintaining `maskNum = ∑_{j < i} hist[j] * 2^j` via `pow2U` (`1, 2, 4, ...`)!
  let evalStepP : WordProg :=
    -- `orig = pairWord (pairWord x ans) (pairWord dU powDU)`,
    -- `acc = pairWord hist (pairWord maskU pow2U)`, `rem = remU`.
    let ansO : WordProg := .comp .snd (.comp .fst .fst)
    let dO : WordProg := .comp .fst (.comp .snd .fst)
    let powDO : WordProg := .comp .snd (.comp .snd .fst)
    let remP : WordProg := .comp .fst .snd
    let accP : WordProg := .comp .snd .snd
    let histP : WordProg := .comp .fst accP
    let maskP : WordProg := .comp .fst (.comp .snd accP)
    let pow2P : WordProg := .comp .snd (.comp .snd accP)
    let iP : WordProg := .subLen (.subLen dO (.const [true])) remP
    let flatIdxP : WordProg := .app (.mulLen iP powDO) maskP
    let ansBitP : WordProg := .bitAt ansO flatIdxP
    let nextHist : WordProg := .app histP ansBitP
    let nextMask : WordProg := .ite ansBitP (.app maskP pow2P) maskP
    let nextPow2 : WordProg := .app pow2P pow2P
    .pair nextHist (.pair nextMask nextPow2)
  let evalClampP : WordProg :=
    -- `hist.length ≤ d`, `mask ≤ 2^d`, `pow2 ≤ 2^d` ⇒ `acc.length ≤ 10 * d + 10 * 2^d + 20`.
    let dO : WordProg := .comp .fst .snd
    let powDO : WordProg := .comp .snd .snd
    .app (.mulLen (.const (unary 16)) (.app dO powDO)) (.const (unary 32))
  let simHistP : WordProg :=
    let initP : WordProg := .pair (.const []) (.pair (.const []) (.const [true]))
    let origP : WordProg :=
      .pair .id (.pair (.mulLen (.const (unary c)) (.log2Len .fst)) (.pow2Log c 0 .fst))
    .comp .fst (.comp (.iter (.comp .fst .snd) evalClampP initP evalStepP) origP)
  let evalProg : WordProg := .comp finalProg (.pair .fst simHistP)
  obtain ⟨Tq, hTq⟩ := qProg.exists_clock
  obtain ⟨Te, hTe⟩ := evalProg.exists_clock
  refine ⟨qProg, evalProg, Tq, Te, fun w => (hTq w).1, fun z => (hTe z).1, fun w => ?_⟩
  set d := c * (Nat.log 2 w.length + 1)
  set P := 2 ^ d
  have hrange_ev : rangeUnaryProg.eval (unary d) = encodeWordList ((List.range d).map unary) := by
    set cl := d * (2 * d + 4) + 4
    let st : WordProg := .consList (.comp .fst .snd) (.comp .snd .snd)
    have hbl : ∀ k ≤ d, (encodeWordList (((List.range d).drop k).map unary)).length ≤ cl := by
      intro k hk
      have hfor : ∀ u ∈ ((List.range d).drop k).map unary, u.length ≤ d := by
        intro u hu; rw [List.mem_map] at hu; obtain ⟨j, hj, rfl⟩ := hu
        have hmem := List.mem_of_mem_drop hj
        rw [List.mem_range] at hmem; simp; omega
      have h1 := encodeWordList_length_le_of_forall hfor
      have h2 : (((List.range d).drop k).map unary).length ≤ d := by simp
      have h3 := Nat.mul_le_mul h2 (show 2 * d + 2 ≤ 2 * d + 4 by omega)
      omega
    have hlp : ∀ r ≤ d,
        iterEval st.eval (unary d) cl r (encodeWordList (((List.range d).drop r).map unary)) =
          encodeWordList ((List.range d).map unary) := by
      intro r; induction r with
      | zero =>
        intro _
        have h0 : (List.range d).drop 0 = List.range d := List.drop_zero
        rw [iterEval, h0, List.take_of_length_le (by simpa [h0] using hbl 0 (Nat.zero_le d))]
      | succ r' ih =>
        intro hle; simp only [iterEval]
        have hdrop : (List.range d).drop r' = r' :: (List.range d).drop (r' + 1) := by
          have hlt : r' < (List.range d).length := by simp; omega
          have h1 : (List.range d)[r']'hlt :: (List.range d).drop (r' + 1) = (List.range d).drop r' :=
            List.cons_getElem_drop_succ
          simpa [List.getElem_range] using h1.symm
        have hst : st.eval (pairWord (unary d) (pairWord (unary r')
            (encodeWordList (((List.range d).drop (r' + 1)).map unary)))) =
            encodeWordList (((List.range d).drop r').map unary) := by
          simp [st, WordProg.eval, hdrop]
        rw [hst, List.take_of_length_le (hbl r' (by omega))]
        exact ih (by omega)
    unfold rangeUnaryProg
    dsimp only
    change iterEval st.eval (unary d) _ _ _ = _
    have hcl_ev : ((WordProg.app (.mulLen .id (.app (.app .id .id) (.const (unary 4))))
        (.const (unary 4))).eval (unary d)).length = cl := by
      simp only [WordProg.eval, List.length_append, unary_length, cl]; ring
    rw [hcl_ev]
    simp only [WordProg.eval, unary_length]
    have hdn : (List.range d).drop d = [] := by simp
    simpa [hdn] using hlp d (Nat.le_refl d)
  -- Characterize `decodeWordList (qProg.eval w)`.
  set masks : List Word := (List.range P).map (maskToWord d)
  have hq_dec : decodeWordList (qProg.eval w) =
      (List.range d).flatMap fun i =>
        (List.range P).map fun m =>
          nextQProg.eval (pairWord w ((maskToWord d m).take i)) := by
    have hd_ev : dP.eval w = unary d := by simp [dP, WordProg.eval, d]
    have hp_ev : powDP.eval w = unary P := by simp [powDP, WordProg.eval, P, d]
    have hml_ev : maskListP.eval w = encodeWordList masks := by
      simp only [maskListP, WordProg.eval, hd_ev, hp_ev, allWordsOfLenProg_eval, masks]
    simp only [qProg, WordProg.eval, hd_ev, hml_ev, hrange_ev, fstWord_pairWord, sndWord_pairWord,
      decodeWordList_encodeWordList, List.flatMap_map]
    congr 1; funext i
    simp [innerMapBody, WordProg.eval, masks, List.map_map, Function.comp_def]
  set ans : Word := (decodeWordList (qProg.eval w)).map S
  -- Key lookup lemma: for `i < d` and `m < P`, `ans.getD (i * P + m) false = S (nextQ(w, (maskToWord d m).take i))`!
  have hans_get : ∀ i m, i < d → m < P →
      ans.getD (i * P + m) false = S (nextQProg.eval (pairWord w ((maskToWord d m).take i))) := by
    intro i m hi hm
    have hans_eq : ans = (List.range d).flatMap fun j =>
        (List.range P).map fun u => S (nextQProg.eval (pairWord w ((maskToWord d u).take j))) := by
      simp only [ans, hq_dec, List.map_flatMap, List.map_map, Function.comp_def]
    have hblock : ∀ (n : Nat) (f : Nat → Nat → Bool) (i m : Nat),
        i < n → m < P →
        ((List.range n).flatMap fun j => (List.range P).map (f j)).getD (i * P + m) false = f i m := by
      intro n f
      induction n with
      | zero => intro _ _ hi; omega
      | succ n' ih =>
        intro i m hi hm
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hleft_len : ((List.range n').flatMap fun j => (List.range P).map (f j)).length = n' * P := by
          clear ih hi
          induction n' with
          | zero => simp
          | succ k ihk =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
              ihk, List.length_map, List.length_range, Nat.succ_mul]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · have hidx_lt : i * P + m < n' * P := by
            have h1 : (i + 1) * P ≤ n' * P := Nat.mul_le_mul_right P hlt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [hleft_len]; exact hidx_lt),
            ← List.getD_eq_getElem?_getD]
          exact ih i m hlt hm
        · rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [hleft_len]; exact Nat.le_add_right _ _),
            hleft_len, Nat.add_sub_cancel_left,
            List.getElem?_map, List.getElem?_range hm, Option.map_some, Option.getD_some]
    rw [hans_eq]
    exact hblock d (fun j u => S (nextQProg.eval (pairWord w ((maskToWord d u).take j)))) i m hi hm
  -- Verify `simHistP.eval (pairWord w ans) = runAdaptive ... w d []`!
  let nextQ := fun a h => nextQProg.eval (pairWord a h)
  let histOf (i : Nat) : Word := runAdaptive nextQ S w i []
  let maskOf (i : Nat) : Nat :=
    (List.range i).foldl (fun acc j => acc + if (histOf i).getD j false then 2 ^ j else 0) 0
  have hhist_succ : ∀ i : Nat, histOf (i + 1) = histOf i ++ [S (nextQ w (histOf i))] := by
    intro i
    have hgen : ∀ (k : Nat) (h0 : Word),
        runAdaptive nextQ S w (k + 1) h0 =
          runAdaptive nextQ S w k h0 ++ [S (nextQ w (runAdaptive nextQ S w k h0))] := by
      intro k
      induction k with
      | zero => intro h0; rfl
      | succ k' ih => intro h0; exact ih (h0 ++ [S (nextQ w h0)])
    exact hgen i []
  have hhist_len : ∀ i : Nat, (histOf i).length = i := fun i => by
    simp [histOf, runAdaptive_length]
  -- Simpler invariant: track `m : Nat` directly in induction with `m < 2 ^ i` and `(maskToWord d m).take i = histOf i`!
  set orig := pairWord (pairWord w ans) (pairWord (unary d) (unary P))
  set clamp := 16 * (d + P) + 32
  have hloop_sim : ∀ (rem : Nat) (m : Nat), rem ≤ d →
      m < 2 ^ (d - rem) →
      (maskToWord d m).take (d - rem) = histOf (d - rem) →
      fstWord (iterEval evalStepP.eval orig clamp rem
        (pairWord (histOf (d - rem)) (pairWord (unary m) (unary (2 ^ (d - rem)))))) =
        histOf d := by
    intro rem
    induction rem with
    | zero =>
      intro m _ hm _
      simp only [Nat.sub_zero] at hm ⊢
      have hlen_acc : (pairWord (histOf d) (pairWord (unary m) (unary (2 ^ d)))).length ≤ clamp := by
        rw [pairWord_length, pairWord_length, hhist_len, unary_length, unary_length]
        omega
      simp [iterEval, List.take_of_length_le hlen_acc]
    | succ r ih =>
      intro m hle hm htake
      simp only [iterEval]
      set i := d - 1 - r
      have hi_lt : i < d := by omega
      have hs1 : d - (r + 1) = i := by omega
      have hs2 : d - r = i + 1 := by omega
      rw [hs1] at hm htake ⊢
      have hm_lt_P : m < P := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
      set b := S (nextQ w (histOf i))
      have hbit_eq : ans.getD (i * P + m) false = b := by
        rw [hans_get i m hi_lt hm_lt_P, htake]
      set m' := if b then m + 2 ^ i else m
      have hm'_lt : m' < 2 ^ (i + 1) := by
        have h2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
        cases hb : b
        · simp only [m', hb, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [m', hb, ↓reduceIte]; omega
      have htake' : (maskToWord d m').take (i + 1) = histOf (i + 1) := by
        rw [hhist_succ i]
        apply List.ext_getElem
        · simp [hhist_len]; omega
        · intro j hj1 hj2
          have hj_lt : j < i + 1 := by simp at hj1; omega
          have hj_d : j < d := by omega
          simp only [List.getElem_take, maskToWord, List.getElem_map, List.getElem_range]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt) with hjl | rfl
          · have htb : Nat.testBit m' j = Nat.testBit m j := by
              cases hb : b
              · simp [m', hb]
              · simp only [m', hb, ↓reduceIte]
                have hshift : (m + 2 ^ i) / 2 ^ j = m / 2 ^ j + 2 ^ (i - j) := by
                  have hdiv : 2 ^ i = 2 ^ (i - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
                  rw [hdiv, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
                simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hshift]
                have heven : 2 ^ (i - j) % 2 = 0 := by
                  have hpos : 1 ≤ i - j := by omega
                  have : 2 ^ (i - j) = 2 * 2 ^ (i - j - 1) := by
                    rw [← pow_succ', show i - j - 1 + 1 = i - j by omega]
                  omega
                have hmod : (m / 2 ^ j + 2 ^ (i - j)) % 2 = (m / 2 ^ j) % 2 := by omega
                have hbit : ∀ t : Nat, (1 &&& t) = t % 2 := fun t => by
                  rw [Nat.land_comm]; exact Nat.and_one_is_mod t
                rw [hbit, hbit, hmod]
            rw [htb]
            have hprev := congrArg (fun l => l[j]?) htake
            have hj_lhs : j < ((maskToWord d m).take i).length := by simp; omega
            have hj_rhs : j < (histOf i).length := by rw [hhist_len]; exact hjl
            simp only [List.getElem?_take_of_lt hjl, maskToWord, List.getElem?_map,
              List.getElem?_range hj_d, List.getElem?_eq_getElem hj_rhs, Option.map_some,
              Option.some.injEq] at hprev
            rw [hprev, List.getElem_append_left hj_rhs]
          · have htb : Nat.testBit m' i = b := by
              have hdiv0 : m / 2 ^ i = 0 := Nat.div_eq_of_lt hm
              cases hb : b
              · simp [m', hb, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0]
              · simp only [m', hb, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
                have hdiv1 : (m + 2 ^ i) / 2 ^ i = 1 := by
                  have := Nat.add_div_right m (Nat.two_pow_pos i)
                  omega
                rw [hdiv1]; rfl
            rw [htb, List.getElem_append_right (by rw [hhist_len])]
            simp [hhist_len, b]
      have hstep_ev : evalStepP.eval
          (pairWord orig (pairWord (unary r)
            (pairWord (histOf i) (pairWord (unary m) (unary (2 ^ i)))))) =
          pairWord (histOf (i + 1)) (pairWord (unary m') (unary (2 ^ (i + 1)))) := by
        have h2pow : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by ring
        have hu_add : ∀ a c : Nat, unary a ++ unary c = unary (a + c) := fun a c => by
          unfold unary; rw [List.replicate_add]
        simp only [evalStepP, WordProg.eval, orig, fstWord_pairWord, sndWord_pairWord,
          unary_length, List.length_singleton, i, hbit_eq, wordToBool_singleton, hhist_succ i,
          m', hu_add, h2pow]
        cases hb : S (nextQ w (histOf i)) <;> simp [b, hb]
      have hlen_next : (pairWord (histOf (i + 1)) (pairWord (unary m') (unary (2 ^ (i + 1))))).length ≤ clamp := by
        have hpow_le : 2 ^ (i + 1) ≤ P := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pairWord_length, pairWord_length, hhist_len, unary_length, unary_length]
        omega
      rw [hstep_ev, List.take_of_length_le hlen_next, ← hs2]
      exact ih m' (by omega) (by rw [hs2]; exact hm'_lt) (by rw [hs2]; exact htake')
  have hsim_ev : simHistP.eval (pairWord w ans) = histOf d := by
    have hcl_ev : (evalClampP.eval orig).length = clamp := by
      simp only [evalClampP, WordProg.eval, orig, fstWord_pairWord, sndWord_pairWord,
        List.length_append, unary_length, clamp]
    have horig_ev : ((WordProg.pair .id (.pair (.mulLen (.const (unary c)) (.log2Len .fst))
        (.pow2Log c 0 .fst))).eval (pairWord w ans)) = orig := by
      simp [WordProg.eval, orig, d, P]
    unfold simHistP
    dsimp only
    change fstWord (iterEval evalStepP.eval _ _ _ _) = histOf d
    rw [horig_ev, hcl_ev]
    simp only [WordProg.eval, orig, fstWord_pairWord, sndWord_pairWord, unary_length]
    have hinit := hloop_sim d 0 (Nat.le_refl d) (by simp) (by simp [histOf, runAdaptive])
    have hu0 : unary 0 = [] := rfl
    have hu1 : unary 1 = [true] := rfl
    simpa only [Nat.sub_self, pow_zero, hu0, hu1, histOf, runAdaptive] using hinit
  simp only [evalProg, WordProg.accepts, WordProg.eval, fstWord_pairWord, hsim_ev, histOf, nextQ]
  exact hacc w

/-- `WordProg` executing a fixed-length greedy binary-search self-reduction for `cnfSatLang`
given a many-one reduction `redLeft` from `leftSatLang false` to `cnfSatLang`, a candidate advice
word `advW`, an advice-assisted `WordProg` `pSat` for `cnfSatLang`, and uniform padded CNF length
`padLen`. Input: `pairWord (pairWord cnfW advW) (unary padLen)`. -/
def adviceSelfRedProg (redLeft pSat : WordProg) : WordProg :=
  let nP : WordProg := .app (.unaryLen (.comp .fst .fst)) (.const [true])
  let stepP : WordProg :=
    let cnfP : WordProg := .comp .fst (.comp .fst .fst)
    let advP : WordProg := .comp .snd (.comp .fst .fst)
    let padLenP : WordProg := .comp .snd .fst
    let accP : WordProg := .comp .snd .snd
    let nO : WordProg := .app (.unaryLen cnfP) (.const [true])
    let candP : WordProg := .app accP (.const [true])
    let loP : WordProg := .app candP (.zeroLen (.subLen nO candP))
    let redP : WordProg := .comp redLeft (.pair cnfP loP)
    let paddedP : WordProg := .app redP (.zeroLen (.subLen padLenP redP))
    .ite (.comp pSat (.pair paddedP advP)) candP (.app accP (.const [false]))
  .iter nP nP (.const []) stepP

/-- Padding any binary word `u` with trailing `false` bits after re-encoding as a CNF list
preserves `cnfSatLang` whenever `u` is re-encoded via `encodeWordList (decodeWordList u)`. -/
theorem cnfSatLang_append_zeroLen_of_reencode (u : Word) (pad : Word) :
    cnfSatLang (encodeWordList (decodeWordList u) ++ pad) = cnfSatLang u := by
  have hdec : decodeCNF (encodeWordList (decodeWordList u) ++ pad) = decodeCNF u := by
    simp [decodeCNF, decodeWordList_encodeWordList_append]
  simp [cnfSatLang, hdec]

/-- **Homer–Longpré (1994) / Karp–Lipton–Style `P/O(log n)` Self-Reduction Collapse:**
if `cnfSatLang ∈ InPLogAdvice`, then `cnfSatLang ∈ InP`.
Pads every `leftSatLang false` reduced CNF instance for a given `cnfW` to a single uniform
polynomial length `L(|cnfW|)` (via `encodeWordList (decodeWordList _)` re-encoding so trailing
zero padding preserves `decodeCNF`), enumerates all `len ≤ c * (Nat.log 2 L + 1)` and
`mask < 2 ^ (c * (Nat.log 2 L + 1))` via `allWordsOfLenProg`, runs `adviceSelfRedProg`, and
verifies each candidate assignment with `cnfEvalProg`. -/
theorem hl94_inPLogAdvice_sat_implies_inP (hAdv : InPLogAdvice cnfSatLang) : InP cnfSatLang := by
  obtain ⟨p, Tp, c, adv, _, hadv_len, hp_spec⟩ := hAdv
  obtain ⟨f0, _, _, hf0⟩ := leftSatLang_reducesM_cnfSatLang false
  -- Re-encode `f0` via `.appendList f0 (.const (encodeWordList []))` so the output is ALWAYS
  -- `encodeWordList (decodeWordList (f0.eval z))` and trailing `false`-padding preserves `cnfSatLang`!
  let redLeft : WordProg := .appendList f0 (.const (encodeWordList []))
  obtain ⟨Tred, hTred⟩ := redLeft.exists_clock
  have hred_spec : ∀ z pad : Word,
      cnfSatLang (redLeft.eval z ++ pad) = leftSatLang false z := by
    intro z pad
    have hev : redLeft.eval z = encodeWordList (decodeWordList (f0.eval z)) := by
      simp [redLeft, WordProg.eval]
    rw [hev, cnfSatLang_append_zeroLen_of_reencode, hf0 z]
  let zLenPoly : PolyBound := (PolyBound.const 3).mul PolyBound.lin
  let padPoly : PolyBound := Tred.comp zLenPoly
  let padLenP : WordProg := polyEvalProg padPoly .id
  let dP : WordProg := .mulLen (.const (unary c)) (.log2Len padLenP)
  let powDP : WordProg := .pow2Log c 0 padLenP
  let allMasksP : WordProg := .comp allWordsOfLenProg (.pair dP powDP)
  let rangeD1Prog : WordProg :=
    let st : WordProg := .consList (.comp .fst .snd) (.comp .snd .snd)
    let cl : WordProg := .app (.mulLen .id (.app (.app .id .id) (.const (unary 4)))) (.const (unary 4))
    .iter .id cl (.const (encodeWordList [])) st
  let tryOne : WordProg :=
    let cnfP : WordProg := .comp .fst (.comp .fst .fst)
    let padLP : WordProg := .comp .snd (.comp .fst .fst)
    let lenP : WordProg := .comp .snd .fst
    let advCand : WordProg := .takeWord lenP .snd
    let candAlpha : WordProg := .comp (adviceSelfRedProg redLeft p) (.pair (.pair cnfP advCand) padLP)
    .comp cnfEvalProg (.pair cnfP candAlpha)
  let tryLen : WordProg :=
    .comp (.anyList tryOne) (.pair (.pair (.comp .fst .fst) .snd) (.comp .snd .fst))
  let decideProg : WordProg :=
    .comp (.anyList tryLen)
      (.pair (.pair (.pair .id padLenP) allMasksP)
        (.comp rangeD1Prog (.app dP (.const [true]))))
  obtain ⟨Td, hTd⟩ := decideProg.exists_clock
  refine ⟨decideProg, Td, fun w => (hTd w).1, fun w => ?_⟩
  set L := padPoly.eval w.length
  set d := c * (Nat.log 2 L + 1)
  set P := 2 ^ d
  set n := w.length + 1
  have hrange_ev : rangeD1Prog.eval (unary (d + 1)) = encodeWordList ((List.range (d + 1)).map unary) := by
    set K := d + 1
    set cl := K * (2 * K + 4) + 4
    let st : WordProg := .consList (.comp .fst .snd) (.comp .snd .snd)
    have hbl : ∀ k ≤ K, (encodeWordList (((List.range K).drop k).map unary)).length ≤ cl := by
      intro k hk
      have hfor : ∀ u ∈ ((List.range K).drop k).map unary, u.length ≤ K := by
        intro u hu; rw [List.mem_map] at hu; obtain ⟨j, hj, rfl⟩ := hu
        have hmem := List.mem_of_mem_drop hj; rw [List.mem_range] at hmem; simp; omega
      have h1 := encodeWordList_length_le_of_forall hfor
      have h2 : (((List.range K).drop k).map unary).length ≤ K := by simp
      have h3 := Nat.mul_le_mul h2 (show 2 * K + 2 ≤ 2 * K + 4 by omega)
      omega
    have hlp : ∀ r ≤ K,
        iterEval st.eval (unary K) cl r (encodeWordList (((List.range K).drop r).map unary)) =
          encodeWordList ((List.range K).map unary) := by
      intro r; induction r with
      | zero =>
        intro _
        have h0 : (List.range K).drop 0 = List.range K := List.drop_zero
        rw [iterEval, h0, List.take_of_length_le (by simpa [h0] using hbl 0 (Nat.zero_le K))]
      | succ r' ih =>
        intro hle; simp only [iterEval]
        have hdrop : (List.range K).drop r' = r' :: (List.range K).drop (r' + 1) := by
          have hlt : r' < (List.range K).length := by simp; omega
          have h1 : (List.range K)[r']'hlt :: (List.range K).drop (r' + 1) = (List.range K).drop r' :=
            List.cons_getElem_drop_succ
          simpa [List.getElem_range] using h1.symm
        have hst : st.eval (pairWord (unary K) (pairWord (unary r')
            (encodeWordList (((List.range K).drop (r' + 1)).map unary)))) =
            encodeWordList (((List.range K).drop r').map unary) := by
          simp [st, WordProg.eval, hdrop]
        rw [hst, List.take_of_length_le (hbl r' (by omega))]
        exact ih (by omega)
    unfold rangeD1Prog
    dsimp only
    change iterEval st.eval (unary K) _ _ _ = _
    have hcl_ev : ((WordProg.app (.mulLen .id (.app (.app .id .id) (.const (unary 4))))
        (.const (unary 4))).eval (unary K)).length = cl := by
      simp only [WordProg.eval, List.length_append, unary_length, cl]; ring
    rw [hcl_ev]
    simp only [WordProg.eval, unary_length]
    have hdn : (List.range K).drop K = [] := List.drop_eq_nil_of_le (by simp)
    simpa [hdn] using hlp K (Nat.le_refl K)
  have hdec_iff : decideProg.accepts w = true ↔
      ∃ len ≤ d, ∃ mask < P,
        (decodeCNF w).evalWord
          ((adviceSelfRedProg redLeft p).eval
            (pairWord (pairWord w ((maskToWord d mask).take len)) (unary L))) = true := by
    have hpad_ev : padLenP.eval w = unary L := by simp [padLenP, polyEvalProg_eval, WordProg.eval, L]
    have hd_ev : dP.eval w = unary d := by simp [dP, WordProg.eval, hpad_ev, d]
    have hp_ev : powDP.eval w = unary P := by simp [powDP, WordProg.eval, hpad_ev, P, d]
    have hmasks_ev : allMasksP.eval w = encodeWordList ((List.range P).map (maskToWord d)) := by
      simp [allMasksP, WordProg.eval, hd_ev, hp_ev]
    have hd1_ev : dP.eval w ++ [true] = unary (d + 1) := by
      rw [hd_ev]; unfold unary; rw [List.replicate_add]; rfl
    have htryOne_ev : ∀ (len : Nat) (mask : Nat),
        wordToBool (tryOne.eval (pairWord (pairWord (pairWord w (unary L)) (unary len)) (maskToWord d mask))) =
          (decodeCNF w).evalWord
            ((adviceSelfRedProg redLeft p).eval
              (pairWord (pairWord w ((maskToWord d mask).take len)) (unary L))) := by
      intro len mask
      have hc := cnfEvalProg_accepts w
        ((adviceSelfRedProg redLeft p).eval
          (pairWord (pairWord w ((maskToWord d mask).take len)) (unary L)))
      simpa only [tryOne, WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        unary_length] using hc
    have htryLen_ev : ∀ len : Nat,
        wordToBool (tryLen.eval
          (pairWord (pairWord (pairWord w (unary L)) (encodeWordList ((List.range P).map (maskToWord d))))
            (unary len))) =
        ((List.range P).map (maskToWord d)).any fun v =>
          wordToBool (tryOne.eval (pairWord (pairWord (pairWord w (unary L)) (unary len)) v)) := by
      intro len
      simp only [tryLen, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        decodeWordList_encodeWordList, wordToBool_singleton]
    have hdec_ev : decideProg.accepts w =
        ((List.range (d + 1)).map unary).any fun u =>
          wordToBool (tryLen.eval
            (pairWord (pairWord (pairWord w (unary L)) (encodeWordList ((List.range P).map (maskToWord d)))) u)) := by
      simp only [decideProg, WordProg.accepts, WordProg.eval, hpad_ev, hmasks_ev, hd1_ev,
        hrange_ev, fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList,
        wordToBool_singleton]
    rw [hdec_ev, List.any_eq_true]
    constructor
    · rintro ⟨u, hu_mem, htry⟩
      rw [List.mem_map] at hu_mem
      obtain ⟨len, hlen, rfl⟩ := hu_mem
      rw [List.mem_range] at hlen
      rw [htryLen_ev len, List.any_eq_true] at htry
      obtain ⟨v, hv_mem, hone⟩ := htry
      rw [List.mem_map] at hv_mem
      obtain ⟨mask, hmask, rfl⟩ := hv_mem
      rw [List.mem_range] at hmask
      rw [htryOne_ev len mask] at hone
      exact ⟨len, by omega, mask, hmask, hone⟩
    · rintro ⟨len, hlen, mask, hmask, hev⟩
      refine ⟨unary len, List.mem_map.mpr ⟨len, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [htryLen_ev len, List.any_eq_true]
      refine ⟨maskToWord d mask, List.mem_map.mpr ⟨mask, List.mem_range.mpr hmask, rfl⟩, ?_⟩
      rwa [htryOne_ev len mask]
  apply Bool.eq_iff_iff.mpr
  rw [hdec_iff, cnfSatLang_iff]
  constructor
  · rintro ⟨_, _, _, _, hev⟩
    exact ⟨fun i => (((adviceSelfRedProg redLeft p).eval _).getD i false),
      by simpa [CNF.evalWord] using hev⟩
  · intro hsat
    have hvb : (decodeCNF w).varBound ≤ n := by have := decodeCNF_varBound_le w; omega
    obtain ⟨αStar, hα_len, hα_sat, hα_max⟩ := max_sat_assignment_exists hvb hsat
    have hl_le : (adv L).length ≤ d := hadv_len L
    let paddedAdv : Word := adv L ++ List.replicate (d - (adv L).length) false
    have hpA_len : paddedAdv.length = d := by simp [paddedAdv]; omega
    obtain ⟨mask, hmask_lt, hmask_eq⟩ := exists_mask_for_word paddedAdv
    rw [hpA_len] at hmask_lt hmask_eq
    have htake_adv : (maskToWord d mask).take (adv L).length = adv L := by
      rw [hmask_eq]; simp [paddedAdv]
    refine ⟨(adv L).length, hl_le, mask, hmask_lt, ?_⟩
    rw [htake_adv]
    -- Prove `(adviceSelfRedProg redLeft p).eval (pairWord (pairWord w (adv L)) (unary L)) = αStar`!
    set orig := pairWord (pairWord w (adv L)) (unary L)
    let stepP : WordProg :=
      let cnfP : WordProg := .comp .fst (.comp .fst .fst)
      let advP : WordProg := .comp .snd (.comp .fst .fst)
      let padLenP : WordProg := .comp .snd .fst
      let accP : WordProg := .comp .snd .snd
      let nO : WordProg := .app (.unaryLen cnfP) (.const [true])
      let candP : WordProg := .app accP (.const [true])
      let loP : WordProg := .app candP (.zeroLen (.subLen nO candP))
      let redP : WordProg := .comp redLeft (.pair cnfP loP)
      let paddedP : WordProg := .app redP (.zeroLen (.subLen padLenP redP))
      .ite (.comp p (.pair paddedP advP)) candP (.app accP (.const [false]))
    have hloop_sr : ∀ (rem : Nat), rem ≤ n →
        iterEval stepP.eval orig n rem (αStar.take (n - rem)) = αStar := by
      intro rem
      induction rem with
      | zero =>
        intro _
        simp [iterEval, List.take_of_length_le (le_of_eq hα_len)]
      | succ r ih =>
        intro hle
        simp only [iterEval]
        set k := n - 1 - r
        have hk_lt : k < n := by omega
        have hs1 : n - (r + 1) = k := by omega
        have hs2 : n - r = k + 1 := by omega
        rw [hs1]
        set pref := αStar.take k
        have hpref_len : pref.length = k := by simp [pref, hα_len]; omega
        set cand := pref ++ [true]
        have hcand_len : cand.length = k + 1 := by simp [cand, hpref_len]
        set z := pairWord w (prefixLo n cand)
        have hz_len : z.length = 3 * w.length + 2 := by
          dsimp only [z]
          rw [pairWord_length, prefixLo_length (by omega)]
          omega
        have hred_le_L : (redLeft.eval z).length ≤ L := by
          have h1 : (redLeft.eval z).length ≤ Tred.eval z.length := (hTred z).2
          have h2 : z.length ≤ zLenPoly.eval w.length := by
            simp only [zLenPoly, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin]; omega
          have h3 := Tred.mono h2
          have h4 := PolyBound.eval_comp_le Tred zLenPoly w.length
          exact le_trans h1 (le_trans h3 h4)
        set padZ := redLeft.eval z ++ List.replicate (L - (redLeft.eval z).length) false
        have hpadZ_len : padZ.length = L := by simp [padZ]; omega
        have hp_eval : wordToBool (p.eval (pairWord padZ (adv L))) = αStar[k]'(by omega) := by
          have h1 : wordToBool (p.eval (pairWord padZ (adv L))) = cnfSatLang padZ := by
            have := hp_spec padZ
            simpa [WordProg.accepts, hpadZ_len] using this
          rw [h1, hred_spec z _, leftSatLang_prefixLo_eq_decide w cand αStar (k + 1)
            hcand_len (by omega) hα_len hα_sat hα_max]
          have htake_s : αStar.take (k + 1) = pref ++ [αStar[k]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [htake_s]
          simp only [cand, toNatMSB_append, List.length_singleton, toNatMSB]
          cases hb : αStar[k]'(by omega) <;> simp
        have hstep_ev : stepP.eval (pairWord orig (pairWord (unary r) pref)) =
            αStar.take (k + 1) := by
          have htake_s : αStar.take (k + 1) = pref ++ [αStar[k]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          have hcond_ev : wordToBool
              ((WordProg.comp p (.pair
                (.app (.comp redLeft (.pair (.comp .fst (.comp .fst .fst))
                  (.app (.app (.comp .snd .snd) (.const [true]))
                    (.zeroLen (.subLen (.app (.unaryLen (.comp .fst (.comp .fst .fst))) (.const [true]))
                      (.app (.comp .snd .snd) (.const [true])))))))
                  (.zeroLen (.subLen (.comp .snd .fst)
                    (.comp redLeft (.pair (.comp .fst (.comp .fst .fst))
                      (.app (.app (.comp .snd .snd) (.const [true]))
                        (.zeroLen (.subLen (.app (.unaryLen (.comp .fst (.comp .fst .fst))) (.const [true]))
                          (.app (.comp .snd .snd) (.const [true]))))))))))
                (.comp .snd (.comp .fst .fst)))).eval (pairWord orig (pairWord (unary r) pref))) =
              αStar[k]'(by omega) := by
            simpa only [WordProg.eval, orig, fstWord_pairWord, sndWord_pairWord,
              List.length_append, unary_length, List.length_singleton, padZ, z, prefixLo, cand, n] using hp_eval
          dsimp only [stepP]
          rw [WordProg.eval, hcond_ev, htake_s]
          cases hb : αStar[k]'(by omega) <;>
            simp [WordProg.eval, orig, sndWord_pairWord]
        rw [hstep_ev, List.take_of_length_le (show (αStar.take (k + 1)).length ≤ n by simp; omega),
          ← hs2]
        exact ih (by omega)
    have hsr_eq : (adviceSelfRedProg redLeft p).eval orig = αStar := by
      unfold adviceSelfRedProg
      dsimp only
      change iterEval stepP.eval orig _ _ _ = αStar
      simp only [WordProg.eval, orig, fstWord_pairWord, List.length_append, unary_length,
        List.length_singleton]
      simpa [Nat.sub_self, n] using hloop_sr n (Nat.le_refl n)
    rw [hsr_eq]
    exact hα_sat

/-- **Homer–Longpré (1994) Length-Oblivious `O(log n)`-Turing Tally Collapse:**
every length-oblivious `O(log n)`-Turing reduction from `cnfSatLang` to any tally (or arbitrary)
oracle places `cnfSatLang` in `InPLogAdvice`, and hence collapses `cnfSatLang` to `InP`. -/
theorem hl94_logTOblivious_tally_implies_sat_inP (c : Nat) (T : Lang)
    (_hT : IsTally T) (hred : ReducesLogTOblivious c cnfSatLang T) :
    InP cnfSatLang :=
  hl94_inPLogAdvice_sat_implies_inP (reducesLogTOblivious_implies_inPLogAdvice hred)

/-! ## Section 2: Unified `P = NP` Collapse Theorems -/

/-- **Flagship Theorem 1 (Homer–Longpré 1994, `SAT ≤_{k-tt}^p SPARSE ⇒ P = NP`):**
for every fixed constant `k : Nat`, if `cnfSatLang` reduces via `k`-bounded truth-table reduction
to any sparse set `S`, then `P = NP` (`∀ L, InNP L → InP L`). -/
theorem hl94_btt_sparse_collapse_P_eq_NP (k : Nat) (S : Lang)
    (hS : IsSparse S) (hred : ReducesBTT k cnfSatLang S) :
    ∀ L : Lang, InNP L → InP L :=
  inP_cnfSatLang_implies_P_eq_NP (hl94_btt_sparse_implies_sat_inP k S hS hred)

/-- **Mahaney Specialization (`k = 1`, `SAT ≤_m^p SPARSE ⇒ P = NP`):**
recovers Mahaney's (1982) collapse theorem as the `k = 1` case of the unified `k`-induction
proof. -/
theorem hl94_mahaney_many_one_sparse_collapse_P_eq_NP (S : Lang)
    (hS : IsSparse S) (hred : ReducesM cnfSatLang S) :
    ∀ L : Lang, InNP L → InP L :=
  hl94_btt_sparse_collapse_P_eq_NP 1 S hS (reducesM_implies_reducesBTT_one hred)

/-- **Bounded Disjunctive Collapse (`SAT ≤_{k-d}^p SPARSE ⇒ P = NP`):**
for every fixed `k : Nat`, `k`-bounded disjunctive reductions to sparse sets collapse `P = NP`. -/
theorem hl94_bounded_disj_sparse_collapse_P_eq_NP (k : Nat) (S : Lang)
    (hS : IsSparse S) (hred : ReducesBoundedDisj k cnfSatLang S) :
    ∀ L : Lang, InNP L → InP L :=
  hl94_btt_sparse_collapse_P_eq_NP k S hS (reducesBoundedDisj_implies_reducesBTT hred)

/-- **Bounded Adaptive Turing Collapse (`SAT ≤_{k-T}^p SPARSE ⇒ P = NP`):**
for every fixed `k : Nat`, `k`-query adaptive Turing reductions to sparse sets collapse `P = NP`
via `(2 ^ k - 1)`-tt query-tree compilation. -/
theorem hl94_boundedT_sparse_collapse_P_eq_NP (k : Nat) (S : Lang)
    (hS : IsSparse S) (hred : ReducesBoundedT k cnfSatLang S) :
    ∀ L : Lang, InNP L → InP L :=
  inP_cnfSatLang_implies_P_eq_NP (hl94_boundedT_sparse_implies_sat_inP k S hS hred)

/-- **Flagship Theorem 2 (Homer–Longpré 1994, Conjunctive & Dual Disjunctive Collapses):**
bundles all four unbounded-conjunctive and disjunctive sparse/co-sparse `P = NP` collapses:
1. `SAT ≤_c^p SPARSE ⇒ P = NP`,
2. `UNSAT ≤_c^p SPARSE ⇒ P = NP`,
3. `SAT ≤_d^p co-SPARSE ⇒ P = NP`,
4. `SAT ≤_{k-d}^p SPARSE ⇒ P = NP` for every fixed `k : Nat`. -/
theorem hl94_conj_and_dual_disj_sparse_collapse_P_eq_NP :
    (∀ S : Lang, IsSparse S → ReducesConj cnfSatLang S → ∀ L : Lang, InNP L → InP L) ∧
    (∀ S : Lang, IsSparse S → ReducesConj unsatLang S → ∀ L : Lang, InNP L → InP L) ∧
    (∀ S : Lang, IsCoSparse S → ReducesDisj cnfSatLang S → ∀ L : Lang, InNP L → InP L) ∧
    (∀ (k : Nat) (S : Lang), IsSparse S → ReducesBoundedDisj k cnfSatLang S →
      ∀ L : Lang, InNP L → InP L) :=
  ⟨fun S hS hred => inP_cnfSatLang_implies_P_eq_NP (hl94_conj_sparse_implies_sat_inP S hS hred),
   fun S hS hred => inP_cnfSatLang_implies_P_eq_NP (hl94_unsat_conj_sparse_implies_sat_inP S hS hred),
   fun S hS hred => inP_cnfSatLang_implies_P_eq_NP (hl94_disj_cosparse_implies_sat_inP S hS hred),
   hl94_bounded_disj_sparse_collapse_P_eq_NP⟩

/-- **Flagship Theorem 3 (Homer–Longpré 1994, Logarithmic-Query & Tally Collapses):**
bundles:
1. `InPLogAdvice cnfSatLang ⇒ P = NP`,
2. `SAT ≤_{O(log n)-T, obl}^p TALLY ⇒ P = NP`,
3. `SAT ≤_{k-T}^p TALLY ⇒ P = NP` for every fixed `k`,
4. `ReducesLogT c L S → ReducesTT L S` (general adaptive `O(log n)`-T to polynomial-size tt),
5. Quasipolynomial `2^{O(log² n)}` elimination threshold `mReq (c * (Nat.log 2 n + 1)) B` for
   general `O(log n)`-tt sparse reductions. -/
theorem hl94_logT_oblivious_tally_collapse_P_eq_NP :
    (InPLogAdvice cnfSatLang → ∀ L : Lang, InNP L → InP L) ∧
    (∀ (c : Nat) (T : Lang), IsTally T → ReducesLogTOblivious c cnfSatLang T →
      ∀ L : Lang, InNP L → InP L) ∧
    (∀ (k : Nat) (T : Lang), IsTally T → ReducesBoundedT k cnfSatLang T →
      ∀ L : Lang, InNP L → InP L) ∧
    (∀ (c : Nat) (L S : Lang), ReducesLogT c L S → ReducesTT L S) ∧
    (∀ C d c : Nat, ∃ A : Nat, ∀ n B : Nat, B ≤ C * (n + 1) ^ d →
      mReq (c * (Nat.log 2 n + 1)) B ≤ 2 ^ (A * (Nat.log 2 n + 1) ^ 2)) :=
  ⟨fun hAdv => inP_cnfSatLang_implies_P_eq_NP (hl94_inPLogAdvice_sat_implies_inP hAdv),
   fun c T hT hred => inP_cnfSatLang_implies_P_eq_NP (hl94_logTOblivious_tally_implies_sat_inP c T hT hred),
   fun k T hT hred => hl94_boundedT_sparse_collapse_P_eq_NP k T (isTally_implies_isSparse hT) hred,
   hl94_logT_implies_reducesTT,
   hl94_logTT_quasipoly_bound⟩

/-! ## Section 3: Sharpness Theorems, Structural Obstructions, and Executable Witnesses -/

/-- **Sharpness Theorem 1 (Exactness of the `2 * B + 1` Disjoint Pigeonhole Threshold):**
given only `2 * B` pairwise-disjoint singleton `1`-tt queries (`B` rejecting on all-false,
`B` accepting on all-false), there exist two `B`-sparse oracles `S_lo` and `S_hi` agreeing
with two strictly different monotone cuts (`0` vs `2 * B`) on all `2 * B` queries!
Thus `2 * B` pairwise-disjoint queries cannot force even a single cut elimination; the
Homer–Longpré threshold `2 * B + 1` is tight. -/
theorem hl94_two_B_plus_one_pigeonhole_tight (B : Nat) :
    let queries : List Word := (List.range (2 * B)).map unary
    let tts : List Word :=
      List.replicate B [true, false] ++ List.replicate B [false, true]
    ∃ (S_lo S_hi : Lang),
      (∀ xs : List Word, xs.Nodup → (∀ q ∈ xs, S_lo q = true) → xs.length ≤ B) ∧
      (∀ xs : List Word, xs.Nodup → (∀ q ∈ xs, S_hi q = true) → xs.length ≤ B) ∧
      (∀ i, (hi : i < 2 * B) →
        evalTT 1 (tts.getD i []) [S_lo (queries.getD i [])] = false) ∧
      (∀ i, (hi : i < 2 * B) →
        evalTT 1 (tts.getD i []) [S_hi (queries.getD i [])] = true) := by
  let queries : List Word := (List.range (2 * B)).map unary
  let tts : List Word := List.replicate B [true, false] ++ List.replicate B [false, true]
  let lowW : List Word := (List.range B).map unary
  let hiW : List Word := (List.range B).map fun j => unary (B + j)
  let S_lo : Lang := fun w => decide (w ∈ lowW)
  let S_hi : Lang := fun w => decide (w ∈ hiW)
  have hcard : ∀ (supp : List Word) (xs : List Word),
      xs.Nodup → (∀ q ∈ xs, decide (q ∈ supp) = true) → xs.length ≤ supp.length := by
    intro supp xs hnd hxs
    have hsub : xs.toFinset ⊆ supp.toFinset := by
      intro q hq; rw [List.mem_toFinset] at hq ⊢; exact of_decide_eq_true (hxs q hq)
    have h1 := List.toFinset_card_of_nodup hnd
    have h2 := Finset.card_le_card hsub
    have h3 := List.toFinset_card_le supp
    omega
  refine ⟨S_lo, S_hi, ?_, ?_, ?_, ?_⟩
  · intro xs hnd hxs
    have hle := hcard lowW xs hnd hxs
    simpa [lowW] using hle
  · intro xs hnd hxs
    have hle := hcard hiW xs hnd hxs
    simpa [hiW] using hle
  · intro i hi
    have hq_i : queries.getD i [] = unary i := by
      rw [List.getD_eq_getElem?_getD]
      simp [queries, List.getElem?_map, List.getElem?_range hi]
    rw [hq_i]
    by_cases hlt : i < B
    · have htt_i : tts.getD i [] = [true, false] := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp; omega)]
        simp [hlt]
      have hmem : S_lo (unary i) = true := by
        simp only [S_lo, lowW, decide_eq_true_eq, List.mem_map, List.mem_range]
        exact ⟨i, hlt, rfl⟩
      rw [htt_i, hmem]; rfl
    · have htt_i : tts.getD i [] = [false, true] := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp; omega)]
        simp [show i - B < B by omega]
      have hnot : S_lo (unary i) = false := by
        simp only [S_lo, lowW, decide_eq_false_iff_not, List.mem_map, List.mem_range, not_exists, not_and]
        intro j hj heq
        have := congrArg List.length heq
        simp at this; omega
      rw [htt_i, hnot]; rfl
  · intro i hi
    have hq_i : queries.getD i [] = unary i := by
      rw [List.getD_eq_getElem?_getD]
      simp [queries, List.getElem?_map, List.getElem?_range hi]
    rw [hq_i]
    by_cases hlt : i < B
    · have htt_i : tts.getD i [] = [true, false] := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp; omega)]
        simp [hlt]
      have hnot : S_hi (unary i) = false := by
        simp only [S_hi, hiW, decide_eq_false_iff_not, List.mem_map, List.mem_range, not_exists, not_and]
        intro j hj heq
        have := congrArg List.length heq
        simp at this; omega
      rw [htt_i, hnot]; rfl
    · have htt_i : tts.getD i [] = [false, true] := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp; omega)]
        simp [show i - B < B by omega]
      have hmem : S_hi (unary i) = true := by
        simp only [S_hi, hiW, decide_eq_true_eq, List.mem_map, List.mem_range]
        exact ⟨i - B, by omega, by congr 1; omega⟩
      rw [htt_i, hmem]; rfl

/-- **Sharpness Theorem 2 (Monotone-Cut Obstruction for Unbounded `SAT ≤_d^p SPARSE`):**
for EVERY sample size `M : Nat`, the polynomial-size suffix query family
`Q_i = [unary i, unary (i + 1), ..., unary (M - 1)]` (`0 ≤ i < M`) realizes ALL `M + 1`
monotone cuts `0, 1, ..., M` under disjunctive evaluation `Q_i.any S` using a `1`-sparse
(even tally!) oracle `S` of total cardinality `≤ 1`!
This formalizes why monotone cut-elimination over polynomial-sized frontiers cannot collapse
unbounded `SAT ≤_d^p SPARSE` (the famous open dual to `SAT ≤_c^p SPARSE`). -/
theorem hl94_unbounded_disj_sparse_cut_obstruction (M : Nat) :
    let queryFamily : Nat → List Word := fun i =>
      (List.range (M - i)).map fun j => unary (i + j)
    ∀ cut ≤ M, ∃ S : Lang,
      IsTally S ∧
      (∀ xs : List Word, xs.Nodup → (∀ q ∈ xs, S q = true) → xs.length ≤ 1) ∧
      ∀ i < M, (queryFamily i).any S = decide (i < cut) := by
  intro queryFamily cut hcut
  cases cut with
  | zero =>
    refine ⟨fun _ => false, (fun _ h => by cases h), (fun xs _ hxs => ?_), (fun i _ => ?_)⟩
    · cases xs with
      | nil => simp
      | cons a _ => exact False.elim (Bool.false_ne_true (hxs a (List.mem_cons_self ..)))
    · simp [queryFamily]
  | succ c =>
    let S : Lang := fun w => decide (w = unary c)
    refine ⟨S, fun w hw => ?_, fun xs hnd hxs => ?_, fun i hi => ?_⟩
    · have heq : w = unary c := of_decide_eq_true hw
      rw [heq]; simp
    · have hsub : xs.toFinset ⊆ ({unary c} : Finset Word) := by
        intro q hq; rw [List.mem_toFinset] at hq
        rw [Finset.mem_singleton]
        exact of_decide_eq_true (hxs q hq)
      have h1 := List.toFinset_card_of_nodup hnd
      have h2 := Finset.card_le_card hsub
      simp at h2; omega
    · apply Bool.eq_iff_iff.mpr
      simp only [queryFamily, S, List.any_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨w, ⟨j, hj, rfl⟩, heq⟩
        have := congrArg List.length heq
        simp at this; omega
      · intro hic
        exact ⟨unary c, ⟨c - i, by omega, by congr 1; omega⟩, rfl⟩

/-- **Sharpness Theorem 3 (Necessity of Sparsity — Self-Reduction of `cnfSatLang`):**
without a sparsity constraint on the oracle `S`, `cnfSatLang` trivially reduces to itself under
`≤_m^p`, `≤_{1-tt}^p`, `≤_c^p`, and `≤_d^p`. Hence dropping `IsSparse S` from any Homer–Longpré
collapse theorem would unconditionally prove `P = NP`. -/
theorem hl94_sparsity_necessity_sat_self_reduces :
    ReducesM cnfSatLang cnfSatLang ∧
    ReducesBTT 1 cnfSatLang cnfSatLang ∧
    ReducesConj cnfSatLang cnfSatLang ∧
    ReducesDisj cnfSatLang cnfSatLang := by
  have hm : ReducesM cnfSatLang cnfSatLang := by
    obtain ⟨T, hT⟩ := WordProg.id.exists_clock
    exact ⟨.id, T, fun w => (hT w).1, fun _ => rfl⟩
  exact ⟨hm, reducesM_implies_reducesBTT_one hm,
    reducesM_implies_reducesConj hm, reducesM_implies_reducesDisj hm⟩

/-! ### Executable Kernel-Checked Finite Witnesses (`decide`) -/

/-- Executable witness: exact Homer–Longpré threshold values `mReq 0 1 = 1`, `mReq 1 1 = 6`,
and `mReq 2 1 = 60`. -/
theorem hl94_mReq_witness :
    mReq 0 1 = 1 ∧ mReq 1 1 = 6 ∧ mReq 2 1 = 60 := by
  decide

/-- Executable witness: `restrictAt` commutes with `evalTT` on a concrete 2-variable XOR truth
table `[false, true, true, false]` under both query assignments `false` and `true`. -/
theorem hl94_evalTT_restrictAt_witness :
    evalTT 1 (restrictAt 1 0 false [false, true, true, false]) [true] =
      evalTT 2 [false, true, true, false] [false, true] ∧
    evalTT 1 (restrictAt 1 0 true [false, true, true, false]) [true] =
      evalTT 2 [false, true, true, false] [true, true] := by
  decide

/-- Executable witness: concrete satisfiable and unsatisfiable CNF formulas evaluated by
`CNF.satBool`. -/
theorem hl94_cnf_satBool_witness :
    CNF.satBool [[⟨0, true⟩, ⟨1, false⟩], [⟨0, false⟩, ⟨1, true⟩]] = true ∧
    CNF.satBool [[⟨0, true⟩], [⟨0, false⟩]] = false := by
  decide

/-- Executable witness: `evalTT` evaluates `disjTT 2` as 2-input Boolean OR on all four inputs. -/
theorem hl94_disjTT_two_witness :
    evalTT 2 (disjTT 2) [false, false] = false ∧
    evalTT 2 (disjTT 2) [false, true] = true ∧
    evalTT 2 (disjTT 2) [true, false] = true ∧
    evalTT 2 (disjTT 2) [true, true] = true := by
  decide

end PNP.HL94


/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HeytingRefutationLattice
import PNP.HeytingFPBinaryBridge
import PNP.ConstructiveKarpLipton
import PNP.ImpagliazzoFiveWorldsCore
import PNP.BogdanovTrevisanAMDerandCore

/-!
# Goldwasser–Sipser (1986) Core: Private/Public-Coin Interactive Proofs and Set Lower-Bound Hashing

This module builds the concrete complexity-theoretic, probabilistic, and combinatorial foundations
for formalizing Shafi Goldwasser and Michael Sipser, *"Private coins versus public coins in
interactive proof systems"*, *Proceedings of the Eighteenth Annual ACM Symposium on Theory of
Computing (STOC '86)*, pp. 59–68, 1986 (`doi:10.1145/12130.12137`).

## Contents

1. **Syntactic Polynomials and Certified Word Combinators (`Section 1`):**
   - `PolyExpr` (univariate polynomials over `Nat` closed under constants, input length, addition,
     multiplication, and powers) with certified `CorePolyTimeFn` unary evaluation
     (`core_polyExpr_unary`).
   - Fixed-arity self-delimiting tuple packing (`packWords`, `unpackWord`, `core_unpackWord`),
     bijective indexing `wordOfIdx`/`idxOfWord` between `Fin (2 ^ n)` and `n`-bit binary words
     `wordsOfLen n`, and certified unary combinators (`core_filterTrue`, `core_halveUnary`,
     `core_unaryLog2`, `core_replicateFalse`).
2. **Pure-`ℚ` Pairwise-Independent Hashing and Set Lower-Bound Protocol (`Section 2`):**
   - Abstract `PairwiseIndepHash ι α β` over finite domains with exact first moment
     (`hashHits_expectation`), exact second moment and variance bound (`hashHits_variance_le`),
     union-bound soundness (`pairwise_hash_hit_le`), Chebyshev completeness
     (`pairwise_hash_hit_ge_chebyshev`), and Paley–Zygmund lower bound
     (`pairwise_hash_hit_ge_paley_zygmund`: `Pr[hit] ≥ |S| / (|β| + |S|)`).
   - Concrete prime-field affine hash family `zmodAffineHash p` on `ZMod p` and concrete `GF(2)`
     affine matrix hash family `gf2PairwiseHash d t` (wrapping `ImpagliazzoFiveWorldsCore.gf2Hash`),
     with key-prefix marginalization (`gf2PrefixHitProb_eq`) and `s`-fold parallel boosting
     (`gf2ParallelHitProb_ge`, `gf2ParallelHitProb_le`).
   - Goldwasser–Sipser set lower-bound protocol (`gs86_set_lower_bound_protocol`) distinguishing
     `|S| ≥ K` (`Pr[hit] ≥ 3/4`) from `4 * |S| ≤ K` (`Pr[hit] ≤ 1/4`) over `ℚ`, plus parallel
     boosted form (`gs86_set_lower_bound_boosted`).
3. **Concrete Clocked Polynomial-Time `k`-Round `PrivateIP` and `PublicAM` Models (`Section 3`):**
   - Finite `k`-round private-coin interaction games (`FinPrivateGame k m a b`), partial transcript
     prefixes (`ConvPrefix`), consistent-coin sets (`consCoins`), accepting-coin witness sets
     (`accCoins`), and exact optimal-prover acceptance counts (`optAccCountRem`,
     `optAccCountAfterMsg`, `optAccCount`).
   - Exact Bellman optimality for both deterministic and arbitrary randomized provers
     (`accProbPrivDet_le_optAccCount`, `accProbPrivRand_le_optAccCount`,
     `exists_optDetProver_accProb`) and exact inductive decompositions across verifier-message
     layers (`optAccCount_verifier_layer`) and prover-message layers (`optAccCount_prover_layer`).
   - Concrete clocked polynomial-time `PrivateIPProtocol k` / `PrivateIP k` and `PublicAMProtocol k`
     / `PublicAM k` certified via `CorePolyTimeFn` (provably equivalent to clocked `BinaryMachine`
     polynomial time via `corePolyTimeFn_iff_bmPolyTimeFn`).
-/

set_option autoImplicit false

namespace PNP.GS86PrivateAndPublicCoinIPCore

open scoped BigOperators
open PNP.HeytingRefutationLattice
  (pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge
  (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
    core_id core_const core_consBit core_headBit core_tailW core_isNil
    core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
    core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
    core_loopBits_bounded)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.ImpagliazzoFiveWorldsCore
  (gf2Hash gf2Hash_length gf2Hash_one_universal gf2Hash_two_universal
    gf2Hash_zero_pair_universal core_gf2Hash core_boundedIndexFold
    takeUnary takeUnary_eq dropUnary dropUnary_eq core_takeUnary core_dropUnary
    unaryLe unaryLe_eq core_unaryLe core_unaryId)
open PNP.BogdanovTrevisanAMDerandCore
  (gf2ZeroCount gf2ZeroCount_sum gf2Hash_zero_miss_ub gf2Hash_zero_any_ub
    core_andBit core_orBit core_notBit core_eqBit core_polyUnary core_lenEqPoly
    core_btUnaryMul btUnaryMul btUnaryMul_len btUnaryMul_allTrue
    bt_eq_replicate_of_allTrue bt_replicate_allTrue wordsOfLen_add_eq_flatMap)

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-- Boolean decision language on binary words. -/
abbrev Lang := Word → Bool

/-! ## Section 1: Syntactic Polynomials and Certified Word Combinators -/

/-- Syntactic univariate polynomials over `Nat` with non-negative coefficients. -/
inductive PolyExpr : Type where
  -- Constant polynomial `k`.
  | const (k : Nat) : PolyExpr
  -- Input-length variable `n`.
  | var : PolyExpr
  -- Sum of two polynomials `p + q`.
  | add (p q : PolyExpr) : PolyExpr
  -- Product of two polynomials `p * q`.
  | mul (p q : PolyExpr) : PolyExpr
  deriving Repr, DecidableEq

/-- Evaluates a syntactic polynomial `PolyExpr` at `n : Nat`. -/
def PolyExpr.eval : PolyExpr → Nat → Nat
  | .const k, _ => k
  | .var, n => n
  | .add p q, n => p.eval n + q.eval n
  | .mul p q, n => p.eval n * q.eval n

/-- Raises a syntactic polynomial to a constant `Nat` power `d`. -/
def PolyExpr.pow (p : PolyExpr) : Nat → PolyExpr
  | 0 => .const 1
  | d + 1 => .mul (p.pow d) p

/-- Exact evaluation law for `PolyExpr.pow`. -/
@[simp]
theorem PolyExpr.eval_pow (p : PolyExpr) (d n : Nat) :
    (p.pow d).eval n = (p.eval n) ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [PolyExpr.pow, PolyExpr.eval, ih, Nat.pow_succ]

/-- Canonical monomial `c * (n + 1) ^ d` as a `PolyExpr`. -/
def PolyExpr.monomial (c d : Nat) : PolyExpr :=
  .mul (.const c) ((PolyExpr.add .var (.const 1)).pow d)

/-- Exact evaluation of `PolyExpr.monomial`. -/
@[simp]
theorem PolyExpr.eval_monomial (c d n : Nat) :
    (PolyExpr.monomial c d).eval n = c * (n + 1) ^ d := by
  simp [PolyExpr.monomial, PolyExpr.eval]

/-- Every `PolyExpr` is upper-bounded by a single monomial `c * (n + 1) ^ d`. -/
theorem PolyExpr.exists_monomial_bound (p : PolyExpr) :
    ∃ c d : Nat, ∀ n : Nat, p.eval n ≤ c * (n + 1) ^ d := by
  induction p with
  | const k =>
      exact ⟨k, 0, fun _ => by simp [PolyExpr.eval]⟩
  | var =>
      exact ⟨1, 1, fun n => by simp [PolyExpr.eval]⟩
  | add p q ihp ihq =>
      obtain ⟨cp, dp, hp⟩ := ihp
      obtain ⟨cq, dq, hq⟩ := ihq
      refine ⟨cp + cq, max dp dq, fun n => ?_⟩
      have h1 : (n + 1) ^ dp ≤ (n + 1) ^ max dp dq :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left dp dq)
      have h2 : (n + 1) ^ dq ≤ (n + 1) ^ max dp dq :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right dp dq)
      calc
        p.eval n + q.eval n ≤ cp * (n + 1) ^ dp + cq * (n + 1) ^ dq :=
          Nat.add_le_add (hp n) (hq n)
        _ ≤ cp * (n + 1) ^ max dp dq + cq * (n + 1) ^ max dp dq :=
          Nat.add_le_add (Nat.mul_le_mul_left cp h1) (Nat.mul_le_mul_left cq h2)
        _ = (cp + cq) * (n + 1) ^ max dp dq := (Nat.add_mul cp cq _).symm
  | mul p q ihp ihq =>
      obtain ⟨cp, dp, hp⟩ := ihp
      obtain ⟨cq, dq, hq⟩ := ihq
      refine ⟨cp * cq, dp + dq, fun n => ?_⟩
      calc
        p.eval n * q.eval n ≤ (cp * (n + 1) ^ dp) * (cq * (n + 1) ^ dq) :=
          Nat.mul_le_mul (hp n) (hq n)
        _ = (cp * cq) * (n + 1) ^ (dp + dq) := by rw [Nat.pow_add]; ring

/-- `CorePolyTimeFn` closure for evaluating any `PolyExpr` in unary on `(nFn u).length`. -/
theorem core_polyExpr_unary (p : PolyExpr) {nFn : Word → Word} (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => List.replicate (p.eval (nFn u).length) true) := by
  induction p with
  | const k =>
      exact core_const (List.replicate k true)
  | var =>
      exact core_unaryId hn
  | add p q ihp ihq =>
      exact (core_append ihp ihq).of_eq fun u => by
        rw [PolyExpr.eval, List.replicate_add]
  | mul p q ihp ihq =>
      exact (core_btUnaryMul ihp ihq).of_eq fun u => by
        have hall := btUnaryMul_allTrue (List.replicate (p.eval (nFn u).length) true)
          (bt_replicate_allTrue (q.eval (nFn u).length))
        rw [bt_eq_replicate_of_allTrue hall, btUnaryMul_len,
          List.length_replicate, List.length_replicate]
        rfl

/-- `CorePolyTimeFn` closure for prefix slicing `(wFn u).take (kFn u).length`. -/
theorem core_takeLen {kFn wFn : Word → Word}
    (hk : CorePolyTimeFn kFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => (wFn u).take (kFn u).length) :=
  (core_takeUnary hk hw).of_eq fun u => takeUnary_eq (kFn u) (wFn u)

/-- `CorePolyTimeFn` closure for suffix slicing `(wFn u).drop (kFn u).length`. -/
theorem core_dropLen {kFn wFn : Word → Word}
    (hk : CorePolyTimeFn kFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => (wFn u).drop (kFn u).length) :=
  (core_dropUnary hk hw).of_eq fun u => dropUnary_eq (kFn u) (wFn u)

/-- `CorePolyTimeFn` closure for generating `List.replicate (kFn u).length false`. -/
theorem core_replicateFalse {kFn : Word → Word} (hk : CorePolyTimeFn kFn) :
    CorePolyTimeFn (fun u => List.replicate (kFn u).length false) := by
  rcases hk with ⟨wk⟩
  have hfold := core_boundedIndexFold (budgetFn := kFn) (initFn := fun _ => [])
    (stepFn := fun _ _ st => false :: st) ⟨wk⟩ (core_const [])
    (core_consBit_of (core_snd_of core_snd) false)
    (fun u j st => j ≤ (kFn u).length ∧ st = List.replicate j false)
    (wk.coeff + 1) wk.deg
    (fun _ => ⟨Nat.zero_le _, rfl⟩)
    (fun _ j st hj ⟨_, hst⟩ => ⟨hj, by rw [hst, List.replicate_succ]⟩)
    (fun u j st ⟨hj, hst⟩ => by
      rw [hst, List.length_replicate]
      exact (hj.trans (wk.toPolyWitness.len_le u)).trans
        (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  refine hfold.of_eq fun u => ?_
  have hgen : ∀ n : Nat,
      (List.range n).foldl (fun st _ => false :: st) [] = List.replicate n false := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          List.replicate_succ]
  exact hgen (kFn u).length

/-- Packs a fixed-arity `k`-tuple of binary words using nested self-delimiting `pairWord`. -/
def packWords : {k : Nat} → (Fin k → Word) → Word
  | 0, _ => []
  | _ + 1, ws => pairWord (ws 0) (packWords (fun i => ws i.succ))

/-- Extracts coordinate `i : Fin k` from a nested `pairWord`-packed word. -/
def unpackWord : {k : Nat} → Fin k → Word → Word
  | _ + 1, i, z =>
      Fin.cases (fstWord z) (fun j => unpackWord j (sndWord z)) i

/-- `unpackWord i` exactly recovers coordinate `i` of `packWords ws`. -/
@[simp]
theorem unpackWord_packWords :
    ∀ {k : Nat} (i : Fin k) (ws : Fin k → Word), unpackWord i (packWords ws) = ws i
  | _ + 1, i, ws => by
      refine Fin.cases ?_ ?_ i
      · simp [unpackWord, packWords, fstWord_pairWord]
      · intro j
        simp [unpackWord, packWords, sndWord_pairWord, unpackWord_packWords j]

/-- `CorePolyTimeFn` closure for extracting coordinate `i : Fin k` via `unpackWord i`. -/
theorem core_unpackWord : ∀ {k : Nat} (i : Fin k), CorePolyTimeFn (unpackWord i)
  | _ + 1, i => by
      refine Fin.cases ?_ ?_ i
      · exact core_fst.of_eq fun _ => rfl
      · intro j
        exact (core_comp (core_unpackWord j) core_snd).of_eq fun _ => rfl

/-- `CorePolyTimeFn` closure for packing `k` `CorePolyTimeFn` outputs via `packWords`. -/
theorem core_packWords :
    ∀ {k : Nat} {fs : Fin k → Word → Word},
      (∀ i : Fin k, CorePolyTimeFn (fs i)) →
      CorePolyTimeFn (fun u => packWords (fun i => fs i u))
  | 0, _, _ => core_const []
  | _ + 1, _, hfs =>
      core_pair (hfs 0) (core_packWords (fun j => hfs j.succ))

/-- `CorePolyTimeFn` closure for finite conjunction over `Fin k`. -/
theorem core_allFin :
    ∀ {k : Nat} {ps : Fin k → Word → Bool},
      (∀ i : Fin k, CorePolyTimeFn (fun u => [ps i u])) →
      CorePolyTimeFn (fun u => [decide (∀ i : Fin k, ps i u = true)])
  | 0, _, _ =>
      (core_const [true]).of_eq fun _ => by simp
  | m + 1, ps, hps =>
      (core_andBit (hps 0) (core_allFin (fun j : Fin m => hps j.succ))).of_eq fun u => by
        congr 1
        by_cases h0 : ps 0 u = true
        · by_cases hrest : ∀ j : Fin m, ps j.succ u = true
          · have hall : ∀ i : Fin (m + 1), ps i u = true := Fin.cases h0 hrest
            simp [h0, hrest, hall]
          · have hnot : ¬ ∀ i : Fin (m + 1), ps i u = true := fun h => hrest fun j => h j.succ
            simp [h0, hrest, hnot]
        · have hnot : ¬ ∀ i : Fin (m + 1), ps i u = true := fun h => h0 (h 0)
          have h0f : ps 0 u = false := Bool.eq_false_iff.mpr h0
          simp [h0f, hnot]

/-- Keeps only the `true` bits of a binary word (in order), producing a unary word of length
equal to the number of `true` bits. -/
def filterTrue (w : Word) : Word :=
  w.foldl (fun acc b => if b then true :: acc else acc) []

/-- Every bit of `filterTrue w` is `true`. -/
theorem filterTrue_allTrue (w : Word) : ∀ x ∈ filterTrue w, x = true := by
  have hgen : ∀ (xs acc : Word), (∀ x ∈ acc, x = true) →
      ∀ x ∈ xs.foldl (fun s b => if b then true :: s else s) acc, x = true := by
    intro xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons b bs ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        apply ih
        cases b
        · exact hacc
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · exact hacc x hx'
  exact hgen w [] (by simp)

/-- Length of `filterTrue w` is at most `w.length`. -/
theorem filterTrue_length_le (w : Word) : (filterTrue w).length ≤ w.length := by
  have hgen : ∀ (xs acc : Word),
      (xs.foldl (fun s b => if b then true :: s else s) acc).length ≤ acc.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons b bs ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]; have := ih acc; omega
        · simp only [↓reduceIte]; have := ih (true :: acc); simp only [List.length_cons] at this; omega
  simpa [filterTrue] using hgen w []

/-- `filterTrue (List.replicate b true ++ List.replicate c false) = List.replicate b true`. -/
theorem filterTrue_replicate_pad (b c : Nat) :
    filterTrue (List.replicate b true ++ List.replicate c false) = List.replicate b true := by
  have hgen : ∀ (xs acc : Word),
      (xs.foldl (fun s bit => if bit then true :: s else s) acc) =
        List.replicate (xs.count true) true ++ acc := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons bit bs ih =>
        intro acc
        simp only [List.foldl_cons]
        cases bit
        · simp [ih]
        · rw [ih, List.count_cons_self]
          have : List.replicate (bs.count true) true ++ (true :: acc) =
              List.replicate (bs.count true + 1) true ++ acc := by
            rw [List.replicate_succ', List.append_assoc]; rfl
          exact this
  rw [filterTrue, hgen, List.append_nil, List.count_append]
  have h1 : (List.replicate b true).count true = b := by simp
  have h2 : (List.replicate c false).count true = 0 := by
    induction c with
    | zero => rfl
    | succ c ih => simp [List.replicate_succ, ih]
  rw [h1, h2, Nat.add_zero]

/-- `CorePolyTimeFn` closure for `filterTrue`. -/
theorem core_filterTrue {wFn : Word → Word} (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => filterTrue (wFn u)) := by
  rcases hw with ⟨ww⟩
  have hfold := core_boundedIndexFold (budgetFn := wFn) (initFn := fun u => pairWord (wFn u) [])
    (stepFn := fun _ _ st =>
      let rem := fstWord st
      let acc := sndWord st
      pairWord rem.tail (if rem.headD false then true :: acc else acc))
    ⟨ww⟩ (core_pair ⟨ww⟩ (core_const []))
    (by
      have hst := core_snd_of core_snd
      have hrem := core_fst_of hst
      have hacc := core_snd_of hst
      have hb : CorePolyTimeFn (fun p => [(fstWord (sndWord (sndWord p))).headD false]) :=
        (core_iteBool (core_isNil_of hrem) (core_const [false])
          (core_comp core_headBit hrem)).of_eq fun p => by
            cases fstWord (sndWord (sndWord p)) <;> rfl
      exact (core_pair (core_tailW_of hrem)
        (core_iteBool hb (core_consBit_of hacc true) hacc)).of_eq fun p => rfl)
    (fun u j st => j ≤ (wFn u).length ∧
      st = pairWord ((wFn u).drop j)
        (((wFn u).take j).foldl (fun acc b => if b then true :: acc else acc) []))
    (4 * ww.coeff + 4) ww.deg
    (fun u => ⟨Nat.zero_le _, by simp⟩)
    (fun u j st hj ⟨_, hst⟩ => by
      refine ⟨hj, ?_⟩
      dsimp only
      rw [hst, fstWord_pairWord, sndWord_pairWord]
      set w := wFn u
      have hdrop : w.drop j = w[j]'hj :: w.drop (j + 1) :=
        List.drop_eq_getElem_cons hj
      have htake : w.take (j + 1) = w.take j ++ [w[j]'hj] :=
        List.take_succ_eq_append_getElem hj
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hdrop]
      rfl)
    (fun u j st ⟨hj, hst⟩ => by
      rw [hst, pairWord_length, List.length_drop]
      have hlen_acc :
          (((wFn u).take j).foldl (fun acc b => if b then true :: acc else acc) []).length ≤ j := by
        have := filterTrue_length_le ((wFn u).take j)
        rw [filterTrue] at this
        exact this.trans (by rw [List.length_take]; exact Nat.min_le_left _ _)
      have hbd := ww.toPolyWitness.len_le u
      have hpos : 1 ≤ (u.length + 1) ^ ww.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have : 2 * ((wFn u).length - j) +
          (((wFn u).take j).foldl (fun acc b => if b then true :: acc else acc) []).length + 1 ≤
          4 * (wFn u).length + 1 := by omega
      calc
        2 * ((wFn u).length - j) +
            (((wFn u).take j).foldl (fun acc b => if b then true :: acc else acc) []).length + 1
            ≤ 4 * (wFn u).length + 1 := this
        _ ≤ 4 * (ww.coeff * (u.length + 1) ^ ww.deg) + 4 * (u.length + 1) ^ ww.deg := by
            have := Nat.mul_le_mul_left 4 hbd; omega
        _ = (4 * ww.coeff + 4) * (u.length + 1) ^ ww.deg := by ring)
  refine (core_snd_of hfold).of_eq fun u => ?_
  have hinv : ∀ n ≤ (wFn u).length,
      (List.range n).foldl (fun st _ =>
        let rem := fstWord st
        let acc := sndWord st
        pairWord rem.tail (if rem.headD false then true :: acc else acc))
        (pairWord (wFn u) []) =
      pairWord ((wFn u).drop n)
        (((wFn u).take n).foldl (fun acc b => if b then true :: acc else acc) []) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
        intro hn
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_succ_le hn)]
        dsimp only
        rw [fstWord_pairWord, sndWord_pairWord]
        set w := wFn u
        have hdrop : w.drop n = w[n]'hn :: w.drop (n + 1) :=
          List.drop_eq_getElem_cons hn
        have htake : w.take (n + 1) = w.take n ++ [w[n]'hn] :=
          List.take_succ_eq_append_getElem hn
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hdrop]
        rfl
  rw [hinv (wFn u).length le_rfl, sndWord_pairWord, List.take_length]
  rfl

/-- Unary halving step: produces `List.replicate (w.length / 2) true`. -/
def halveUnary (w : Word) : Word :=
  sndWord (w.foldl (fun st _ =>
    if (fstWord st).isEmpty then pairWord [true] (sndWord st)
    else pairWord [] (true :: sndWord st)) (pairWord [] []))

/-- Exact characterization of `halveUnary`: outputs `List.replicate (w.length / 2) true`. -/
theorem halveUnary_eq (w : Word) : halveUnary w = List.replicate (w.length / 2) true := by
  have hgen : ∀ (xs : Word) (odd : Bool) (acc : Word),
      xs.foldl (fun st _ =>
        if (fstWord st).isEmpty then pairWord [true] (sndWord st)
        else pairWord [] (true :: sndWord st))
        (pairWord (if odd then [true] else []) acc) =
      pairWord (if (xs.length + (if odd then 1 else 0)) % 2 = 1 then [true] else [])
        (List.replicate ((xs.length + (if odd then 1 else 0)) / 2) true ++ acc) := by
    intro xs
    induction xs with
    | nil =>
        intro odd acc
        cases odd <;> simp
    | cons _ tl ih =>
        intro odd acc
        simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.length_cons]
        cases odd
        · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
          have h := ih true acc
          simp only [↓reduceIte] at h
          rw [h]
        · simp only [↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
          have h := ih false (true :: acc)
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [h]
          have hm : (tl.length + 0) % 2 = (tl.length + 1 + 1) % 2 := by omega
          have hd : (tl.length + 0) / 2 + 1 = (tl.length + 1 + 1) / 2 := by omega
          rw [hm, ← hd, List.replicate_succ', List.append_assoc]
          rfl
  unfold halveUnary
  have h := hgen w false []
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.append_nil] at h
  rw [h, sndWord_pairWord]

/-- `CorePolyTimeFn` closure for `halveUnary`. -/
theorem core_halveUnary {wFn : Word → Word} (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => halveUnary (wFn u)) := by
  rcases hw with ⟨ww⟩
  have hstep : CorePolyTimeFn (fun p =>
      let st := sndWord (sndWord p)
      if (fstWord st).isEmpty then pairWord [true] (sndWord st)
      else pairWord [] (true :: sndWord st)) := by
    have hst := core_snd_of core_snd
    exact (core_iteBool (core_isNil_of (core_fst_of hst))
      (core_pair (core_const [true]) (core_snd_of hst))
      (core_pair (core_const []) (core_consBit_of (core_snd_of hst) true))).of_eq fun p => by
      cases h : fstWord (sndWord (sndWord p)) <;> simp [h]
  have hfold := core_boundedIndexFold (budgetFn := wFn)
    (initFn := fun _ => pairWord [] [])
    (stepFn := fun _ _ st =>
      if (fstWord st).isEmpty then pairWord [true] (sndWord st)
      else pairWord [] (true :: sndWord st))
    ⟨ww⟩ (core_pair (core_const []) (core_const [])) hstep
    (fun u j st => j ≤ (wFn u).length ∧
      st = pairWord (if j % 2 = 1 then [true] else []) (List.replicate (j / 2) true))
    (ww.coeff + 4) ww.deg
    (fun _ => ⟨Nat.zero_le _, by simp⟩)
    (fun _ j st hj ⟨_, hst⟩ => by
      refine ⟨hj, ?_⟩
      rw [hst, fstWord_pairWord, sndWord_pairWord]
      rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
      · have h0' : ¬ j % 2 = 1 := by omega
        have h1' : (j + 1) % 2 = 1 := by omega
        have hd : (j + 1) / 2 = j / 2 := by omega
        simp [h0', h1', hd]
      · have h0' : ¬ (j + 1) % 2 = 1 := by omega
        have hd : (j + 1) / 2 = j / 2 + 1 := by omega
        simp [h1, h0', hd, List.replicate_succ])
    (fun u j st ⟨hj, hst⟩ => by
      rw [hst, pairWord_length, List.length_replicate]
      have hfl : (if j % 2 = 1 then ([true] : Word) else []).length ≤ 1 := by split_ifs <;> simp
      have hbd := ww.toPolyWitness.len_le u
      have hpos : 1 ≤ (u.length + 1) ^ ww.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      calc
        2 * (if j % 2 = 1 then ([true] : Word) else []).length + j / 2 + 1
            ≤ j + 3 := by omega
        _ ≤ (wFn u).length + 3 := by omega
        _ ≤ ww.coeff * (u.length + 1) ^ ww.deg + 4 * (u.length + 1) ^ ww.deg := by omega
        _ = (ww.coeff + 4) * (u.length + 1) ^ ww.deg := by ring)
  refine (core_snd_of hfold).of_eq fun u => ?_
  have hinv : ∀ n : Nat,
      (List.range n).foldl (fun st _ =>
        if (fstWord st).isEmpty then pairWord [true] (sndWord st)
        else pairWord [] (true :: sndWord st)) (pairWord [] []) =
      pairWord (if n % 2 = 1 then [true] else []) (List.replicate (n / 2) true) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          fstWord_pairWord, sndWord_pairWord]
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · have h0' : ¬ n % 2 = 1 := by omega
          have h1' : (n + 1) % 2 = 1 := by omega
          have hd : (n + 1) / 2 = n / 2 := by omega
          simp [h0', h1', hd]
        · have h0' : ¬ (n + 1) % 2 = 1 := by omega
          have hd : (n + 1) / 2 = n / 2 + 1 := by omega
          simp [h1, h0', hd, List.replicate_succ]
  rw [hinv (wFn u).length, sndWord_pairWord, halveUnary_eq]

/-- Unary binary logarithm: produces `List.replicate (Nat.log 2 w.length) true`. -/
def unaryLog2 (w : Word) : Word :=
  sndWord ((List.range w.length).foldl (fun st _ =>
    let cur := fstWord st
    let cnt := sndWord st
    if cur.tail.isEmpty then st
    else pairWord (halveUnary cur) (true :: cnt)) (pairWord w []))

/-- Exact characterization of `unaryLog2`: outputs `List.replicate (Nat.log 2 w.length) true`. -/
theorem unaryLog2_eq (w : Word) : unaryLog2 w = List.replicate (Nat.log 2 w.length) true := by
  have hgen : ∀ (k : Nat) (cur cnt : Word),
      cur.length ≤ k + 1 →
      sndWord ((List.range k).foldl (fun st _ =>
        let c := fstWord st
        let a := sndWord st
        if c.tail.isEmpty then st
        else pairWord (halveUnary c) (true :: a)) (pairWord cur cnt)) =
      List.replicate (Nat.log 2 cur.length) true ++ cnt := by
    intro k
    induction k with
    | zero =>
        intro cur cnt hle
        have hlog : Nat.log 2 cur.length = 0 := by
          have : cur.length ≤ 1 := by omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h1
          · simp [h0]
          · simp [h1]
        simp [hlog, sndWord_pairWord]
    | succ k ih =>
        intro cur cnt hle
        have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) :=
          List.range_succ_eq_map (n := k)
        rw [hrange, List.foldl_cons, List.foldl_map, fstWord_pairWord, sndWord_pairWord]
        by_cases hemp : cur.tail.isEmpty = true
        · simp only [hemp, ↓reduceIte]
          have hlen1 : cur.length ≤ 1 := by
            cases cur with
            | nil => simp
            | cons _ bs =>
                cases bs with
                | nil => simp
                | cons _ _ => simp at hemp
          have hlog : Nat.log 2 cur.length = 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlen1 with h0 | h1
            · simp [h0]
            · simp [h1]
          have hst := ih cur cnt (by omega)
          simpa [hlog] using hst
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
          have hge2 : 2 ≤ cur.length := by
            cases cur with
            | nil => simp at hemp
            | cons _ bs =>
                cases bs with
                | nil => simp at hemp
                | cons _ _ => simp
          have hhalf_len : (halveUnary cur).length = cur.length / 2 := by
            rw [halveUnary_eq, List.length_replicate]
          have hih := ih (halveUnary cur) (true :: cnt) (by rw [hhalf_len]; omega)
          rw [hih, hhalf_len]
          have hlog : Nat.log 2 cur.length = Nat.log 2 (cur.length / 2) + 1 :=
            Nat.log_of_one_lt_of_le (by decide) hge2
          rw [hlog, List.replicate_succ', List.append_assoc]
          rfl
  unfold unaryLog2
  simpa using hgen w.length w [] (by omega)

/-- `CorePolyTimeFn` closure for `unaryLog2`. -/
theorem core_unaryLog2 {wFn : Word → Word} (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => unaryLog2 (wFn u)) := by
  rcases hw with ⟨ww⟩
  have hstep : CorePolyTimeFn (fun p =>
      let st := sndWord (sndWord p)
      let cur := fstWord st
      let cnt := sndWord st
      if cur.tail.isEmpty then st
      else pairWord (halveUnary cur) (true :: cnt)) := by
    have hst := core_snd_of core_snd
    have hcur := core_fst_of hst
    have hcnt := core_snd_of hst
    exact (core_iteBool (core_isNil_of (core_tailW_of hcur))
      hst (core_pair (core_halveUnary hcur) (core_consBit_of hcnt true))).of_eq fun p => by
      cases h : (fstWord (sndWord (sndWord p))).tail <;> simp [h]
  have hfold := core_boundedIndexFold (budgetFn := wFn)
    (initFn := fun u => pairWord (wFn u) [])
    (stepFn := fun _ _ st =>
      let cur := fstWord st
      let cnt := sndWord st
      if cur.tail.isEmpty then st
      else pairWord (halveUnary cur) (true :: cnt))
    ⟨ww⟩ (core_pair ⟨ww⟩ (core_const [])) hstep
    (fun u j st => j ≤ (wFn u).length ∧
      (fstWord st).length ≤ (wFn u).length ∧ (sndWord st).length ≤ j ∧
      st = pairWord (fstWord st) (sndWord st))
    (3 * ww.coeff + 2) ww.deg
    (fun u => ⟨Nat.zero_le _, by simp [fstWord_pairWord], by simp [sndWord_pairWord],
      by simp [fstWord_pairWord, sndWord_pairWord]⟩)
    (fun u j st hj ⟨_, hcur, hcnt, hst⟩ => by
      refine ⟨hj, ?_⟩
      by_cases hemp : (fstWord st).tail.isEmpty = true
      · simp only [hemp, ↓reduceIte]
        exact ⟨hcur, by omega, hst⟩
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
        refine ⟨?_, ?_, trivial⟩
        · rw [halveUnary_eq, List.length_replicate]; omega
        · simp only [List.length_cons]; omega)
    (fun u j st ⟨hj, hcur, hcnt, hst⟩ => by
      rw [hst, pairWord_length]
      have hbd := ww.toPolyWitness.len_le u
      have hpos : 1 ≤ (u.length + 1) ^ ww.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      calc
        2 * (fstWord st).length + (sndWord st).length + 1
            ≤ 3 * (wFn u).length + 1 := by omega
        _ ≤ 3 * (ww.coeff * (u.length + 1) ^ ww.deg) + 2 * (u.length + 1) ^ ww.deg := by omega
        _ = (3 * ww.coeff + 2) * (u.length + 1) ^ ww.deg := by ring)
  exact (core_snd_of hfold).of_eq fun _ => rfl

/-- Bijection between `Fin (2 ^ n)` and `n`-bit binary words `wordsOfLen n`. -/
def wordOfIdx (n : Nat) (i : Fin (2 ^ n)) : Word :=
  let l := wordsOfLen n
  l[i.val]'(by rw [wordsOfLen_length]; exact i.isLt)

/-- Every `wordOfIdx n i` has length `n`. -/
@[simp]
theorem wordOfIdx_length (n : Nat) (i : Fin (2 ^ n)) : (wordOfIdx n i).length = n :=
  (mem_wordsOfLen_iff n _).mp (List.getElem_mem _)

/-- `wordOfIdx n` is injective. -/
theorem wordOfIdx_injective (n : Nat) : Function.Injective (wordOfIdx n) := by
  intro i j h
  exact Fin.ext ((List.Nodup.getElem_inj_iff (wordsOfLen_nodup n)).mp h)

/-- Inverse index of an `n`-bit word inside `Fin (2 ^ n)`. -/
def idxOfWord (n : Nat) (w : Word) : Fin (2 ^ n) :=
  if h : (wordsOfLen n).idxOf w < 2 ^ n then ⟨(wordsOfLen n).idxOf w, h⟩
  else ⟨0, Nat.pow_pos (by decide)⟩

/-- `wordOfIdx n (idxOfWord n w) = w` for every `n`-bit word `w`. -/
theorem wordOfIdx_idxOfWord (n : Nat) (w : Word) (hw : w.length = n) :
    wordOfIdx n (idxOfWord n w) = w := by
  have hmem : w ∈ wordsOfLen n := (mem_wordsOfLen_iff n w).mpr hw
  have hlt : (wordsOfLen n).idxOf w < (wordsOfLen n).length :=
    List.idxOf_lt_length_iff.mpr hmem
  have hlt2 : (wordsOfLen n).idxOf w < 2 ^ n := by rw [wordsOfLen_length] at hlt; exact hlt
  simp only [idxOfWord, hlt2, ↓reduceDIte, wordOfIdx]
  exact List.getElem_idxOf hlt

/-- `idxOfWord n (wordOfIdx n i) = i` for every `i : Fin (2 ^ n)`. -/
@[simp]
theorem idxOfWord_wordOfIdx (n : Nat) (i : Fin (2 ^ n)) :
    idxOfWord n (wordOfIdx n i) = i :=
  wordOfIdx_injective n (wordOfIdx_idxOfWord n (wordOfIdx n i) (wordOfIdx_length n i))

/-- Cardinality of a filtered subset of `Fin (2 ^ n)` equals the `wordsOfLen n` filter length. -/
theorem card_filter_fin_eq_wordsOfLen_filter (n : Nat) (p : Word → Bool) :
    (Finset.univ.filter (fun i : Fin (2 ^ n) => p (wordOfIdx n i) = true)).card =
      ((wordsOfLen n).filter p).length := by
  have hnodup : ((wordsOfLen n).filter p).Nodup := (wordsOfLen_nodup n).filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun i _ => wordOfIdx n i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨List.getElem_mem _, hi⟩
  · intro i₁ _ i₂ _ h
    exact wordOfIdx_injective n h
  · intro w hw
    rw [List.mem_toFinset, List.mem_filter] at hw
    have hlen := (mem_wordsOfLen_iff n w).mp hw.1
    refine ⟨idxOfWord n w, ?_, wordOfIdx_idxOfWord n w hlen⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [wordOfIdx_idxOfWord n w hlen]
    exact hw.2

/-- Exact prefix-marginalization identity for `wordsOfLen (a + b)` filters depending only on
the first `a` bits. -/
theorem wordsOfLen_prefix_filter_length (a b : Nat) (p : Word → Bool) :
    ((wordsOfLen (a + b)).filter (fun r => p (r.take a))).length =
      ((wordsOfLen a).filter p).length * 2 ^ b := by
  rw [wordsOfLen_add_eq_flatMap a b]
  have hgen : ∀ (ls : List Word), (∀ u ∈ ls, u.length = a) →
      ((ls.flatMap fun u => (wordsOfLen b).map (u ++ ·)).filter (fun r => p (r.take a))).length =
        (ls.filter p).length * 2 ^ b := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons u us ih =>
        have hu : u.length = a := hls u List.mem_cons_self
        have hus : ∀ v ∈ us, v.length = a := fun v hv => hls v (List.mem_cons_of_mem u hv)
        simp only [List.flatMap_cons, List.filter_append, List.length_append, ih hus,
          List.filter_cons]
        have hmap : (((wordsOfLen b).map (u ++ ·)).filter (fun r => p (r.take a))).length =
            if p u = true then 2 ^ b else 0 := by
          have htake : ∀ v : Word, (u ++ v).take a = u := fun v => by
            rw [List.take_append_of_le_length (le_of_eq hu.symm), ← hu, List.take_length]
          rw [List.filter_map, List.length_map]
          have hcomp : ((fun r : Word => p (r.take a)) ∘ (u ++ ·)) = fun _ => p u := by
            funext v; simp [htake]
          rw [hcomp]
          cases hpu : p u <;> simp [wordsOfLen_length]
        rw [hmap]
        cases hpu : p u
        · simp
        · simp only [↓reduceIte, List.length_cons]
          ring
  exact hgen (wordsOfLen a) (fun u hu => (mem_wordsOfLen_iff a u).mp hu)

/-! ## Section 2: Pure-`ℚ` Pairwise-Independent Hashing and Goldwasser–Sipser Set Lower Bound -/

/-- A finite uniform pairwise-independent (`2`-universal) hash family `eval : ι → α → β`:
each key `h : ι` maps `α` to `β` uniformly per input and pairwise independently on distinct
inputs `x₁ ≠ x₂`. -/
structure PairwiseIndepHash (ι α β : Type)
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β] where
  -- Evaluates hash key `h : ι` on domain element `x : α`.
  eval : ι → α → β
  -- Marginal uniformity: for every `(x, y)`, `|{h | eval h x = y}| * |β| = |ι|`.
  uniform : ∀ (x : α) (y : β),
    (Finset.univ.filter fun h : ι => eval h x = y).card * Fintype.card β = Fintype.card ι
  -- Pairwise independence: for distinct `x₁ ≠ x₂` and any `y₁, y₂`,
  -- `|{h | eval h x₁ = y₁ ∧ eval h x₂ = y₂}| * |β|² = |ι|`.
  pairwise : ∀ (x₁ x₂ : α), x₁ ≠ x₂ → ∀ (y₁ y₂ : β),
    (Finset.univ.filter fun h : ι => eval h x₁ = y₁ ∧ eval h x₂ = y₂).card *
      (Fintype.card β) ^ 2 = Fintype.card ι

section PairwiseHashMoments

variable {ι α β : Type}
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]

/-- Number of elements of `S` hashed to target `y` under key `h`. -/
def hashHits (H : PairwiseIndepHash ι α β) (S : Finset α) (h : ι) (y : β) : Nat :=
  (S.filter fun s => H.eval h s = y).card

/-- Exact rational probability over uniform `h : ι` that at least one `s ∈ S` hits target `y`. -/
def hashHitProb (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) : ℚ :=
  ((Finset.univ.filter fun h : ι => ∃ s ∈ S, H.eval h s = y).card : ℚ) /
    (Fintype.card ι : ℚ)

/-- Exact rational probability over uniform `(h, y) : ι × β` that `∃ s ∈ S, H.eval h s = y`. -/
def hashHitProbAvg (H : PairwiseIndepHash ι α β) (S : Finset α) : ℚ :=
  (∑ y : β, hashHitProb H S y) / (Fintype.card β : ℚ)

/-- `0 ≤ hashHitProb H S y`. -/
theorem hashHitProb_nonneg (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) :
    0 ≤ hashHitProb H S y := by
  unfold hashHitProb; positivity

/-- `hashHitProb H S y ≤ 1`. -/
theorem hashHitProb_le_one (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) :
    hashHitProb H S y ≤ 1 := by
  unfold hashHitProb
  have hpos : (0 : ℚ) < (Fintype.card ι : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hpos]
  exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset ι) _).trans_eq Finset.card_univ

/-- Exact first-moment sum of `hashHits` over all keys `h : ι`. -/
theorem hashHits_sum (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) :
    (∑ h : ι, (hashHits H S h y : ℚ)) =
      (Fintype.card ι : ℚ) * ((S.card : ℚ) / (Fintype.card β : ℚ)) := by
  have hbpos : (Fintype.card β : ℚ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hnat : ∑ h : ι, hashHits H S h y =
      ∑ s ∈ S, (Finset.univ.filter fun h : ι => H.eval h s = y).card := by
    calc
      ∑ h : ι, (S.filter fun s => H.eval h s = y).card
          = ∑ h : ι, ∑ s ∈ S, (if H.eval h s = y then 1 else 0) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.card_filter]
      _ = ∑ s ∈ S, ∑ h : ι, (if H.eval h s = y then 1 else 0) := Finset.sum_comm
      _ = ∑ s ∈ S, (Finset.univ.filter fun h : ι => H.eval h s = y).card := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.card_filter]
  have hrat : (∑ h : ι, (hashHits H S h y : ℚ)) =
      ∑ s ∈ S, ((Finset.univ.filter fun h : ι => H.eval h s = y).card : ℚ) := by
    exact_mod_cast hnat
  rw [hrat]
  have hterm : ∀ s ∈ S,
      ((Finset.univ.filter fun h : ι => H.eval h s = y).card : ℚ) =
        (Fintype.card ι : ℚ) / (Fintype.card β : ℚ) := by
    intro s _
    have hu : ((Finset.univ.filter fun h : ι => H.eval h s = y).card : ℚ) *
        (Fintype.card β : ℚ) = (Fintype.card ι : ℚ) := by
      exact_mod_cast H.uniform s y
    field_simp [hbpos]
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Exact first moment (expectation) of `hashHits`: `E_h[hits(h, y)] = |S| / |β|`. -/
theorem hashHits_expectation (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) :
    (∑ h : ι, (hashHits H S h y : ℚ)) / (Fintype.card ι : ℚ) =
      (S.card : ℚ) / (Fintype.card β : ℚ) := by
  have hipos : (Fintype.card ι : ℚ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  rw [hashHits_sum]
  field_simp [hipos]

/-- Exact second-moment sum of `hashHits` over all keys `h : ι`. -/
theorem hashHits_sq_sum (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) :
    (∑ h : ι, ((hashHits H S h y : ℚ) ^ 2)) =
      (Fintype.card ι : ℚ) *
        ((S.card : ℚ) / (Fintype.card β : ℚ) +
          (S.card : ℚ) * ((S.card : ℚ) - 1) / ((Fintype.card β : ℚ) ^ 2)) := by
  have hbpos : (Fintype.card β : ℚ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hsq : ∀ h : ι, ((hashHits H S h y : ℚ) ^ 2) =
      ∑ s₁ ∈ S, ∑ s₂ ∈ S, (if H.eval h s₁ = y ∧ H.eval h s₂ = y then (1 : ℚ) else 0) := by
    intro h
    have hc : (hashHits H S h y : ℚ) = ∑ s ∈ S, (if H.eval h s = y then (1 : ℚ) else 0) := by
      unfold hashHits
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
    rw [sq, hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ => by split_ifs <;> simp_all
  calc
    ∑ h : ι, ((hashHits H S h y : ℚ) ^ 2)
        = ∑ h : ι, ∑ s₁ ∈ S, ∑ s₂ ∈ S,
            (if H.eval h s₁ = y ∧ H.eval h s₂ = y then (1 : ℚ) else 0) :=
          Finset.sum_congr rfl fun h _ => hsq h
    _ = ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ h : ι,
            (if H.eval h s₁ = y ∧ H.eval h s₂ = y then (1 : ℚ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_comm
    _ = ∑ s₁ ∈ S, ∑ s₂ ∈ S,
            (if s₁ = s₂ then (Fintype.card ι : ℚ) / (Fintype.card β : ℚ)
             else (Fintype.card ι : ℚ) / ((Fintype.card β : ℚ) ^ 2)) := by
          refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
          have hcard :
              ∑ h : ι, (if H.eval h s₁ = y ∧ H.eval h s₂ = y then (1 : ℚ) else 0) =
              ((Finset.univ.filter fun h : ι => H.eval h s₁ = y ∧ H.eval h s₂ = y).card : ℚ) := by
            rw [Finset.card_filter]
            push_cast
            refine Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
          rw [hcard]
          by_cases heq : s₁ = s₂
          · subst heq
            simp only [↓reduceIte, and_self]
            have hu : ((Finset.univ.filter fun h : ι => H.eval h s₁ = y).card : ℚ) *
                (Fintype.card β : ℚ) = (Fintype.card ι : ℚ) := by
              exact_mod_cast H.uniform s₁ y
            field_simp [hbpos]
            linarith
          · simp only [heq, ↓reduceIte]
            have hp : ((Finset.univ.filter fun h : ι =>
                H.eval h s₁ = y ∧ H.eval h s₂ = y).card : ℚ) *
                ((Fintype.card β : ℚ) ^ 2) = (Fintype.card ι : ℚ) := by
              exact_mod_cast H.pairwise s₁ s₂ heq y y
            field_simp [hbpos]
            linarith
    _ = ∑ s₁ ∈ S, ((Fintype.card ι : ℚ) / (Fintype.card β : ℚ) +
            ((S.card : ℚ) - 1) * ((Fintype.card ι : ℚ) / ((Fintype.card β : ℚ) ^ 2))) := by
          refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
          rw [← Finset.add_sum_erase S _ hs₁]
          simp only [↓reduceIte]
          have hoff : ∑ s₂ ∈ S.erase s₁,
              (if s₁ = s₂ then (Fintype.card ι : ℚ) / (Fintype.card β : ℚ)
               else (Fintype.card ι : ℚ) / ((Fintype.card β : ℚ) ^ 2)) =
              ((S.erase s₁).card : ℚ) * ((Fintype.card ι : ℚ) / ((Fintype.card β : ℚ) ^ 2)) := by
            have hc : ∀ s₂ ∈ S.erase s₁,
                (if s₁ = s₂ then (Fintype.card ι : ℚ) / (Fintype.card β : ℚ)
                 else (Fintype.card ι : ℚ) / ((Fintype.card β : ℚ) ^ 2)) =
                (Fintype.card ι : ℚ) / ((Fintype.card β : ℚ) ^ 2) := by
              intro s₂ hs₂
              have hne : s₁ ≠ s₂ := (Finset.mem_erase.mp hs₂).1.symm
              simp [hne]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
          rw [hoff, Finset.card_erase_of_mem hs₁]
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨s₁, hs₁⟩
          rw [Nat.cast_sub hpos, Nat.cast_one]
    _ = (Fintype.card ι : ℚ) *
          ((S.card : ℚ) / (Fintype.card β : ℚ) +
            (S.card : ℚ) * ((S.card : ℚ) - 1) / ((Fintype.card β : ℚ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

/-- Exact variance upper bound over `ℚ`: `Var_h[hits(h, y)] ≤ |S| / |β|`. -/
theorem hashHits_variance_le (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) :
    (∑ h : ι, ((hashHits H S h y : ℚ) - (S.card : ℚ) / (Fintype.card β : ℚ)) ^ 2) /
      (Fintype.card ι : ℚ) ≤ (S.card : ℚ) / (Fintype.card β : ℚ) := by
  set μ : ℚ := (S.card : ℚ) / (Fintype.card β : ℚ)
  have hipos : (0 : ℚ) < (Fintype.card ι : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbpos : (0 : ℚ) < (Fintype.card β : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hexp :
      ∑ h : ι, ((hashHits H S h y : ℚ) - μ) ^ 2 =
        (∑ h : ι, (hashHits H S h y : ℚ) ^ 2) -
        2 * μ * (∑ h : ι, (hashHits H S h y : ℚ)) +
        (Fintype.card ι : ℚ) * μ ^ 2 := by
    have h1 : ∀ h : ι, ((hashHits H S h y : ℚ) - μ) ^ 2 =
        (hashHits H S h y : ℚ) ^ 2 - 2 * μ * (hashHits H S h y : ℚ) + μ ^ 2 := fun h => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexp, hashHits_sq_sum, hashHits_sum]
  rw [div_le_iff₀ hipos]
  have hsub : (S.card : ℚ) / ((Fintype.card β : ℚ) ^ 2) ≥ 0 := by positivity
  have hEq :
      (Fintype.card ι : ℚ) *
        ((S.card : ℚ) / (Fintype.card β : ℚ) +
          (S.card : ℚ) * ((S.card : ℚ) - 1) / ((Fintype.card β : ℚ) ^ 2)) -
        2 * μ * ((Fintype.card ι : ℚ) * μ) + (Fintype.card ι : ℚ) * μ ^ 2 =
      (Fintype.card ι : ℚ) * (μ - (S.card : ℚ) / ((Fintype.card β : ℚ) ^ 2)) := by
    dsimp only [μ]
    field_simp [ne_of_gt hbpos]
    ring
  rw [hEq]
  nlinarith

/-- Union-bound soundness over `ℚ`: `Pr_h[∃ s ∈ S, H.eval h s = y] ≤ |S| / |β|`. -/
theorem pairwise_hash_hit_le (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) :
    hashHitProb H S y ≤ (S.card : ℚ) / (Fintype.card β : ℚ) := by
  unfold hashHitProb
  have hipos : (0 : ℚ) < (Fintype.card ι : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hipos]
  have hle :
      ((Finset.univ.filter fun h : ι => ∃ s ∈ S, H.eval h s = y).card : ℚ) ≤
        ∑ h : ι, (hashHits H S h y : ℚ) := by
    have hnat :
        (Finset.univ.filter fun h : ι => ∃ s ∈ S, H.eval h s = y).card ≤
          ∑ h : ι, hashHits H S h y := by
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun h _ => ?_
      by_cases hex : ∃ s ∈ S, H.eval h s = y
      · simp only [hex, ↓reduceIte]
        obtain ⟨s, hs, hy⟩ := hex
        exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hy⟩⟩
      · simp [hex]
    exact_mod_cast hnat
  calc
    ((Finset.univ.filter fun h : ι => ∃ s ∈ S, H.eval h s = y).card : ℚ)
        ≤ ∑ h : ι, (hashHits H S h y : ℚ) := hle
    _ = (Fintype.card ι : ℚ) * ((S.card : ℚ) / (Fintype.card β : ℚ)) := hashHits_sum H S y
    _ = (S.card : ℚ) / (Fintype.card β : ℚ) * (Fintype.card ι : ℚ) := mul_comm _ _

private theorem card_filter_add_not {γ : Type} [Fintype γ] [DecidableEq γ]
    (p : γ → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun x => ¬ p x).card = Fintype.card γ := by
  have hdisj : Disjoint (Finset.univ.filter p) (Finset.univ.filter fun x => ¬ p x) := by
    rw [Finset.disjoint_filter]
    intro x _ hp hnp; exact hnp hp
  have hunion : Finset.univ.filter p ∪ Finset.univ.filter (fun x => ¬ p x) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (p x)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- Chebyshev miss upper bound over `ℚ`: for `1 ≤ |S|`, `1 - Pr_h[hit] ≤ |β| / |S|`. -/
theorem pairwise_hash_miss_le_chebyshev (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β)
    (hS : 1 ≤ S.card) :
    1 - hashHitProb H S y ≤ (Fintype.card β : ℚ) / (S.card : ℚ) := by
  set μ : ℚ := (S.card : ℚ) / (Fintype.card β : ℚ)
  have hipos : (0 : ℚ) < (Fintype.card ι : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbpos : (0 : ℚ) < (Fintype.card β : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr hS
  have hμpos : 0 < μ := div_pos hSpos hbpos
  let Miss := Finset.univ.filter (fun h : ι => ¬ ∃ s ∈ S, H.eval h s = y)
  have hpart : (Finset.univ.filter fun h : ι => ∃ s ∈ S, H.eval h s = y).card + Miss.card =
      Fintype.card ι :=
    card_filter_add_not (fun h : ι => ∃ s ∈ S, H.eval h s = y)
  have hmiss_eq : 1 - hashHitProb H S y = (Miss.card : ℚ) / (Fintype.card ι : ℚ) := by
    unfold hashHitProb
    have hq : ((Finset.univ.filter fun h : ι => ∃ s ∈ S, H.eval h s = y).card : ℚ) +
        (Miss.card : ℚ) = (Fintype.card ι : ℚ) := by exact_mod_cast hpart
    field_simp [ne_of_gt hipos]
    linarith
  rw [hmiss_eq]
  have hcheb : (Miss.card : ℚ) * μ ^ 2 ≤ ∑ h : ι, ((hashHits H S h y : ℚ) - μ) ^ 2 := by
    calc
      (Miss.card : ℚ) * μ ^ 2
          = ∑ _h ∈ Miss, μ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ h ∈ Miss, ((hashHits H S h y : ℚ) - μ) ^ 2 := by
            refine Finset.sum_congr rfl fun h hh => ?_
            have hno := (Finset.mem_filter.mp hh).2
            have hz : hashHits H S h y = 0 := by
              unfold hashHits
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro s hs heq; exact hno ⟨s, hs, heq⟩
            rw [hz]; simp
      _ ≤ ∑ h : ι, ((hashHits H S h y : ℚ) - μ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun h => sq_nonneg _
  have hvar := hashHits_variance_le H S y
  have hstep : ((Miss.card : ℚ) / (Fintype.card ι : ℚ)) * μ ^ 2 ≤ μ := by
    calc
      ((Miss.card : ℚ) / (Fintype.card ι : ℚ)) * μ ^ 2
          = ((Miss.card : ℚ) * μ ^ 2) / (Fintype.card ι : ℚ) := by ring
      _ ≤ (∑ h : ι, ((hashHits H S h y : ℚ) - μ) ^ 2) / (Fintype.card ι : ℚ) :=
            div_le_div_of_nonneg_right hcheb (le_of_lt hipos)
      _ ≤ μ := hvar
  have hinv : (Fintype.card β : ℚ) / (S.card : ℚ) = 1 / μ := by
    dsimp only [μ]; field_simp [ne_of_gt hbpos, ne_of_gt hSpos]
  rw [hinv, le_div_iff₀ hμpos]
  have : ((Miss.card : ℚ) / (Fintype.card ι : ℚ)) * μ * μ ≤ 1 * μ := by nlinarith
  exact le_of_mul_le_mul_right this hμpos

/-- Chebyshev completeness lower bound over `ℚ`: for `1 ≤ |S|`, `1 - |β| / |S| ≤ Pr_h[hit]`. -/
theorem pairwise_hash_hit_ge_chebyshev (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β)
    (hS : 1 ≤ S.card) :
    1 - (Fintype.card β : ℚ) / (S.card : ℚ) ≤ hashHitProb H S y := by
  linarith [pairwise_hash_miss_le_chebyshev H S y hS]

/-- Pure-`ℚ` Paley–Zygmund second-moment completeness lower bound:
`|S| / (|β| + |S|) ≤ Pr_h[∃ s ∈ S, H.eval h s = y]`. -/
theorem pairwise_hash_hit_ge_paley_zygmund (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) :
    (S.card : ℚ) / ((Fintype.card β : ℚ) + (S.card : ℚ)) ≤ hashHitProb H S y := by
  by_cases hS0 : S.card = 0
  · rw [hS0]; simp [hashHitProb_nonneg]
  have hSpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hipos : (0 : ℚ) < (Fintype.card ι : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbpos : (0 : ℚ) < (Fintype.card β : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  let Hit := Finset.univ.filter (fun h : ι => ∃ s ∈ S, H.eval h s = y)
  have hzero_out : ∀ h : ι, h ∉ Hit → hashHits H S h y = 0 := by
    intro h hh
    have hno : ¬ ∃ s ∈ S, H.eval h s = y := fun hex =>
      hh (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hex⟩)
    unfold hashHits
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs heq; exact hno ⟨s, hs, heq⟩
  have hsum_hit : ∑ h ∈ Hit, (hashHits H S h y : ℚ) = ∑ h : ι, (hashHits H S h y : ℚ) := by
    refine Finset.sum_subset (Finset.subset_univ Hit) fun h _ hh => ?_
    rw [hzero_out h hh]; simp
  have hsq_hit : ∑ h ∈ Hit, (hashHits H S h y : ℚ) ^ 2 = ∑ h : ι, (hashHits H S h y : ℚ) ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ Hit) fun h _ hh => ?_
    rw [hzero_out h hh]; simp
  have hcs : (∑ h ∈ Hit, (hashHits H S h y : ℚ)) ^ 2 ≤
      (Hit.card : ℚ) * (∑ h ∈ Hit, (hashHits H S h y : ℚ) ^ 2) := by
    have hnn : 0 ≤ ∑ h₁ ∈ Hit, ∑ h₂ ∈ Hit,
        ((hashHits H S h₁ y : ℚ) - (hashHits H S h₂ y : ℚ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand :
        ∑ h₁ ∈ Hit, ∑ h₂ ∈ Hit, ((hashHits H S h₁ y : ℚ) - (hashHits H S h₂ y : ℚ)) ^ 2 =
          2 * (Hit.card : ℚ) * (∑ h ∈ Hit, (hashHits H S h y : ℚ) ^ 2) -
          2 * (∑ h ∈ Hit, (hashHits H S h y : ℚ)) ^ 2 := by
      have hsub : ∀ h₁ h₂ : ι,
          ((hashHits H S h₁ y : ℚ) - (hashHits H S h₂ y : ℚ)) ^ 2 =
            (hashHits H S h₁ y : ℚ) ^ 2 - 2 * (hashHits H S h₁ y : ℚ) * (hashHits H S h₂ y : ℚ) +
            (hashHits H S h₂ y : ℚ) ^ 2 := fun _ _ => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hcross :
          ∑ h₁ ∈ Hit, ∑ h₂ ∈ Hit, 2 * (hashHits H S h₁ y : ℚ) * (hashHits H S h₂ y : ℚ) =
            2 * (∑ h ∈ Hit, (hashHits H S h y : ℚ)) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₂ _ => by ring
      rw [hcross]
      have hcomm : ∑ _h₁ ∈ Hit, ∑ h₂ ∈ Hit, (hashHits H S h₂ y : ℚ) ^ 2 =
          (Hit.card : ℚ) * ∑ h ∈ Hit, (hashHits H S h y : ℚ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have hleft : ∑ h₁ ∈ Hit, ∑ _h₂ ∈ Hit, (hashHits H S h₁ y : ℚ) ^ 2 =
          (Hit.card : ℚ) * ∑ h ∈ Hit, (hashHits H S h y : ℚ) ^ 2 := by
        simp_rw [Finset.sum_const, nsmul_eq_mul]
        exact (Finset.mul_sum ..).symm
      rw [hcomm, hleft]
      ring
    linarith
  rw [hsum_hit, hsq_hit, hashHits_sum, hashHits_sq_sum] at hcs
  have hsq_le :
      (S.card : ℚ) / (Fintype.card β : ℚ) +
        (S.card : ℚ) * ((S.card : ℚ) - 1) / ((Fintype.card β : ℚ) ^ 2) ≤
      (S.card : ℚ) / (Fintype.card β : ℚ) +
        (S.card : ℚ) * (S.card : ℚ) / ((Fintype.card β : ℚ) ^ 2) := by
    have : (S.card : ℚ) * ((S.card : ℚ) - 1) ≤ (S.card : ℚ) * (S.card : ℚ) := by nlinarith
    linarith [div_le_div_of_nonneg_right this (sq_nonneg (Fintype.card β : ℚ))]
  have hcs2 :
      ((Fintype.card ι : ℚ) * ((S.card : ℚ) / (Fintype.card β : ℚ))) ^ 2 ≤
      (Hit.card : ℚ) * ((Fintype.card ι : ℚ) *
        ((S.card : ℚ) / (Fintype.card β : ℚ) +
          (S.card : ℚ) * (S.card : ℚ) / ((Fintype.card β : ℚ) ^ 2))) :=
    hcs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (le_of_lt hipos))
      (Nat.cast_nonneg _))
  unfold hashHitProb
  change (S.card : ℚ) / ((Fintype.card β : ℚ) + (S.card : ℚ)) ≤
    (Hit.card : ℚ) / (Fintype.card ι : ℚ)
  rw [div_le_div_iff₀ (by positivity) hipos]
  have hfac :
      (Fintype.card ι : ℚ) * ((S.card : ℚ) / ((Fintype.card β : ℚ) ^ 2)) > 0 := by positivity
  have hstep :
      (Fintype.card ι : ℚ) * ((S.card : ℚ) / ((Fintype.card β : ℚ) ^ 2)) *
        ((S.card : ℚ) * (Fintype.card ι : ℚ)) ≤
      (Fintype.card ι : ℚ) * ((S.card : ℚ) / ((Fintype.card β : ℚ) ^ 2)) *
        ((Hit.card : ℚ) * ((Fintype.card β : ℚ) + (S.card : ℚ))) := by
    have hL :
        (Fintype.card ι : ℚ) * ((S.card : ℚ) / ((Fintype.card β : ℚ) ^ 2)) *
          ((S.card : ℚ) * (Fintype.card ι : ℚ)) =
        ((Fintype.card ι : ℚ) * ((S.card : ℚ) / (Fintype.card β : ℚ))) ^ 2 := by
      field_simp [ne_of_gt hbpos]
    have hR :
        (Fintype.card ι : ℚ) * ((S.card : ℚ) / ((Fintype.card β : ℚ) ^ 2)) *
          ((Hit.card : ℚ) * ((Fintype.card β : ℚ) + (S.card : ℚ))) =
        (Hit.card : ℚ) * ((Fintype.card ι : ℚ) *
          ((S.card : ℚ) / (Fintype.card β : ℚ) +
            (S.card : ℚ) * (S.card : ℚ) / ((Fintype.card β : ℚ) ^ 2))) := by
      field_simp [ne_of_gt hbpos]
    rw [hL, hR]
    exact hcs2
  exact le_of_mul_le_mul_left hstep hfac

/-- Averaged over `(h, y)` uniformly, `hashHitProbAvg` satisfies the same union bound and
Chebyshev/Paley–Zygmund lower bounds. -/
theorem hashHitProbAvg_bounds (H : PairwiseIndepHash ι α β) (S : Finset α) :
    (S.card : ℚ) / ((Fintype.card β : ℚ) + (S.card : ℚ)) ≤ hashHitProbAvg H S ∧
    hashHitProbAvg H S ≤ (S.card : ℚ) / (Fintype.card β : ℚ) := by
  have hbpos : (0 : ℚ) < (Fintype.card β : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold hashHitProbAvg
  constructor
  · rw [le_div_iff₀ hbpos]
    calc
      (S.card : ℚ) / ((Fintype.card β : ℚ) + (S.card : ℚ)) * (Fintype.card β : ℚ)
          = ∑ _y : β, (S.card : ℚ) / ((Fintype.card β : ℚ) + (S.card : ℚ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y : β, hashHitProb H S y :=
            Finset.sum_le_sum fun y _ => pairwise_hash_hit_ge_paley_zygmund H S y
  · rw [div_le_iff₀ hbpos]
    calc
      ∑ y : β, hashHitProb H S y
          ≤ ∑ _y : β, (S.card : ℚ) / (Fintype.card β : ℚ) :=
            Finset.sum_le_sum fun y _ => pairwise_hash_hit_le H S y
      _ = (S.card : ℚ) / (Fintype.card β : ℚ) * (Fintype.card β : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end PairwiseHashMoments

/-- Concrete prime-field affine pairwise-independent hash family `(a, b) ↦ a * x + b` on `ZMod p`. -/
def zmodAffineHash (p : Nat) [Fact p.Prime] :
    PairwiseIndepHash (ZMod p × ZMod p) (ZMod p) (ZMod p) where
  eval := fun ab x => ab.1 * x + ab.2
  uniform := fun x y => by
    have hbij : (Finset.univ.filter fun ab : ZMod p × ZMod p => ab.1 * x + ab.2 = y).card =
        (Finset.univ : Finset (ZMod p)).card := by
      refine Finset.card_bij (fun ab _ => ab.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ab₁ h₁ ab₂ h₂ ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        refine Prod.ext ha ?_
        rw [ha] at h₁
        exact add_left_cancel (h₁.trans h₂.symm)
      · intro a _
        refine ⟨(a, y - a * x), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ring
    rw [hbij, Finset.card_univ, Fintype.card_prod]
  pairwise := fun x₁ x₂ hne y₁ y₂ => by
    have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
    let a0 : ZMod p := (y₁ - y₂) * (x₁ - x₂)⁻¹
    let b0 : ZMod p := y₁ - a0 * x₁
    have huniq : (Finset.univ.filter fun ab : ZMod p × ZMod p =>
        ab.1 * x₁ + ab.2 = y₁ ∧ ab.1 * x₂ + ab.2 = y₂) = {(a0, b0)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        have hsub : a * (x₁ - x₂) = y₁ - y₂ := by
          calc
            a * (x₁ - x₂) = (a * x₁ + b) - (a * x₂ + b) := by ring
            _ = y₁ - y₂ := by rw [h1, h2]
        have ha : a = a0 := by
          dsimp only [a0]
          rw [← hsub, mul_assoc, mul_inv_cancel₀ hdiff, mul_one]
        refine ⟨ha, ?_⟩
        dsimp only [b0]
        rw [← ha, ← h1]; ring
      · rintro ⟨rfl, rfl⟩
        constructor
        · dsimp only [b0]; ring
        · dsimp only [b0, a0]
          have h1 : (y₁ - y₂) * (x₁ - x₂)⁻¹ * (x₁ - x₂) = y₁ - y₂ := by
            rw [mul_assoc, inv_mul_cancel₀ hdiff, mul_one]
          calc
            (y₁ - y₂) * (x₁ - x₂)⁻¹ * x₂ + (y₁ - (y₁ - y₂) * (x₁ - x₂)⁻¹ * x₁)
                = y₁ - (y₁ - y₂) * (x₁ - x₂)⁻¹ * (x₁ - x₂) := by ring
            _ = y₁ - (y₁ - y₂) := by rw [h1]
            _ = y₂ := by ring
    rw [huniq, Finset.card_singleton, one_mul, Fintype.card_prod, sq]

/-- Concrete `GF(2)` affine hash family on `Fin (2 ^ d) → Fin (2 ^ t)` backed by
`ImpagliazzoFiveWorldsCore.gf2Hash`. -/
def gf2PairwiseHash (d t : Nat) :
    PairwiseIndepHash (Fin (2 ^ (t * (d + 1)))) (Fin (2 ^ d)) (Fin (2 ^ t)) where
  eval := fun key x => idxOfWord t (gf2Hash d t (wordOfIdx (t * (d + 1)) key) (wordOfIdx d x))
  uniform := fun x y => by
    have hcard :
        (Finset.univ.filter fun key : Fin (2 ^ (t * (d + 1))) =>
          idxOfWord t (gf2Hash d t (wordOfIdx (t * (d + 1)) key) (wordOfIdx d x)) = y).card =
        ((wordsOfLen (t * (d + 1))).filter fun kw =>
          decide (gf2Hash d t kw (wordOfIdx d x) = wordOfIdx t y)).length := by
      rw [← card_filter_fin_eq_wordsOfLen_filter]
      congr 1
      ext key
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · intro h
        have h1 := congrArg (wordOfIdx t) h
        rw [wordOfIdx_idxOfWord t _ (gf2Hash_length d t _ _)] at h1
        exact h1
      · intro h
        rw [h, idxOfWord_wordOfIdx]
    rw [hcard, gf2Hash_one_universal d t (wordOfIdx d x) (wordOfIdx t y) (wordOfIdx_length t y),
      Fintype.card_fin, Fintype.card_fin, ← pow_add]
    congr 1
  pairwise := fun x₁ x₂ hne y₁ y₂ => by
    have hxne : wordOfIdx d x₁ ≠ wordOfIdx d x₂ := fun h => hne (wordOfIdx_injective d h)
    have hcard :
        (Finset.univ.filter fun key : Fin (2 ^ (t * (d + 1))) =>
          idxOfWord t (gf2Hash d t (wordOfIdx (t * (d + 1)) key) (wordOfIdx d x₁)) = y₁ ∧
          idxOfWord t (gf2Hash d t (wordOfIdx (t * (d + 1)) key) (wordOfIdx d x₂)) = y₂).card =
        ((wordsOfLen (t * (d + 1))).filter fun kw =>
          decide (gf2Hash d t kw (wordOfIdx d x₁) = wordOfIdx t y₁ ∧
            gf2Hash d t kw (wordOfIdx d x₂) = wordOfIdx t y₂)).length := by
      rw [← card_filter_fin_eq_wordsOfLen_filter]
      congr 1
      ext key
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by
            have := congrArg (wordOfIdx t) h1
            rwa [wordOfIdx_idxOfWord t _ (gf2Hash_length d t _ _)] at this,
          by
            have := congrArg (wordOfIdx t) h2
            rwa [wordOfIdx_idxOfWord t _ (gf2Hash_length d t _ _)] at this⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h1, idxOfWord_wordOfIdx], by rw [h2, idxOfWord_wordOfIdx]⟩
    -- Reduce `(y₁, y₂)` to `(0, 0)` by XORing the constant shift bits in each row of `kw`.
    -- Specifically, `gf2Hash` is affine in the bias bits, so shifting each row's head bit by `z₁`
    -- is a bijection on `wordsOfLen (t * (d + 1))` mapping `(y₁, y₂)` to `(0, y₂ ⊕ y₁)`?
    -- Actually `gf2Hash_zero_pair_universal` directly covers `(0, 0)`, and for arbitrary `(y₁, y₂)`
    -- we prove the row-by-row product formula by induction on `t`!
    have hpair_any : ∀ (m : Nat) (z₁ z₂ : Word), z₁.length = m → z₂.length = m →
        ((wordsOfLen (m * (d + 1))).filter fun kw =>
          decide (gf2Hash d m kw (wordOfIdx d x₁) = z₁ ∧
            gf2Hash d m kw (wordOfIdx d x₂) = z₂)).length * (2 ^ m) ^ 2 =
        2 ^ (m * (d + 1)) := by
      intro m
      induction m with
      | zero =>
          intro z₁ z₂ hz₁ hz₂
          cases z₁ with
          | nil =>
              cases z₂ with
              | nil => simp [gf2Hash, wordsOfLen]
              | cons _ _ => simp at hz₂
          | cons _ _ => simp at hz₁
      | succ m ih =>
          intro z₁ z₂ hz₁ hz₂
          cases z₁ with
          | nil => simp at hz₁
          | cons b₁ zs₁ =>
              cases z₂ with
              | nil => simp at hz₂
              | cons b₂ zs₂ =>
                  simp only [List.length_cons, Nat.add_right_cancel_iff] at hz₁ hz₂
                  have hsplit : (m + 1) * (d + 1) = (d + 1) + m * (d + 1) := by ring
                  have hrow :
                      ((wordsOfLen (d + 1)).filter fun row =>
                        decide (PNP.ImpagliazzoFiveWorldsCore.gf2RowBit row (wordOfIdx d x₁) = b₁ ∧
                          PNP.ImpagliazzoFiveWorldsCore.gf2RowBit row (wordOfIdx d x₂) = b₂)).length
                        * 4 = 2 ^ (d + 1) := by
                    -- Count `row = b :: a` with `b ⊕ ⟨a, x₁⟩ = b₁` and `b ⊕ ⟨a, x₂⟩ = b₂`.
                    -- Equivalently `b = b₁ ⊕ ⟨a, x₁⟩` (unique!) and `⟨a, x₁⟩ ⊕ ⟨a, x₂⟩ = b₁ ⊕ b₂`,
                    -- which by `dotBool_diff_eq_count` holds for `2 ^ (d - 1)` vectors `a` when `d ≥ 1`.
                    have hdpos : 1 ≤ d := by
                      by_contra h0
                      have hd0 : d = 0 := by omega
                      subst hd0
                      exact hxne (List.eq_nil_of_length_eq_zero (wordOfIdx_length 0 x₁) |>.trans
                        (List.eq_nil_of_length_eq_zero (wordOfIdx_length 0 x₂)).symm)
                    have hsplit1 : d + 1 = 1 + d := by omega
                    rw [hsplit1, wordsOfLen_add_eq_flatMap 1 d]
                    have h1 : wordsOfLen 1 = [[false], [true]] := rfl
                    rw [h1, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
                      List.append_nil, List.filter_append, List.length_append]
                    have hsum_b :
                        (((wordsOfLen d).map ([false] ++ ·)).filter fun row =>
                          decide (PNP.ImpagliazzoFiveWorldsCore.gf2RowBit row (wordOfIdx d x₁) = b₁ ∧
                            PNP.ImpagliazzoFiveWorldsCore.gf2RowBit row (wordOfIdx d x₂) = b₂)).length +
                        (((wordsOfLen d).map ([true] ++ ·)).filter fun row =>
                          decide (PNP.ImpagliazzoFiveWorldsCore.gf2RowBit row (wordOfIdx d x₁) = b₁ ∧
                            PNP.ImpagliazzoFiveWorldsCore.gf2RowBit row (wordOfIdx d x₂) = b₂)).length =
                        ((wordsOfLen d).filter fun a =>
                          decide (Bool.xor (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₁))
                            (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₂)) =
                            Bool.xor b₁ b₂)).length := by
                      rw [List.filter_map, List.filter_map, List.length_map, List.length_map]
                      have hfold_list : ∀ (ls : List Word),
                          (ls.filter fun a =>
                            decide (Bool.xor false (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₁)) = b₁ ∧
                              Bool.xor false (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₂)) = b₂)).length +
                          (ls.filter fun a =>
                            decide (Bool.xor true (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₁)) = b₁ ∧
                              Bool.xor true (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₂)) = b₂)).length =
                          (ls.filter fun a =>
                            decide (Bool.xor (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₁))
                              (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₂)) =
                              Bool.xor b₁ b₂)).length := by
                        intro ls
                        induction ls with
                        | nil => simp
                        | cons a as ihl =>
                            simp only [List.filter_cons]
                            let d1 := PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₁)
                            let d2 := PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₂)
                            have hstep :
                                (if decide (Bool.xor false d1 = b₁ ∧ Bool.xor false d2 = b₂) = true
                                  then 1 else 0) +
                                (if decide (Bool.xor true d1 = b₁ ∧ Bool.xor true d2 = b₂) = true
                                  then 1 else 0) =
                                (if decide (Bool.xor d1 d2 = Bool.xor b₁ b₂) = true
                                  then 1 else 0) := by
                              cases d1 <;> cases d2 <;> cases b₁ <;> cases b₂ <;> rfl
                            change (if decide (Bool.xor false d1 = b₁ ∧ Bool.xor false d2 = b₂) = true
                                then a :: _ else _).length +
                              (if decide (Bool.xor true d1 = b₁ ∧ Bool.xor true d2 = b₂) = true
                                then a :: _ else _).length =
                              (if decide (Bool.xor d1 d2 = Bool.xor b₁ b₂) = true
                                then a :: _ else _).length
                            split_ifs at hstep ⊢ <;>
                              (try simp only [List.length_cons]) <;> omega
                      simpa [Function.comp_def, PNP.ImpagliazzoFiveWorldsCore.gf2RowBit] using
                        hfold_list (wordsOfLen d)
                    rw [hsum_b]
                    have hdot_eq := PNP.ImpagliazzoFiveWorldsCore.dotBool_diff_eq_count d
                      (wordOfIdx d x₁) (wordOfIdx d x₂) (wordOfIdx_length d x₁)
                      (wordOfIdx_length d x₂) hxne
                    have hxor_cnt :
                        ((wordsOfLen d).filter fun a =>
                          decide (Bool.xor (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₁))
                            (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₂)) =
                            Bool.xor b₁ b₂)).length = 2 ^ (d - 1) := by
                      cases hbx : Bool.xor b₁ b₂
                      · have hcongr :
                            ((wordsOfLen d).filter fun a =>
                              decide (Bool.xor (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₁))
                                (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₂)) = false)) =
                            ((wordsOfLen d).filter fun a =>
                              decide (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₁) =
                                PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₂))) :=
                          List.filter_congr fun a _ => by
                            cases PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₁) <;>
                              cases PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₂) <;> rfl
                        rw [hcongr, hdot_eq]
                      · have hpart : ∀ ls : List Word,
                            (ls.filter fun a =>
                              decide (Bool.xor (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₁))
                                (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₂)) = true)).length +
                            (ls.filter fun a =>
                              decide (PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₁) =
                                PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₂))).length =
                            ls.length := by
                          intro ls
                          induction ls with
                          | nil => simp
                          | cons a as ihl =>
                              simp only [List.filter_cons]
                              let d1 := PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₁)
                              let d2 := PNP.ImpagliazzoFiveWorldsCore.dotBool a (wordOfIdx d x₂)
                              have hstep :
                                  (if decide (Bool.xor d1 d2 = true) = true then 1 else 0) +
                                  (if decide (d1 = d2) = true then 1 else 0) = 1 := by
                                cases d1 <;> cases d2 <;> rfl
                              change (if decide (Bool.xor d1 d2 = true) = true
                                  then a :: _ else _).length +
                                (if decide (d1 = d2) = true then a :: _ else _).length = _
                              split_ifs at hstep ⊢ <;>
                                (try simp only [List.length_cons]) <;> omega
                        have hp := hpart (wordsOfLen d)
                        rw [hdot_eq, wordsOfLen_length] at hp
                        have hpow2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
                          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
                        omega
                    rw [hxor_cnt]
                    have : 2 ^ (d - 1) * 4 = 2 ^ (1 + d) := by
                      have hd1 : (d - 1) + 2 = 1 + d := by omega
                      rw [show (4 : Nat) = 2 ^ 2 by rfl, ← pow_add, hd1]
                    exact this
                  have hprod_filt :
                      ((wordsOfLen (d + 1 + m * (d + 1))).filter fun kw =>
                        decide (gf2Hash d (m + 1) kw (wordOfIdx d x₁) = b₁ :: zs₁ ∧
                          gf2Hash d (m + 1) kw (wordOfIdx d x₂) = b₂ :: zs₂)).length =
                      ((wordsOfLen (d + 1)).filter fun row =>
                        decide (PNP.ImpagliazzoFiveWorldsCore.gf2RowBit row (wordOfIdx d x₁) = b₁ ∧
                          PNP.ImpagliazzoFiveWorldsCore.gf2RowBit row (wordOfIdx d x₂) = b₂)).length *
                      ((wordsOfLen (m * (d + 1))).filter fun rem =>
                        decide (gf2Hash d m rem (wordOfIdx d x₁) = zs₁ ∧
                          gf2Hash d m rem (wordOfIdx d x₂) = zs₂)).length := by
                    rw [wordsOfLen_add_eq_flatMap (d + 1) (m * (d + 1))]
                    have hgen : ∀ (rs : List Word), (∀ r ∈ rs, r.length = d + 1) →
                        ((rs.flatMap fun r => (wordsOfLen (m * (d + 1))).map (r ++ ·)).filter
                          fun kw => decide (gf2Hash d (m + 1) kw (wordOfIdx d x₁) = b₁ :: zs₁ ∧
                            gf2Hash d (m + 1) kw (wordOfIdx d x₂) = b₂ :: zs₂)).length =
                        (rs.filter fun r =>
                          decide (PNP.ImpagliazzoFiveWorldsCore.gf2RowBit r (wordOfIdx d x₁) = b₁ ∧
                            PNP.ImpagliazzoFiveWorldsCore.gf2RowBit r (wordOfIdx d x₂) = b₂)).length *
                        ((wordsOfLen (m * (d + 1))).filter fun rem =>
                          decide (gf2Hash d m rem (wordOfIdx d x₁) = zs₁ ∧
                            gf2Hash d m rem (wordOfIdx d x₂) = zs₂)).length := by
                      intro rs hrs
                      induction rs with
                      | nil => simp
                      | cons r rs' ihr =>
                          have hr : r.length = d + 1 := hrs r List.mem_cons_self
                          have hrs' : ∀ u ∈ rs', u.length = d + 1 :=
                            fun u hu => hrs u (List.mem_cons_of_mem r hu)
                          simp only [List.flatMap_cons, List.filter_append, List.length_append,
                            ihr hrs', List.filter_cons]
                          rw [List.filter_map, List.length_map]
                          have hcomp :
                              ((fun kw => decide (gf2Hash d (m + 1) kw (wordOfIdx d x₁) = b₁ :: zs₁ ∧
                                gf2Hash d (m + 1) kw (wordOfIdx d x₂) = b₂ :: zs₂)) ∘ (r ++ ·)) =
                              fun rem =>
                                decide (PNP.ImpagliazzoFiveWorldsCore.gf2RowBit r (wordOfIdx d x₁) = b₁ ∧
                                  PNP.ImpagliazzoFiveWorldsCore.gf2RowBit r (wordOfIdx d x₂) = b₂) &&
                                decide (gf2Hash d m rem (wordOfIdx d x₁) = zs₁ ∧
                                  gf2Hash d m rem (wordOfIdx d x₂) = zs₂) := by
                            funext rem
                            simp only [Function.comp_def, gf2Hash]
                            have ht : (r ++ rem).take (d + 1) = r := by
                              rw [List.take_append_of_le_length (le_of_eq hr.symm), ← hr,
                                List.take_length]
                            have hd : (r ++ rem).drop (d + 1) = rem := by
                              rw [List.drop_append_of_le_length (le_of_eq hr.symm), ← hr,
                                List.drop_length, List.nil_append]
                            simp only [ht, hd]
                            by_cases h1 :
                                PNP.ImpagliazzoFiveWorldsCore.gf2RowBit r (wordOfIdx d x₁) = b₁ ∧
                                PNP.ImpagliazzoFiveWorldsCore.gf2RowBit r (wordOfIdx d x₂) = b₂
                            · by_cases h2 :
                                  gf2Hash d m rem (wordOfIdx d x₁) = zs₁ ∧
                                  gf2Hash d m rem (wordOfIdx d x₂) = zs₂
                              · simp [h1, h2]
                              · simp only [h1, h2, decide_false, Bool.and_false,
                                  List.cons.injEq, decide_eq_false_iff_not]
                                intro h; exact h2 ⟨h.1.2, h.2.2⟩
                            · simp only [h1, decide_false, Bool.false_and, List.cons.injEq,
                                decide_eq_false_iff_not]
                              intro h; exact h1 ⟨h.1.1, h.2.1⟩
                          rw [hcomp]
                          by_cases hrb :
                              PNP.ImpagliazzoFiveWorldsCore.gf2RowBit r (wordOfIdx d x₁) = b₁ ∧
                              PNP.ImpagliazzoFiveWorldsCore.gf2RowBit r (wordOfIdx d x₂) = b₂
                          · simp [hrb, Nat.add_mul, Nat.add_comm]
                          · simp [hrb]
                    exact hgen (wordsOfLen (d + 1)) (fun r hr => (mem_wordsOfLen_iff _ r).mp hr)
                  rw [hsplit, hprod_filt]
                  have hih := ih zs₁ zs₂ hz₁ hz₂
                  calc
                    ((wordsOfLen (d + 1)).filter fun row =>
                        decide (PNP.ImpagliazzoFiveWorldsCore.gf2RowBit row (wordOfIdx d x₁) = b₁ ∧
                          PNP.ImpagliazzoFiveWorldsCore.gf2RowBit row (wordOfIdx d x₂) = b₂)).length *
                      ((wordsOfLen (m * (d + 1))).filter fun rem =>
                        decide (gf2Hash d m rem (wordOfIdx d x₁) = zs₁ ∧
                          gf2Hash d m rem (wordOfIdx d x₂) = zs₂)).length * (2 ^ (m + 1)) ^ 2
                        = (((wordsOfLen (d + 1)).filter fun row =>
                            decide (PNP.ImpagliazzoFiveWorldsCore.gf2RowBit row (wordOfIdx d x₁) = b₁ ∧
                              PNP.ImpagliazzoFiveWorldsCore.gf2RowBit row (wordOfIdx d x₂) = b₂)).length * 4) *
                          (((wordsOfLen (m * (d + 1))).filter fun rem =>
                            decide (gf2Hash d m rem (wordOfIdx d x₁) = zs₁ ∧
                              gf2Hash d m rem (wordOfIdx d x₂) = zs₂)).length * (2 ^ m) ^ 2) := by
                          rw [pow_succ]; ring
                    _ = 2 ^ (d + 1) * 2 ^ (m * (d + 1)) := by rw [hrow, hih]
                    _ = 2 ^ (d + 1 + m * (d + 1)) := (pow_add 2 _ _).symm
    rw [hcard, Fintype.card_fin, Fintype.card_fin]
    exact hpair_any t (wordOfIdx t y₁) (wordOfIdx t y₂) (wordOfIdx_length t y₁)
      (wordOfIdx_length t y₂)

/-- Target index `0^t` in `Fin (2 ^ t)`. -/
def zeroTargetIdx (t : Nat) : Fin (2 ^ t) :=
  idxOfWord t (List.replicate t false)

/-- `wordOfIdx t (zeroTargetIdx t) = List.replicate t false`. -/
@[simp]
theorem wordOfIdx_zeroTargetIdx (t : Nat) :
    wordOfIdx t (zeroTargetIdx t) = List.replicate t false :=
  wordOfIdx_idxOfWord t (List.replicate t false) (List.length_replicate ..)

/-- Exact rational probability that a uniform `GF(2)` hash key maps at least one element of `S`
to `0^t`. -/
def gf2HitProb (d t : Nat) (S : Finset (Fin (2 ^ d))) : ℚ :=
  hashHitProb (gf2PairwiseHash d t) S (zeroTargetIdx t)

/-- `gf2HitProb d t S` equals the exact fraction of keys `key ∈ Fin (2 ^ (t * (d + 1)))` where
some `x ∈ S` satisfies `gf2Hash d t (wordOfIdx _ key) (wordOfIdx d x) = List.replicate t false`. -/
theorem gf2HitProb_eq_word_filter (d t : Nat) (S : Finset (Fin (2 ^ d))) :
    gf2HitProb d t S =
      (((wordsOfLen (t * (d + 1))).filter fun kw =>
        decide (∃ x ∈ S, gf2Hash d t kw (wordOfIdx d x) = List.replicate t false)).length : ℚ) /
        ((2 : ℚ) ^ (t * (d + 1))) := by
  unfold gf2HitProb hashHitProb gf2PairwiseHash
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  congr 2
  rw [← card_filter_fin_eq_wordsOfLen_filter]
  congr 1
  ext key
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    have h1 := congrArg (wordOfIdx t) h
    rwa [wordOfIdx_idxOfWord t _ (gf2Hash_length d t _ _), wordOfIdx_zeroTargetIdx] at h1
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, by rw [h]; rfl⟩

/-- Union-bound soundness for `gf2HitProb`: `Pr[hit] ≤ |S| / 2^t`. -/
theorem gf2HitProb_le_union (d t : Nat) (S : Finset (Fin (2 ^ d))) :
    gf2HitProb d t S ≤ (S.card : ℚ) / (2 : ℚ) ^ t := by
  simpa [gf2HitProb, Fintype.card_fin] using
    pairwise_hash_hit_le (gf2PairwiseHash d t) S (zeroTargetIdx t)

/-- Chebyshev completeness for `gf2HitProb`: for `1 ≤ |S|`, `1 - 2^t / |S| ≤ Pr[hit]`. -/
theorem gf2HitProb_ge_chebyshev (d t : Nat) (S : Finset (Fin (2 ^ d))) (hS : 1 ≤ S.card) :
    1 - (2 : ℚ) ^ t / (S.card : ℚ) ≤ gf2HitProb d t S := by
  simpa [gf2HitProb, Fintype.card_fin] using
    pairwise_hash_hit_ge_chebyshev (gf2PairwiseHash d t) S (zeroTargetIdx t) hS

/-- Paley–Zygmund completeness for `gf2HitProb`: `|S| / (2^t + |S|) ≤ Pr[hit]`. -/
theorem gf2HitProb_ge_paley_zygmund (d t : Nat) (S : Finset (Fin (2 ^ d))) :
    (S.card : ℚ) / ((2 : ℚ) ^ t + (S.card : ℚ)) ≤ gf2HitProb d t S := by
  simpa [gf2HitProb, Fintype.card_fin] using
    pairwise_hash_hit_ge_paley_zygmund (gf2PairwiseHash d t) S (zeroTargetIdx t)

/-- `gf2Hash d t key x` depends only on the first `t * (d + 1)` bits of `key`. -/
theorem gf2Hash_take_prefix :
    ∀ (d t : Nat) (key x : Word),
      gf2Hash d t (key.take (t * (d + 1))) x = gf2Hash d t key x
  | _, 0, _, _ => rfl
  | d, t + 1, key, x => by
      simp only [gf2Hash]
      have hlen : d + 1 ≤ (t + 1) * (d + 1) := by
        rw [Nat.succ_mul]; omega
      have htake : (key.take ((t + 1) * (d + 1))).take (d + 1) = key.take (d + 1) := by
        rw [List.take_take, Nat.min_eq_left hlen]
      have hdrop : (key.take ((t + 1) * (d + 1))).drop (d + 1) =
          (key.drop (d + 1)).take (t * (d + 1)) := by
        rw [List.drop_take]
        congr 1
        rw [Nat.succ_mul]; omega
      rw [htake, hdrop, gf2Hash_take_prefix d t (key.drop (d + 1)) x]

/-- Padded-key hit probability when keys have length `keyLen ≥ t * (d + 1)`. -/
def gf2PaddedHitProb (d t keyLen : Nat) (S : Finset (Fin (2 ^ d))) : ℚ :=
  ((Finset.univ.filter fun key : Fin (2 ^ keyLen) =>
      ∃ x ∈ S, gf2Hash d t (wordOfIdx keyLen key) (wordOfIdx d x) =
        List.replicate t false).card : ℚ) /
    ((2 : ℚ) ^ keyLen)

/-- Marginalization invariance: for any `keyLen ≥ t * (d + 1)`, padded `GF(2)` keys have the
exact same hit probability as minimal-length keys (`gf2HitProb d t S`). -/
theorem gf2PaddedHitProb_eq (d t keyLen : Nat) (hle : t * (d + 1) ≤ keyLen)
    (S : Finset (Fin (2 ^ d))) :
    gf2PaddedHitProb d t keyLen S = gf2HitProb d t S := by
  unfold gf2PaddedHitProb
  rw [gf2HitProb_eq_word_filter]
  have hcard :
      (Finset.univ.filter fun key : Fin (2 ^ keyLen) =>
        ∃ x ∈ S, gf2Hash d t (wordOfIdx keyLen key) (wordOfIdx d x) =
          List.replicate t false).card =
      ((wordsOfLen keyLen).filter fun kw =>
        decide (∃ x ∈ S, gf2Hash d t (kw.take (t * (d + 1))) (wordOfIdx d x) =
          List.replicate t false)).length := by
    rw [← card_filter_fin_eq_wordsOfLen_filter]
    congr 1
    ext key
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, gf2Hash_take_prefix]
  rw [hcard]
  have hsplit : keyLen = t * (d + 1) + (keyLen - t * (d + 1)) := by omega
  conv_lhs => rw [hsplit]
  rw [wordsOfLen_prefix_filter_length (t * (d + 1)) (keyLen - t * (d + 1))
    (fun kw => decide (∃ x ∈ S, gf2Hash d t kw (wordOfIdx d x) = List.replicate t false))]
  push_cast
  rw [pow_add]
  have h2pos : (2 : ℚ) ^ (keyLen - t * (d + 1)) ≠ 0 := by positivity
  field_simp [h2pos]

/-- `s`-fold parallel `GF(2)` hash hit probability with padded keys of length `keyLen`:
probability over `s` independent uniform keys that at least one trial hits `S`. -/
def gf2ParallelHitProb (s d t keyLen : Nat) (S : Finset (Fin (2 ^ d))) : ℚ :=
  ((Finset.univ.filter fun keys : Fin s → Fin (2 ^ keyLen) =>
      ∃ j : Fin s, ∃ x ∈ S,
        gf2Hash d t (wordOfIdx keyLen (keys j)) (wordOfIdx d x) =
          List.replicate t false).card : ℚ) /
    ((2 : ℚ) ^ (s * keyLen))

/-- Exact independent-trials identity: `gf2ParallelHitProb = 1 - (1 - gf2PaddedHitProb)^s`. -/
theorem gf2ParallelHitProb_eq_one_sub_pow (s d t keyLen : Nat) (S : Finset (Fin (2 ^ d))) :
    gf2ParallelHitProb s d t keyLen S = 1 - (1 - gf2PaddedHitProb d t keyLen S) ^ s := by
  let Good : Finset (Fin (2 ^ keyLen)) :=
    Finset.univ.filter fun key =>
      ∃ x ∈ S, gf2Hash d t (wordOfIdx keyLen key) (wordOfIdx d x) = List.replicate t false
  let Miss : Finset (Fin (2 ^ keyLen)) :=
    Finset.univ.filter fun key =>
      ¬ ∃ x ∈ S, gf2Hash d t (wordOfIdx keyLen key) (wordOfIdx d x) = List.replicate t false
  let AllMiss : Finset (Fin s → Fin (2 ^ keyLen)) :=
    Finset.univ.filter fun keys =>
      ¬ ∃ j : Fin s, ∃ x ∈ S,
        gf2Hash d t (wordOfIdx keyLen (keys j)) (wordOfIdx d x) = List.replicate t false
  have hpart1 : Good.card + Miss.card = 2 ^ keyLen := by
    simpa [Good, Miss] using card_filter_add_not (fun key : Fin (2 ^ keyLen) =>
      ∃ x ∈ S, gf2Hash d t (wordOfIdx keyLen key) (wordOfIdx d x) = List.replicate t false)
  have hpart_s :
      (Finset.univ.filter fun keys : Fin s → Fin (2 ^ keyLen) =>
        ∃ j : Fin s, ∃ x ∈ S,
          gf2Hash d t (wordOfIdx keyLen (keys j)) (wordOfIdx d x) =
            List.replicate t false).card + AllMiss.card = (2 ^ keyLen) ^ s := by
    simpa [AllMiss, Fintype.card_fun, Fintype.card_fin] using
      card_filter_add_not (fun keys : Fin s → Fin (2 ^ keyLen) =>
        ∃ j : Fin s, ∃ x ∈ S,
          gf2Hash d t (wordOfIdx keyLen (keys j)) (wordOfIdx d x) = List.replicate t false)
  have hallMiss_card : AllMiss.card = Miss.card ^ s := by
    have heq : AllMiss = Fintype.piFinset (fun _ : Fin s => Miss) := by
      ext keys
      simp only [AllMiss, Miss, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists]
    simp [heq, Fintype.card_piFinset]
  have h1miss : 1 - gf2PaddedHitProb d t keyLen S = (Miss.card : ℚ) / ((2 : ℚ) ^ keyLen) := by
    unfold gf2PaddedHitProb
    have hq : (Good.card : ℚ) + (Miss.card : ℚ) = (2 : ℚ) ^ keyLen := by exact_mod_cast hpart1
    have h2 : (2 : ℚ) ^ keyLen ≠ 0 := by positivity
    change 1 - (Good.card : ℚ) / (2 : ℚ) ^ keyLen = (Miss.card : ℚ) / (2 : ℚ) ^ keyLen
    field_simp [h2]
    linarith
  rw [h1miss, div_pow, ← pow_mul, mul_comm keyLen s]
  unfold gf2ParallelHitProb
  have hq_s :
      ((Finset.univ.filter fun keys : Fin s → Fin (2 ^ keyLen) =>
        ∃ j : Fin s, ∃ x ∈ S,
          gf2Hash d t (wordOfIdx keyLen (keys j)) (wordOfIdx d x) =
            List.replicate t false).card : ℚ) + (Miss.card : ℚ) ^ s =
      (2 : ℚ) ^ (s * keyLen) := by
    have h1 :
        ((Finset.univ.filter fun keys : Fin s → Fin (2 ^ keyLen) =>
          ∃ j : Fin s, ∃ x ∈ S,
            gf2Hash d t (wordOfIdx keyLen (keys j)) (wordOfIdx d x) =
              List.replicate t false).card : ℚ) + (AllMiss.card : ℚ) =
        ((2 ^ keyLen) ^ s : ℚ) := by exact_mod_cast hpart_s
    rw [hallMiss_card, Nat.cast_pow, ← pow_mul, mul_comm keyLen s] at h1
    exact h1
  have h2s : (2 : ℚ) ^ (s * keyLen) ≠ 0 := by positivity
  field_simp [h2s]
  linarith

/-- Parallel completeness boost: whenever `2 ^ t ≤ |S|` and `t * (d + 1) ≤ keyLen`,
`1 - (1 / 2) ^ s ≤ gf2ParallelHitProb s d t keyLen S`. -/
theorem gf2ParallelHitProb_ge (s d t keyLen : Nat) (hle : t * (d + 1) ≤ keyLen)
    (S : Finset (Fin (2 ^ d))) (hS : 2 ^ t ≤ S.card) :
    1 - (1 / 2 : ℚ) ^ s ≤ gf2ParallelHitProb s d t keyLen S := by
  rw [gf2ParallelHitProb_eq_one_sub_pow, gf2PaddedHitProb_eq d t keyLen hle S]
  have hpz := gf2HitProb_ge_paley_zygmund d t S
  have hSrat : (2 : ℚ) ^ t ≤ (S.card : ℚ) := by exact_mod_cast hS
  have hhalf : (1 / 2 : ℚ) ≤ (S.card : ℚ) / ((2 : ℚ) ^ t + (S.card : ℚ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hmiss_le : 1 - gf2HitProb d t S ≤ 1 / 2 := by linarith
  have hmiss_nn : 0 ≤ 1 - gf2HitProb d t S := by
    have := hashHitProb_le_one (gf2PairwiseHash d t) S (zeroTargetIdx t)
    linarith [show gf2HitProb d t S ≤ 1 from this]
  have hpow : (1 - gf2HitProb d t S) ^ s ≤ (1 / 2 : ℚ) ^ s :=
    pow_le_pow_left₀ hmiss_nn hmiss_le s
  linarith

/-- Parallel soundness union bound: whenever `t * (d + 1) ≤ keyLen`,
`gf2ParallelHitProb s d t keyLen S ≤ s * |S| / 2^t`. -/
theorem gf2ParallelHitProb_le (s d t keyLen : Nat) (hle : t * (d + 1) ≤ keyLen)
    (S : Finset (Fin (2 ^ d))) :
    gf2ParallelHitProb s d t keyLen S ≤ (s : ℚ) * (S.card : ℚ) / (2 : ℚ) ^ t := by
  rw [gf2ParallelHitProb_eq_one_sub_pow, gf2PaddedHitProb_eq d t keyLen hle S]
  have hbern : ∀ (p : ℚ) (n : Nat), 0 ≤ p → p ≤ 1 → 1 - (1 - p) ^ n ≤ (n : ℚ) * p := by
    intro p n hp0 hp1
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        have h1 : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
        have h2 : (1 - p) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        nlinarith
  have hp0 : 0 ≤ gf2HitProb d t S :=
    hashHitProb_nonneg (gf2PairwiseHash d t) S (zeroTargetIdx t)
  have hp1 : gf2HitProb d t S ≤ 1 :=
    hashHitProb_le_one (gf2PairwiseHash d t) S (zeroTargetIdx t)
  have h1 := hbern (gf2HitProb d t S) s hp0 hp1
  have hu := gf2HitProb_le_union d t S
  calc
    1 - (1 - gf2HitProb d t S) ^ s ≤ (s : ℚ) * gf2HitProb d t S := h1
    _ ≤ (s : ℚ) * ((S.card : ℚ) / (2 : ℚ) ^ t) :=
          mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg s)
    _ = (s : ℚ) * (S.card : ℚ) / (2 : ℚ) ^ t := by ring

/-- `3`-fold Cartesian cube padded by `Fin 16`, amplifying a `4x` cardinality gap into a `64x` gap
so a single pairwise-independent hash separates `|S| ≥ K` (`≥ 3/4`) from `4 * |S| ≤ K` (`≤ 1/4`). -/
def gs86BlockSet {α : Type} [DecidableEq α] (S : Finset α) :
    Finset (((α × α) × α) × Fin 16) :=
  ((S ×ˢ S) ×ˢ S) ×ˢ Finset.univ

/-- Exact cardinality of `gs86BlockSet S`: `16 * |S|^3`. -/
theorem gs86BlockSet_card {α : Type} [DecidableEq α] (S : Finset α) :
    (gs86BlockSet S).card = 16 * S.card ^ 3 := by
  unfold gs86BlockSet
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  ring

/-- **Goldwasser–Sipser Set Lower-Bound Protocol (`gs86_set_lower_bound_protocol`):**
For any threshold `K ≥ 1`, let `t = Nat.log 2 (4 * K^3)` so `2 * K^3 < 2^t ≤ 4 * K^3`, and let
`H` be any pairwise-independent hash family on the `3`-block padded space `(((α × α) × α) × Fin 16)`
with range size `|β| = 2^t`. Then over `ℚ`:
1. **Completeness (large set):** If `|S| ≥ K`, then `Pr_h[∃ s' ∈ S', H.eval h s' = y] ≥ 3 / 4`;
2. **Soundness (small set):** If `4 * |S| ≤ K`, then `Pr_h[∃ s' ∈ S', H.eval h s' = y] ≤ 1 / 4`. -/
theorem gs86_set_lower_bound_protocol
    {ι α β : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
    (K : Nat) (hK : 1 ≤ K)
    (H : PairwiseIndepHash ι (((α × α) × α) × Fin 16) β)
    (hCard : Fintype.card β = 2 ^ (Nat.log 2 (4 * K ^ 3)))
    (S : Finset α) (y : β) :
    (K ≤ S.card → (3 / 4 : ℚ) ≤ hashHitProb H (gs86BlockSet S) y) ∧
    (4 * S.card ≤ K → hashHitProb H (gs86BlockSet S) y ≤ (1 / 4 : ℚ)) := by
  set t := Nat.log 2 (4 * K ^ 3)
  have hK3pos : 0 < 4 * K ^ 3 := by positivity
  have hpow_le : 2 ^ t ≤ 4 * K ^ 3 :=
    Nat.pow_log_le_self 2 (Nat.ne_of_gt hK3pos)
  have hpow_gt : 4 * K ^ 3 < 2 ^ (t + 1) :=
    Nat.lt_pow_succ_log_self (by decide) (4 * K ^ 3)
  have hbeta_le : (Fintype.card β : ℚ) ≤ 4 * (K : ℚ) ^ 3 := by
    rw [hCard]; exact_mod_cast hpow_le
  have hbeta_ge : 2 * (K : ℚ) ^ 3 ≤ (Fintype.card β : ℚ) := by
    have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
    have hnat : 2 * K ^ 3 ≤ 2 ^ t := by omega
    rw [hCard]; exact_mod_cast hnat
  have hKpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hK
  constructor
  · intro hge
    have hSpos : 1 ≤ (gs86BlockSet S).card := by
      rw [gs86BlockSet_card]
      have : 1 ≤ S.card := le_trans hK hge
      have : 1 ≤ S.card ^ 3 := Nat.one_le_pow 3 _ this
      omega
    have hcheb := pairwise_hash_hit_ge_chebyshev H (gs86BlockSet S) y hSpos
    have hcard_ge : 16 * (K : ℚ) ^ 3 ≤ ((gs86BlockSet S).card : ℚ) := by
      rw [gs86BlockSet_card]
      have h1 : K ^ 3 ≤ S.card ^ 3 := Nat.pow_le_pow_left hge 3
      exact_mod_cast Nat.mul_le_mul_left 16 h1
    have hratio : (Fintype.card β : ℚ) / ((gs86BlockSet S).card : ℚ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  · intro hle
    have hu := pairwise_hash_hit_le H (gs86BlockSet S) y
    have hcard_le : 4 * ((gs86BlockSet S).card : ℚ) ≤ (K : ℚ) ^ 3 := by
      rw [gs86BlockSet_card]
      have h1 : (4 * S.card) ^ 3 ≤ K ^ 3 := Nat.pow_le_pow_left hle 3
      have h2 : 4 * (16 * S.card ^ 3) = (4 * S.card) ^ 3 := by ring
      rw [← h2] at h1
      exact_mod_cast h1
    have hratio : ((gs86BlockSet S).card : ℚ) / (Fintype.card β : ℚ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hu.trans hratio

/-- Boosted `s`-fold parallel `GF(2)` set lower-bound protocol: for any calibrated `2^t ≤ K`,
large sets (`|S| ≥ K`) hit with probability `≥ 1 - (1/2)^s` while any set `H` hits with
probability `≤ s * |H| / 2^t`. -/
theorem gs86_set_lower_bound_boosted (s d t keyLen K : Nat) (hle : t * (d + 1) ≤ keyLen)
    (hK : 2 ^ t ≤ K) (S H : Finset (Fin (2 ^ d))) :
    (K ≤ S.card → 1 - (1 / 2 : ℚ) ^ s ≤ gf2ParallelHitProb s d t keyLen S) ∧
    gf2ParallelHitProb s d t keyLen H ≤ (s : ℚ) * (H.card : ℚ) / (2 : ℚ) ^ t :=
  ⟨fun hS => gf2ParallelHitProb_ge s d t keyLen hle S (hK.trans hS),
   gf2ParallelHitProb_le s d t keyLen hle H⟩

/-! ## Section 3: Concrete `k`-Round `PrivateIP` and `PublicAM` Interactive Proof Models -/

/-- A concrete finite-domain `k`-round private-coin verifier game on a fixed input:
verifier private coins lie in `Fin (2 ^ m)`, verifier messages in `Fin (2 ^ a)`, and prover
replies in `Fin (2 ^ b)`. At round `i : Fin k`, the verifier computes `msg i r (b_0, ..., b_{i-1})`
from its secret coin tape `r` and prior prover replies, and finally outputs `accept r b`. -/
structure FinPrivateGame (k m a b : Nat) where
  -- Round-`i` verifier message determined by private coins `r` and prior prover replies.
  msg : (i : Fin k) → Fin (2 ^ m) → (Fin i.val → Fin (2 ^ b)) → Fin (2 ^ a)
  -- Final acceptance decision determined by private coins `r` and all `k` prover replies.
  accept : Fin (2 ^ m) → (Fin k → Fin (2 ^ b)) → Bool

/-- Public conversation prefix of `j` completed `(verifier_msg, prover_reply)` exchanges. -/
abbrev ConvPrefix (j a b : Nat) := Fin j → Fin (2 ^ a) × Fin (2 ^ b)

/-- Empty `0`-round conversation prefix. -/
def emptyPrefix (a b : Nat) : ConvPrefix 0 a b := Fin.elim0

/-- Appends one `(msg, reply)` exchange to a `j`-round conversation prefix. -/
def snocPrefix {j a b : Nat} (tr : ConvPrefix j a b) (pair : Fin (2 ^ a) × Fin (2 ^ b)) :
    ConvPrefix (j + 1) a b :=
  Fin.snoc (α := fun _ => Fin (2 ^ a) × Fin (2 ^ b)) tr pair

/-- Prefix projection of a `j`-round conversation onto its first `i ≤ j` rounds. -/
def takePrefix {j a b : Nat} (tr : ConvPrefix j a b) {i : Nat} (hi : i ≤ j) :
    ConvPrefix i a b :=
  fun t => tr ⟨t.val, lt_of_lt_of_le t.isLt hi⟩

/-- Extracts the `j`-tuple of prover replies from a `j`-round conversation prefix. -/
def prefixReplies {j a b : Nat} (tr : ConvPrefix j a b) : Fin j → Fin (2 ^ b) :=
  fun t => (tr t).2

/-- `snocPrefix` evaluated at a prior index `t.castSucc` equals `tr t`. -/
@[simp]
theorem snocPrefix_castSucc {j a b : Nat} (tr : ConvPrefix j a b)
    (pair : Fin (2 ^ a) × Fin (2 ^ b)) (t : Fin j) :
    snocPrefix tr pair t.castSucc = tr t := by
  simp [snocPrefix]

/-- `snocPrefix` evaluated at `Fin.last j` equals `pair`. -/
@[simp]
theorem snocPrefix_last {j a b : Nat} (tr : ConvPrefix j a b)
    (pair : Fin (2 ^ a) × Fin (2 ^ b)) :
    snocPrefix tr pair (Fin.last j) = pair := by
  simp [snocPrefix]

/-- `snocPrefix` evaluated at any raw index `i < j` equals `tr ⟨i, hi⟩`. -/
@[simp]
theorem snocPrefix_mk_lt {j a b : Nat} (tr : ConvPrefix j a b)
    (pair : Fin (2 ^ a) × Fin (2 ^ b)) (i : Nat) (hi : i < j) (hi' : i < j + 1) :
    snocPrefix tr pair ⟨i, hi'⟩ = tr ⟨i, hi⟩ :=
  snocPrefix_castSucc tr pair ⟨i, hi⟩

/-- `ConsCoins(G, tr)`: the finite set of verifier private coin tapes `r ∈ Fin (2 ^ m)` that
produce every verifier message recorded in the `j`-round prefix `tr` (`j ≤ k`). -/
def consCoins {k m a b : Nat} (G : FinPrivateGame k m a b) {j : Nat} (hj : j ≤ k)
    (tr : ConvPrefix j a b) : Finset (Fin (2 ^ m)) :=
  Finset.univ.filter fun r =>
    ∀ t : Fin j,
      G.msg ⟨t.val, lt_of_lt_of_le t.isLt hj⟩ r
        (fun l => (tr ⟨l.val, lt_trans l.isLt t.isLt⟩).2) = (tr t).1

/-- Verifier coin tapes consistent with `j`-round prefix `tr` and round-`j` verifier message `m0`. -/
def consCoinsMsg {k m a b : Nat} (G : FinPrivateGame k m a b) {j : Nat} (hj : j < k)
    (tr : ConvPrefix j a b) (m0 : Fin (2 ^ a)) : Finset (Fin (2 ^ m)) :=
  (consCoins G (Nat.le_of_lt hj) tr).filter fun r =>
    G.msg ⟨j, hj⟩ r (prefixReplies tr) = m0

/-- `consCoins` after extending `tr` by `(m0, y0)` equals `consCoinsMsg G hj tr m0` (independent
of the prover's reply `y0`!). -/
theorem consCoins_snoc {k m a b : Nat} (G : FinPrivateGame k m a b) {j : Nat} (hj : j < k)
    (tr : ConvPrefix j a b) (m0 : Fin (2 ^ a)) (y0 : Fin (2 ^ b)) :
    consCoins G hj (snocPrefix tr (m0, y0)) = consCoinsMsg G hj tr m0 := by
  ext r
  simp only [consCoins, consCoinsMsg, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hall
    refine ⟨fun t => ?_, ?_⟩
    · have h := hall t.castSucc
      rw [snocPrefix_castSucc] at h
      have heq : (fun l : Fin t.val => (tr ⟨l.val, lt_trans l.isLt t.isLt⟩).2) =
          (fun l : Fin t.val => (snocPrefix tr (m0, y0) ⟨l.val, lt_trans l.isLt t.castSucc.isLt⟩).2) := by
        funext l
        exact congrArg Prod.snd (snocPrefix_mk_lt tr (m0, y0) l.val (lt_trans l.isLt t.isLt) _).symm
      rw [heq]; exact h
    · have h := hall (Fin.last j)
      rw [snocPrefix_last] at h
      have heq : prefixReplies tr =
          (fun l : Fin j => (snocPrefix tr (m0, y0) ⟨l.val, lt_trans l.isLt (Fin.last j).isLt⟩).2) := by
        funext l
        exact congrArg Prod.snd (snocPrefix_mk_lt tr (m0, y0) l.val l.isLt _).symm
      rw [heq]; exact h
  · rintro ⟨hprev, hlast⟩ t
    refine Fin.lastCases ?_ (fun t' => ?_) t
    · simp only [Fin.val_last, snocPrefix_last]
      have heq : (fun l : Fin j => (snocPrefix tr (m0, y0) ⟨l.val, lt_trans l.isLt (Fin.last j).isLt⟩).2) =
          prefixReplies tr := by
        funext l
        exact congrArg Prod.snd (snocPrefix_mk_lt tr (m0, y0) l.val l.isLt _)
      rw [heq]; exact hlast
    · simp only [Fin.val_castSucc, snocPrefix_castSucc]
      have heq : (fun l : Fin t'.val => (snocPrefix tr (m0, y0) ⟨l.val, lt_trans l.isLt t'.castSucc.isLt⟩).2) =
          (fun l : Fin t'.val => (tr ⟨l.val, lt_trans l.isLt t'.isLt⟩).2) := by
        funext l
        exact congrArg Prod.snd (snocPrefix_mk_lt tr (m0, y0) l.val (lt_trans l.isLt t'.isLt) _)
      rw [heq]; exact hprev t'

/-- Disjoint partition sum: `{consCoinsMsg G hj tr msg}_{msg}` partitions `consCoins G tr`. -/
theorem consCoins_partition_sum {k m a b : Nat} (G : FinPrivateGame k m a b) {j : Nat} (hj : j < k)
    (tr : ConvPrefix j a b) :
    ∑ m0 : Fin (2 ^ a), (consCoinsMsg G hj tr m0).card =
      (consCoins G (Nat.le_of_lt hj) tr).card := by
  unfold consCoinsMsg
  rw [← Finset.card_biUnion]
  · congr 1
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun ⟨_, hr, _⟩ => hr, fun hr => ⟨G.msg ⟨j, hj⟩ r (prefixReplies tr), hr, rfl⟩⟩
  · intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro r _ h1 h2
    exact hne (h1.symm.trans h2)

/-- `AccCoins(G, tr)`: the finite set of verifier private coin tapes `r ∈ Fin (2 ^ m)` consistent
with a full `k`-round transcript `tr` on which the verifier accepts. -/
def accCoins {k m a b : Nat} (G : FinPrivateGame k m a b) {j : Nat} (h : j = k)
    (tr : ConvPrefix j a b) : Finset (Fin (2 ^ m)) :=
  (consCoins G (le_of_eq h) tr).filter fun r =>
    G.accept r (fun i => (tr (Fin.cast h.symm i)).2) = true

/-- Exact optimal-prover acceptance count `optAccCountRem G h tr : Nat` at prefix `tr` of length `j`
with `d` remaining exchanges (`j + d = k`), computed bottom-up by summing over verifier messages
and maximizing over prover replies. -/
def optAccCountRem {k m a b : Nat} (G : FinPrivateGame k m a b) :
    ∀ {j d : Nat}, j + d = k → ConvPrefix j a b → Nat
  | _, 0, h, tr => (accCoins G h tr).card
  | j, d + 1, h, tr =>
      ∑ m0 : Fin (2 ^ a),
        Finset.univ.sup fun y0 : Fin (2 ^ b) =>
          optAccCountRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0))

/-- Optimal-prover acceptance count immediately after verifier sends message `m0` from prefix `tr`
(maximizing over the prover's reply `y0`). -/
def optAccCountAfterMsg {k m a b : Nat} (G : FinPrivateGame k m a b)
    {j d : Nat} (h : j + (d + 1) = k) (tr : ConvPrefix j a b) (m0 : Fin (2 ^ a)) : Nat :=
  Finset.univ.sup fun y0 : Fin (2 ^ b) =>
    optAccCountRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0))

/-- Root optimal-prover acceptance count `optAccCount G = optAccCountRem G []`. -/
def optAccCount {k m a b : Nat} (G : FinPrivateGame k m a b) : Nat :=
  optAccCountRem G (j := 0) (d := k) (Nat.zero_add k) (emptyPrefix a b)

/-- Exact leaf identity: at `d = 0`, `optAccCountRem` equals `|AccCoins(G, tr)|`. -/
theorem optAccCount_leaf {k m a b : Nat} (G : FinPrivateGame k m a b)
    {j : Nat} (h : j + 0 = k) (tr : ConvPrefix j a b) :
    optAccCountRem G h tr = (accCoins G h tr).card :=
  rfl

/-- Exact verifier-message layer decomposition:
`optAccCount(tr) = ∑_{msg} optAccCountAfterMsg(tr, msg)`. -/
theorem optAccCount_verifier_layer {k m a b : Nat} (G : FinPrivateGame k m a b)
    {j d : Nat} (h : j + (d + 1) = k) (tr : ConvPrefix j a b) :
    optAccCountRem G h tr = ∑ m0 : Fin (2 ^ a), optAccCountAfterMsg G h tr m0 :=
  rfl

/-- Exact prover-message layer decomposition:
`optAccCountAfterMsg(tr, msg) = max_{reply} optAccCount(tr ++ [(msg, reply)])`. -/
theorem optAccCount_prover_layer {k m a b : Nat} (G : FinPrivateGame k m a b)
    {j d : Nat} (h : j + (d + 1) = k) (tr : ConvPrefix j a b) (m0 : Fin (2 ^ a)) :
    optAccCountAfterMsg G h tr m0 =
      Finset.univ.sup fun y0 : Fin (2 ^ b) =>
        optAccCountRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0)) :=
  rfl

/-- `optAccCountRem G h tr ≤ |consCoins G tr|` at every prefix `tr`. -/
theorem optAccCountRem_le_consCoins {k m a b : Nat} (G : FinPrivateGame k m a b) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j a b),
      optAccCountRem G h tr ≤ (consCoins G (by omega) tr).card
  | _, 0, h, tr => Finset.card_filter_le _ _
  | j, d + 1, h, tr => by
      have hj : j < k := by omega
      rw [optAccCount_verifier_layer, ← consCoins_partition_sum G hj tr]
      refine Finset.sum_le_sum fun m0 _ => ?_
      rw [optAccCount_prover_layer]
      refine Finset.sup_le fun y0 _ => ?_
      calc
        optAccCountRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0))
            ≤ (consCoins G hj (snocPrefix tr (m0, y0))).card :=
              optAccCountRem_le_consCoins G (by omega) (snocPrefix tr (m0, y0))
        _ = (consCoinsMsg G hj tr m0).card := by rw [consCoins_snoc]

/-- Root optimal acceptance count never exceeds `2 ^ m`. -/
theorem optAccCount_le_pow {k m a b : Nat} (G : FinPrivateGame k m a b) :
    optAccCount G ≤ 2 ^ m := by
  have h := optAccCountRem_le_consCoins G (j := 0) (d := k) (Nat.zero_add k) (emptyPrefix a b)
  calc
    optAccCount G ≤ (consCoins G (Nat.zero_le k) (emptyPrefix a b)).card := h
    _ ≤ (Finset.univ : Finset (Fin (2 ^ m))).card := Finset.card_filter_le _ _
    _ = 2 ^ m := by simp

/-- A deterministic unbounded prover strategy for a finite `k`-round game: at round `j`, chooses
a reply `Fin (2 ^ b)` depending only on the public prefix `tr` and current verifier message `m0`
(strictly independent of the verifier's secret coins `r`). -/
structure FinPrivateDetProver (k a b : Nat) where
  -- Deterministic reply at round `i` given public history `tr` and current verifier message `m0`.
  reply : (i : Fin k) → ConvPrefix i.val a b → Fin (2 ^ a) → Fin (2 ^ b)

/-- Finite-support rational probability distribution on a `Fintype`. -/
structure FinDist (α : Type) [Fintype α] where
  -- Rational point mass assigned to each element.
  prob : α → ℚ
  -- Every point mass is non-negative.
  nonneg : ∀ x, 0 ≤ prob x
  -- Total mass equals `1`.
  sum_eq_one : ∑ x : α, prob x = 1

/-- A randomized unbounded prover strategy for a finite `k`-round game: at round `i`, outputs a
rational distribution `FinDist (Fin (2 ^ b))` conditioned solely on the public transcript. -/
structure FinPrivateRandProver (k a b : Nat) where
  -- Conditional distribution of prover reply at round `i`.
  reply : (i : Fin k) → ConvPrefix i.val a b → Fin (2 ^ a) → FinDist (Fin (2 ^ b))

/-- Embeds any deterministic prover into a point-mass randomized prover. -/
def FinPrivateDetProver.toRand {k a b : Nat} (P : FinPrivateDetProver k a b) :
    FinPrivateRandProver k a b where
  reply := fun i tr m0 =>
    { prob := fun y => if y = P.reply i tr m0 then 1 else 0
      nonneg := fun y => by split_ifs <;> norm_num
      sum_eq_one := by simp }

/-- Prefix acceptance count achieved by a fixed randomized prover `P` starting from prefix `tr`
with `d` remaining exchanges (`j + d = k`), as an exact rational number in `[0, |consCoins tr|]`. -/
def provAccCountRem {k m a b : Nat} (G : FinPrivateGame k m a b) (P : FinPrivateRandProver k a b) :
    ∀ {j d : Nat}, j + d = k → ConvPrefix j a b → ℚ
  | _, 0, h, tr => ((accCoins G h tr).card : ℚ)
  | j, d + 1, h, tr =>
      ∑ m0 : Fin (2 ^ a),
        ∑ y0 : Fin (2 ^ b),
          (P.reply ⟨j, by omega⟩ tr m0).prob y0 *
            provAccCountRem G P (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0))

/-- Exact rational acceptance probability of `(G, P)` for any randomized prover `P`. -/
def accProbPrivRand {k m a b : Nat} (G : FinPrivateGame k m a b) (P : FinPrivateRandProver k a b) :
    ℚ :=
  provAccCountRem G P (j := 0) (d := k) (Nat.zero_add k) (emptyPrefix a b) / ((2 : ℚ) ^ m)

/-- Exact rational acceptance probability of `(G, P)` for any deterministic prover `P`. -/
def accProbPrivDet {k m a b : Nat} (G : FinPrivateGame k m a b) (P : FinPrivateDetProver k a b) :
    ℚ :=
  accProbPrivRand G P.toRand

/-- Executes `(G, P)` deterministically on secret coin tape `r`, producing the `j`-round prefix. -/
def runDetPrefix {k m a b : Nat} (G : FinPrivateGame k m a b) (P : FinPrivateDetProver k a b)
    (r : Fin (2 ^ m)) : (j : Nat) → j ≤ k → ConvPrefix j a b
  | 0, _ => emptyPrefix a b
  | j + 1, hj =>
      let prev := runDetPrefix G P r j (Nat.le_of_succ_le hj)
      let m0 := G.msg ⟨j, hj⟩ r (prefixReplies prev)
      let y0 := P.reply ⟨j, hj⟩ prev m0
      snocPrefix prev (m0, y0)

/-- `runDetPrefix` stays consistent with `r` at every prefix length `j ≤ k`. -/
theorem mem_consCoins_runDetPrefix {k m a b : Nat} (G : FinPrivateGame k m a b)
    (P : FinPrivateDetProver k a b) (r : Fin (2 ^ m)) :
    ∀ (j : Nat) (hj : j ≤ k), r ∈ consCoins G hj (runDetPrefix G P r j hj)
  | 0, _ => by simp [consCoins, runDetPrefix]
  | j + 1, hj => by
      rw [runDetPrefix, consCoins_snoc]
      exact Finset.mem_filter.mpr ⟨mem_consCoins_runDetPrefix G P r j (Nat.le_of_succ_le hj), rfl⟩

/-- Continuation of `(G, P)` from a given `j`-round prefix `tr` for `d` remaining exchanges
(`j + d = k`) on secret coin tape `r`. -/
def runDetFrom {k m a b : Nat} (G : FinPrivateGame k m a b) (P : FinPrivateDetProver k a b)
    (r : Fin (2 ^ m)) : ∀ {j d : Nat}, j + d = k → ConvPrefix j a b → ConvPrefix k a b
  | _, 0, h, tr => fun i => tr (Fin.cast h.symm i)
  | j, d + 1, h, tr =>
      let m0 := G.msg ⟨j, by omega⟩ r (prefixReplies tr)
      let y0 := P.reply ⟨j, by omega⟩ tr m0
      runDetFrom G P r (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0))

/-- Exact leaf-counting formula for `provAccCountRem` under a deterministic prover `P`:
counts `r ∈ consCoins G tr` accepted by `runDetFrom G P r h tr`. -/
theorem provAccCountRem_det_eq_runDetFrom {k m a b : Nat} (G : FinPrivateGame k m a b)
    (P : FinPrivateDetProver k a b) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j a b),
      provAccCountRem G P.toRand h tr =
        (((consCoins G (by omega) tr).filter fun r =>
            G.accept r (prefixReplies (runDetFrom G P r h tr)) = true).card : ℚ)
  | _, 0, h, tr => by
      unfold provAccCountRem accCoins runDetFrom prefixReplies
      rfl
  | j, d + 1, h, tr => by
      have hj : j < k := by omega
      unfold provAccCountRem
      have hsum_y : ∀ m0 : Fin (2 ^ a),
          ∑ y0 : Fin (2 ^ b),
            (P.toRand.reply ⟨j, hj⟩ tr m0).prob y0 *
              provAccCountRem G P.toRand (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0)) =
          provAccCountRem G P.toRand (j := j + 1) (d := d) (by omega)
            (snocPrefix tr (m0, P.reply ⟨j, hj⟩ tr m0)) := by
        intro m0
        simp [FinPrivateDetProver.toRand]
      simp_rw [hsum_y, provAccCountRem_det_eq_runDetFrom G P (j := j + 1) (d := d) (by omega)]
      norm_cast
      rw [← Finset.card_biUnion]
      · congr 1
        ext r
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
          consCoins_snoc, consCoinsMsg]
        constructor
        · rintro ⟨m0, ⟨hr, hmsg⟩, hacc⟩
          refine ⟨hr, ?_⟩
          simpa [runDetFrom, hmsg] using hacc
        · rintro ⟨hr, hacc⟩
          exact ⟨G.msg ⟨j, hj⟩ r (prefixReplies tr), ⟨hr, rfl⟩, by simpa [runDetFrom] using hacc⟩
      · intro m₁ _ m₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_filter, consCoins_snoc, consCoinsMsg] at hr1 hr2
        exact hne (hr1.1.2.symm.trans hr2.1.2)

/-- Root acceptance probability of a deterministic prover equals the exact fraction of private
coins `r ∈ Fin (2 ^ m)` on which the execution `runDetFrom` accepts. -/
theorem accProbPrivDet_eq_card {k m a b : Nat} (G : FinPrivateGame k m a b)
    (P : FinPrivateDetProver k a b) :
    accProbPrivDet G P =
      ((Finset.univ.filter fun r : Fin (2 ^ m) =>
          G.accept r (prefixReplies (runDetFrom G P r (Nat.zero_add k) (emptyPrefix a b))) =
            true).card : ℚ) / ((2 : ℚ) ^ m) := by
  unfold accProbPrivDet accProbPrivRand
  rw [provAccCountRem_det_eq_runDetFrom]
  congr 3
  ext r
  simp [consCoins]

/-- Prefix Bellman upper bound: for EVERY randomized prover `P`,
`provAccCountRem G P h tr ≤ optAccCountRem G h tr`. -/
theorem provAccCountRem_le_optAccCountRem {k m a b : Nat} (G : FinPrivateGame k m a b)
    (P : FinPrivateRandProver k a b) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j a b),
      provAccCountRem G P h tr ≤ (optAccCountRem G h tr : ℚ)
  | _, 0, _, _ => le_rfl
  | j, d + 1, h, tr => by
      unfold provAccCountRem
      rw [optAccCount_verifier_layer, Nat.cast_sum]
      refine Finset.sum_le_sum fun m0 _ => ?_
      have hsup_le : ∀ y0 : Fin (2 ^ b),
          provAccCountRem G P (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0)) ≤
            (optAccCountAfterMsg G h tr m0 : ℚ) := by
        intro y0
        calc
          provAccCountRem G P (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0))
              ≤ (optAccCountRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0)) : ℚ) :=
                provAccCountRem_le_optAccCountRem G P (by omega) (snocPrefix tr (m0, y0))
          _ ≤ (optAccCountAfterMsg G h tr m0 : ℚ) := by
                exact_mod_cast Finset.le_sup (f := fun y : Fin (2 ^ b) =>
                  optAccCountRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y)))
                  (Finset.mem_univ y0)
      calc
        ∑ y0 : Fin (2 ^ b),
            (P.reply ⟨j, by omega⟩ tr m0).prob y0 *
              provAccCountRem G P (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0))
            ≤ ∑ y0 : Fin (2 ^ b),
                (P.reply ⟨j, by omega⟩ tr m0).prob y0 * (optAccCountAfterMsg G h tr m0 : ℚ) :=
              Finset.sum_le_sum fun y0 _ =>
                mul_le_mul_of_nonneg_left (hsup_le y0) ((P.reply ⟨j, by omega⟩ tr m0).nonneg y0)
        _ = (∑ y0 : Fin (2 ^ b), (P.reply ⟨j, by omega⟩ tr m0).prob y0) *
              (optAccCountAfterMsg G h tr m0 : ℚ) := (Finset.sum_mul ..).symm
        _ = (optAccCountAfterMsg G h tr m0 : ℚ) := by
              rw [(P.reply ⟨j, by omega⟩ tr m0).sum_eq_one, one_mul]

/-- **Universal Prover Upper Bound (`accProbPrivRand_le_optAccCount`):**
For EVERY (even arbitrarily randomized) prover `P`,
`accProbPrivRand G P ≤ (optAccCount G : ℚ) / 2^m`. -/
theorem accProbPrivRand_le_optAccCount {k m a b : Nat} (G : FinPrivateGame k m a b)
    (P : FinPrivateRandProver k a b) :
    accProbPrivRand G P ≤ (optAccCount G : ℚ) / ((2 : ℚ) ^ m) :=
  div_le_div_of_nonneg_right
    (provAccCountRem_le_optAccCountRem G P (Nat.zero_add k) (emptyPrefix a b)) (by positivity)

/-- Every deterministic prover also satisfies `accProbPrivDet G P ≤ (optAccCount G : ℚ) / 2^m`. -/
theorem accProbPrivDet_le_optAccCount {k m a b : Nat} (G : FinPrivateGame k m a b)
    (P : FinPrivateDetProver k a b) :
    accProbPrivDet G P ≤ (optAccCount G : ℚ) / ((2 : ℚ) ^ m) :=
  accProbPrivRand_le_optAccCount G P.toRand

/-- Optimal deterministic prover choosing at each node `(i, tr, m0)` a reply achieving the
`Finset.sup` in `optAccCountAfterMsg`. -/
noncomputable def optDetProver {k m a b : Nat} (G : FinPrivateGame k m a b) :
    FinPrivateDetProver k a b where
  reply := fun i tr m0 =>
    Classical.choose (Finset.exists_mem_eq_sup
      (s := (Finset.univ : Finset (Fin (2 ^ b))))
      ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
      (fun y0 : Fin (2 ^ b) =>
        optAccCountRem G (j := i.val + 1) (d := k - (i.val + 1)) (by omega)
          (snocPrefix tr (m0, y0))))

/-- `optDetProver` achieves exact equality `provAccCountRem = optAccCountRem` at every prefix. -/
theorem provAccCountRem_optDetProver {k m a b : Nat} (G : FinPrivateGame k m a b) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j a b),
      provAccCountRem G (optDetProver G).toRand h tr = (optAccCountRem G h tr : ℚ)
  | _, 0, _, _ => rfl
  | j, d + 1, h, tr => by
      have hj : j < k := by omega
      unfold provAccCountRem
      rw [optAccCount_verifier_layer, Nat.cast_sum]
      refine Finset.sum_congr rfl fun m0 _ => ?_
      have hterm :
          ∑ y0 : Fin (2 ^ b),
            ((optDetProver G).toRand.reply ⟨j, hj⟩ tr m0).prob y0 *
              provAccCountRem G (optDetProver G).toRand (j := j + 1) (d := d) (by omega)
                (snocPrefix tr (m0, y0)) =
          provAccCountRem G (optDetProver G).toRand (j := j + 1) (d := d) (by omega)
            (snocPrefix tr (m0, (optDetProver G).reply ⟨j, hj⟩ tr m0)) := by
        simp [FinPrivateDetProver.toRand]
      rw [hterm, provAccCountRem_optDetProver G (j := j + 1) (d := d) (by omega)]
      congr 1
      have hspec := Classical.choose_spec (Finset.exists_mem_eq_sup
        (s := (Finset.univ : Finset (Fin (2 ^ b))))
        ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
        (fun y0 : Fin (2 ^ b) =>
          optAccCountRem G (j := j + 1) (d := k - (j + 1)) (by omega)
            (snocPrefix tr (m0, y0))))
      have hd_eq : k - (j + 1) = d := by omega
      subst hd_eq
      exact hspec.2.symm

/-- **Exact Optimal Prover Existence (`exists_optDetProver_accProb`):**
There exists a deterministic prover `P*` achieving exact acceptance probability
`(optAccCount G : ℚ) / 2^m`. -/
theorem exists_optDetProver_accProb {k m a b : Nat} (G : FinPrivateGame k m a b) :
    ∃ P : FinPrivateDetProver k a b,
      accProbPrivDet G P = (optAccCount G : ℚ) / ((2 : ℚ) ^ m) := by
  refine ⟨optDetProver G, ?_⟩
  unfold accProbPrivDet accProbPrivRand optAccCount
  rw [provAccCountRem_optDetProver]

/-- Concrete clocked polynomial-time `k`-round Private-Coin Interactive Proof protocol over binary
words (`CorePolyTimeFn` certified, provably equivalent to clocked `BinaryMachine` polynomial time
via `corePolyTimeFn_iff_bmPolyTimeFn`). -/
structure PrivateIPProtocol (k : Nat) where
  -- Polynomial coin length `coinPoly.eval |x|`.
  coinPoly : PolyExpr
  -- Polynomial verifier message length `msgPoly.eval |x|`.
  msgPoly : PolyExpr
  -- Polynomial prover reply length `repPoly.eval |x|`.
  repPoly : PolyExpr
  -- Round-`i` verifier message function given input `x`, private coins `r`, and prior replies.
  nextMsg : (i : Fin k) → Word → Word → (Fin i.val → Word) → Word
  -- Final verifier acceptance predicate given input `x`, private coins `r`, and all `k` replies.
  accept : Word → Word → (Fin k → Word) → Bool
  -- Certified polynomial-time computability of each verifier message function (`CorePolyTimeFn`).
  core_nextMsg : ∀ i : Fin k,
    CorePolyTimeFn (fun z =>
      nextMsg i (fstWord (fstWord z)) (sndWord (fstWord z))
        (fun l => unpackWord l (sndWord z)))
  -- Output length guarantee for `nextMsg` on well-formed inputs.
  nextMsg_len : ∀ (i : Fin k) (x r : Word) (bs : Fin i.val → Word),
    r.length = coinPoly.eval x.length →
    (∀ l : Fin i.val, (bs l).length = repPoly.eval x.length) →
    (nextMsg i x r bs).length = msgPoly.eval x.length
  -- Certified polynomial-time computability of the final acceptance decision (`CorePolyTimeFn`).
  core_accept :
    CorePolyTimeFn (fun z =>
      [accept (fstWord (fstWord z)) (sndWord (fstWord z))
        (fun i => unpackWord i (sndWord z))])

/-- Private coin length on input `x`. -/
def PrivateIPProtocol.coinLen {k : Nat} (V : PrivateIPProtocol k) (x : Word) : Nat :=
  V.coinPoly.eval x.length

/-- Verifier message length on input `x`. -/
def PrivateIPProtocol.msgLen {k : Nat} (V : PrivateIPProtocol k) (x : Word) : Nat :=
  V.msgPoly.eval x.length

/-- Prover reply length on input `x`. -/
def PrivateIPProtocol.repLen {k : Nat} (V : PrivateIPProtocol k) (x : Word) : Nat :=
  V.repPoly.eval x.length

/-- Every `PrivateIPProtocol k` verifier is also a clocked `BinaryMachine` polynomial-time
transducer (`BMPolyTimeFn`). -/
theorem PrivateIPProtocol.bm_certified {k : Nat} (V : PrivateIPProtocol k) :
    (∀ i : Fin k, BMPolyTimeFn (fun z =>
      V.nextMsg i (fstWord (fstWord z)) (sndWord (fstWord z))
        (fun l => unpackWord l (sndWord z)))) ∧
    BMPolyTimeFn (fun z =>
      [V.accept (fstWord (fstWord z)) (sndWord (fstWord z))
        (fun i => unpackWord i (sndWord z))]) :=
  ⟨fun i => (corePolyTimeFn_iff_bmPolyTimeFn _).mp (V.core_nextMsg i),
   (corePolyTimeFn_iff_bmPolyTimeFn _).mp V.core_accept⟩

/-- Instantiates a `PrivateIPProtocol k` on a concrete input `x : Word` as a finite game
`FinPrivateGame k (V.coinLen x) (V.msgLen x) (V.repLen x)`. -/
def PrivateIPProtocol.toFinGame {k : Nat} (V : PrivateIPProtocol k) (x : Word) :
    FinPrivateGame k (V.coinLen x) (V.msgLen x) (V.repLen x) where
  msg := fun i r bs =>
    idxOfWord (V.msgLen x)
      (V.nextMsg i x (wordOfIdx (V.coinLen x) r) (fun l => wordOfIdx (V.repLen x) (bs l)))
  accept := fun r bs =>
    V.accept x (wordOfIdx (V.coinLen x) r) (fun i => wordOfIdx (V.repLen x) (bs i))

/-- Family of (possibly randomized) unbounded provers for a `PrivateIPProtocol k`, indexed by
input `x`. -/
abbrev PrivateIPProver {k : Nat} (V : PrivateIPProtocol k) :=
  (x : Word) → FinPrivateRandProver k (V.msgLen x) (V.repLen x)

/-- Exact rational acceptance probability `accProbPriv V P x : ℚ` of private-coin verifier `V`
interacting with prover `P` on input `x`. -/
def accProbPriv {k : Nat} (V : PrivateIPProtocol k) (P : PrivateIPProver V) (x : Word) : ℚ :=
  accProbPrivRand (V.toFinGame x) (P x)

/-- Exact optimal-prover acceptance count `optAccCountPriv V x : Nat` on input `x`. -/
def optAccCountPriv {k : Nat} (V : PrivateIPProtocol k) (x : Word) : Nat :=
  optAccCount (V.toFinGame x)

/-- Universal upper bound on `accProbPriv` and existence of an optimal deterministic prover on
every input `x`. -/
theorem accProbPriv_opt_characterization {k : Nat} (V : PrivateIPProtocol k) (x : Word) :
    (∀ P : PrivateIPProver V,
      accProbPriv V P x ≤ (optAccCountPriv V x : ℚ) / ((2 : ℚ) ^ V.coinLen x)) ∧
    (∃ P : PrivateIPProver V,
      accProbPriv V P x = (optAccCountPriv V x : ℚ) / ((2 : ℚ) ^ V.coinLen x)) := by
  refine ⟨fun P => accProbPrivRand_le_optAccCount (V.toFinGame x) (P x), ?_⟩
  obtain ⟨Pstar, hstar⟩ := exists_optDetProver_accProb (V.toFinGame x)
  exact ⟨fun y => (optDetProver (V.toFinGame y)).toRand, by
    change accProbPrivDet (V.toFinGame x) (optDetProver (V.toFinGame x)) = _
    unfold accProbPrivDet accProbPrivRand optAccCountPriv optAccCount
    rw [provAccCountRem_optDetProver]⟩

/-- Parameterized `k`-round private-coin interactive proof class with completeness `≥ c` and
soundness `≤ s`. -/
def PrivateIPGap (k : Nat) (c s : ℚ) (L : Lang) : Prop :=
  ∃ V : PrivateIPProtocol k,
    (∀ x : Word, L x = true → ∃ P : PrivateIPProver V, c ≤ accProbPriv V P x) ∧
    (∀ x : Word, L x = false → ∀ P : PrivateIPProver V, accProbPriv V P x ≤ s)

/-- Standard `k`-round private-coin interactive proof class `PrivateIP k` (`≥ 2/3` vs `≤ 1/3`). -/
def PrivateIP (k : Nat) (L : Lang) : Prop :=
  PrivateIPGap k (2 / 3) (1 / 3) L

/-- Equivalent characterization of `PrivateIPGap` via `optAccCountPriv V x / 2^(coinLen x)`. -/
theorem privateIPGap_iff_optAccCount (k : Nat) (c s : ℚ) (L : Lang) :
    PrivateIPGap k c s L ↔
      ∃ V : PrivateIPProtocol k,
        (∀ x : Word, L x = true → c ≤ (optAccCountPriv V x : ℚ) / ((2 : ℚ) ^ V.coinLen x)) ∧
        (∀ x : Word, L x = false → (optAccCountPriv V x : ℚ) / ((2 : ℚ) ^ V.coinLen x) ≤ s) := by
  constructor
  · rintro ⟨V, hc, hs⟩
    refine ⟨V, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨P, hP⟩ := hc x hx
      exact hP.trans ((accProbPriv_opt_characterization V x).1 P)
    · obtain ⟨Pstar, hstar⟩ := (accProbPriv_opt_characterization V x).2
      rw [← hstar]
      exact hs x hx Pstar
  · rintro ⟨V, hc, hs⟩
    refine ⟨V, fun x hx => ?_, fun x hx P => ?_⟩
    · obtain ⟨Pstar, hstar⟩ := (accProbPriv_opt_characterization V x).2
      exact ⟨Pstar, by rw [hstar]; exact hc x hx⟩
    · exact ((accProbPriv_opt_characterization V x).1 P).trans (hs x hx)

/-! ### Public-Coin (`Arthur–Merlin`) `k`-Round Interactive Proofs (`PublicAM k`) -/

/-- A concrete finite-domain `k`-round public-coin Arthur–Merlin game on a fixed input:
in each of `k` exchanges, Arthur sends `m` fresh public coin bits (`Fin (2 ^ m)`) and Merlin
replies with `b` bits (`Fin (2 ^ b)`), after which Arthur evaluates `accept a b`. -/
structure FinPublicAMGame (k m b : Nat) where
  -- Deterministic public-coin acceptance predicate given Arthur's coins and Merlin's replies.
  accept : (Fin k → Fin (2 ^ m)) → (Fin k → Fin (2 ^ b)) → Bool

/-- Exact Bellman optimal acceptance probability for a `FinPublicAMGame` starting from a `j`-round
public prefix with `d` remaining exchanges (`j + d = k`), averaging uniformly over Arthur's
coins and maximizing over Merlin's replies. -/
def optAccProbPubRem {k m b : Nat} (G : FinPublicAMGame k m b) :
    ∀ {j d : Nat}, j + d = k → ConvPrefix j m b → ℚ
  | _, 0, h, tr =>
      if G.accept (fun i => (tr (Fin.cast h.symm i)).1) (fun i => (tr (Fin.cast h.symm i)).2) = true
      then 1 else 0
  | j, d + 1, h, tr =>
      (∑ a0 : Fin (2 ^ m),
        Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
          fun y0 : Fin (2 ^ b) =>
            optAccProbPubRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (a0, y0))) /
        ((2 : ℚ) ^ m)

/-- Root Bellman optimal acceptance probability of a `FinPublicAMGame`. -/
def optAccProbPubFin {k m b : Nat} (G : FinPublicAMGame k m b) : ℚ :=
  optAccProbPubRem G (j := 0) (d := k) (Nat.zero_add k) (emptyPrefix m b)

/-- `0 ≤ optAccProbPubRem G h tr`. -/
theorem optAccProbPubRem_nonneg {k m b : Nat} (G : FinPublicAMGame k m b) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j m b), 0 ≤ optAccProbPubRem G h tr
  | _, 0, _, _ => by unfold optAccProbPubRem; split_ifs <;> norm_num
  | j, d + 1, h, tr => by
      unfold optAccProbPubRem
      refine div_nonneg (Finset.sum_nonneg fun a0 _ => ?_) (by positivity)
      exact le_trans
        (optAccProbPubRem_nonneg G (j := j + 1) (d := d) (by omega)
          (snocPrefix tr (a0, ⟨0, Nat.pow_pos (by decide)⟩)))
        (Finset.le_sup' (f := fun y0 : Fin (2 ^ b) =>
          optAccProbPubRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (a0, y0)))
          (Finset.mem_univ _))

/-- `optAccProbPubRem G h tr ≤ 1`. -/
theorem optAccProbPubRem_le_one {k m b : Nat} (G : FinPublicAMGame k m b) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j m b), optAccProbPubRem G h tr ≤ 1
  | _, 0, _, _ => by unfold optAccProbPubRem; split_ifs <;> norm_num
  | j, d + 1, h, tr => by
      unfold optAccProbPubRem
      rw [div_le_one (by positivity)]
      calc
        ∑ a0 : Fin (2 ^ m),
            Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
              (fun y0 : Fin (2 ^ b) =>
                optAccProbPubRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (a0, y0)))
            ≤ ∑ _a0 : Fin (2 ^ m), (1 : ℚ) :=
              Finset.sum_le_sum fun a0 _ =>
                Finset.sup'_le _ _ fun y0 _ =>
                  optAccProbPubRem_le_one G (by omega) (snocPrefix tr (a0, y0))
        _ = (2 : ℚ) ^ m := by simp

/-- Prefix acceptance probability achieved by an arbitrary randomized prover `P` in a
`FinPublicAMGame`. -/
def provAccProbPubRem {k m b : Nat} (G : FinPublicAMGame k m b) (P : FinPrivateRandProver k m b) :
    ∀ {j d : Nat}, j + d = k → ConvPrefix j m b → ℚ
  | _, 0, h, tr =>
      if G.accept (fun i => (tr (Fin.cast h.symm i)).1) (fun i => (tr (Fin.cast h.symm i)).2) = true
      then 1 else 0
  | j, d + 1, h, tr =>
      (∑ a0 : Fin (2 ^ m),
        ∑ y0 : Fin (2 ^ b),
          (P.reply ⟨j, by omega⟩ tr a0).prob y0 *
            provAccProbPubRem G P (j := j + 1) (d := d) (by omega) (snocPrefix tr (a0, y0))) /
        ((2 : ℚ) ^ m)

/-- Exact acceptance probability of `(G, P)` in a `FinPublicAMGame`. -/
def accProbPubFin {k m b : Nat} (G : FinPublicAMGame k m b) (P : FinPrivateRandProver k m b) : ℚ :=
  provAccProbPubRem G P (j := 0) (d := k) (Nat.zero_add k) (emptyPrefix m b)

/-- Every randomized prover satisfies `provAccProbPubRem G P h tr ≤ optAccProbPubRem G h tr`. -/
theorem provAccProbPubRem_le_opt {k m b : Nat} (G : FinPublicAMGame k m b)
    (P : FinPrivateRandProver k m b) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j m b),
      provAccProbPubRem G P h tr ≤ optAccProbPubRem G h tr
  | _, 0, _, _ => le_rfl
  | j, d + 1, h, tr => by
      unfold provAccProbPubRem optAccProbPubRem
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a0 _ => ?_) (by positivity)
      set M : ℚ := Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
        fun y0 : Fin (2 ^ b) =>
          optAccProbPubRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (a0, y0))
      calc
        ∑ y0 : Fin (2 ^ b),
            (P.reply ⟨j, by omega⟩ tr a0).prob y0 *
              provAccProbPubRem G P (j := j + 1) (d := d) (by omega) (snocPrefix tr (a0, y0))
            ≤ ∑ y0 : Fin (2 ^ b), (P.reply ⟨j, by omega⟩ tr a0).prob y0 * M :=
              Finset.sum_le_sum fun y0 _ =>
                mul_le_mul_of_nonneg_left
                  ((provAccProbPubRem_le_opt G P (by omega) (snocPrefix tr (a0, y0))).trans
                    (Finset.le_sup' (f := fun y : Fin (2 ^ b) =>
                      optAccProbPubRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (a0, y)))
                      (Finset.mem_univ y0)))
                  ((P.reply ⟨j, by omega⟩ tr a0).nonneg y0)
        _ = (∑ y0 : Fin (2 ^ b), (P.reply ⟨j, by omega⟩ tr a0).prob y0) * M := (Finset.sum_mul ..).symm
        _ = M := by rw [(P.reply ⟨j, by omega⟩ tr a0).sum_eq_one, one_mul]

/-- Optimal deterministic prover for a `FinPublicAMGame`. -/
noncomputable def optPubDetProver {k m b : Nat} (G : FinPublicAMGame k m b) :
    FinPrivateDetProver k m b where
  reply := fun i tr a0 =>
    Classical.choose (Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset (Fin (2 ^ b))))
      ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
      (fun y0 : Fin (2 ^ b) =>
        optAccProbPubRem G (j := i.val + 1) (d := k - (i.val + 1)) (by omega)
          (snocPrefix tr (a0, y0))))

/-- `optPubDetProver` achieves exact Bellman optimality at every prefix. -/
theorem provAccProbPubRem_optPubDetProver {k m b : Nat} (G : FinPublicAMGame k m b) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j m b),
      provAccProbPubRem G (optPubDetProver G).toRand h tr = optAccProbPubRem G h tr
  | _, 0, _, _ => rfl
  | j, d + 1, h, tr => by
      have hj : j < k := by omega
      unfold provAccProbPubRem optAccProbPubRem
      congr 1
      refine Finset.sum_congr rfl fun a0 _ => ?_
      have hterm :
          ∑ y0 : Fin (2 ^ b),
            ((optPubDetProver G).toRand.reply ⟨j, hj⟩ tr a0).prob y0 *
              provAccProbPubRem G (optPubDetProver G).toRand (j := j + 1) (d := d) (by omega)
                (snocPrefix tr (a0, y0)) =
          provAccProbPubRem G (optPubDetProver G).toRand (j := j + 1) (d := d) (by omega)
            (snocPrefix tr (a0, (optPubDetProver G).reply ⟨j, hj⟩ tr a0)) := by
        simp [FinPrivateDetProver.toRand]
      rw [hterm, provAccProbPubRem_optPubDetProver G (j := j + 1) (d := d) (by omega)]
      have hspec := Classical.choose_spec (Finset.exists_mem_eq_sup'
        (s := (Finset.univ : Finset (Fin (2 ^ b))))
        ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
        (fun y0 : Fin (2 ^ b) =>
          optAccProbPubRem G (j := j + 1) (d := k - (j + 1)) (by omega)
            (snocPrefix tr (a0, y0))))
      have hd_eq : k - (j + 1) = d := by omega
      subst hd_eq
      exact hspec.2.symm

/-- Concrete clocked polynomial-time `k`-round Public-Coin (`Arthur–Merlin`) Interactive Proof
protocol over binary words (`CorePolyTimeFn` certified, equivalent to `BMPolyTimeFn`). -/
structure PublicAMProtocol (k : Nat) where
  -- Polynomial coin length per Arthur round `coinPoly.eval |x|`.
  coinPoly : PolyExpr
  -- Polynomial reply length per Merlin round `repPoly.eval |x|`.
  repPoly : PolyExpr
  -- Deterministic Arthur acceptance predicate on input `x`, Arthur's `k` public coins, and
  -- Merlin's `k` replies.
  accept : Word → (Fin k → Word) → (Fin k → Word) → Bool
  -- Certified polynomial-time computability of Arthur's verifier (`CorePolyTimeFn`).
  core_accept :
    CorePolyTimeFn (fun z =>
      [accept (fstWord (fstWord z))
        (fun i => unpackWord i (sndWord (fstWord z)))
        (fun i => unpackWord i (sndWord z))])

/-- Arthur's per-round coin length on input `x`. -/
def PublicAMProtocol.coinLen {k : Nat} (A : PublicAMProtocol k) (x : Word) : Nat :=
  A.coinPoly.eval x.length

/-- Merlin's per-round reply length on input `x`. -/
def PublicAMProtocol.repLen {k : Nat} (A : PublicAMProtocol k) (x : Word) : Nat :=
  A.repPoly.eval x.length

/-- Every `PublicAMProtocol k` verifier is also a clocked `BinaryMachine` polynomial-time
transducer (`BMPolyTimeFn`). -/
theorem PublicAMProtocol.bm_certified {k : Nat} (A : PublicAMProtocol k) :
    BMPolyTimeFn (fun z =>
      [A.accept (fstWord (fstWord z))
        (fun i => unpackWord i (sndWord (fstWord z)))
        (fun i => unpackWord i (sndWord z))]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp A.core_accept

/-- Instantiates a `PublicAMProtocol k` on input `x` as a `FinPublicAMGame`. -/
def PublicAMProtocol.toFinGame {k : Nat} (A : PublicAMProtocol k) (x : Word) :
    FinPublicAMGame k (A.coinLen x) (A.repLen x) where
  accept := fun as bs =>
    A.accept x (fun i => wordOfIdx (A.coinLen x) (as i))
      (fun i => wordOfIdx (A.repLen x) (bs i))

/-- Family of unbounded provers for a `PublicAMProtocol k`. -/
abbrev PublicAMProver {k : Nat} (A : PublicAMProtocol k) :=
  (x : Word) → FinPrivateRandProver k (A.coinLen x) (A.repLen x)

/-- Exact rational acceptance probability `accProbPub A P x : ℚ`. -/
def accProbPub {k : Nat} (A : PublicAMProtocol k) (P : PublicAMProver A) (x : Word) : ℚ :=
  accProbPubFin (A.toFinGame x) (P x)

/-- Exact Bellman optimal acceptance probability `optAccProbPub A x : ℚ`. -/
def optAccProbPub {k : Nat} (A : PublicAMProtocol k) (x : Word) : ℚ :=
  optAccProbPubFin (A.toFinGame x)

/-- Universal upper bound and optimal-prover attainment for `accProbPub`. -/
theorem accProbPub_opt_characterization {k : Nat} (A : PublicAMProtocol k) (x : Word) :
    (∀ P : PublicAMProver A, accProbPub A P x ≤ optAccProbPub A x) ∧
    (∃ P : PublicAMProver A, accProbPub A P x = optAccProbPub A x) :=
  ⟨fun P => provAccProbPubRem_le_opt (A.toFinGame x) (P x) (Nat.zero_add k) (emptyPrefix _ _),
   ⟨fun y => (optPubDetProver (A.toFinGame y)).toRand,
    provAccProbPubRem_optPubDetProver (A.toFinGame x) (Nat.zero_add k) (emptyPrefix _ _)⟩⟩

/-- Parameterized `k`-round public-coin Arthur–Merlin class with completeness `≥ c` and
soundness `≤ s`. -/
def PublicAMGap (k : Nat) (c s : ℚ) (L : Lang) : Prop :=
  ∃ A : PublicAMProtocol k,
    (∀ x : Word, L x = true → ∃ P : PublicAMProver A, c ≤ accProbPub A P x) ∧
    (∀ x : Word, L x = false → ∀ P : PublicAMProver A, accProbPub A P x ≤ s)

/-- Standard `k`-round public-coin Arthur–Merlin class `PublicAM k` (`≥ 2/3` vs `≤ 1/3`). -/
def PublicAM (k : Nat) (L : Lang) : Prop :=
  PublicAMGap k (2 / 3) (1 / 3) L

/-- Equivalent characterization of `PublicAMGap` via `optAccProbPub`. -/
theorem publicAMGap_iff_optAccProb (k : Nat) (c s : ℚ) (L : Lang) :
    PublicAMGap k c s L ↔
      ∃ A : PublicAMProtocol k,
        (∀ x : Word, L x = true → c ≤ optAccProbPub A x) ∧
        (∀ x : Word, L x = false → optAccProbPub A x ≤ s) := by
  constructor
  · rintro ⟨A, hc, hs⟩
    refine ⟨A, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨P, hP⟩ := hc x hx
      exact hP.trans ((accProbPub_opt_characterization A x).1 P)
    · obtain ⟨Pstar, hstar⟩ := (accProbPub_opt_characterization A x).2
      rw [← hstar]; exact hs x hx Pstar
  · rintro ⟨A, hc, hs⟩
    refine ⟨A, fun x hx => ?_, fun x hx P => ?_⟩
    · obtain ⟨Pstar, hstar⟩ := (accProbPub_opt_characterization A x).2
      exact ⟨Pstar, by rw [hstar]; exact hc x hx⟩
    · exact ((accProbPub_opt_characterization A x).1 P).trans (hs x hx)


/-! ## Section 4: Fixed-Width Block Bijection and Parallel Majority Amplification -/

/-- Concatenates `t` binary words `ws : Fin t → Word` in index order `0, ..., t - 1`. -/
def joinBlocks {t : Nat} (ws : Fin t → Word) : Word :=
  (List.finRange t).flatMap ws

/-- Extracts block `j` of width `w` from a concatenated word `z`. -/
def splitBlock (w : Nat) (z : Word) (j : Nat) : Word :=
  (z.drop (j * w)).take w

/-- Length of `joinBlocks ws` equals `t * w` when every block has length `w`. -/
theorem joinBlocks_length {t w : Nat} (ws : Fin t → Word)
    (h : ∀ j : Fin t, (ws j).length = w) :
    (joinBlocks ws).length = t * w := by
  unfold joinBlocks
  induction t with
  | zero => simp
  | succ t ih =>
      rw [List.finRange_succ, List.flatMap_cons, List.length_append, h 0, List.flatMap_map]
      have hih := ih (fun j => ws j.succ) (fun j => h j.succ)
      rw [hih, Nat.succ_mul, Nat.add_comm]

/-- `splitBlock w (joinBlocks ws) j.val = ws j` when every block has length `w`. -/
theorem splitBlock_joinBlocks {t w : Nat} (ws : Fin t → Word)
    (h : ∀ j : Fin t, (ws j).length = w) (j : Fin t) :
    splitBlock w (joinBlocks ws) j.val = ws j := by
  unfold splitBlock joinBlocks
  induction t with
  | zero => exact Fin.elim0 j
  | succ t ih =>
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
        rw [List.take_append_of_le_length (le_of_eq (h 0).symm), ← h 0, List.take_length]
      · simp only [Fin.val_succ]
        have hmul : (j'.val + 1) * w = w + j'.val * w := by rw [Nat.succ_mul, Nat.add_comm]
        rw [hmul, ← List.drop_drop, List.drop_append_of_le_length (le_of_eq (h 0).symm),
          List.drop_eq_nil_of_le (le_of_eq (h 0)), List.nil_append]
        exact ih (fun i => ws i.succ) (fun i => h i.succ) j'

/-- `joinBlocks (fun j => splitBlock w z j.val) = z` whenever `z.length = t * w`. -/
theorem joinBlocks_splitBlock {t w : Nat} (z : Word) (hz : z.length = t * w) :
    joinBlocks (fun j : Fin t => splitBlock w z j.val) = z := by
  unfold joinBlocks splitBlock
  induction t generalizing z with
  | zero =>
      simp only [Nat.zero_mul] at hz
      simp [List.eq_nil_of_length_eq_zero hz]
  | succ t ih =>
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, Fin.val_succ]
      have hlen_drop : (z.drop w).length = t * w := by
        rw [List.length_drop, hz, Nat.succ_mul]; omega
      have hcongr :
          (List.finRange t).flatMap (fun j : Fin t => (z.drop ((j.val + 1) * w)).take w) =
          (List.finRange t).flatMap (fun j : Fin t => ((z.drop w).drop (j.val * w)).take w) := by
        congr 1
        funext j
        have hmul : (j.val + 1) * w = w + j.val * w := by rw [Nat.succ_mul, Nat.add_comm]
        rw [hmul, ← List.drop_drop]
      rw [hcongr, ih (z.drop w) hlen_drop, List.take_append_drop]

/-- Length of `splitBlock w z j` equals `w` whenever `j < t` and `z.length = t * w`. -/
theorem splitBlock_length {t w : Nat} (z : Word) (hz : z.length = t * w) (j : Fin t) :
    (splitBlock w z j.val).length = w := by
  unfold splitBlock
  rw [List.length_take, List.length_drop, hz]
  have hle : (j.val + 1) * w ≤ t * w := Nat.mul_le_mul_right w j.isLt
  rw [Nat.succ_mul] at hle
  omega

/-- Canonical bijection `Fin (2 ^ (t * w)) ≃ (Fin t → Fin (2 ^ w))` via fixed-width blocks. -/
def splitIdx (t w : Nat) : Fin (2 ^ (t * w)) ≃ (Fin t → Fin (2 ^ w)) where
  toFun := fun idx j => idxOfWord w (splitBlock w (wordOfIdx (t * w) idx) j.val)
  invFun := fun f => idxOfWord (t * w) (joinBlocks (fun j => wordOfIdx w (f j)))
  left_inv := fun idx => by
    dsimp only
    have hjoin :
        joinBlocks (fun j : Fin t =>
          wordOfIdx w (idxOfWord w (splitBlock w (wordOfIdx (t * w) idx) j.val))) =
        wordOfIdx (t * w) idx := by
      have hcongr :
          (fun j : Fin t =>
            wordOfIdx w (idxOfWord w (splitBlock w (wordOfIdx (t * w) idx) j.val))) =
          (fun j : Fin t => splitBlock w (wordOfIdx (t * w) idx) j.val) := by
        funext j
        exact wordOfIdx_idxOfWord w _ (splitBlock_length _ (wordOfIdx_length (t * w) idx) j)
      rw [hcongr]
      exact joinBlocks_splitBlock _ (wordOfIdx_length (t * w) idx)
    rw [hjoin, idxOfWord_wordOfIdx]
  right_inv := fun f => by
    funext j
    dsimp only
    have hlen : (joinBlocks (fun i : Fin t => wordOfIdx w (f i))).length = t * w :=
      joinBlocks_length _ (fun i => wordOfIdx_length w (f i))
    rw [wordOfIdx_idxOfWord (t * w) _ hlen,
      splitBlock_joinBlocks _ (fun i => wordOfIdx_length w (f i)) j, idxOfWord_wordOfIdx]

/-- `wordOfIdx w (splitIdx t w idx j) = splitBlock w (wordOfIdx (t * w) idx) j.val`. -/
theorem wordOfIdx_splitIdx (t w : Nat) (idx : Fin (2 ^ (t * w))) (j : Fin t) :
    wordOfIdx w (splitIdx t w idx j) = splitBlock w (wordOfIdx (t * w) idx) j.val := by
  unfold splitIdx
  exact wordOfIdx_idxOfWord w _ (splitBlock_length _ (wordOfIdx_length (t * w) idx) j)

/-- `wordOfIdx (t * w) ((splitIdx t w).symm f) = joinBlocks (fun j => wordOfIdx w (f j))`. -/
theorem wordOfIdx_splitIdx_symm (t w : Nat) (f : Fin t → Fin (2 ^ w)) :
    wordOfIdx (t * w) ((splitIdx t w).symm f) = joinBlocks (fun j => wordOfIdx w (f j)) := by
  unfold splitIdx
  exact wordOfIdx_idxOfWord (t * w) _ (joinBlocks_length _ (fun j => wordOfIdx_length w (f j)))

/-- Weighted optimal-prover value `optWeightedRem G w h tr : Nat` for a non-negative leaf weight
function `w : Fin (2 ^ m) → (Fin k → Fin (2 ^ b)) → Nat`. -/
def optWeightedRem {k m a b : Nat} (G : FinPrivateGame k m a b)
    (w : Fin (2 ^ m) → (Fin k → Fin (2 ^ b)) → Nat) :
    ∀ {j d : Nat}, j + d = k → ConvPrefix j a b → Nat
  | _, 0, h, tr =>
      ∑ r ∈ consCoins G (le_of_eq h) tr, w r (fun i => (tr (Fin.cast h.symm i)).2)
  | j, d + 1, h, tr =>
      ∑ m0 : Fin (2 ^ a),
        Finset.univ.sup fun y0 : Fin (2 ^ b) =>
          optWeightedRem G w (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0))

/-- Monotonicity of `optWeightedRem` in the leaf weight function. -/
theorem optWeightedRem_mono {k m a b : Nat} (G : FinPrivateGame k m a b)
    {w₁ w₂ : Fin (2 ^ m) → (Fin k → Fin (2 ^ b)) → Nat}
    (hle : ∀ r bs, w₁ r bs ≤ w₂ r bs) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j a b),
      optWeightedRem G w₁ h tr ≤ optWeightedRem G w₂ h tr
  | _, 0, _, _ => Finset.sum_le_sum fun r _ => hle r _
  | j, d + 1, h, tr =>
      Finset.sum_le_sum fun m0 _ =>
        Finset.sup_mono_fun fun y0 _ =>
          optWeightedRem_mono G hle (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0))

/-- Scaling of `optWeightedRem` by a constant `c : Nat`. -/
theorem optWeightedRem_mul_const {k m a b : Nat} (G : FinPrivateGame k m a b)
    (c : Nat) (w : Fin (2 ^ m) → (Fin k → Fin (2 ^ b)) → Nat) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j a b),
      optWeightedRem G (fun r bs => c * w r bs) h tr = c * optWeightedRem G w h tr
  | _, 0, _, _ => by
      unfold optWeightedRem
      rw [← Finset.mul_sum]
  | j, d + 1, h, tr => by
      unfold optWeightedRem
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m0 _ => ?_
      have hsup :
          (Finset.univ.sup fun y0 : Fin (2 ^ b) =>
            optWeightedRem G (fun r bs => c * w r bs) (j := j + 1) (d := d) (by omega)
              (snocPrefix tr (m0, y0))) =
          c * (Finset.univ.sup fun y0 : Fin (2 ^ b) =>
            optWeightedRem G w (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0))) := by
        apply le_antisymm
        · refine Finset.sup_le fun y0 _ => ?_
          rw [optWeightedRem_mul_const G c w (j := j + 1) (d := d) (by omega)]
          exact Nat.mul_le_mul_left c (Finset.le_sup (f := fun y : Fin (2 ^ b) =>
            optWeightedRem G w (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y)))
            (Finset.mem_univ y0))
        · have hne : (Finset.univ : Finset (Fin (2 ^ b))).Nonempty :=
            ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
          obtain ⟨y0, _, hy0⟩ := Finset.exists_mem_eq_sup Finset.univ hne
            (fun y : Fin (2 ^ b) =>
              optWeightedRem G w (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y)))
          rw [hy0, ← optWeightedRem_mul_const G c w (j := j + 1) (d := d) (by omega)]
          exact Finset.le_sup (f := fun y : Fin (2 ^ b) =>
            optWeightedRem G (fun r bs => c * w r bs) (j := j + 1) (d := d) (by omega)
              (snocPrefix tr (m0, y))) (Finset.mem_univ y0)
      exact hsup

/-- For the leaf indicator `if G.accept r bs then 1 else 0`, `optWeightedRem` equals
`optAccCountRem`. -/
theorem optWeightedRem_indicator {k m a b : Nat} (G : FinPrivateGame k m a b) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j a b),
      optWeightedRem G (fun r bs => if G.accept r bs = true then 1 else 0) h tr =
        optAccCountRem G h tr
  | _, 0, h, tr => by
      unfold optWeightedRem optAccCountRem accCoins
      rw [Finset.card_filter]
  | j, d + 1, h, tr => by
      unfold optWeightedRem optAccCountRem
      refine Finset.sum_congr rfl fun m0 _ => ?_
      refine Finset.sup_congr rfl fun y0 _ => ?_
      exact optWeightedRem_indicator G (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0))

/-- Exact `2/1`-weight identity: for `w(r, bs) = if G.accept r bs then 2 else 1`,
`optWeightedRem G w h tr = |consCoins G tr| + optAccCountRem G h tr`. -/
theorem optWeightedRem_two_one {k m a b : Nat} (G : FinPrivateGame k m a b) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j a b),
      optWeightedRem G (fun r bs => if G.accept r bs = true then 2 else 1) h tr =
        (consCoins G (by omega) tr).card + optAccCountRem G h tr
  | _, 0, h, tr => by
      unfold optWeightedRem optAccCountRem accCoins
      have hsplit : ∀ r : Fin (2 ^ m),
          (if G.accept r (fun i => (tr (Fin.cast h.symm i)).2) = true then (2 : Nat) else 1) =
          1 + (if G.accept r (fun i => (tr (Fin.cast h.symm i)).2) = true then 1 else 0) := by
        intro r; split_ifs <;> rfl
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_filter]
  | j, d + 1, h, tr => by
      have hj : j < k := by omega
      unfold optWeightedRem
      rw [optAccCount_verifier_layer, ← consCoins_partition_sum G hj tr, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m0 _ => ?_
      have hsup_add :
          (Finset.univ.sup fun y0 : Fin (2 ^ b) =>
            optWeightedRem G (fun r bs => if G.accept r bs = true then 2 else 1)
              (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0))) =
          (consCoinsMsg G hj tr m0).card + optAccCountAfterMsg G h tr m0 := by
        have hcongr : ∀ y0 : Fin (2 ^ b),
            optWeightedRem G (fun r bs => if G.accept r bs = true then 2 else 1)
              (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0)) =
            (consCoinsMsg G hj tr m0).card +
              optAccCountRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0)) := by
          intro y0
          rw [optWeightedRem_two_one G (j := j + 1) (d := d) (by omega), consCoins_snoc]
        simp_rw [hcongr]
        apply le_antisymm
        · refine Finset.sup_le fun y0 _ => Nat.add_le_add_left
            (Finset.le_sup (f := fun y : Fin (2 ^ b) =>
              optAccCountRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y)))
              (Finset.mem_univ y0)) _
        · have hne : (Finset.univ : Finset (Fin (2 ^ b))).Nonempty :=
            ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
          obtain ⟨y0, _, hy0⟩ := Finset.exists_mem_eq_sup Finset.univ hne
            (fun y : Fin (2 ^ b) =>
              optAccCountRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y)))
          change (consCoinsMsg G hj tr m0).card +
              (Finset.univ.sup fun y : Fin (2 ^ b) =>
                optAccCountRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y))) ≤ _
          rw [hy0]
          exact Finset.le_sup (f := fun y : Fin (2 ^ b) =>
            (consCoinsMsg G hj tr m0).card +
              optAccCountRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y)))
            (Finset.mem_univ y0)
      exact hsup_add

/-- `t`-fold parallel product private-coin game with majority threshold `thresh`:
runs `t` independent copies of `G` in parallel and accepts iff at least `thresh` copies accept. -/
def parThreshFinGame {k m a b : Nat} (G : FinPrivateGame k m a b) (t thresh : Nat) :
    FinPrivateGame k (t * m) (t * a) (t * b) where
  msg := fun i r bs =>
    (splitIdx t a).symm fun c =>
      G.msg i (splitIdx t m r c) (fun l => splitIdx t b (bs l) c)
  accept := fun r bs =>
    decide (thresh ≤
      (Finset.univ.filter fun c : Fin t =>
        G.accept (splitIdx t m r c) (fun i => splitIdx t b (bs i) c) = true).card)

/-- `2u`-fold parallel majority game with threshold `u`. -/
abbrev parMajFinGame {k m a b : Nat} (G : FinPrivateGame k m a b) (u : Nat) :
    FinPrivateGame k (2 * u * m) (2 * u * a) (2 * u * b) :=
  parThreshFinGame G (2 * u) u

/-- Projects a `t`-fold parallel conversation prefix onto coordinate `c : Fin t`. -/
def projParPrefix {t j a b : Nat} (tr : ConvPrefix j (t * a) (t * b)) (c : Fin t) :
    ConvPrefix j a b :=
  fun l => (splitIdx t a (tr l).1 c, splitIdx t b (tr l).2 c)

/-- `projParPrefix` commutes with `snocPrefix`. -/
theorem projParPrefix_snoc {t j a b : Nat} (tr : ConvPrefix j (t * a) (t * b))
    (m0 : Fin (2 ^ (t * a))) (y0 : Fin (2 ^ (t * b))) (c : Fin t) :
    projParPrefix (snocPrefix tr (m0, y0)) c =
      snocPrefix (projParPrefix tr c) (splitIdx t a m0 c, splitIdx t b y0 c) := by
  funext l
  refine Fin.lastCases ?_ (fun l' => ?_) l
  · simp [projParPrefix, snocPrefix_last]
  · simp [projParPrefix, snocPrefix_castSucc]

/-- `consCoins` of a `t`-fold parallel game factors as the Cartesian product of coordinate
`consCoins` sets under `splitIdx t m`. -/
theorem consCoins_parThresh {k m a b t thresh : Nat} (G : FinPrivateGame k m a b)
    {j : Nat} (hj : j ≤ k) (tr : ConvPrefix j (t * a) (t * b)) (r : Fin (2 ^ (t * m))) :
    r ∈ consCoins (parThreshFinGame G t thresh) hj tr ↔
      ∀ c : Fin t, splitIdx t m r c ∈ consCoins G hj (projParPrefix tr c) := by
  unfold consCoins parThreshFinGame projParPrefix
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h c l
    have hl := h l
    have hl' := congrArg (fun x => splitIdx t a x c) hl
    simpa only [Equiv.apply_symm_apply] using hl'
  · intro h l
    apply (splitIdx t a).injective
    funext c
    simpa only [Equiv.apply_symm_apply] using h c l

/-- `Finset.sup` over a function space `Fin t → α` of a product of `Nat`-valued functions equals
the product of coordinatewise `Finset.sup`s. -/
theorem finset_sup_prod_nat {t : Nat} {α : Type} [Fintype α] [Nonempty α]
    (g : Fin t → α → Nat) :
    (Finset.univ.sup fun f : Fin t → α => ∏ c : Fin t, g c (f c)) =
      ∏ c : Fin t, Finset.univ.sup (g c) := by
  apply le_antisymm
  · refine Finset.sup_le fun f _ => ?_
    have hprod_le : ∀ (s : Finset (Fin t)),
        ∏ c ∈ s, g c (f c) ≤ ∏ c ∈ s, Finset.univ.sup (g c) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact Nat.mul_le_mul (Finset.le_sup (f := g a) (Finset.mem_univ (f a))) ih
    exact hprod_le Finset.univ
  · have hne : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
    let fstar : Fin t → α := fun c =>
      Classical.choose (Finset.exists_mem_eq_sup Finset.univ hne (g c))
    have hfstar : ∀ c : Fin t, Finset.univ.sup (g c) = g c (fstar c) := fun c =>
      (Classical.choose_spec (Finset.exists_mem_eq_sup Finset.univ hne (g c))).2
    have hprod : ∏ c : Fin t, Finset.univ.sup (g c) = ∏ c : Fin t, g c (fstar c) :=
      Finset.prod_congr rfl fun c _ => hfstar c
    rw [hprod]
    exact Finset.le_sup (f := fun f : Fin t → α => ∏ c : Fin t, g c (f c)) (Finset.mem_univ fstar)

/-- **Exact Adaptive-Prover MGF Factorization (`optWeightedRem_par_factor`):**
For ANY `k`-round private-coin game `G` and ANY coordinate leaf weight `w`, the optimal weighted
count of the `t`-fold parallel game under the product weight `∏_c w(r_c, bs_c)` equals the
EXACT `t`-fold product of coordinate optimal weighted counts — an adaptive cheating prover
correlating across all `t` coordinates gains zero multiplicative advantage! -/
theorem optWeightedRem_par_factor {k m a b t thresh : Nat} (G : FinPrivateGame k m a b)
    (w : Fin (2 ^ m) → (Fin k → Fin (2 ^ b)) → Nat) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j (t * a) (t * b)),
      optWeightedRem (parThreshFinGame G t thresh)
        (fun r bs => ∏ c : Fin t, w (splitIdx t m r c) (fun i => splitIdx t b (bs i) c)) h tr =
      ∏ c : Fin t, optWeightedRem G w h (projParPrefix tr c)
  | _, 0, h, tr => by
      unfold optWeightedRem
      let S : Fin t → Finset (Fin (2 ^ m)) := fun c =>
        consCoins G (le_of_eq h) (projParPrefix tr c)
      have hbij :
          ∑ r ∈ consCoins (parThreshFinGame G t thresh) (le_of_eq h) tr,
            ∏ c : Fin t, w (splitIdx t m r c) (fun i => splitIdx t b (tr (Fin.cast h.symm i)).2 c) =
          ∑ f ∈ Fintype.piFinset S,
            ∏ c : Fin t, w (f c) (fun i => (projParPrefix tr c (Fin.cast h.symm i)).2) := by
        refine Finset.sum_bij (fun r _ => splitIdx t m r) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Fintype.mem_piFinset]
          exact (consCoins_parThresh G (le_of_eq h) tr r).mp hr
        · intro r₁ _ r₂ _ heq
          exact (splitIdx t m).injective heq
        · intro f hf
          refine ⟨(splitIdx t m).symm f, ?_, Equiv.apply_symm_apply _ f⟩
          rw [consCoins_parThresh]
          intro c
          rw [Equiv.apply_symm_apply]
          exact (Fintype.mem_piFinset.mp hf) c
        · intro r _
          rfl
      rw [hbij]
      exact (Finset.prod_univ_sum (t := S)
        (f := fun c rc => w rc (fun i => (projParPrefix tr c (Fin.cast h.symm i)).2))).symm
  | j, d + 1, h, tr => by
      unfold optWeightedRem
      have hsup_eq : ∀ m0 : Fin (2 ^ (t * a)),
          (Finset.univ.sup fun y0 : Fin (2 ^ (t * b)) =>
            optWeightedRem (parThreshFinGame G t thresh)
              (fun r bs => ∏ c : Fin t, w (splitIdx t m r c) (fun i => splitIdx t b (bs i) c))
              (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0))) =
          ∏ c : Fin t, Finset.univ.sup fun yc : Fin (2 ^ b) =>
            optWeightedRem G w (j := j + 1) (d := d) (by omega)
              (snocPrefix (projParPrefix tr c) (splitIdx t a m0 c, yc)) := by
        intro m0
        have hstep : ∀ y0 : Fin (2 ^ (t * b)),
            optWeightedRem (parThreshFinGame G t thresh)
              (fun r bs => ∏ c : Fin t, w (splitIdx t m r c) (fun i => splitIdx t b (bs i) c))
              (j := j + 1) (d := d) (by omega) (snocPrefix tr (m0, y0)) =
            ∏ c : Fin t, optWeightedRem G w (j := j + 1) (d := d) (by omega)
              (snocPrefix (projParPrefix tr c) (splitIdx t a m0 c, splitIdx t b y0 c)) := by
          intro y0
          rw [optWeightedRem_par_factor G w (j := j + 1) (d := d) (by omega)]
          refine Finset.prod_congr rfl fun c _ => by rw [projParPrefix_snoc]
        simp_rw [hstep]
        have hreidx :
            (Finset.univ.sup fun y0 : Fin (2 ^ (t * b)) =>
              ∏ c : Fin t, optWeightedRem G w (j := j + 1) (d := d) (by omega)
                (snocPrefix (projParPrefix tr c) (splitIdx t a m0 c, splitIdx t b y0 c))) =
            (Finset.univ.sup fun yf : Fin t → Fin (2 ^ b) =>
              ∏ c : Fin t, optWeightedRem G w (j := j + 1) (d := d) (by omega)
                (snocPrefix (projParPrefix tr c) (splitIdx t a m0 c, yf c))) := by
          apply le_antisymm
          · refine Finset.sup_le fun y0 _ =>
              Finset.le_sup (f := fun yf : Fin t → Fin (2 ^ b) =>
                ∏ c : Fin t, optWeightedRem G w (j := j + 1) (d := d) (by omega)
                  (snocPrefix (projParPrefix tr c) (splitIdx t a m0 c, yf c)))
                (Finset.mem_univ (splitIdx t b y0))
          · refine Finset.sup_le fun yf _ => ?_
            have hinv :
                (∏ c : Fin t, optWeightedRem G w (j := j + 1) (d := d) (by omega)
                  (snocPrefix (projParPrefix tr c) (splitIdx t a m0 c, yf c))) =
                (∏ c : Fin t, optWeightedRem G w (j := j + 1) (d := d) (by omega)
                  (snocPrefix (projParPrefix tr c)
                    (splitIdx t a m0 c, splitIdx t b ((splitIdx t b).symm yf) c))) := by
              refine Finset.prod_congr rfl fun c _ => by rw [Equiv.apply_symm_apply]
            rw [hinv]
            exact Finset.le_sup (f := fun y0 : Fin (2 ^ (t * b)) =>
              ∏ c : Fin t, optWeightedRem G w (j := j + 1) (d := d) (by omega)
                (snocPrefix (projParPrefix tr c) (splitIdx t a m0 c, splitIdx t b y0 c)))
              (Finset.mem_univ ((splitIdx t b).symm yf))
        rw [hreidx]
        have : Nonempty (Fin (2 ^ b)) := ⟨⟨0, Nat.pow_pos (by decide)⟩⟩
        exact finset_sup_prod_nat (fun c yc =>
          optWeightedRem G w (j := j + 1) (d := d) (by omega)
            (snocPrefix (projParPrefix tr c) (splitIdx t a m0 c, yc)))
      simp_rw [hsup_eq]
      rw [← Equiv.sum_comp (splitIdx t a).symm]
      have hcongr :
          ∑ mf : Fin t → Fin (2 ^ a),
            ∏ c : Fin t, Finset.univ.sup (fun yc : Fin (2 ^ b) =>
              optWeightedRem G w (j := j + 1) (d := d) (by omega)
                (snocPrefix (projParPrefix tr c) (splitIdx t a ((splitIdx t a).symm mf) c, yc))) =
          ∑ mf : Fin t → Fin (2 ^ a),
            ∏ c : Fin t, Finset.univ.sup (fun yc : Fin (2 ^ b) =>
              optWeightedRem G w (j := j + 1) (d := d) (by omega)
                (snocPrefix (projParPrefix tr c) (mf c, yc))) := by
        refine Finset.sum_congr rfl fun mf _ => Finset.prod_congr rfl fun c _ => ?_
        rw [Equiv.apply_symm_apply]
      rw [hcongr]
      exact (Fintype.prod_sum fun c mc =>
        Finset.univ.sup (fun yc : Fin (2 ^ b) =>
          optWeightedRem G w (j := j + 1) (d := d) (by omega)
            (snocPrefix (projParPrefix tr c) (mc, yc)))).symm

/-- **Pure-`ℚ` Soundness Amplification (`parMajFinGame_sound`):**
If `(optAccCount G : ℚ) / 2^m ≤ 1 / 3`, then for every `u : Nat`, the `2u`-fold parallel majority
game satisfies `(optAccCount (parMajFinGame G u) : ℚ) / 2^(2*u*m) ≤ (8 / 9)^u`. -/
theorem parMajFinGame_sound {k m a b : Nat} (G : FinPrivateGame k m a b) (u : Nat)
    (hs : (optAccCount G : ℚ) / ((2 : ℚ) ^ m) ≤ 1 / 3) :
    (optAccCount (parMajFinGame G u) : ℚ) / ((2 : ℚ) ^ (2 * u * m)) ≤ ((8 : ℚ) / 9) ^ u := by
  let w1 : Fin (2 ^ m) → (Fin k → Fin (2 ^ b)) → Nat :=
    fun r bs => if G.accept r bs = true then 2 else 1
  let W : Fin (2 ^ (2 * u * m)) → (Fin k → Fin (2 ^ (2 * u * b))) → Nat :=
    fun r bs => ∏ c : Fin (2 * u), w1 (splitIdx (2 * u) m r c) (fun i => splitIdx (2 * u) b (bs i) c)
  have hdom : ∀ r bs,
      2 ^ u * (if (parMajFinGame G u).accept r bs = true then 1 else 0) ≤ W r bs := by
    intro r bs
    by_cases hacc : (parMajFinGame G u).accept r bs = true
    · simp only [hacc, ↓reduceIte, mul_one]
      have hcnt : u ≤ (Finset.univ.filter fun c : Fin (2 * u) =>
          G.accept (splitIdx (2 * u) m r c) (fun i => splitIdx (2 * u) b (bs i) c) = true).card :=
        decide_eq_true_eq.mp hacc
      let Acc := Finset.univ.filter fun c : Fin (2 * u) =>
        G.accept (splitIdx (2 * u) m r c) (fun i => splitIdx (2 * u) b (bs i) c) = true
      have hprod_ge : ∏ c ∈ Acc, (2 : Nat) ≤ W r bs := by
        calc
          ∏ _c ∈ Acc, (2 : Nat)
              = ∏ c ∈ Acc, w1 (splitIdx (2 * u) m r c) (fun i => splitIdx (2 * u) b (bs i) c) := by
                refine Finset.prod_congr rfl fun c hc => ?_
                have := (Finset.mem_filter.mp hc).2
                simp [w1, this]
          _ ≤ ∏ c ∈ (Finset.univ : Finset (Fin (2 * u))),
                w1 (splitIdx (2 * u) m r c) (fun i => splitIdx (2 * u) b (bs i) c) := by
                refine Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ Acc) ?_
                intro c _ _
                dsimp only [w1]; split_ifs <;> omega
      rw [Finset.prod_const] at hprod_ge
      exact (Nat.pow_le_pow_right (by decide) hcnt).trans hprod_ge
    · simp [hacc]
  have hnat : 2 ^ u * optAccCount (parMajFinGame G u) ≤ (2 ^ m + optAccCount G) ^ (2 * u) := by
    have h1 := optWeightedRem_mono (parMajFinGame G u) hdom (Nat.zero_add k) (emptyPrefix _ _)
    rw [optWeightedRem_mul_const, optWeightedRem_indicator] at h1
    have hfac := optWeightedRem_par_factor (t := 2 * u) (thresh := u) G w1
      (Nat.zero_add k) (emptyPrefix _ _)
    rw [hfac] at h1
    have hcoord : ∀ c : Fin (2 * u),
        optWeightedRem G w1 (Nat.zero_add k) (projParPrefix (emptyPrefix _ _) c) =
          2 ^ m + optAccCount G := by
      intro c
      have hemp : projParPrefix (emptyPrefix (2 * u * a) (2 * u * b)) c = emptyPrefix a b := by
        funext l; exact Fin.elim0 l
      rw [hemp, optWeightedRem_two_one]
      have hc : (consCoins G (Nat.zero_le k) (emptyPrefix a b)).card = 2 ^ m := by
        have hall : consCoins G (Nat.zero_le k) (emptyPrefix a b) = Finset.univ := by
          ext r; simp [consCoins]
        rw [hall]; simp
      rw [hc]; rfl
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hrat : (2 : ℚ) ^ u * (optAccCount (parMajFinGame G u) : ℚ) ≤
      ((2 : ℚ) ^ m + (optAccCount G : ℚ)) ^ (2 * u) := by
    exact_mod_cast hnat
  have hsum_le : (2 : ℚ) ^ m + (optAccCount G : ℚ) ≤ (4 / 3 : ℚ) * (2 : ℚ) ^ m := by
    have h2m : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [div_le_iff₀ h2m] at hs
    linarith
  have hpow_le : ((2 : ℚ) ^ m + (optAccCount G : ℚ)) ^ (2 * u) ≤
      ((4 / 3 : ℚ) * (2 : ℚ) ^ m) ^ (2 * u) :=
    pow_le_pow_left₀ (by positivity) hsum_le (2 * u)
  have hcomb : (2 : ℚ) ^ u * (optAccCount (parMajFinGame G u) : ℚ) ≤
      ((4 / 3 : ℚ) * (2 : ℚ) ^ m) ^ (2 * u) := hrat.trans hpow_le
  have hrhs : ((4 / 3 : ℚ) * (2 : ℚ) ^ m) ^ (2 * u) =
      (2 : ℚ) ^ u * ((8 : ℚ) / 9) ^ u * (2 : ℚ) ^ (2 * u * m) := by
    rw [mul_pow, ← pow_mul, mul_comm m (2 * u)]
    have h43 : ((4 / 3 : ℚ)) ^ (2 * u) = (2 : ℚ) ^ u * ((8 : ℚ) / 9) ^ u := by
      rw [pow_mul, ← mul_pow]
      congr 1; norm_num
    rw [h43]
  rw [hrhs] at hcomb
  have h2u : (0 : ℚ) < (2 : ℚ) ^ u := by positivity
  have h2um : (0 : ℚ) < (2 : ℚ) ^ (2 * u * m) := by positivity
  rw [div_le_iff₀ h2um]
  have hcomb' : (2 : ℚ) ^ u * (optAccCount (parMajFinGame G u) : ℚ) ≤
      (2 : ℚ) ^ u * (((8 : ℚ) / 9) ^ u * (2 : ℚ) ^ (2 * u * m)) := by linarith
  exact le_of_mul_le_mul_left hcomb' h2u

/-- Independent coordinatewise product of a deterministic prover `P` across `t` parallel copies. -/
def parDetProver {k a b : Nat} (P : FinPrivateDetProver k a b) (t : Nat) :
    FinPrivateDetProver k (t * a) (t * b) where
  reply := fun i tr m0 =>
    (splitIdx t b).symm fun c => P.reply i (projParPrefix tr c) (splitIdx t a m0 c)

/-- Coordinatewise projection of `runDetFrom` under `parDetProver` equals running `P` on each
coordinate independently. -/
theorem runDetFrom_parDetProver {k m a b t thresh : Nat} (G : FinPrivateGame k m a b)
    (P : FinPrivateDetProver k a b) (r : Fin (2 ^ (t * m))) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j (t * a) (t * b)) (c : Fin t),
      projParPrefix (runDetFrom (parThreshFinGame G t thresh) (parDetProver P t) r h tr) c =
        runDetFrom G P (splitIdx t m r c) h (projParPrefix tr c)
  | _, 0, h, tr, c => by
      funext i; rfl
  | j, d + 1, h, tr, c => by
      unfold runDetFrom
      rw [runDetFrom_parDetProver G P r (j := j + 1) (d := d) (by omega), projParPrefix_snoc]
      have hm :
          splitIdx t a ((parThreshFinGame G t thresh).msg ⟨j, by omega⟩ r (prefixReplies tr)) c =
          G.msg ⟨j, by omega⟩ (splitIdx t m r c) (prefixReplies (projParPrefix tr c)) := by
        simp only [parThreshFinGame, Equiv.apply_symm_apply]
        rfl
      have hy :
          splitIdx t b ((parDetProver P t).reply ⟨j, by omega⟩ tr
            ((parThreshFinGame G t thresh).msg ⟨j, by omega⟩ r (prefixReplies tr))) c =
          P.reply ⟨j, by omega⟩ (projParPrefix tr c)
            (G.msg ⟨j, by omega⟩ (splitIdx t m r c) (prefixReplies (projParPrefix tr c))) := by
        simp only [parDetProver, Equiv.apply_symm_apply, hm]
      rw [hm, hy]

/-- **Pure-`ℚ` Completeness Amplification (`parMajFinGame_complete`):**
If `2 / 3 ≤ (optAccCount G : ℚ) / 2^m`, then for every `u : Nat`, the `2u`-fold parallel majority
game satisfies `1 - (8 / 9)^u ≤ (optAccCount (parMajFinGame G u) : ℚ) / 2^(2*u*m)`. -/
theorem parMajFinGame_complete {k m a b : Nat} (G : FinPrivateGame k m a b) (u : Nat)
    (hc : 2 / 3 ≤ (optAccCount G : ℚ) / ((2 : ℚ) ^ m)) :
    1 - ((8 : ℚ) / 9) ^ u ≤ (optAccCount (parMajFinGame G u) : ℚ) / ((2 : ℚ) ^ (2 * u * m)) := by
  let Pstar : FinPrivateDetProver k a b := optDetProver G
  let Ppar : FinPrivateDetProver k (2 * u * a) (2 * u * b) := parDetProver Pstar (2 * u)
  let acc1 : Fin (2 ^ m) → Bool := fun r =>
    G.accept r (prefixReplies (runDetFrom G Pstar r (Nat.zero_add k) (emptyPrefix a b)))
  let accPar : Fin (2 ^ (2 * u * m)) → Bool := fun r =>
    (parMajFinGame G u).accept r
      (prefixReplies (runDetFrom (parMajFinGame G u) Ppar r (Nat.zero_add k) (emptyPrefix _ _)))
  have hacc1_card : (Finset.univ.filter fun r : Fin (2 ^ m) => acc1 r = true).card =
      optAccCount G := by
    have hp := accProbPrivDet_eq_card G Pstar
    have hopt : accProbPrivDet G Pstar = (optAccCount G : ℚ) / ((2 : ℚ) ^ m) := by
      unfold accProbPrivDet accProbPrivRand optAccCount
      rw [provAccCountRem_optDetProver G (Nat.zero_add k) (emptyPrefix a b)]
    rw [hopt] at hp
    have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
    have hq : ((Finset.univ.filter fun r : Fin (2 ^ m) => acc1 r = true).card : ℚ) =
        (optAccCount G : ℚ) := by
      field_simp [h2m] at hp
      exact hp.symm
    exact_mod_cast hq
  have hrej1_card : (Finset.univ.filter fun r : Fin (2 ^ m) => acc1 r = false).card =
      2 ^ m - optAccCount G := by
    have hdisj : Disjoint (Finset.univ.filter fun r : Fin (2 ^ m) => acc1 r = true)
        (Finset.univ.filter fun r : Fin (2 ^ m) => acc1 r = false) := by
      rw [Finset.disjoint_filter]
      intro r _ h1 h2; rw [h1] at h2; cases h2
    have hunion : (Finset.univ.filter fun r : Fin (2 ^ m) => acc1 r = true) ∪
        (Finset.univ.filter fun r : Fin (2 ^ m) => acc1 r = false) = Finset.univ := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases acc1 r <;> simp
    have hsum : (Finset.univ.filter fun r : Fin (2 ^ m) => acc1 r = true).card +
        (Finset.univ.filter fun r : Fin (2 ^ m) => acc1 r = false).card = 2 ^ m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have haccPar_iff : ∀ r : Fin (2 ^ (2 * u * m)),
      accPar r = true ↔
        u ≤ (Finset.univ.filter fun c : Fin (2 * u) => acc1 (splitIdx (2 * u) m r c) = true).card := by
    intro r
    change decide (u ≤ (Finset.univ.filter fun c : Fin (2 * u) =>
      G.accept (splitIdx (2 * u) m r c)
        (fun i => splitIdx (2 * u) b
          (prefixReplies (runDetFrom (parMajFinGame G u) Ppar r (Nat.zero_add k)
            (emptyPrefix _ _)) i) c) = true).card) = true ↔ _
    rw [decide_eq_true_eq]
    have hset :
        (Finset.univ.filter fun c : Fin (2 * u) =>
          G.accept (splitIdx (2 * u) m r c)
            (fun i => splitIdx (2 * u) b
              (prefixReplies (runDetFrom (parMajFinGame G u) Ppar r (Nat.zero_add k)
                (emptyPrefix _ _)) i) c) = true) =
        (Finset.univ.filter fun c : Fin (2 * u) => acc1 (splitIdx (2 * u) m r c) = true) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, acc1]
      have hproj := runDetFrom_parDetProver (t := 2 * u) (thresh := u) G Pstar r
        (Nat.zero_add k) (emptyPrefix _ _) c
      have hemp : projParPrefix (emptyPrefix (2 * u * a) (2 * u * b)) c = emptyPrefix a b := by
        funext l; exact Fin.elim0 l
      rw [hemp] at hproj
      have hrep :
          (fun i => splitIdx (2 * u) b
            (prefixReplies (runDetFrom (parMajFinGame G u) Ppar r (Nat.zero_add k) (emptyPrefix _ _)) i) c) =
          prefixReplies (runDetFrom G Pstar (splitIdx (2 * u) m r c) (Nat.zero_add k) (emptyPrefix a b)) := by
        funext i
        exact congrArg Prod.snd (congrFun hproj i)
      rw [hrep]
    rw [hset]
  -- Bound rejecting coin tuples using weight `∏_c (if acc1 r_c then 1 else 2)`.
  let rejW : Fin (2 ^ m) → Nat := fun r => if acc1 r = true then 1 else 2
  have hrej_dom : ∀ r : Fin (2 ^ (2 * u * m)),
      2 ^ u * (if accPar r = false then 1 else 0) ≤
        ∏ c : Fin (2 * u), rejW (splitIdx (2 * u) m r c) := by
    intro r
    by_cases hr : accPar r = false
    · simp only [hr, ↓reduceIte, mul_one]
      have hlt : (Finset.univ.filter fun c : Fin (2 * u) =>
          acc1 (splitIdx (2 * u) m r c) = true).card < u := by
        by_contra hge
        have htrue := (haccPar_iff r).mpr (Nat.le_of_not_lt hge)
        rw [hr] at htrue; cases htrue
      let Rej := Finset.univ.filter fun c : Fin (2 * u) =>
        acc1 (splitIdx (2 * u) m r c) = false
      have hRej_ge : u ≤ Rej.card := by
        have hdisj : Disjoint
            (Finset.univ.filter fun c : Fin (2 * u) => acc1 (splitIdx (2 * u) m r c) = true) Rej := by
          rw [Finset.disjoint_filter]; intro c _ h1 h2; rw [h1] at h2; cases h2
        have hunion :
            (Finset.univ.filter fun c : Fin (2 * u) => acc1 (splitIdx (2 * u) m r c) = true) ∪
              Rej = Finset.univ := by
          ext c; simp only [Rej, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          cases acc1 (splitIdx (2 * u) m r c) <;> simp
        have htot :
            (Finset.univ.filter fun c : Fin (2 * u) => acc1 (splitIdx (2 * u) m r c) = true).card +
              Rej.card = 2 * u := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        omega
      have hprod_ge : ∏ _c ∈ Rej, (2 : Nat) ≤ ∏ c : Fin (2 * u), rejW (splitIdx (2 * u) m r c) := by
        calc
          ∏ _c ∈ Rej, (2 : Nat) = ∏ c ∈ Rej, rejW (splitIdx (2 * u) m r c) := by
            refine Finset.prod_congr rfl fun c hc => ?_
            have hcf := (Finset.mem_filter.mp hc).2
            simp [rejW, hcf]
          _ ≤ ∏ c ∈ (Finset.univ : Finset (Fin (2 * u))), rejW (splitIdx (2 * u) m r c) := by
            refine Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ Rej) ?_
            intro c _ _; dsimp only [rejW]; split_ifs <;> omega
      rw [Finset.prod_const] at hprod_ge
      exact (Nat.pow_le_pow_right (by decide) hRej_ge).trans hprod_ge
    · simp [hr]
  have hsum_rejW : ∑ r : Fin (2 ^ m), rejW r = 2 ^ m + (2 ^ m - optAccCount G) := by
    have hsplit : ∀ r : Fin (2 ^ m), rejW r = 1 + (if acc1 r = false then 1 else 0) := by
      intro r; dsimp only [rejW]; cases acc1 r <;> rfl
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, ← Finset.card_filter, hrej1_card]
  have hnat_rej :
      2 ^ u * (Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = false).card ≤
        (2 ^ m + (2 ^ m - optAccCount G)) ^ (2 * u) := by
    calc
      2 ^ u * (Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = false).card
          = ∑ r : Fin (2 ^ (2 * u * m)), 2 ^ u * (if accPar r = false then 1 else 0) := by
            rw [Finset.card_filter, Finset.mul_sum]
      _ ≤ ∑ r : Fin (2 ^ (2 * u * m)), ∏ c : Fin (2 * u), rejW (splitIdx (2 * u) m r c) :=
            Finset.sum_le_sum fun r _ => hrej_dom r
      _ = ∑ f : Fin (2 * u) → Fin (2 ^ m), ∏ c : Fin (2 * u), rejW (f c) := by
            rw [← Equiv.sum_comp (splitIdx (2 * u) m).symm]
            refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun c _ => ?_
            rw [Equiv.apply_symm_apply]
      _ = ∏ _c : Fin (2 * u), ∑ r : Fin (2 ^ m), rejW r := (Fintype.prod_sum fun _ r => rejW r).symm
      _ = (2 ^ m + (2 ^ m - optAccCount G)) ^ (2 * u) := by
            rw [hsum_rejW, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpart_par :
      (Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = true).card +
      (Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = false).card =
        2 ^ (2 * u * m) := by
    have hdisj : Disjoint (Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = true)
        (Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = false) := by
      rw [Finset.disjoint_filter]; intro r _ h1 h2; rw [h1] at h2; cases h2
    have hunion : (Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = true) ∪
        (Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = false) = Finset.univ := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases accPar r <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hrej_rat :
      ((Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = false).card : ℚ) /
        ((2 : ℚ) ^ (2 * u * m)) ≤ ((8 : ℚ) / 9) ^ u := by
    have hsub_le : ((2 ^ m + (2 ^ m - optAccCount G) : Nat) : ℚ) ≤ (4 / 3 : ℚ) * (2 : ℚ) ^ m := by
      have hle_pow := optAccCount_le_pow G
      have hq : ((2 ^ m - optAccCount G : Nat) : ℚ) = (2 : ℚ) ^ m - (optAccCount G : ℚ) := by
        rw [Nat.cast_sub hle_pow]; push_cast; rfl
      have h2m : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
      rw [le_div_iff₀ h2m] at hc
      push_cast
      rw [hq]
      linarith
    have hq_nat :
        (2 : ℚ) ^ u *
          ((Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = false).card : ℚ) ≤
        ((4 / 3 : ℚ) * (2 : ℚ) ^ m) ^ (2 * u) := by
      have h1 : (2 : ℚ) ^ u *
          ((Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = false).card : ℚ) ≤
          (((2 ^ m + (2 ^ m - optAccCount G) : Nat) : ℚ)) ^ (2 * u) := by
        exact_mod_cast hnat_rej
      exact h1.trans (pow_le_pow_left₀ (by positivity) hsub_le (2 * u))
    have hrhs : ((4 / 3 : ℚ) * (2 : ℚ) ^ m) ^ (2 * u) =
        (2 : ℚ) ^ u * (((8 : ℚ) / 9) ^ u * (2 : ℚ) ^ (2 * u * m)) := by
      rw [mul_pow, ← pow_mul, mul_comm m (2 * u)]
      have h43 : ((4 / 3 : ℚ)) ^ (2 * u) = (2 : ℚ) ^ u * ((8 : ℚ) / 9) ^ u := by
        rw [pow_mul, ← mul_pow]; congr 1; norm_num
      rw [h43]; ring
    rw [hrhs] at hq_nat
    have h2u : (0 : ℚ) < (2 : ℚ) ^ u := by positivity
    have h2um : (0 : ℚ) < (2 : ℚ) ^ (2 * u * m) := by positivity
    rw [div_le_iff₀ h2um]
    exact le_of_mul_le_mul_left hq_nat h2u
  have hacc_eq :
      accProbPrivDet (parMajFinGame G u) Ppar =
        1 - ((Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = false).card : ℚ) /
          ((2 : ℚ) ^ (2 * u * m)) := by
    rw [accProbPrivDet_eq_card]
    have hq :
        ((Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = true).card : ℚ) +
        ((Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = false).card : ℚ) =
        (2 : ℚ) ^ (2 * u * m) := by exact_mod_cast hpart_par
    have h2um : (2 : ℚ) ^ (2 * u * m) ≠ 0 := by positivity
    change ((Finset.univ.filter fun r : Fin (2 ^ (2 * u * m)) => accPar r = true).card : ℚ) /
        ((2 : ℚ) ^ (2 * u * m)) = _
    field_simp [h2um]
    linarith
  have hle_opt := accProbPrivDet_le_optAccCount (parMajFinGame G u) Ppar
  linarith


end PNP.GS86PrivateAndPublicCoinIPCore

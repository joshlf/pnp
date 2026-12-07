/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.Computability.Halting
import PNP.Kummer92GeneralCardinalityTheoremCore

/-!
# Beigel's Nonspeedup Theorem, Halting Barriers & Sharpness (Kummer 1992)

This module derives Beigel's Nonspeedup Theorem and its sharpness boundaries from Kummer's (1992)
general all-`n` Cardinality Theorem (`PNP.Kummer92GeneralCardinalityTheoremCore`), following
Martin Kummer (1992), *"A proof of Beigel's cardinality conjecture"*, *The Journal of Symbolic
Logic* 57(2):677–681 (June 1992), `doi:10.2307/2275299`.

## Main Results

1. **Concrete Adaptive `k`-Query Oracle Model (`OracleQueryTree k`):**
   An explicit depth-`k` binary decision tree querying an arbitrary oracle `B : ℕ → Bool`, endowed
   with a bijection `oracleQueryTreeEquiv k : OracleQueryTree k ≃ ℕ` and `Primcodable` instance.
   Every depth-`k` tree has exactly `2 ^ k` leaves (`leaves_length`), and its evaluation on any
   oracle `B` belongs to `leaves t` (`evalTree_mem_leaves`).
2. **Beigel's Nonspeedup Theorem (`kummer92_beigel_nonspeedup_theorem`):**
   For every `k ≥ 1`, every set `A : ℕ → Bool`, every `m ≥ 2 ^ k`, and every oracle `B : ℕ → Bool`,
   if a computable `k`-adaptive-query oracle machine computes `cardA A` on all `Nodup` `m`-tuples
   using oracle `B`, then `CardEnumTotal m A` holds and hence `A` is computable.
3. **Halting Problem Barriers (`halting_not_cardEnumRE`, `halting_not_k_query_card`):**
   Using Mathlib's undecidability of the Halting Problem (`Nat.Partrec.Code.halting_problem` and
   `halting_problem_re`), the coded Halting predicate `haltBool : ℕ → Bool` admits NO r.e.
   `n`-cardinality enumerator for any `n ≥ 1` and NO `k`-adaptive-query computation of `#_{2^k}`
   relative to ANY oracle `B`.
4. **Sharpness at Both Thresholds:**
   - **`n` vs. `n + 1` candidate outputs (`cardEnum_succ_trivial`):** Every `A` (including
     `haltBool`) trivially admits a computable `(n + 1)`-cardinality enumerator on `n`-tuples.
   - **`2^k - 1` vs. `2^k` inputs with `k` adaptive queries (`k_query_card_two_pow_minus_one_sharp`):**
     For every `k ≥ 1` and every `A : ℕ → Bool` (including `haltBool`), `k` adaptive binary-search
     queries to `thresholdOracle A` compute `cardA A` on every `(2 ^ k - 1)`-tuple. Together with
     Beigel's Nonspeedup Theorem, this establishes the razor-sharp dichotomy
     `kummer92_beigel_sharp_dichotomy` for every non-computable set `A`.
5. **Executable `decide` Witnesses:**
   Kernel-verified finite evaluations for `n = 2, 3` cardinality exclusion trees and `k = 2`
   adaptive binary-search trees (`2^2 - 1 = 3` inputs vs. `2^2 = 4` leaves).
-/

namespace PNP.Kummer92BoundedQueryAndSharpnessTheorem

open Encodable
open PNP.Kummer92CardEnumAndTreeCore
open PNP.Kummer92GeneralCardinalityTheoremCore

/-! ## Section 1: Concrete Depth-`k` Adaptive Oracle Query Trees -/

/-- A binary decision tree of adaptive oracle query depth `k`: leaves output a natural number, and
internal nodes query an oracle at `q : ℕ` and branch to `no` (`false`) or `yes` (`true`). -/
inductive OracleQueryTree : ℕ → Type
  | leaf (val : ℕ) : OracleQueryTree 0
  | query {k : ℕ} (q : ℕ) (no yes : OracleQueryTree k) : OracleQueryTree (k + 1)
  deriving DecidableEq

/-- Evaluate a depth-`k` adaptive oracle query tree relative to an oracle `B : ℕ → Bool`. -/
def evalTree (B : ℕ → Bool) : {k : ℕ} → OracleQueryTree k → ℕ
  | _, .leaf v => v
  | _, .query q no yes => if B q = true then evalTree B yes else evalTree B no

/-- Collect all leaf outputs of a depth-`k` oracle query tree in left-to-right order. -/
def leaves : {k : ℕ} → OracleQueryTree k → List ℕ
  | _, .leaf v => [v]
  | _, .query _ no yes => leaves no ++ leaves yes

/-- Every depth-`k` binary oracle query tree has exactly `2 ^ k` leaves. -/
theorem leaves_length : ∀ {k : ℕ} (t : OracleQueryTree k), (leaves t).length = 2 ^ k
  | 0, .leaf _ => rfl
  | k + 1, .query _ no yes => by
    simp only [leaves, List.length_append, leaves_length no, leaves_length yes, Nat.pow_succ]
    omega

/-- For any oracle `B : ℕ → Bool`, evaluating `t` against `B` yields one of `leaves t`. -/
theorem evalTree_mem_leaves (B : ℕ → Bool) :
    ∀ {k : ℕ} (t : OracleQueryTree k), evalTree B t ∈ leaves t
  | 0, .leaf v => by simp [evalTree, leaves]
  | k + 1, .query q no yes => by
    simp only [evalTree, leaves, List.mem_append]
    split_ifs
    · exact Or.inr (evalTree_mem_leaves B yes)
    · exact Or.inl (evalTree_mem_leaves B no)

/-- Bijective natural-number encoding of a depth-`k` oracle query tree via Cantor pairing. -/
def encodeTree : {k : ℕ} → OracleQueryTree k → ℕ
  | _, .leaf v => v
  | _, .query q no yes => Nat.pair q (Nat.pair (encodeTree no) (encodeTree yes))

/-- Inverse decoding of a natural number into a depth-`k` oracle query tree. -/
def decodeTree : (k : ℕ) → ℕ → OracleQueryTree k
  | 0, c => .leaf c
  | k + 1, c =>
    .query c.unpair.1 (decodeTree k c.unpair.2.unpair.1) (decodeTree k c.unpair.2.unpair.2)

/-- `decodeTree k` is a left inverse to `encodeTree`. -/
theorem decodeTree_encodeTree : ∀ {k : ℕ} (t : OracleQueryTree k), decodeTree k (encodeTree t) = t
  | 0, .leaf _ => rfl
  | k + 1, .query q no yes => by
    simp [encodeTree, decodeTree, Nat.unpair_pair, decodeTree_encodeTree no,
      decodeTree_encodeTree yes]

/-- `encodeTree` is a left inverse to `decodeTree k`. -/
theorem encodeTree_decodeTree : ∀ (k c : ℕ), encodeTree (decodeTree k c) = c
  | 0, _ => rfl
  | k + 1, c => by
    simp only [decodeTree, encodeTree, encodeTree_decodeTree k, Nat.pair_unpair]

/-- Explicit equivalence `OracleQueryTree k ≃ ℕ` inducing a canonical `Primcodable` structure. -/
def oracleQueryTreeEquiv (k : ℕ) : OracleQueryTree k ≃ ℕ where
  toFun := encodeTree
  invFun := decodeTree k
  left_inv := decodeTree_encodeTree
  right_inv := encodeTree_decodeTree k

/-- Canonical `Primcodable` instance on `OracleQueryTree k` via `oracleQueryTreeEquiv k`. -/
instance instPrimcodableOracleQueryTree (k : ℕ) : Primcodable (OracleQueryTree k) :=
  Primcodable.ofEquiv ℕ (oracleQueryTreeEquiv k)

/-- `encode` on `OracleQueryTree k` is definitionally `encodeTree`. -/
theorem encode_oracleQueryTree {k : ℕ} (t : OracleQueryTree k) :
    encode t = encodeTree t := rfl

/-- `decode` on `OracleQueryTree k` is definitionally `some ∘ decodeTree k`. -/
theorem decode_oracleQueryTree (k c : ℕ) :
    decode (α := OracleQueryTree k) c = some (decodeTree k c) := rfl

/-- A function into `OracleQueryTree k` is computable iff its `encodeTree` composition is
computable. -/
theorem computable_to_oracleQueryTree {α : Type*} [Primcodable α] {k : ℕ}
    {f : α → OracleQueryTree k} (h : Computable (fun a => encodeTree (f a))) :
    Computable f := by
  have hdec : Computable (fun a => decode (α := OracleQueryTree k) (encodeTree (f a))) :=
    Computable.decode.comp h
  have hget : Computable (fun a =>
      (decode (α := OracleQueryTree k) (encodeTree (f a))).getD (decodeTree k 0)) :=
    Computable.option_getD hdec (Computable.const (decodeTree k 0))
  exact hget.of_eq fun a => by
    rw [decode_oracleQueryTree, Option.getD_some, decodeTree_encodeTree]

/-- Leaf list of a coded depth-`k` oracle query tree. -/
def leavesCode (k : ℕ) (c : ℕ) : List ℕ :=
  leaves (decodeTree k c)

/-- `leavesCode k` is computable for every fixed depth `k`. -/
theorem computable_leavesCode (k : ℕ) : Computable (leavesCode k) := by
  induction k with
  | zero =>
    exact (Computable.list_cons.comp Computable.id (Computable.const ([] : List ℕ))).of_eq
      fun _ => rfl
  | succ j ih =>
    have hno : Computable (fun c : ℕ => leavesCode j c.unpair.2.unpair.1) :=
      (ih.comp (Computable.fst.comp (Computable.unpair.comp
        (Computable.snd.comp Computable.unpair)))).of_eq fun _ => rfl
    have hyes : Computable (fun c : ℕ => leavesCode j c.unpair.2.unpair.2) :=
      (ih.comp (Computable.snd.comp (Computable.unpair.comp
        (Computable.snd.comp Computable.unpair)))).of_eq fun _ => rfl
    exact (Computable.list_append.comp hno hyes).of_eq fun c => by
      simp [leavesCode, decodeTree, leaves]

/-- Extracting the list of all `2 ^ k` leaf outputs from an `OracleQueryTree k` is computable. -/
theorem computable_leaves (k : ℕ) : Computable (leaves (k := k)) := by
  refine ((computable_leavesCode k).comp Computable.encode).of_eq fun t => ?_
  simp only [leavesCode, encode_oracleQueryTree, decodeTree_encodeTree]

/-! ## Section 2: Beigel's Nonspeedup Theorem (All `k ≥ 1`, Arbitrary Oracle `B`) -/

/-- `ComputableKQueryCard k n B A` asserts that a computable `k`-adaptive-query oracle machine
computes the `n`-cardinality function `cardA A` on every `Nodup` `n`-tuple using oracle `B`. -/
def ComputableKQueryCard (k n : ℕ) (B A : ℕ → Bool) : Prop :=
  ∃ gen : List ℕ → OracleQueryTree k,
    Computable gen ∧
    ∀ xs : List ℕ, xs.length = n → xs.Nodup → evalTree B (gen xs) = cardA A xs

/-- **Leaf-List Reduction to Total Cardinality Enumeration:** Any `k`-adaptive-query oracle machine
computing `cardA A` on `Nodup` `m`-tuples with `2 ^ k ≤ m` yields a computable total
`m`-cardinality enumerator (`CardEnumTotal m A`), independently of the oracle `B`. -/
theorem cardEnumTotal_of_k_query_card {k m : ℕ} (hkm : 2 ^ k ≤ m) {B A : ℕ → Bool}
    (hQ : ComputableKQueryCard k m B A) :
    CardEnumTotal m A := by
  rcases hQ with ⟨gen, hgen, hspec⟩
  let f : List ℕ → List ℕ := fun xs => (leaves (gen xs)).filter (fun v => decide (v ≤ m))
  have hf_comp : Computable f := by
    have hl : Computable (fun xs : List ℕ => leaves (gen xs)) :=
      ((computable_leaves k).comp hgen).of_eq fun _ => rfl
    have hp : Computable (fun q : List ℕ × ℕ => decide (q.2 ≤ m)) :=
      (computable_le (Computable.snd : Computable (Prod.snd : List ℕ × ℕ → ℕ))
        (Computable.const m)).of_eq fun _ => rfl
    exact (computable_list_filter hl hp).of_eq fun _ => rfl
  refine ⟨f, hf_comp, ?_⟩
  intro xs hlen hnd
  have hlen_le : (f xs).length ≤ m := by
    have h1 : (f xs).length ≤ (leaves (gen xs)).length := List.length_filter_le _ _
    rw [leaves_length (gen xs)] at h1
    exact le_trans h1 hkm
  have hhit : cardA A xs ∈ f xs := by
    change cardA A xs ∈ (leaves (gen xs)).filter (fun v => decide (v ≤ m))
    rw [← hspec xs hlen hnd]
    refine List.mem_filter.mpr ⟨evalTree_mem_leaves B (gen xs), ?_⟩
    rw [decide_eq_true_eq, hspec xs hlen hnd]
    exact hlen ▸ cardA_le_length A xs
  exact ⟨hlen_le, hhit⟩

/-- **Beigel's Nonspeedup Theorem (Kummer 1992, Generalized `m ≥ 2 ^ k` Form):**
For every `k : ℕ`, every `m ≥ 2 ^ k`, every set `A : ℕ → Bool`, and every oracle `B : ℕ → Bool`,
if a computable `k`-adaptive-query machine with oracle `B` computes `cardA A` on all `Nodup`
`m`-tuples, then `A` is computable. -/
theorem kummer92_beigel_nonspeedup_ge {k m : ℕ} (hkm : 2 ^ k ≤ m) {B A : ℕ → Bool}
    (hQ : ComputableKQueryCard k m B A) :
    Computable A :=
  kummer92_cardinality_theorem (le_trans Nat.one_le_two_pow hkm)
    (cardEnumTotal_of_k_query_card hkm hQ)

/-- **Beigel's Nonspeedup Theorem (Kummer 1992, Exact `2 ^ k` Form):**
For every `k ≥ 1`, every set `A : ℕ → Bool`, and every oracle `B : ℕ → Bool`, computing the
`(2 ^ k)`-cardinality function `cardA A` using `k` adaptive queries to `B` forces `A` to be
computable. -/
theorem kummer92_beigel_nonspeedup_theorem {k : ℕ} (_hk : 1 ≤ k) {B A : ℕ → Bool}
    (hQ : ComputableKQueryCard k (2 ^ k) B A) :
    Computable A :=
  kummer92_beigel_nonspeedup_ge (le_refl (2 ^ k)) hQ

/-- Contrapositive Nonspeedup Barrier: no non-computable set `A` has its `m`-cardinality function
(`m ≥ 2 ^ k`) computable by `k` adaptive queries to ANY oracle `B`. -/
theorem not_k_query_card_of_not_computable {A : ℕ → Bool} (hNC : ¬Computable A)
    {k m : ℕ} (hkm : 2 ^ k ≤ m) (B : ℕ → Bool) :
    ¬ComputableKQueryCard k m B A :=
  fun hQ => hNC (kummer92_beigel_nonspeedup_ge hkm hQ)

/-! ## Section 3: Halting Problem Cardinality & Bounded-Query Barriers -/

open Classical in
/-- Coded Halting Problem predicate `haltBool : ℕ → Bool`: returns `true` iff `n` decodes to a
partial recursive code `c : Nat.Partrec.Code` whose evaluation on `0` halts. -/
noncomputable def haltBool (n : ℕ) : Bool :=
  match decode (α := Nat.Partrec.Code) n with
  | none => false
  | some c => decide (Nat.Partrec.Code.eval c 0).Dom

/-- `haltBool` evaluated on `encode c` decides `(c.eval 0).Dom`. -/
theorem haltBool_encode (c : Nat.Partrec.Code) :
    haltBool (encode c) = true ↔ (Nat.Partrec.Code.eval c 0).Dom := by
  classical
  simp [haltBool]

/-- The Halting predicate `haltBool` is recursively enumerable (`REPred`). -/
theorem haltBool_re : REPred (fun n => haltBool n = true) := by
  have hcode_re : REPred (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) :=
    ComputablePred.halting_problem_re 0
  rcases rePred_iff_exists_computable.mp hcode_re with ⟨fH, hfH, hfH_iff⟩
  have hf_nat : Computable (fun q : ℕ × ℕ =>
      optElim (decode (α := Nat.Partrec.Code) q.1) false (fun c => fH (c, q.2))) :=
    (computable_optElim
      (Computable.decode.comp (Computable.fst : Computable (Prod.fst : ℕ × ℕ → ℕ)))
      (Computable.const false)
      (hfH.comp ((Computable.snd : Computable (Prod.snd : (ℕ × ℕ) × Nat.Partrec.Code →
          Nat.Partrec.Code)).pair
        (Computable.snd.comp
          (Computable.fst : Computable (Prod.fst : (ℕ × ℕ) × Nat.Partrec.Code → ℕ × ℕ)))))).of_eq
      fun _ => rfl
  refine (rePred_exists_computable hf_nat).of_eq fun n => ?_
  classical
  simp only [haltBool]
  cases hd : decode (α := Nat.Partrec.Code) n with
  | none => simp [optElim]
  | some c => simp [optElim, hfH_iff c]

/-- The Halting predicate `haltBool` is NOT computable. -/
theorem haltBool_not_computable : ¬Computable haltBool := by
  intro hComp
  have hpred : ComputablePred (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) := by
    classical
    refine Computable.computablePred
      ((hComp.comp Computable.encode).of_eq fun c => ?_)
    apply Bool.eq_iff_iff.mpr
    simp [haltBool_encode]
  exact ComputablePred.halting_problem 0 hpred

/-- **All-`n` R.E. Cardinality Barrier for the Halting Problem:** For every `n ≥ 1`, `haltBool`
admits NO r.e. `n`-cardinality enumerator (`¬CardEnumRE n haltBool`). -/
theorem halting_not_cardEnumRE (n : ℕ) (hn : 1 ≤ n) : ¬CardEnumRE n haltBool :=
  fun hCard => haltBool_not_computable (kummer92_re_set_cardinality_theorem n hn haltBool
    haltBool_re hCard)

/-- **All-`n` Total Cardinality Barrier for the Halting Problem:** For every `n ≥ 1`, `haltBool`
admits NO computable total `n`-cardinality enumerator (`¬CardEnumTotal n haltBool`). -/
theorem halting_not_cardEnumTotal (n : ℕ) (hn : 1 ≤ n) : ¬CardEnumTotal n haltBool :=
  fun hCard => halting_not_cardEnumRE n hn (cardEnumTotal_imp_cardEnumRE hCard)

/-- **All-`k`, All-Oracle Bounded-Query Barrier for the Halting Problem:** For every `k : ℕ`,
every `m ≥ 2 ^ k`, and EVERY oracle `B : ℕ → Bool` (even `B = haltBool` or any higher jump), no
computable `k`-adaptive-query oracle machine computes `cardA haltBool` on `Nodup` `m`-tuples. -/
theorem halting_not_k_query_card (k m : ℕ) (hkm : 2 ^ k ≤ m) (B : ℕ → Bool) :
    ¬ComputableKQueryCard k m B haltBool :=
  not_k_query_card_of_not_computable haltBool_not_computable hkm B

/-! ## Section 4: Sharpness Theorems (`n` vs. `n + 1` and `2^k - 1` vs. `2^k`) -/

/-- **Sharpness of the `n` vs. `n + 1` Candidate Bound:** Every set `A : ℕ → Bool` (including
undecidable sets such as `haltBool`) admits a trivial computable enumerator returning `n + 1`
candidates `{0, …, n}` containing `cardA A xs` on every `n`-tuple `xs`. -/
theorem cardEnum_succ_trivial (n : ℕ) (A : ℕ → Bool) :
    ∃ enum : List ℕ → List ℕ,
      Computable enum ∧
      ∀ xs : List ℕ, xs.length = n → xs.Nodup →
        (enum xs).length = n + 1 ∧
        (∀ v ∈ enum xs, v ≤ n) ∧
        cardA A xs ∈ enum xs := by
  refine ⟨fun _ => List.range (n + 1), Computable.const (List.range (n + 1)), ?_⟩
  intro xs hlen _
  refine ⟨List.length_range, fun v hv => Nat.lt_succ_iff.mp (List.mem_range.mp hv), ?_⟩
  exact List.mem_range.mpr (Nat.lt_succ_of_le (hlen ▸ cardA_le_length A xs))

/-- Cardinality-threshold oracle for `A`: decodes a query `q = Nat.pair (encode xs) t` and answers
whether `t ≤ cardA A xs`. -/
def thresholdOracle (A : ℕ → Bool) (q : ℕ) : Bool :=
  match decode (α := List ℕ) q.unpair.1 with
  | none => false
  | some xs => decide (q.unpair.2 ≤ cardA A xs)

/-- Explicit `k`-step adaptive binary-search tree querying `thresholdOracle A` over the half-open
interval `[lo, lo + 2 ^ k)` to locate `cardA A xs`. -/
def binSearchTree (xs : List ℕ) : (k : ℕ) → ℕ → OracleQueryTree k
  | 0, lo => .leaf lo
  | k + 1, lo =>
    let mid := lo + 2 ^ k
    .query (Nat.pair (encode xs) mid) (binSearchTree xs k lo) (binSearchTree xs k mid)

/-- Correctness of `binSearchTree`: whenever `lo ≤ cardA A xs < lo + 2 ^ k`, evaluating
`binSearchTree xs k lo` against `thresholdOracle A` returns `cardA A xs` exactly. -/
theorem evalTree_binSearchTree (A : ℕ → Bool) (xs : List ℕ) :
    ∀ (k lo : ℕ), lo ≤ cardA A xs → cardA A xs < lo + 2 ^ k →
      evalTree (thresholdOracle A) (binSearchTree xs k lo) = cardA A xs
  | 0, lo, hlo, hhi => by
    simp only [binSearchTree, evalTree]
    omega
  | k + 1, lo, hlo, hhi => by
    simp only [binSearchTree, evalTree, thresholdOracle, Nat.unpair_pair, encodek,
      decide_eq_true_eq]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    split_ifs with hmid
    · exact evalTree_binSearchTree A xs k (lo + 2 ^ k) hmid (by omega)
    · exact evalTree_binSearchTree A xs k lo hlo (by omega)

/-- The code of `binSearchTree xs k lo` is computable in `(xs, lo)` for every fixed `k`. -/
theorem computable_encode_binSearchTree (k : ℕ) :
    Computable (fun p : List ℕ × ℕ => encodeTree (binSearchTree p.1 k p.2)) := by
  induction k with
  | zero =>
    exact (Computable.snd : Computable (Prod.snd : List ℕ × ℕ → ℕ)).of_eq fun _ => rfl
  | succ j ih =>
    have hfst : Computable (Prod.fst : List ℕ × ℕ → List ℕ) := Computable.fst
    have hsnd : Computable (Prod.snd : List ℕ × ℕ → ℕ) := Computable.snd
    have hmid : Computable (fun p : List ℕ × ℕ => p.2 + 2 ^ j) :=
      (computable_add hsnd (Computable.const (2 ^ j))).of_eq fun _ => rfl
    have hq : Computable (fun p : List ℕ × ℕ => Nat.pair (encode p.1) (p.2 + 2 ^ j)) :=
      (Primrec₂.natPair.to_comp.comp (Computable.encode.comp hfst) hmid).of_eq fun _ => rfl
    have hno : Computable (fun p : List ℕ × ℕ => encodeTree (binSearchTree p.1 j p.2)) := ih
    have hyes : Computable (fun p : List ℕ × ℕ =>
        encodeTree (binSearchTree p.1 j (p.2 + 2 ^ j))) :=
      (ih.comp (hfst.pair hmid)).of_eq fun _ => rfl
    have hsub : Computable (fun p : List ℕ × ℕ =>
        Nat.pair (encodeTree (binSearchTree p.1 j p.2))
          (encodeTree (binSearchTree p.1 j (p.2 + 2 ^ j)))) :=
      (Primrec₂.natPair.to_comp.comp hno hyes).of_eq fun _ => rfl
    exact (Primrec₂.natPair.to_comp.comp hq hsub).of_eq fun _ => rfl

/-- `fun xs => binSearchTree xs k 0` is computable as a map `List ℕ → OracleQueryTree k`. -/
theorem computable_binSearchTree (k : ℕ) :
    Computable (fun xs : List ℕ => binSearchTree xs k 0) :=
  computable_to_oracleQueryTree
    ((computable_encode_binSearchTree k).comp (Computable.id.pair (Computable.const 0)))

/-- **Sharpness of the `2 ^ k - 1` vs. `2 ^ k` Query Boundary:** For every `k ≥ 1` and every set
`A : ℕ → Bool` (including undecidable sets such as `haltBool`), `k` adaptive binary-search queries
to `thresholdOracle A` compute `cardA A` on every `(2 ^ k - 1)`-tuple. -/
theorem k_query_card_two_pow_minus_one_sharp (k : ℕ) (_hk : 1 ≤ k) (A : ℕ → Bool) :
    ComputableKQueryCard k (2 ^ k - 1) (thresholdOracle A) A := by
  refine ⟨fun xs => binSearchTree xs k 0, computable_binSearchTree k, ?_⟩
  intro xs hlen _
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hle : cardA A xs ≤ 2 ^ k - 1 := hlen ▸ cardA_le_length A xs
  exact evalTree_binSearchTree A xs k 0 (Nat.zero_le _) (by omega)

/-- **Razor-Sharp Beigel Query Dichotomy:** For every `k ≥ 1` and every non-computable set
`A : ℕ → Bool`, `cardA A` IS computable on `(2 ^ k - 1)`-tuples with `k` adaptive queries to an
appropriate oracle `B`, and is NOT computable on `(2 ^ k)`-tuples with `k` adaptive queries to ANY
oracle `B`. -/
theorem kummer92_beigel_sharp_dichotomy (k : ℕ) (hk : 1 ≤ k) {A : ℕ → Bool}
    (hNC : ¬Computable A) :
    (∃ B : ℕ → Bool, ComputableKQueryCard k (2 ^ k - 1) B A) ∧
    (∀ B : ℕ → Bool, ¬ComputableKQueryCard k (2 ^ k) B A) :=
  ⟨⟨thresholdOracle A, k_query_card_two_pow_minus_one_sharp k hk A⟩,
   fun B => not_k_query_card_of_not_computable hNC (le_refl (2 ^ k)) B⟩

/-- Explicit specialization of the razor-sharp `2 ^ k - 1` vs. `2 ^ k` dichotomy to the Halting
Problem `haltBool` for every `k ≥ 1`. -/
theorem halting_beigel_sharp_dichotomy (k : ℕ) (hk : 1 ≤ k) :
    (∃ B : ℕ → Bool, ComputableKQueryCard k (2 ^ k - 1) B haltBool) ∧
    (∀ B : ℕ → Bool, ¬ComputableKQueryCard k (2 ^ k) B haltBool) :=
  kummer92_beigel_sharp_dichotomy k hk haltBool_not_computable

/-! ## Section 5: Executable `decide` Witnesses (`n = 2`, `n = 3`, `k = 2`) -/

/-- Executable `decide` witness (`n = 2`): on the constant excluder `fun _ => 2`, the length-3
prefix `[true, false, false]` survives `exclTree`, while `[true, true, false]` is pruned because
the increasing pair `[0, 1]` realizes the forbidden cardinality `2`. -/
theorem decide_witness_exclTree_n2 :
    exclTree (fun _ => 2) 2 [true, false, false] = true ∧
    exclTree (fun _ => 2) 2 [true, true, false] = false := by
  decide

/-- Executable `decide` witness (`n = 3`): on the constant excluder `fun _ => 3`, the length-4
prefix `[true, true, false, false]` survives `exclTree`, while `[true, true, true, false]` is
pruned because `[0, 1, 2]` realizes the forbidden cardinality `3`, and `firstOmitted 3 [0, 1, 3] = 2`. -/
theorem decide_witness_exclTree_n3 :
    exclTree (fun _ => 3) 3 [true, true, false, false] = true ∧
    exclTree (fun _ => 3) 3 [true, true, true, false] = false ∧
    firstOmitted 3 [0, 1, 3] = 2 := by
  decide

/-- Executable `decide` witness (`k = 2`, sharp `2^2 - 1 = 3` vs. `2^2 = 4` boundary): for
`A := fun x => decide (x = 0 ∨ x = 2)` on the 3-tuple `[0, 1, 2]`, the depth-2 binary-search tree
`t` querying thresholds `{1, 2, 3}` has exactly `4 = 2^2` leaves `[0, 1, 2, 3]` and evaluates to
`cardA A [0, 1, 2] = 2`. -/
theorem decide_witness_binSearch_k2 :
    let A : ℕ → Bool := fun x => decide (x = 0 ∨ x = 2)
    let t : OracleQueryTree 2 :=
      .query 2 (.query 1 (.leaf 0) (.leaf 1)) (.query 3 (.leaf 2) (.leaf 3))
    leaves t = [0, 1, 2, 3] ∧
    (leaves t).length = 4 ∧
    evalTree (fun q => decide (q ≤ cardA A [0, 1, 2])) t = 2 ∧
    cardA A [0, 1, 2] = 2 := by
  decide

/-- Exact kernel-checked evaluation of `binSearchTree [0, 1, 2] 2 0` against `thresholdOracle A`
for `A := fun x => decide (x = 0 ∨ x = 2)`. -/
theorem witness_binSearchTree_k2 :
    let A : ℕ → Bool := fun x => decide (x = 0 ∨ x = 2)
    leaves (binSearchTree [0, 1, 2] 2 0) = [0, 1, 2, 3] ∧
    evalTree (thresholdOracle A) (binSearchTree [0, 1, 2] 2 0) = 2 := by
  refine ⟨by decide, ?_⟩
  have hc : cardA (fun x => decide (x = 0 ∨ x = 2)) [0, 1, 2] = 2 := by decide
  rw [evalTree_binSearchTree _ _ 2 0 (Nat.zero_le _) (by omega), hc]

end PNP.Kummer92BoundedQueryAndSharpnessTheorem

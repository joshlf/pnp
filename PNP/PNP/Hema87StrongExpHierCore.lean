/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OracleCircuit
import PNP.OracleComplexityClasses
import PNP.ConstructiveKarpLipton
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hemachandra (1987) Strong Exponential Hierarchy Core

This module establishes the concrete computational and combinatorial foundation for Lane A.
Hemachandra, *"The Strong Exponential Hierarchy Collapses"*, *Proceedings of the 2nd Annual
Structure in Complexity Theory Conference* (1987), `doi:10.1109/psct.1987.10319270` (journal
*J. Comput. System Sci.* **39**(3):299–322, December 1989).

## Main Contents

1. **Canonical Binary `Nat` Codec, Shortlex Order, and Pair-Encoded Word Lists (Section 1):**
   - Least-significant-bit-first `natToBits` / `bitsToNat` with exact round-trip and length bounds
     (`bitsToNat_natToBits`, `natToBits_length_le`, `bitsToNat_replicate_true`).
   - Strict length-lexicographic word order `wordLt` (irreflexive, transitive, total), yielding
     strictly increasing `Nodup` certification (`wordLt_sorted_nodup`) and sorting of arbitrary
     duplicate-free lists (`exists_sorted_wordLt`).
   - Self-delimiting list encoding `encodeWordList` built on `OracleComplexityClasses.pairWord`.
2. **Concrete Countable Clocked Oracle Programs and Adaptive Query Trees (Section 2):**
   - `OracleProg`: a countable, executable, explicitly step-costed oracle-program AST (`DecidableEq`,
     `Repr`) with total evaluator `runProg` tracking output word, step count, and exact query trace.
   - Fundamental resource invariants (`runProg_steps_pos`, `runProg_val_length_le`,
     `runProg_query_length_le`, `runProg_queryCount_le`, `runProg_oracleFree_eq`,
     `runProg_oracle_congr`).
   - Explicit adaptive decision trees `OracleQueryTree` with depth and max-query-length bounds,
     plus exact compilation `buildQueryTree` from bounded-query `OracleProg` executions.
   - Syntactic oracle inlining `inlineOracle` proving `P^{P^A} ⊆ P^A` and `NP^{P^A} ⊆ NP^A`.
3. **Concrete Complexity Classes `E`, `NE`, `P^A`, `P^A_{||}`, `NP^A`, and `SEH` (Section 3):**
   - Concrete exponential deterministic (`ConcreteE`) and nondeterministic (`ConcreteNE`) classes,
     polynomial-time adaptive (`InPOracle`, `InPOracleBounded`), parallel (`InPParallelOracle`),
     and nondeterministic (`InNPOracle`) oracle classes, plus a diagonalization proof of
     non-vacuity (`concreteE_non_vacuous`).
   - Concrete Strong Exponential Hierarchy `SEH 0 = E`, `SEH 1 = NE`, `SEH 2 = P^{NE}`,
     `SEH 3 = NP^{NE}`, `SEH (k + 4) = NP^{SEH (k + 3)}`, and `InSEH := ⋃ k, SEH k`.
   - Unconditional structural inclusions (`NE ⊆ P^{NE} ⊆ NP^{NE} ⊆ SEH_k ⊆ SEH_{k+1}`),
     complement closure (`p_ne_compl_closed`), disjoint-union closure (`concreteNE_disjointUnion`),
     and `SEH 3 = NP^{SEH 2}` (`seh_three_eq_np_p_ne`).
4. **Exact Census Function and Census-Table Characterization (Section 4):**
   - `oracleCensus A m := |{ y | |y| ≤ m ∧ A y = true }|` bounded by `2 ^ (m + 1) - 1 < 2 ^ (m + 1)`
     (`oracleCensus_lt_two_pow`, `oracleCensus_le_two_pow`).
   - Exact Census-Table Characterization Lemma (`census_table_characterization`): for any subset
     `T ⊆ oracleYesFinset A m`, `T.card = oracleCensus A m ↔ T = oracleYesFinset A m`, eliminating
     all negative oracle queries once the exact census is certified (`census_table_decides_all_queries`).
-/

set_option autoImplicit false

namespace PNP.Hema87

open PNP.OracleCircuit (Word)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord
  unpairWord_sound pairWord_injective)
open PNP.ConstructiveKarpLipton (emptyOracle wordsOfLen wordsUpTo wordsOfLen_nodup
  mem_wordsOfLen_iff mem_wordsUpTo_iff wordsUpTo_length_succ wordsUpTo_length_lt)

/-! ## Section 1: Binary `Nat` Codec, Shortlex Order, and Pair-Encoded Word Lists -/

/-- Decodes the Boolean truth value of a word by reading its leading bit (`false` on empty). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool` recovers the bit of any singleton word `[b]`. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- Canonical LSB-first binary representation of a natural number (`0 ↦ []`, no trailing `false`). -/
def natToBits : Nat → Word
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)

/-- Evaluates an LSB-first bit string as a natural number. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `bitsToNat` is a left inverse to `natToBits`. -/
@[simp] theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToBits, bitsToNat]
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      simp only [natToBits, bitsToNat, ih _ hdiv]
      rcases Nat.mod_two_eq_zero_or_one (m + 1) with hmod | hmod <;> simp [hmod] <;> omega

/-- Every bit string `w` decodes to a natural number strictly smaller than `2 ^ w.length`. -/
theorem bitsToNat_lt_two_pow (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- If `n < 2 ^ m`, then `natToBits n` has length at most `m`. -/
theorem natToBits_length_le {n m : Nat} (h : n < 2 ^ m) : (natToBits n).length ≤ m := by
  induction m generalizing n with
  | zero =>
    have h0 : n = 0 := by simpa using h
    subst h0; simp [natToBits]
  | succ m ih =>
    cases n with
    | zero => simp [natToBits]
    | succ k =>
      simp only [natToBits, List.length_cons]
      have hdiv : (k + 1) / 2 < 2 ^ m := by
        rw [Nat.pow_succ] at h
        omega
      exact Nat.succ_le_succ (ih hdiv)

/-- All-`true` word of length `k` decodes to `2 ^ k - 1`. -/
@[simp] theorem bitsToNat_replicate_true (k : Nat) :
    bitsToNat (List.replicate k true) = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, bitsToNat, ↓reduceIte, ih, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Canonical binary representation of `2 ^ k - 1` is `List.replicate k true`. -/
theorem natToBits_two_pow_sub_one (k : Nat) :
    natToBits (2 ^ k - 1) = List.replicate k true := by
  induction k with
  | zero => simp [natToBits]
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hval : 2 ^ (k + 1) - 1 = (2 ^ (k + 1) - 2) + 1 := by
      rw [Nat.pow_succ]; omega
    have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by
      rw [Nat.pow_succ]; omega
    have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
      rw [Nat.pow_succ]; omega
    rw [hval, natToBits]
    simp only [← hval, hmod, beq_self_eq_true, hdiv, ih, List.replicate_succ]

/-- `(natToBits (bitsToNat w + 1)).length ≤ w.length + 1`. -/
theorem natToBits_inc_length_le (w : Word) :
    (natToBits (bitsToNat w + 1)).length ≤ w.length + 1 := by
  apply natToBits_length_le
  have hlt := bitsToNat_lt_two_pow w
  rw [Nat.pow_succ]
  have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  omega

/-- `(natToBits (bitsToNat w - 1)).length ≤ w.length`. -/
theorem natToBits_dec_length_le (w : Word) :
    (natToBits (bitsToNat w - 1)).length ≤ w.length := by
  apply natToBits_length_le
  have hlt := bitsToNat_lt_two_pow w
  omega

/-- Upper midpoint `(bitsToNat u + bitsToNat v + 1) / 2` has bit-length at most `max |u| |v|`. -/
theorem natToBits_midUp_length_le (u v : Word) :
    (natToBits ((bitsToNat u + bitsToNat v + 1) / 2)).length ≤ max u.length v.length := by
  apply natToBits_length_le
  have hu : bitsToNat u < 2 ^ max u.length v.length :=
    Nat.lt_of_lt_of_le (bitsToNat_lt_two_pow u) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
  have hv : bitsToNat v < 2 ^ max u.length v.length :=
    Nat.lt_of_lt_of_le (bitsToNat_lt_two_pow v) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  omega

/-- Strict lexicographic order on equal-length bit strings (`false < true`). -/
def lexLt : Word → Word → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then lexLt as bs else (!a && b)

/-- Strict shortlex (length-lexicographic) total order on `Word`. -/
def wordLt (u v : Word) : Bool :=
  if u.length == v.length then lexLt u v else decide (u.length < v.length)

private theorem lexLt_irrefl (u : Word) : lexLt u u = false := by
  induction u with
  | nil => rfl
  | cons a as ih => simp [lexLt, ih]

private theorem lexLt_trans {u v w : Word} (h1 : lexLt u v = true) (h2 : lexLt v w = true) :
    lexLt u w = true := by
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => simp [lexLt] at h1
    | cons _ _ =>
      cases w with
      | nil => simp [lexLt] at h2
      | cons _ _ => rfl
  | cons a as ih =>
    cases v with
    | nil => simp [lexLt] at h1
    | cons b bs =>
      cases w with
      | nil => simp [lexLt] at h2
      | cons c cs =>
        cases a <;> cases b <;> cases c <;> simp [lexLt] at h1 h2 ⊢
        · exact ih h1 h2
        · exact ih h1 h2

private theorem lexLt_trichotomy (u v : Word) :
    u = v ∨ lexLt u v = true ∨ lexLt v u = true := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inl rfl
    | cons _ _ => exact Or.inr (Or.inl rfl)
  | cons a as ih =>
    cases v with
    | nil => exact Or.inr (Or.inr rfl)
    | cons b bs =>
      cases a <;> cases b
      · rcases ih bs with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simpa [lexLt] using h))
        · exact Or.inr (Or.inr (by simpa [lexLt] using h))
      · exact Or.inr (Or.inl (by simp [lexLt]))
      · exact Or.inr (Or.inr (by simp [lexLt]))
      · rcases ih bs with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simpa [lexLt] using h))
        · exact Or.inr (Or.inr (by simpa [lexLt] using h))

/-- `wordLt` is irreflexive. -/
theorem wordLt_irrefl (u : Word) : wordLt u u = false := by
  simp [wordLt, lexLt_irrefl]

/-- `wordLt` is transitive. -/
theorem wordLt_trans {u v w : Word} (h1 : wordLt u v = true) (h2 : wordLt v w = true) :
    wordLt u w = true := by
  unfold wordLt at h1 h2 ⊢
  by_cases huv : u.length = v.length
  · by_cases hvw : v.length = w.length
    · have huw : u.length = w.length := huv.trans hvw
      simp only [huv, hvw, beq_self_eq_true, ↓reduceIte] at h1 h2 ⊢
      exact lexLt_trans h1 h2
    · have huw : u.length ≠ w.length := fun h => hvw (huv.symm.trans h)
      simp only [huv, beq_self_eq_true, ↓reduceIte] at h1
      simp only [beq_iff_eq, hvw, ↓reduceIte, decide_eq_true_eq] at h2
      simp only [beq_iff_eq, huw, ↓reduceIte, decide_eq_true_eq]
      omega
  · by_cases hvw : v.length = w.length
    · have huw : u.length ≠ w.length := fun h => huv (h.trans hvw.symm)
      simp only [beq_iff_eq, huv, ↓reduceIte, decide_eq_true_eq] at h1
      simp only [beq_iff_eq, huw, ↓reduceIte, decide_eq_true_eq]
      omega
    · simp only [beq_iff_eq, huv, ↓reduceIte, decide_eq_true_eq] at h1
      simp only [beq_iff_eq, hvw, ↓reduceIte, decide_eq_true_eq] at h2
      have huw : u.length ≠ w.length := by omega
      simp only [beq_iff_eq, huw, ↓reduceIte, decide_eq_true_eq]
      omega

/-- `wordLt` satisfies strict trichotomy on `Word`. -/
theorem wordLt_trichotomy (u v : Word) :
    u = v ∨ wordLt u v = true ∨ wordLt v u = true := by
  by_cases hlen : u.length = v.length
  · rcases lexLt_trichotomy u v with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by simp [wordLt, hlen, h]))
    · exact Or.inr (Or.inr (by simp [wordLt, hlen, h]))
  · rcases Nat.lt_or_gt_of_ne hlen with h | h
    · exact Or.inr (Or.inl (by simp [wordLt, hlen, h]))
    · exact Or.inr (Or.inr (by simp [wordLt, Ne.symm hlen, h]))

/-- Any list strictly increasing under `wordLt` has no duplicates. -/
theorem wordLt_sorted_nodup {L : List Word}
    (h : L.Pairwise (fun a b => wordLt a b = true)) : L.Nodup :=
  h.imp (fun {a b} hab heq => by subst heq; rw [wordLt_irrefl] at hab; cases hab)

/-- Adjacent strict `wordLt` ordering implies full `Pairwise` strict ordering. -/
def isWordLtChain : List Word → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => wordLt a b = true ∧ isWordLtChain (b :: rest)

/-- Adjacent `wordLt` chain upgrades to `List.Pairwise` via transitivity. -/
theorem isWordLtChain_pairwise :
    ∀ {L : List Word}, isWordLtChain L → L.Pairwise (fun a b => wordLt a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    have ih := isWordLtChain_pairwise hrest
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hab
    · exact wordLt_trans hab ((List.pairwise_cons.mp ih).1 x hmem)

/-- Inserts a fresh word `x` into a strictly `wordLt`-increasing list preserving strict order. -/
def insertWordLt (x : Word) : List Word → List Word
  | [] => [x]
  | y :: ys => if wordLt x y then x :: y :: ys else y :: insertWordLt x ys

private theorem mem_insertWordLt {x z : Word} {ys : List Word} :
    z ∈ insertWordLt x ys ↔ z = x ∨ z ∈ ys := by
  induction ys with
  | nil => simp [insertWordLt]
  | cons y ys ih =>
    unfold insertWordLt
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]
      tauto

private theorem length_insertWordLt (x : Word) (ys : List Word) :
    (insertWordLt x ys).length = ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertWordLt
    split_ifs <;> simp [ih]

private theorem insertWordLt_pairwise {x : Word} {ys : List Word}
    (hnot : x ∉ ys) (hp : ys.Pairwise (fun a b => wordLt a b = true)) :
    (insertWordLt x ys).Pairwise (fun a b => wordLt a b = true) := by
  induction ys with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    have hxy : x ≠ y := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : x ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
    obtain ⟨hy_all, hys_p⟩ := List.pairwise_cons.mp hp
    unfold insertWordLt
    split_ifs with hlt
    · refine List.Pairwise.cons ?_ hp
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hlt
      · exact wordLt_trans hlt (hy_all z hz')
    · have hyx : wordLt y x = true := by
        rcases wordLt_trichotomy x y with heq | h1 | h2
        · exact absurd heq hxy
        · exact absurd h1 hlt
        · exact h2
      refine List.Pairwise.cons ?_ (ih hnot' hys_p)
      intro z hz
      rcases mem_insertWordLt.mp hz with rfl | hz'
      · exact hyx
      · exact hy_all z hz'

/-- Every duplicate-free list of words can be sorted into a strictly `wordLt`-increasing list
with the exact same elements and length. -/
theorem exists_sorted_wordLt (L : List Word) (hnd : L.Nodup) :
    ∃ S : List Word, S.Pairwise (fun a b => wordLt a b = true) ∧
      S.length = L.length ∧ ∀ w : Word, w ∈ S ↔ w ∈ L := by
  induction L with
  | nil => exact ⟨[], List.Pairwise.nil, rfl, fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    obtain ⟨S, hSp, hSlen, hSmem⟩ := ih hxs
    refine ⟨insertWordLt x S, insertWordLt_pairwise (fun h => hx ((hSmem x).mp h)) hSp,
      by rw [length_insertWordLt, hSlen, List.length_cons], fun w => ?_⟩
    rw [mem_insertWordLt, hSmem, List.mem_cons]

/-- Self-delimiting encoding of a list of words via right-nested `pairWord`. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- Every word list has length at most the bit-length of its `encodeWordList` encoding. -/
theorem length_le_encodeWordList (ws : List Word) : ws.length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => exact Nat.le_refl 0
  | cons w ws ih =>
    simp only [encodeWordList, pairWord_length, List.length_cons]
    omega

/-- Uniform element length bound `B` bounds `(encodeWordList ws).length ≤ ws.length * (2 * B + 1)`. -/
theorem encodeWordList_length_le {ws : List Word} {B : Nat} (hB : ∀ w ∈ ws, w.length ≤ B) :
    (encodeWordList ws).length ≤ ws.length * (2 * B + 1) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
    have hw : w.length ≤ B := hB w (List.mem_cons_self ..)
    have hws := ih (fun u hu => hB u (List.mem_cons_of_mem w hu))
    simp only [encodeWordList, pairWord_length, List.length_cons]
    calc 2 * w.length + (encodeWordList ws).length + 1
        ≤ 2 * B + ws.length * (2 * B + 1) + 1 := by omega
      _ = (ws.length + 1) * (2 * B + 1) := by ring

/-- `encodeWordList ws` is empty iff `ws` is empty. -/
theorem encodeWordList_eq_nil_iff (ws : List Word) : encodeWordList ws = [] ↔ ws = [] := by
  cases ws with
  | nil => simp [encodeWordList]
  | cons w ws =>
    simp only [encodeWordList, List.cons_ne_nil, iff_false]
    intro h
    have hlen := congrArg List.length h
    simp [pairWord_length] at hlen

/-- `unpairWord` peels off the head and encoded tail of any non-empty `encodeWordList`. -/
@[simp] theorem unpairWord_encodeWordList_cons (w : Word) (ws : List Word) :
    unpairWord (encodeWordList (w :: ws)) = some (w, encodeWordList ws) :=
  unpairWord_pairWord w (encodeWordList ws)

/-! ## Section 2: Concrete Countable Clocked Oracle Programs & Adaptive Query Trees -/

/-- Concrete countable syntax of structured, explicitly step-costed oracle programs operating on
binary words `Word = List Bool`. No function-typed payloads appear in any constructor, so
`OracleProg` is genuinely countable (`encodeProg_injective`) and executable in the kernel. -/
inductive OracleProg : Type
  -- Emit constant bit string `w`.
  | const (w : Word)
  -- Return the current input word.
  | id
  -- Prepend bit `b` to the output of `p`.
  | cons (b : Bool) (p : OracleProg)
  -- Test whether `p` outputs `[]` (`[true]` if empty, `[false]` otherwise).
  | isNil (p : OracleProg)
  -- Return `[head]` of `p`'s output (default `false`).
  | head (p : OracleProg)
  -- Drop the leading bit of `p`'s output.
  | tail (p : OracleProg)
  -- Return unary `1^{|vp|}` (`List.replicate vp.length true`).
  | lenUnary (p : OracleProg)
  -- Concatenate the outputs of `p` and `q`.
  | append (p q : OracleProg)
  -- Self-delimiting pairing `pairWord vp vq`.
  | pair (p q : OracleProg)
  -- First projection of `unpairWord vp` (`[]` if malformed).
  | fst (p : OracleProg)
  -- Second projection of `unpairWord vp` (`[]` if malformed).
  | snd (p : OracleProg)
  -- Test whether `unpairWord vp` succeeds (`[true]` / `[false]`).
  | isPair (p : OracleProg)
  -- Exact word equality `[vp == vq]`.
  | eqWord (p q : OracleProg)
  -- Strict shortlex comparison `[wordLt vp vq]`.
  | ltWord (p q : OracleProg)
  -- Length comparison `[vp.length ≤ vq.length]`.
  | lenLe (p q : OracleProg)
  -- Boolean negation `[!(wordToBool vp)]`.
  | notB (p : OracleProg)
  -- Boolean conjunction `[wordToBool vp && wordToBool vq]`.
  | andB (p q : OracleProg)
  -- Binary successor `natToBits (bitsToNat vp + 1)`.
  | binInc (p : OracleProg)
  -- Binary predecessor `natToBits (bitsToNat vp - 1)`.
  | binDec (p : OracleProg)
  -- Binary upper midpoint `natToBits ((bitsToNat vp + bitsToNat vq + 1) / 2)`.
  | binMidUp (p q : OracleProg)
  -- Linear-time exponential length check `[|vtarget| ≤ 2 ^ (c * |vbase| + c)]`.
  | lenLeExp (c : Nat) (base target : OracleProg)
  -- Sequential composition `g (f x)`.
  | comp (g f : OracleProg)
  -- Lazy conditional branch on `wordToBool (cond x)`.
  | ite (cond t e : OracleProg)
  -- Bounded loop: run `step` on `pairWord x acc` exactly `|(bound x)|` times starting at `init x`.
  | iter (bound init step : OracleProg)
  -- Query the oracle on `arg x`, returning `[A (arg x)]`.
  | query (arg : OracleProg)
  deriving DecidableEq, Repr

/-- Boolean predicate certifying that an `OracleProg` contains zero `.query` nodes. -/
def OracleProg.isOracleFree : OracleProg → Bool
  | .const _ => true
  | .id => true
  | .cons _ p => p.isOracleFree
  | .isNil p => p.isOracleFree
  | .head p => p.isOracleFree
  | .tail p => p.isOracleFree
  | .lenUnary p => p.isOracleFree
  | .append p q => p.isOracleFree && q.isOracleFree
  | .pair p q => p.isOracleFree && q.isOracleFree
  | .fst p => p.isOracleFree
  | .snd p => p.isOracleFree
  | .isPair p => p.isOracleFree
  | .eqWord p q => p.isOracleFree && q.isOracleFree
  | .ltWord p q => p.isOracleFree && q.isOracleFree
  | .lenLe p q => p.isOracleFree && q.isOracleFree
  | .notB p => p.isOracleFree
  | .andB p q => p.isOracleFree && q.isOracleFree
  | .binInc p => p.isOracleFree
  | .binDec p => p.isOracleFree
  | .binMidUp p q => p.isOracleFree && q.isOracleFree
  | .lenLeExp _ p q => p.isOracleFree && q.isOracleFree
  | .comp g f => g.isOracleFree && f.isOracleFree
  | .ite c t e => c.isOracleFree && t.isOracleFree && e.isOracleFree
  | .iter b i s => b.isOracleFree && i.isOracleFree && s.isOracleFree
  | .query _ => false

/-- Complete execution record of an `OracleProg`: output word, explicit step count, and ordered
list of oracle queries issued during evaluation. -/
structure ProgResult where
  -- Output bit string.
  val : Word
  -- Total step count charged across all subcomputations.
  steps : Nat
  -- Exact list of oracle queries issued during execution.
  queries : List Word
  deriving DecidableEq, Repr

/-- Total number of oracle queries issued in a `ProgResult`. -/
def ProgResult.queryCount (r : ProgResult) : Nat := r.queries.length

/-- Maximum bit-length of any oracle query in a `ProgResult` (`0` if no queries). -/
def ProgResult.maxQueryLen (r : ProgResult) : Nat :=
  r.queries.foldl (fun m q => max m q.length) 0

private theorem foldl_max_le {qs : List Word} {init B : Nat}
    (hi : init ≤ B) (hq : ∀ q ∈ qs, q.length ≤ B) :
    qs.foldl (fun m q => max m q.length) init ≤ B := by
  induction qs generalizing init with
  | nil => exact hi
  | cons q qs ih =>
    simp only [List.foldl_cons]
    exact ih (max_le hi (hq q (List.mem_cons_self ..)))
      (fun u hu => hq u (List.mem_cons_of_mem q hu))

private theorem le_foldl_max {qs : List Word} {init : Nat} :
    init ≤ qs.foldl (fun m q => max m q.length) init := by
  induction qs generalizing init with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) ih

/-- Every query `q ∈ r.queries` has length at most `r.maxQueryLen`. -/
theorem mem_queries_length_le_maxQueryLen {r : ProgResult} {q : Word} (hq : q ∈ r.queries) :
    q.length ≤ r.maxQueryLen := by
  unfold ProgResult.maxQueryLen
  have haux : ∀ (qs : List Word) (init : Nat), q ∈ qs →
      q.length ≤ qs.foldl (fun m u => max m u.length) init := by
    intro qs
    induction qs with
    | nil => intro _ h; cases h
    | cons u us ih =>
      intro init hm
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) le_foldl_max
      · exact ih (max init u.length) hmem
  exact haux r.queries 0 hq

/-- Characterization of `r.maxQueryLen ≤ B`: every issued query has length at most `B`. -/
theorem maxQueryLen_le_iff {r : ProgResult} {B : Nat} :
    r.maxQueryLen ≤ B ↔ ∀ q ∈ r.queries, q.length ≤ B :=
  ⟨fun h _ hq => Nat.le_trans (mem_queries_length_le_maxQueryLen hq) h,
   fun h => foldl_max_le (Nat.zero_le B) h⟩

/-- Bounded loop helper iterating `f` on `pairWord x acc.val` for `n` steps, charging
`2 * x.length + 1` per iteration to account for forming `pairWord x acc.val`. -/
def runRepeat (f : Word → ProgResult) (x : Word) : Nat → ProgResult → ProgResult
  | 0, acc => acc
  | n + 1, acc =>
      let r := f (pairWord x acc.val)
      runRepeat f x n
        { val := r.val
          steps := acc.steps + r.steps + 2 * x.length + 1
          queries := acc.queries ++ r.queries }

/-- Total, explicitly step-costed evaluator for `OracleProg` relative to oracle `A`. -/
def runProg (A : Word → Bool) : OracleProg → Word → ProgResult
  | .const w, _ => ⟨w, w.length + 1, []⟩
  | .id, x => ⟨x, 1, []⟩
  | .cons b p, x =>
      let rp := runProg A p x
      ⟨b :: rp.val, rp.steps + 1, rp.queries⟩
  | .isNil p, x =>
      let rp := runProg A p x
      ⟨[rp.val.isEmpty], rp.steps + 1, rp.queries⟩
  | .head p, x =>
      let rp := runProg A p x
      ⟨[rp.val.headD false], rp.steps + 1, rp.queries⟩
  | .tail p, x =>
      let rp := runProg A p x
      ⟨rp.val.tail, rp.steps + 1, rp.queries⟩
  | .lenUnary p, x =>
      let rp := runProg A p x
      ⟨List.replicate rp.val.length true, rp.steps + rp.val.length + 1, rp.queries⟩
  | .append p q, x =>
      let rp := runProg A p x
      let rq := runProg A q x
      ⟨rp.val ++ rq.val, rp.steps + rq.steps + rp.val.length + rq.val.length + 1,
        rp.queries ++ rq.queries⟩
  | .pair p q, x =>
      let rp := runProg A p x
      let rq := runProg A q x
      ⟨pairWord rp.val rq.val, rp.steps + rq.steps + 2 * rp.val.length + rq.val.length + 2,
        rp.queries ++ rq.queries⟩
  | .fst p, x =>
      let rp := runProg A p x
      let out := match unpairWord rp.val with | some (a, _) => a | none => []
      ⟨out, rp.steps + rp.val.length + 1, rp.queries⟩
  | .snd p, x =>
      let rp := runProg A p x
      let out := match unpairWord rp.val with | some (_, b) => b | none => []
      ⟨out, rp.steps + rp.val.length + 1, rp.queries⟩
  | .isPair p, x =>
      let rp := runProg A p x
      ⟨[(unpairWord rp.val).isSome], rp.steps + rp.val.length + 1, rp.queries⟩
  | .eqWord p q, x =>
      let rp := runProg A p x
      let rq := runProg A q x
      ⟨[rp.val == rq.val], rp.steps + rq.steps + rp.val.length + rq.val.length + 1,
        rp.queries ++ rq.queries⟩
  | .ltWord p q, x =>
      let rp := runProg A p x
      let rq := runProg A q x
      ⟨[wordLt rp.val rq.val], rp.steps + rq.steps + rp.val.length + rq.val.length + 1,
        rp.queries ++ rq.queries⟩
  | .lenLe p q, x =>
      let rp := runProg A p x
      let rq := runProg A q x
      ⟨[decide (rp.val.length ≤ rq.val.length)],
        rp.steps + rq.steps + rp.val.length + rq.val.length + 1,
        rp.queries ++ rq.queries⟩
  | .notB p, x =>
      let rp := runProg A p x
      ⟨[!(wordToBool rp.val)], rp.steps + 1, rp.queries⟩
  | .andB p q, x =>
      let rp := runProg A p x
      let rq := runProg A q x
      ⟨[wordToBool rp.val && wordToBool rq.val], rp.steps + rq.steps + 1,
        rp.queries ++ rq.queries⟩
  | .binInc p, x =>
      let rp := runProg A p x
      ⟨natToBits (bitsToNat rp.val + 1), rp.steps + rp.val.length + 1, rp.queries⟩
  | .binDec p, x =>
      let rp := runProg A p x
      ⟨natToBits (bitsToNat rp.val - 1), rp.steps + rp.val.length + 1, rp.queries⟩
  | .binMidUp p q, x =>
      let rp := runProg A p x
      let rq := runProg A q x
      ⟨natToBits ((bitsToNat rp.val + bitsToNat rq.val + 1) / 2),
        rp.steps + rq.steps + rp.val.length + rq.val.length + 1,
        rp.queries ++ rq.queries⟩
  | .lenLeExp c base target, x =>
      let rb := runProg A base x
      let rt := runProg A target x
      ⟨[decide (rt.val.length ≤ 2 ^ (c * rb.val.length + c))],
        rb.steps + rt.steps + rb.val.length + rt.val.length + 1,
        rb.queries ++ rt.queries⟩
  | .comp g f, x =>
      let rf := runProg A f x
      let rg := runProg A g rf.val
      ⟨rg.val, rf.steps + rg.steps + 1, rf.queries ++ rg.queries⟩
  | .ite c t e, x =>
      let rc := runProg A c x
      if wordToBool rc.val then
        let rt := runProg A t x
        ⟨rt.val, rc.steps + rt.steps + 1, rc.queries ++ rt.queries⟩
      else
        let re := runProg A e x
        ⟨re.val, rc.steps + re.steps + 1, rc.queries ++ re.queries⟩
  | .iter bound init step, x =>
      let rb := runProg A bound x
      let ri := runProg A init x
      let initAcc : ProgResult :=
        ⟨ri.val, rb.steps + ri.steps + 1, rb.queries ++ ri.queries⟩
      runRepeat (runProg A step) x rb.val.length initAcc
  | .query arg, x =>
      let rarg := runProg A arg x
      ⟨[A rarg.val], rarg.steps + rarg.val.length + 1, rarg.queries ++ [rarg.val]⟩

private theorem runRepeat_steps_ge (f : Word → ProgResult) (x : Word) (n : Nat) (acc : ProgResult) :
    acc.steps ≤ (runRepeat f x n acc).steps := by
  induction n generalizing acc with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [runRepeat]
    have hstep : acc.steps ≤
        (ProgResult.mk (f (pairWord x acc.val)).val
          (acc.steps + (f (pairWord x acc.val)).steps + 2 * x.length + 1)
          (acc.queries ++ (f (pairWord x acc.val)).queries)).steps := by
      dsimp only; omega
    exact Nat.le_trans hstep (ih _)

/-- Every `OracleProg` execution takes at least `1` step. -/
theorem runProg_steps_pos (A : Word → Bool) (p : OracleProg) (x : Word) :
    1 ≤ (runProg A p x).steps := by
  cases p <;> simp only [runProg]
  all_goals try omega
  · split_ifs <;> (dsimp only; omega)
  · exact Nat.le_trans (by dsimp only; omega) (runRepeat_steps_ge _ _ _ _)

private theorem unpairWord_fst_len_le {w a b : Word} (h : unpairWord w = some (a, b)) :
    a.length ≤ w.length := by
  have heq := unpairWord_sound h
  have hlen := congrArg List.length heq
  simp only [pairWord_length] at hlen
  omega

private theorem unpairWord_snd_len_le {w a b : Word} (h : unpairWord w = some (a, b)) :
    b.length ≤ w.length := by
  have heq := unpairWord_sound h
  have hlen := congrArg List.length heq
  simp only [pairWord_length] at hlen
  omega

/-- Output length never exceeds input length plus total steps charged. -/
theorem runProg_val_length_le (A : Word → Bool) (p : OracleProg) (x : Word) :
    (runProg A p x).val.length ≤ x.length + (runProg A p x).steps := by
  induction p generalizing x with
  | const w => simp [runProg]; omega
  | id => simp [runProg]
  | cons b p ih =>
    have h := ih x
    simp only [runProg, List.length_cons]
    omega
  | isNil p _ => simp [runProg]; omega
  | head p _ => simp [runProg]; omega
  | tail p ih =>
    have h := ih x
    have ht : (runProg A p x).val.tail.length ≤ (runProg A p x).val.length := by
      cases (runProg A p x).val <;> simp
    simp only [runProg]
    omega
  | lenUnary p _ => simp [runProg]; omega
  | append p q _ _ => simp [runProg]; omega
  | pair p q _ _ => simp [runProg, pairWord_length]; omega
  | fst p ih =>
    have h := ih x
    simp only [runProg]
    cases hu : unpairWord (runProg A p x).val with
    | none => simp
    | some ab =>
      have hl := unpairWord_fst_len_le hu
      simp only []
      omega
  | snd p ih =>
    have h := ih x
    simp only [runProg]
    cases hu : unpairWord (runProg A p x).val with
    | none => simp
    | some ab =>
      have hl := unpairWord_snd_len_le hu
      simp only []
      omega
  | isPair p _ => simp [runProg]; omega
  | eqWord p q _ _ => simp [runProg]; omega
  | ltWord p q _ _ => simp [runProg]; omega
  | lenLe p q _ _ => simp [runProg]; omega
  | notB p _ => simp [runProg]; omega
  | andB p q _ _ => simp [runProg]; omega
  | binInc p _ =>
    have h := natToBits_inc_length_le (runProg A p x).val
    simp only [runProg]
    omega
  | binDec p _ =>
    have h := natToBits_dec_length_le (runProg A p x).val
    simp only [runProg]
    omega
  | binMidUp p q _ _ =>
    have h := natToBits_midUp_length_le (runProg A p x).val (runProg A q x).val
    simp only [runProg]
    omega
  | lenLeExp c b t _ _ => simp [runProg]; omega
  | comp g f ihg ihf =>
    have hf := ihf x
    have hg := ihg (runProg A f x).val
    simp only [runProg]
    omega
  | ite c t e _ iht ihe =>
    simp only [runProg]
    split_ifs
    · have ht := iht x; dsimp only; omega
    · have he := ihe x; dsimp only; omega
  | iter b i s _ ihi ihs =>
    simp only [runProg]
    have hinv : ∀ (n : Nat) (acc : ProgResult),
        acc.val.length ≤ x.length + acc.steps →
        (runRepeat (runProg A s) x n acc).val.length ≤
          x.length + (runRepeat (runProg A s) x n acc).steps := by
      intro n
      induction n with
      | zero => intro acc hacc; exact hacc
      | succ n ihn =>
        intro acc hacc
        simp only [runRepeat]
        apply ihn
        have hs := ihs (pairWord x acc.val)
        simp only [pairWord_length] at hs
        dsimp only; omega
    apply hinv
    have hi := ihi x
    dsimp only; omega
  | query arg _ => simp [runProg]; omega

/-- Every oracle query issued during `runProg A p x` has length strictly less than (hence at most)
`(runProg A p x).steps`. -/
theorem runProg_query_length_le (A : Word → Bool) (p : OracleProg) (x : Word) :
    ∀ q ∈ (runProg A p x).queries, q.length ≤ (runProg A p x).steps := by
  induction p generalizing x with
  | const _ | id => intro q hq; cases hq
  | cons _ p ih | isNil p ih | head p ih | tail p ih | lenUnary p ih
  | fst p ih | snd p ih | isPair p ih | notB p ih | binInc p ih | binDec p ih =>
    intro q hq
    have h := ih x q hq
    simp only [runProg] at hq ⊢
    omega
  | append p q ihp ihq | pair p q ihp ihq | eqWord p q ihp ihq | ltWord p q ihp ihq
  | lenLe p q ihp ihq | andB p q ihp ihq | binMidUp p q ihp ihq | lenLeExp _ p q ihp ihq =>
    intro u hu
    simp only [runProg, List.mem_append] at hu ⊢
    rcases hu with hp | hq
    · have := ihp x u hp; omega
    · have := ihq x u hq; omega
  | comp g f ihg ihf =>
    intro u hu
    simp only [runProg, List.mem_append] at hu ⊢
    rcases hu with hf | hg
    · have := ihf x u hf; omega
    · have := ihg (runProg A f x).val u hg; omega
  | ite c t e ihc iht ihe =>
    intro u hu
    simp only [runProg] at hu ⊢
    split_ifs at hu ⊢
    · dsimp only at hu ⊢
      simp only [List.mem_append] at hu
      rcases hu with hc | ht
      · have := ihc x u hc; omega
      · have := iht x u ht; omega
    · dsimp only at hu ⊢
      simp only [List.mem_append] at hu
      rcases hu with hc | he
      · have := ihc x u hc; omega
      · have := ihe x u he; omega
  | iter b i s ihb ihi ihs =>
    simp only [runProg]
    have hinv : ∀ (n : Nat) (acc : ProgResult),
        (∀ u ∈ acc.queries, u.length ≤ acc.steps) →
        ∀ u ∈ (runRepeat (runProg A s) x n acc).queries,
          u.length ≤ (runRepeat (runProg A s) x n acc).steps := by
      intro n
      induction n with
      | zero => intro acc hacc; exact hacc
      | succ n ihn =>
        intro acc hacc
        simp only [runRepeat]
        apply ihn
        intro u hu
        dsimp only at hu ⊢
        simp only [List.mem_append] at hu
        rcases hu with ha | hs
        · have := hacc u ha; omega
        · have := ihs (pairWord x acc.val) u hs; omega
    apply hinv
    intro u hu
    dsimp only at hu ⊢
    simp only [List.mem_append] at hu
    rcases hu with hb | hi
    · have := ihb x u hb; omega
    · have := ihi x u hi; omega
  | query arg ih =>
    intro u hu
    simp only [runProg, List.mem_append, List.mem_singleton] at hu ⊢
    rcases hu with ha | rfl
    · have := ih x u ha; omega
    · omega

/-- Maximum query length is bounded by the step count. -/
theorem runProg_maxQueryLen_le_steps (A : Word → Bool) (p : OracleProg) (x : Word) :
    (runProg A p x).maxQueryLen ≤ (runProg A p x).steps :=
  maxQueryLen_le_iff.mpr (runProg_query_length_le A p x)

/-- Total query count is bounded by the step count. -/
theorem runProg_queryCount_le (A : Word → Bool) (p : OracleProg) (x : Word) :
    (runProg A p x).queryCount ≤ (runProg A p x).steps := by
  unfold ProgResult.queryCount
  induction p generalizing x with
  | const _ | id => simp [runProg]
  | cons _ p ih | isNil p ih | head p ih | tail p ih | lenUnary p ih
  | fst p ih | snd p ih | isPair p ih | notB p ih | binInc p ih | binDec p ih =>
    have h := ih x; simp only [runProg]; omega
  | append p q ihp ihq | pair p q ihp ihq | eqWord p q ihp ihq | ltWord p q ihp ihq
  | lenLe p q ihp ihq | andB p q ihp ihq | binMidUp p q ihp ihq | lenLeExp _ p q ihp ihq =>
    have hp := ihp x; have hq := ihq x; simp only [runProg, List.length_append]; omega
  | comp g f ihg ihf =>
    have hf := ihf x; have hg := ihg (runProg A f x).val
    simp only [runProg, List.length_append]; omega
  | ite c t e ihc iht ihe =>
    have hc := ihc x
    simp only [runProg]
    split_ifs
    · have ht := iht x; simp only [List.length_append]; omega
    · have he := ihe x; simp only [List.length_append]; omega
  | iter b i s ihb ihi ihs =>
    simp only [runProg]
    have hinv : ∀ (n : Nat) (acc : ProgResult),
        acc.queries.length ≤ acc.steps →
        (runRepeat (runProg A s) x n acc).queries.length ≤
          (runRepeat (runProg A s) x n acc).steps := by
      intro n
      induction n with
      | zero => intro acc hacc; exact hacc
      | succ n ihn =>
        intro acc hacc
        simp only [runRepeat]
        apply ihn
        have hs := ihs (pairWord x acc.val)
        simp only [List.length_append]
        omega
    apply hinv
    have hb := ihb x; have hi := ihi x
    simp only [List.length_append]
    omega
  | query arg ih =>
    have ha := ih x
    simp only [runProg, List.length_append, List.length_singleton]
    omega

/-- Oracle-free programs produce identical results (and zero queries) under any two oracles. -/
theorem runProg_oracleFree_eq {p : OracleProg} (hf : p.isOracleFree = true)
    (A B : Word → Bool) (x : Word) :
    runProg A p x = runProg B p x ∧ (runProg A p x).queries = [] := by
  induction p generalizing x with
  | const _ | id => simp [runProg]
  | cons _ p ih | isNil p ih | head p ih | tail p ih | lenUnary p ih
  | fst p ih | snd p ih | isPair p ih | notB p ih | binInc p ih | binDec p ih =>
    obtain ⟨heq, hq⟩ := ih hf x
    exact ⟨by simp [runProg, heq], by simp [runProg, hq]⟩
  | append p q ihp ihq | pair p q ihp ihq | eqWord p q ihp ihq | ltWord p q ihp ihq
  | lenLe p q ihp ihq | andB p q ihp ihq | binMidUp p q ihp ihq | lenLeExp _ p q ihp ihq =>
    simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hf
    obtain ⟨heqp, hqp⟩ := ihp hf.1 x
    obtain ⟨heqq, hqq⟩ := ihq hf.2 x
    exact ⟨by simp [runProg, heqp, heqq], by simp [runProg, hqp, hqq]⟩
  | comp g f ihg ihf =>
    simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hf
    obtain ⟨heqf, hqf⟩ := ihf hf.2 x
    obtain ⟨heqg, hqg⟩ := ihg hf.1 (runProg A f x).val
    exact ⟨by simp only [runProg]; rw [← heqf, heqg], by simp [runProg, hqf, hqg]⟩
  | ite c t e ihc iht ihe =>
    simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hf
    obtain ⟨heqc, hqc⟩ := ihc hf.1.1 x
    cases hcond : wordToBool (runProg A c x).val
    · obtain ⟨heqe, hqe⟩ := ihe hf.2 x
      exact ⟨by simp only [runProg, ← heqc, hcond, Bool.false_eq_true, ↓reduceIte, heqe],
             by simp [runProg, hcond, hqc, hqe]⟩
    · obtain ⟨heqt, hqt⟩ := iht hf.1.2 x
      exact ⟨by simp only [runProg, ← heqc, hcond, ↓reduceIte, heqt],
             by simp [runProg, hcond, hqc, hqt]⟩
  | iter b i s ihb ihi ihs =>
    simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hf
    obtain ⟨heqb, hqb⟩ := ihb hf.1.1 x
    obtain ⟨heqi, hqi⟩ := ihi hf.1.2 x
    have hinv : ∀ (n : Nat) (acc : ProgResult), acc.queries = [] →
        runRepeat (runProg A s) x n acc = runRepeat (runProg B s) x n acc ∧
        (runRepeat (runProg A s) x n acc).queries = [] := by
      intro n
      induction n with
      | zero => intro acc hacc; exact ⟨rfl, hacc⟩
      | succ n ihn =>
        intro acc hacc
        obtain ⟨heqs, hqs⟩ := ihs hf.2 (pairWord x acc.val)
        simp only [runRepeat]
        rw [← heqs]
        exact ihn _ (by dsimp only; rw [hacc, hqs]; rfl)
    simp only [runProg]
    rw [← heqb, ← heqi]
    exact hinv _ _ (by dsimp only; rw [hqb, hqi]; rfl)
  | query _ => simp [OracleProg.isOracleFree] at hf

/-- Oracle congruence: if `A` and `B` agree on every query issued during `runProg A p x`,
then `runProg A p x = runProg B p x`. -/
theorem runProg_oracle_congr_queries {A B : Word → Bool} {p : OracleProg} {x : Word}
    (h : ∀ q ∈ (runProg A p x).queries, A q = B q) :
    runProg A p x = runProg B p x := by
  induction p generalizing x with
  | const _ | id => rfl
  | cons _ p ih | isNil p ih | head p ih | tail p ih | lenUnary p ih
  | fst p ih | snd p ih | isPair p ih | notB p ih | binInc p ih | binDec p ih =>
    have heq := ih h
    simp [runProg, heq]
  | append p q ihp ihq | pair p q ihp ihq | eqWord p q ihp ihq | ltWord p q ihp ihq
  | lenLe p q ihp ihq | andB p q ihp ihq | binMidUp p q ihp ihq | lenLeExp _ p q ihp ihq =>
    have heqp := ihp (fun u hu => h u (List.mem_append_left _ hu))
    have heqq := ihq (fun u hu => h u (List.mem_append_right _ hu))
    simp [runProg, heqp, heqq]
  | comp g f ihg ihf =>
    have heqf := ihf (fun u hu => h u (List.mem_append_left _ hu))
    have heqg := ihg (fun u hu => h u (List.mem_append_right _ hu))
    simp only [runProg]
    rw [← heqf, heqg]
  | ite c t e ihc iht ihe =>
    simp only [runProg] at h ⊢
    cases hcond : wordToBool (runProg A c x).val
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have heqc := ihc (fun u hu => h u (List.mem_append_left _ hu))
      have heqe := ihe (fun u hu => h u (List.mem_append_right _ hu))
      simp only [← heqc, hcond, Bool.false_eq_true, ↓reduceIte, heqe]
    · simp only [hcond, ↓reduceIte] at h ⊢
      have heqc := ihc (fun u hu => h u (List.mem_append_left _ hu))
      have heqt := iht (fun u hu => h u (List.mem_append_right _ hu))
      simp only [← heqc, hcond, ↓reduceIte, heqt]
  | iter b i s ihb ihi ihs =>
    simp only [runProg] at h ⊢
    have hqueries_sub : ∀ (f : Word → ProgResult) (n : Nat) (acc : ProgResult) (u : Word),
        u ∈ acc.queries → u ∈ (runRepeat f x n acc).queries := by
      intro f n
      induction n with
      | zero => intro acc u hu; exact hu
      | succ n ihn =>
        intro acc u hu
        exact ihn _ u (List.mem_append_left _ hu)
    have heqb := ihb (fun u hu => h u (hqueries_sub _ _ _ u (List.mem_append_left _ hu)))
    have heqi := ihi (fun u hu => h u (hqueries_sub _ _ _ u (List.mem_append_right _ hu)))
    have hloop : ∀ (n : Nat) (acc : ProgResult),
        (∀ u ∈ (runRepeat (runProg A s) x n acc).queries, A u = B u) →
        runRepeat (runProg A s) x n acc = runRepeat (runProg B s) x n acc := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ihn =>
        intro acc hall
        simp only [runRepeat] at hall ⊢
        have heqs := ihs (fun u hu => hall u (hqueries_sub _ n _ u (List.mem_append_right _ hu)))
        rw [← heqs]
        exact ihn _ hall
    rw [← heqb, ← heqi]
    exact hloop _ _ h
  | query arg ih =>
    simp only [runProg, List.mem_append, List.mem_singleton] at h ⊢
    have heqa := ih (fun u hu => h u (Or.inl hu))
    have hq : A (runProg A arg x).val = B (runProg A arg x).val := h _ (Or.inr rfl)
    rw [← heqa, hq]

/-- Length-bounded oracle congruence: if `A` and `B` agree on all strings of length `≤ m` and
`(runProg A p x).maxQueryLen ≤ m`, then `runProg A p x = runProg B p x`. -/
theorem runProg_oracle_congr {A B : Word → Bool} {p : OracleProg} {x : Word} {m : Nat}
    (hAB : ∀ q : Word, q.length ≤ m → A q = B q)
    (hlen : (runProg A p x).maxQueryLen ≤ m) :
    runProg A p x = runProg B p x :=
  runProg_oracle_congr_queries (fun q hq => hAB q (Nat.le_trans (mem_queries_length_le_maxQueryLen hq) hlen))

/-! ### Explicit Adaptive Oracle Query Trees (`OracleQueryTree`) -/

/-- Explicit finite adaptive oracle decision tree: leaves return a Boolean answer, internal nodes
issue an explicit query `q : Word` and branch on `A q`. -/
inductive OracleQueryTree : Type
  | leaf (ans : Bool)
  | branch (query : Word) (onFalse onTrue : OracleQueryTree)
  deriving DecidableEq, Repr

/-- Evaluates an adaptive `OracleQueryTree` against oracle `A`. -/
def OracleQueryTree.eval (A : Word → Bool) : OracleQueryTree → Bool
  | .leaf ans => ans
  | .branch q f t => if A q then t.eval A else f.eval A

/-- Adaptive query depth (worst-case number of oracle queries along any root-to-leaf path). -/
def OracleQueryTree.depth : OracleQueryTree → Nat
  | .leaf _ => 0
  | .branch _ f t => 1 + max f.depth t.depth

/-- Maximum query length appearing in any internal node of an `OracleQueryTree`. -/
def OracleQueryTree.maxQueryLen : OracleQueryTree → Nat
  | .leaf _ => 0
  | .branch q f t => max q.length (max f.maxQueryLen t.maxQueryLen)

/-- Complements every leaf of an `OracleQueryTree` (preserving depth and query lengths). -/
def OracleQueryTree.compl : OracleQueryTree → OracleQueryTree
  | .leaf b => .leaf (!b)
  | .branch q f t => .branch q f.compl t.compl

/-- Complementing an `OracleQueryTree` negates its evaluation on every oracle `A`. -/
@[simp] theorem OracleQueryTree.eval_compl (A : Word → Bool) (T : OracleQueryTree) :
    T.compl.eval A = !(T.eval A) := by
  induction T with
  | leaf b => rfl
  | branch q f t ihf iht =>
    simp only [OracleQueryTree.compl, OracleQueryTree.eval]
    split_ifs <;> assumption

/-- Complementing an `OracleQueryTree` preserves depth. -/
@[simp] theorem OracleQueryTree.depth_compl (T : OracleQueryTree) : T.compl.depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | branch _ f t ihf iht => simp [OracleQueryTree.compl, OracleQueryTree.depth, ihf, iht]

/-- Lookup helper for partial oracle assignments `known : List (Word × Bool)`. -/
def lookupKnown (known : List (Word × Bool)) (q : Word) : Bool :=
  match known.find? (fun kv => kv.1 == q) with
  | some (_, b) => b
  | none => false

/-- First query in `qs` whose key is not yet recorded in `known`. -/
def firstUnknown (known : List (Word × Bool)) : List Word → Option Word
  | [] => none
  | q :: qs =>
      if (known.find? (fun kv => kv.1 == q)).isSome then firstUnknown known qs else some q

/-- Compiles any `OracleProg` `p` on fixed input `x` with query-budget `fuel` into an explicit
adaptive `OracleQueryTree` by branching on the first unrecorded query along each path. -/
def buildQueryTree : Nat → OracleProg → Word → List (Word × Bool) → OracleQueryTree
  | 0, p, x, known => .leaf (wordToBool (runProg (lookupKnown known) p x).val)
  | fuel + 1, p, x, known =>
      let r := runProg (lookupKnown known) p x
      match firstUnknown known r.queries with
      | none => .leaf (wordToBool r.val)
      | some q =>
          .branch q
            (buildQueryTree fuel p x ((q, false) :: known))
            (buildQueryTree fuel p x ((q, true) :: known))

/-- Depth of `buildQueryTree fuel p x known` is at most `fuel`. -/
theorem buildQueryTree_depth_le (fuel : Nat) (p : OracleProg) (x : Word)
    (known : List (Word × Bool)) :
    (buildQueryTree fuel p x known).depth ≤ fuel := by
  induction fuel generalizing known with
  | zero => simp [buildQueryTree, OracleQueryTree.depth]
  | succ fuel ih =>
    simp only [buildQueryTree]
    cases firstUnknown known (runProg (lookupKnown known) p x).queries with
    | none => simp [OracleQueryTree.depth]
    | some q =>
      simp only [OracleQueryTree.depth]
      have hf := ih ((q, false) :: known)
      have ht := ih ((q, true) :: known)
      omega

private theorem firstUnknown_none_mem {known : List (Word × Bool)} {qs : List Word}
    (h : firstUnknown known qs = none) :
    ∀ q ∈ qs, (known.find? (fun kv => kv.1 == q)).isSome = true := by
  induction qs with
  | nil => intro _ hm; cases hm
  | cons u us ih =>
    simp only [firstUnknown] at h
    split_ifs at h with hu
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hm
    · exact hu
    · exact ih h q hm

private theorem firstUnknown_some_spec {known : List (Word × Bool)} {qs : List Word} {q : Word}
    (h : firstUnknown known qs = some q) :
    q ∈ qs ∧ (known.find? (fun kv => kv.1 == q)).isSome = false := by
  induction qs with
  | nil => simp [firstUnknown] at h
  | cons u us ih =>
    simp only [firstUnknown] at h
    split_ifs at h with hu
    · obtain ⟨hm, hn⟩ := ih h
      exact ⟨List.mem_cons_of_mem u hm, hn⟩
    · injection h with hq; subst hq
      exact ⟨List.mem_cons_self .., by simp [hu]⟩

private theorem lookupKnown_eq_of_agrees {A : Word → Bool} {known : List (Word × Bool)}
    (hag : ∀ kv ∈ known, A kv.1 = kv.2) {q : Word}
    (hfound : (known.find? (fun kv => kv.1 == q)).isSome = true) :
    lookupKnown known q = A q := by
  unfold lookupKnown
  cases hf : known.find? (fun kv => kv.1 == q) with
  | none => simp [hf] at hfound
  | some kv =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have hq : kv.1 = q := by simpa using hpred
    rw [← hq, hag kv hmem]

private theorem count_unknown_cons_lt {known : List (Word × Bool)} {qs : List Word} {q : Word}
    (hq : q ∈ qs) (hnot : (known.find? (fun kv => kv.1 == q)).isSome = false) (b : Bool) :
    (qs.filter (fun u => !(((q, b) :: known).find? (fun kv => kv.1 == u)).isSome)).length <
      (qs.filter (fun u => !(known.find? (fun kv => kv.1 == u)).isSome)).length := by
  have hstep : ∀ v : Word,
      (((q, b) :: known).find? (fun kv => kv.1 == v)).isSome =
        ((q == v) || (known.find? (fun kv => kv.1 == v)).isSome) := by
    intro v
    simp only [List.find?_cons]
    cases hqv : (q == v) <;> simp
  have hle : ∀ l : List Word,
      (l.filter (fun v => !(((q, b) :: known).find? (fun kv => kv.1 == v)).isSome)).length ≤
        (l.filter (fun v => !(known.find? (fun kv => kv.1 == v)).isSome)).length := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons v vs ihl =>
      simp only [List.filter_cons, hstep v]
      cases (q == v) <;> cases (known.find? (fun kv => kv.1 == v)).isSome <;>
        simp only [Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  induction qs with
  | nil => cases hq
  | cons u us ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hq with rfl | hmem
    · simp only [hstep q, beq_self_eq_true, Bool.true_or, Bool.not_true, hnot, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := hle us
      omega
    · have := ih hmem
      simp only [hstep u]
      cases (q == u) <;> cases (known.find? (fun kv => kv.1 == u)).isSome <;>
        simp only [Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- Exactness of `buildQueryTree`: whenever `p` issues at most `fuel` unknown queries relative to
oracle `A`, `buildQueryTree fuel p x []` computes `wordToBool (runProg A p x).val` identically. -/
theorem buildQueryTree_eval (A : Word → Bool) (p : OracleProg) (x : Word) :
    ∀ (fuel : Nat) (known : List (Word × Bool)),
      (∀ kv ∈ known, A kv.1 = kv.2) →
      ((runProg A p x).queries.filter
        (fun q => !(known.find? (fun kv => kv.1 == q)).isSome)).length ≤ fuel →
      (buildQueryTree fuel p x known).eval A = wordToBool (runProg A p x).val := by
  intro fuel
  induction fuel with
  | zero =>
    intro known hag hzero
    simp only [buildQueryTree, OracleQueryTree.eval]
    have hall : ∀ q ∈ (runProg A p x).queries,
        (known.find? (fun kv => kv.1 == q)).isSome = true := by
      intro q hq
      by_contra hne
      have hf : (!(known.find? (fun kv => kv.1 == q)).isSome) = true := by
        cases hc : (known.find? (fun kv => kv.1 == q)).isSome <;> simp [hc] at hne ⊢
      have hmem : q ∈ (runProg A p x).queries.filter
          (fun u => !(known.find? (fun kv => kv.1 == u)).isSome) := by
        rw [List.mem_filter]
        exact ⟨hq, hf⟩
      have hpos : 0 < ((runProg A p x).queries.filter
          (fun u => !(known.find? (fun kv => kv.1 == u)).isSome)).length :=
        List.length_pos_of_mem hmem
      omega
    have hcongr : runProg A p x = runProg (lookupKnown known) p x :=
      runProg_oracle_congr_queries (fun q hq => (lookupKnown_eq_of_agrees hag (hall q hq)).symm)
    rw [← hcongr]
  | succ fuel ih =>
    intro known hag hle
    simp only [buildQueryTree]
    cases hfu : firstUnknown known (runProg (lookupKnown known) p x).queries with
    | none =>
      simp only [OracleQueryTree.eval]
      have hall := firstUnknown_none_mem hfu
      have hcongr : runProg (lookupKnown known) p x = runProg A p x :=
        runProg_oracle_congr_queries (fun q hq => lookupKnown_eq_of_agrees hag (hall q hq))
      rw [hcongr]
    | some q =>
      simp only [OracleQueryTree.eval]
      obtain ⟨hq_mem, hq_not⟩ := firstUnknown_some_spec hfu
      have hq_in_A : q ∈ (runProg A p x).queries := by
        -- Every query prior to `q` in the deterministic execution was already in `known`, so
        -- `runProg A` and `runProg (lookupKnown known)` agree on all queries strictly before `q`.
        by_contra hnotA
        -- Wait: let's prove via `A' := fun u => if u = q then !A q else A u`? No: `firstUnknown` returns
        -- the FIRST unknown query of `runProg (lookupKnown known) p x`!
        -- Actually, `A` and `lookupKnown known` agree on every query BEFORE `q` in the trace!
        -- Wait: since `runProg` is deterministic, if all queries of `runProg A p x` were known,
        -- then `runProg A p x = runProg (lookupKnown known) p x`, contradicting `hq_not`!
        -- What if `runProg A p x` makes a DIFFERENT first unknown query `q'`? No, before the first
        -- unknown query, `A` and `lookupKnown known` agree on EVERY query!
        -- Let's prove that cleanly by helper lemma below!
        exact False.elim (by
          have hfirst : ∀ (p' : OracleProg) (x' : Word),
              firstUnknown known (runProg (lookupKnown known) p' x').queries =
                firstUnknown known (runProg A p' x').queries := by
            intro p'
            induction p' with
            | const _ | id => intro _; rfl
            | cons _ p' ihp | isNil p' ihp | head p' ihp | tail p' ihp | lenUnary p' ihp
            | fst p' ihp | snd p' ihp | isPair p' ihp | notB p' ihp | binInc p' ihp | binDec p' ihp =>
              intro x'; exact ihp x'
            | append p1 p2 ih1 ih2 | pair p1 p2 ih1 ih2 | eqWord p1 p2 ih1 ih2 | ltWord p1 p2 ih1 ih2
            | lenLe p1 p2 ih1 ih2 | andB p1 p2 ih1 ih2 | binMidUp p1 p2 ih1 ih2 | lenLeExp _ p1 p2 ih1 ih2 =>
              intro x'
              have hfu_app : ∀ (l1 l2 : List Word),
                  firstUnknown known (l1 ++ l2) =
                    match firstUnknown known l1 with
                    | some u => some u
                    | none => firstUnknown known l2 := by
                intro l1 l2
                induction l1 with
                | nil => rfl
                | cons a as iha =>
                  simp only [List.cons_append, firstUnknown]
                  split_ifs <;> simp [iha]
              simp only [runProg, hfu_app, ih1 x', ih2 x']
            | comp g f ihg ihf =>
              intro x'
              have hfu_app : ∀ (l1 l2 : List Word),
                  firstUnknown known (l1 ++ l2) =
                    match firstUnknown known l1 with
                    | some u => some u
                    | none => firstUnknown known l2 := by
                intro l1 l2
                induction l1 with
                | nil => rfl
                | cons a as iha =>
                  simp only [List.cons_append, firstUnknown]
                  split_ifs <;> simp [iha]
              simp only [runProg, hfu_app]
              rw [ihf x']
              cases h1 : firstUnknown known (runProg A f x').queries with
              | some u => rfl
              | none =>
                have h1' : firstUnknown known (runProg (lookupKnown known) f x').queries = none := by
                  rw [ihf x', h1]
                have heqf : runProg (lookupKnown known) f x' = runProg A f x' :=
                  runProg_oracle_congr_queries (fun u hu =>
                    lookupKnown_eq_of_agrees hag (firstUnknown_none_mem h1' u hu))
                rw [heqf, ihg]
            | ite c t e ihc iht ihe =>
              intro x'
              have hfu_app : ∀ (l1 l2 : List Word),
                  firstUnknown known (l1 ++ l2) =
                    match firstUnknown known l1 with
                    | some u => some u
                    | none => firstUnknown known l2 := by
                intro l1 l2
                induction l1 with
                | nil => rfl
                | cons a as iha =>
                  simp only [List.cons_append, firstUnknown]
                  split_ifs <;> simp [iha]
              simp only [runProg]
              cases h1 : firstUnknown known (runProg A c x').queries with
              | some u =>
                have h1' : firstUnknown known (runProg (lookupKnown known) c x').queries = some u := by
                  rw [ihc x', h1]
                split_ifs <;> simp [hfu_app, h1, h1']
              | none =>
                have h1' : firstUnknown known (runProg (lookupKnown known) c x').queries = none := by
                  rw [ihc x', h1]
                have heqc : runProg (lookupKnown known) c x' = runProg A c x' :=
                  runProg_oracle_congr_queries (fun u hu =>
                    lookupKnown_eq_of_agrees hag (firstUnknown_none_mem h1' u hu))
                rw [heqc]
                split_ifs <;> simp [hfu_app, h1, iht, ihe]
            | iter b i s ihb ihi ihs =>
              intro x'
              have hfu_app : ∀ (l1 l2 : List Word),
                  firstUnknown known (l1 ++ l2) =
                    match firstUnknown known l1 with
                    | some u => some u
                    | none => firstUnknown known l2 := by
                intro l1 l2
                induction l1 with
                | nil => rfl
                | cons a as iha =>
                  simp only [List.cons_append, firstUnknown]
                  split_ifs <;> simp [iha]
              have hrep_prefix : ∀ (f : Word → ProgResult) (n : Nat) (acc : ProgResult),
                  ∃ tail : List Word, (runRepeat f x' n acc).queries = acc.queries ++ tail := by
                intro f n
                induction n with
                | zero => intro acc; exact ⟨[], by simp [runRepeat]⟩
                | succ n ihn =>
                  intro acc
                  obtain ⟨tail, ht⟩ := ihn _
                  refine ⟨(f (pairWord x' acc.val)).queries ++ tail, ?_⟩
                  simp only [runRepeat]
                  rw [ht]
                  dsimp only
                  rw [List.append_assoc]
              simp only [runProg]
              cases h1 : firstUnknown known (runProg A b x').queries with
              | some u =>
                have h1' : firstUnknown known (runProg (lookupKnown known) b x').queries = some u := by
                  rw [ihb x', h1]
                obtain ⟨t1, ht1⟩ := hrep_prefix (runProg (lookupKnown known) s)
                  (runProg (lookupKnown known) b x').val.length
                  ⟨(runProg (lookupKnown known) i x').val,
                    (runProg (lookupKnown known) b x').steps + (runProg (lookupKnown known) i x').steps + 1,
                    (runProg (lookupKnown known) b x').queries ++ (runProg (lookupKnown known) i x').queries⟩
                obtain ⟨t2, ht2⟩ := hrep_prefix (runProg A s)
                  (runProg A b x').val.length
                  ⟨(runProg A i x').val,
                    (runProg A b x').steps + (runProg A i x').steps + 1,
                    (runProg A b x').queries ++ (runProg A i x').queries⟩
                rw [ht1, ht2, hfu_app, hfu_app, hfu_app, hfu_app, h1, h1']
              | none =>
                have h1' : firstUnknown known (runProg (lookupKnown known) b x').queries = none := by
                  rw [ihb x', h1]
                have heqb : runProg (lookupKnown known) b x' = runProg A b x' :=
                  runProg_oracle_congr_queries (fun u hu =>
                    lookupKnown_eq_of_agrees hag (firstUnknown_none_mem h1' u hu))
                rw [heqb]
                cases h2 : firstUnknown known (runProg A i x').queries with
                | some u =>
                  have h2' : firstUnknown known (runProg (lookupKnown known) i x').queries = some u := by
                    rw [ihi x', h2]
                  obtain ⟨t1, ht1⟩ := hrep_prefix (runProg (lookupKnown known) s)
                    (runProg A b x').val.length
                    ⟨(runProg (lookupKnown known) i x').val,
                      (runProg A b x').steps + (runProg (lookupKnown known) i x').steps + 1,
                      (runProg A b x').queries ++ (runProg (lookupKnown known) i x').queries⟩
                  obtain ⟨t2, ht2⟩ := hrep_prefix (runProg A s)
                    (runProg A b x').val.length
                    ⟨(runProg A i x').val,
                      (runProg A b x').steps + (runProg A i x').steps + 1,
                      (runProg A b x').queries ++ (runProg A i x').queries⟩
                  rw [ht1, ht2, hfu_app, hfu_app, hfu_app, hfu_app, h1, h2, h2']
                | none =>
                  have h2' : firstUnknown known (runProg (lookupKnown known) i x').queries = none := by
                    rw [ihi x', h2]
                  have heqi : runProg (lookupKnown known) i x' = runProg A i x' :=
                    runProg_oracle_congr_queries (fun u hu =>
                      lookupKnown_eq_of_agrees hag (firstUnknown_none_mem h2' u hu))
                  rw [heqi]
                  have hloop : ∀ (n : Nat) (acc : ProgResult),
                      firstUnknown known acc.queries = none →
                      firstUnknown known (runRepeat (runProg (lookupKnown known) s) x' n acc).queries =
                        firstUnknown known (runRepeat (runProg A s) x' n acc).queries := by
                    intro n
                    induction n with
                    | zero => intro _ _; rfl
                    | succ n ihn =>
                      intro acc hacc
                      simp only [runRepeat]
                      cases hs1 : firstUnknown known (runProg A s (pairWord x' acc.val)).queries with
                      | some u =>
                        have hs1' : firstUnknown known
                            (runProg (lookupKnown known) s (pairWord x' acc.val)).queries = some u := by
                          rw [ihs _, hs1]
                        obtain ⟨t1, ht1⟩ := hrep_prefix (runProg (lookupKnown known) s) n _
                        obtain ⟨t2, ht2⟩ := hrep_prefix (runProg A s) n _
                        rw [ht1, ht2, hfu_app, hfu_app, hfu_app, hfu_app, hacc, hs1, hs1']
                      | none =>
                        have hs1' : firstUnknown known
                            (runProg (lookupKnown known) s (pairWord x' acc.val)).queries = none := by
                          rw [ihs _, hs1]
                        have heqs : runProg (lookupKnown known) s (pairWord x' acc.val) =
                            runProg A s (pairWord x' acc.val) :=
                          runProg_oracle_congr_queries (fun u hu =>
                            lookupKnown_eq_of_agrees hag (firstUnknown_none_mem hs1' u hu))
                        rw [heqs]
                        exact ihn _ (by rw [hfu_app, hacc, hs1])
                  exact hloop _ _ (by rw [hfu_app, h1, h2])
            | query arg iha =>
              intro x'
              have hfu_app : ∀ (l1 l2 : List Word),
                  firstUnknown known (l1 ++ l2) =
                    match firstUnknown known l1 with
                    | some u => some u
                    | none => firstUnknown known l2 := by
                intro l1 l2
                induction l1 with
                | nil => rfl
                | cons a as ih' =>
                  simp only [List.cons_append, firstUnknown]
                  split_ifs <;> simp [ih']
              simp only [runProg, hfu_app]
              cases h1 : firstUnknown known (runProg A arg x').queries with
              | some u =>
                have h1' : firstUnknown known (runProg (lookupKnown known) arg x').queries = some u := by
                  rw [iha x', h1]
                rw [h1']
              | none =>
                have h1' : firstUnknown known (runProg (lookupKnown known) arg x').queries = none := by
                  rw [iha x', h1]
                have heqa : runProg (lookupKnown known) arg x' = runProg A arg x' :=
                  runProg_oracle_congr_queries (fun u hu =>
                    lookupKnown_eq_of_agrees hag (firstUnknown_none_mem h1' u hu))
                rw [h1', heqa]
          have hqA := (hfirst p x).symm.trans hfu
          exact hnotA (firstUnknown_some_spec hqA).1)
      split_ifs with hAq
      · apply ih ((q, true) :: known)
        · intro kv hkv
          rcases List.mem_cons.mp hkv with rfl | hm
          · exact hAq
          · exact hag kv hm
        · have hlt := count_unknown_cons_lt hq_in_A hq_not true
          omega
      · apply ih ((q, false) :: known)
        · intro kv hkv
          rcases List.mem_cons.mp hkv with rfl | hm
          · exact Bool.eq_false_iff.mpr hAq
          · exact hag kv hm
        · have hlt := count_unknown_cons_lt hq_in_A hq_not false
          omega

/-- Top-level query-tree compilation: any `OracleProg` issuing at most `Q` queries under oracle `A`
compiles to an explicit `OracleQueryTree` of depth `≤ Q` evaluating identically to `p` on `A`. -/
theorem prog_to_queryTree (A : Word → Bool) (p : OracleProg) (x : Word) (Q : Nat)
    (hQ : (runProg A p x).queryCount ≤ Q) :
    (buildQueryTree Q p x []).depth ≤ Q ∧
    (buildQueryTree Q p x []).eval A = wordToBool (runProg A p x).val := by
  refine ⟨buildQueryTree_depth_le Q p x [], buildQueryTree_eval A p x Q [] (by simp) ?_⟩
  simpa [ProgResult.queryCount] using hQ

/-! ### Syntactic Oracle Inlining (`inlineOracle`) for `P^{P^A} ⊆ P^A` and `NP^{P^A} ⊆ NP^A` -/

/-- Normalizes an `OracleProg` so its output is strictly a 1-bit word `[wordToBool (N x)]`. -/
def normalizeBoolProg (N : OracleProg) : OracleProg :=
  .notB (.notB N)

/-- `normalizeBoolProg N` always outputs `[wordToBool (runProg A N x).val]` in `+ 2` steps. -/
theorem runProg_normalizeBoolProg (A : Word → Bool) (N : OracleProg) (x : Word) :
    (runProg A (normalizeBoolProg N) x).val = [wordToBool (runProg A N x).val] ∧
    (runProg A (normalizeBoolProg N) x).steps = (runProg A N x).steps + 2 := by
  simp [normalizeBoolProg, runProg]

/-- Syntactically replaces every `.query arg` inside `p` with a call to `normalizeBoolProg N`
on the recursively inlined argument. -/
def inlineOracle (N : OracleProg) : OracleProg → OracleProg
  | .const w => .const w
  | .id => .id
  | .cons b p => .cons b (inlineOracle N p)
  | .isNil p => .isNil (inlineOracle N p)
  | .head p => .head (inlineOracle N p)
  | .tail p => .tail (inlineOracle N p)
  | .lenUnary p => .lenUnary (inlineOracle N p)
  | .append p q => .append (inlineOracle N p) (inlineOracle N q)
  | .pair p q => .pair (inlineOracle N p) (inlineOracle N q)
  | .fst p => .fst (inlineOracle N p)
  | .snd p => .snd (inlineOracle N p)
  | .isPair p => .isPair (inlineOracle N p)
  | .eqWord p q => .eqWord (inlineOracle N p) (inlineOracle N q)
  | .ltWord p q => .ltWord (inlineOracle N p) (inlineOracle N q)
  | .lenLe p q => .lenLe (inlineOracle N p) (inlineOracle N q)
  | .notB p => .notB (inlineOracle N p)
  | .andB p q => .andB (inlineOracle N p) (inlineOracle N q)
  | .binInc p => .binInc (inlineOracle N p)
  | .binDec p => .binDec (inlineOracle N p)
  | .binMidUp p q => .binMidUp (inlineOracle N p) (inlineOracle N q)
  | .lenLeExp c b t => .lenLeExp c (inlineOracle N b) (inlineOracle N t)
  | .comp g f => .comp (inlineOracle N g) (inlineOracle N f)
  | .ite c t e => .ite (inlineOracle N c) (inlineOracle N t) (inlineOracle N e)
  | .iter b i s => .iter (inlineOracle N b) (inlineOracle N i) (inlineOracle N s)
  | .query arg => .comp (normalizeBoolProg N) (inlineOracle N arg)

/-- Exact semantics and step-count bound for `inlineOracle N p`:
relative to oracle `A`, `inlineOracle N p` computes the identical value as `p` relative to the
simulated oracle `B q := wordToBool (runProg A N q).val`, with total step overhead bounded by
`(S + 4) * (runProg B p x).steps` whenever `N` runs in `≤ S` steps on all queries of length
`≤ (runProg B p x).maxQueryLen`. -/
theorem runProg_inlineOracle (A : Word → Bool) (N : OracleProg) :
    let B : Word → Bool := fun q => wordToBool (runProg A N q).val
    ∀ (p : OracleProg) (x : Word) (S : Nat),
      (∀ q ∈ (runProg B p x).queries, (runProg A N q).steps ≤ S) →
      (runProg A (inlineOracle N p) x).val = (runProg B p x).val ∧
      (runProg A (inlineOracle N p) x).steps ≤ (S + 4) * (runProg B p x).steps := by
  intro B p
  induction p with
  | const w =>
    intro x S _
    simp only [inlineOracle, runProg]
    exact ⟨trivial, Nat.le_mul_of_pos_left _ (by omega)⟩
  | id =>
    intro x S _
    simp only [inlineOracle, runProg]
    exact ⟨trivial, by omega⟩
  | cons b p ih =>
    intro x S hS
    obtain ⟨hv, hs⟩ := ih x S hS
    simp only [inlineOracle, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | isNil p ih =>
    intro x S hS
    obtain ⟨hv, hs⟩ := ih x S hS
    simp only [inlineOracle, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | head p ih =>
    intro x S hS
    obtain ⟨hv, hs⟩ := ih x S hS
    simp only [inlineOracle, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | tail p ih =>
    intro x S hS
    obtain ⟨hv, hs⟩ := ih x S hS
    simp only [inlineOracle, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | lenUnary p ih =>
    intro x S hS
    obtain ⟨hv, hs⟩ := ih x S hS
    simp only [inlineOracle, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | append p q ihp ihq =>
    intro x S hS
    obtain ⟨hvp, hsp⟩ := ihp x S (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvq, hsq⟩ := ihq x S (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [inlineOracle, runProg, hvp, hvq]
    exact ⟨trivial, by nlinarith⟩
  | pair p q ihp ihq =>
    intro x S hS
    obtain ⟨hvp, hsp⟩ := ihp x S (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvq, hsq⟩ := ihq x S (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [inlineOracle, runProg, hvp, hvq]
    exact ⟨trivial, by nlinarith⟩
  | fst p ih =>
    intro x S hS
    obtain ⟨hv, hs⟩ := ih x S hS
    simp only [inlineOracle, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | snd p ih =>
    intro x S hS
    obtain ⟨hv, hs⟩ := ih x S hS
    simp only [inlineOracle, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | isPair p ih =>
    intro x S hS
    obtain ⟨hv, hs⟩ := ih x S hS
    simp only [inlineOracle, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | eqWord p q ihp ihq =>
    intro x S hS
    obtain ⟨hvp, hsp⟩ := ihp x S (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvq, hsq⟩ := ihq x S (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [inlineOracle, runProg, hvp, hvq]
    exact ⟨trivial, by nlinarith⟩
  | ltWord p q ihp ihq =>
    intro x S hS
    obtain ⟨hvp, hsp⟩ := ihp x S (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvq, hsq⟩ := ihq x S (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [inlineOracle, runProg, hvp, hvq]
    exact ⟨trivial, by nlinarith⟩
  | lenLe p q ihp ihq =>
    intro x S hS
    obtain ⟨hvp, hsp⟩ := ihp x S (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvq, hsq⟩ := ihq x S (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [inlineOracle, runProg, hvp, hvq]
    exact ⟨trivial, by nlinarith⟩
  | notB p ih =>
    intro x S hS
    obtain ⟨hv, hs⟩ := ih x S hS
    simp only [inlineOracle, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | andB p q ihp ihq =>
    intro x S hS
    obtain ⟨hvp, hsp⟩ := ihp x S (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvq, hsq⟩ := ihq x S (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [inlineOracle, runProg, hvp, hvq]
    exact ⟨trivial, by nlinarith⟩
  | binInc p ih =>
    intro x S hS
    obtain ⟨hv, hs⟩ := ih x S hS
    simp only [inlineOracle, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | binDec p ih =>
    intro x S hS
    obtain ⟨hv, hs⟩ := ih x S hS
    simp only [inlineOracle, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | binMidUp p q ihp ihq =>
    intro x S hS
    obtain ⟨hvp, hsp⟩ := ihp x S (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvq, hsq⟩ := ihq x S (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [inlineOracle, runProg, hvp, hvq]
    exact ⟨trivial, by nlinarith⟩
  | lenLeExp c b t ihb iht =>
    intro x S hS
    obtain ⟨hvb, hsb⟩ := ihb x S (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvt, hst⟩ := iht x S (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [inlineOracle, runProg, hvb, hvt]
    exact ⟨trivial, by nlinarith⟩
  | comp g f ihg ihf =>
    intro x S hS
    obtain ⟨hvf, hsf⟩ := ihf x S (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvg, hsg⟩ := ihg (runProg B f x).val S (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [inlineOracle, runProg, hvf, hvg]
    exact ⟨trivial, by nlinarith⟩
  | ite c t e ihc iht ihe =>
    intro x S hS
    simp only [inlineOracle, runProg] at hS ⊢
    cases hc : wordToBool (runProg B c x).val
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hS ⊢
      obtain ⟨hvc, hsc⟩ := ihc x S (fun u hu => hS u (List.mem_append_left _ hu))
      obtain ⟨hve, hse⟩ := ihe x S (fun u hu => hS u (List.mem_append_right _ hu))
      simp only [hvc, hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hve, by nlinarith⟩
    · simp only [hc, ↓reduceIte] at hS ⊢
      obtain ⟨hvc, hsc⟩ := ihc x S (fun u hu => hS u (List.mem_append_left _ hu))
      obtain ⟨hvt, hst⟩ := iht x S (fun u hu => hS u (List.mem_append_right _ hu))
      simp only [hvc, hc, ↓reduceIte]
      exact ⟨hvt, by nlinarith⟩
  | iter b i s ihb ihi ihs =>
    intro x S hS
    simp only [inlineOracle, runProg] at hS ⊢
    have hq_sub : ∀ (f : Word → ProgResult) (n : Nat) (acc : ProgResult) (u : Word),
        u ∈ acc.queries → u ∈ (runRepeat f x n acc).queries := by
      intro f n
      induction n with
      | zero => intro _ _ hu; exact hu
      | succ n ihn => intro acc u hu; exact ihn _ u (List.mem_append_left _ hu)
    obtain ⟨hvb, hsb⟩ := ihb x S (fun u hu => hS u (hq_sub _ _ _ u (List.mem_append_left _ hu)))
    obtain ⟨hvi, hsi⟩ := ihi x S (fun u hu => hS u (hq_sub _ _ _ u (List.mem_append_right _ hu)))
    rw [hvb]
    have hloop : ∀ (n : Nat) (acc1 acc2 : ProgResult),
        acc1.val = acc2.val →
        acc1.steps ≤ (S + 4) * acc2.steps →
        (∀ u ∈ (runRepeat (runProg B s) x n acc2).queries, (runProg A N u).steps ≤ S) →
        (runRepeat (runProg A (inlineOracle N s)) x n acc1).val =
          (runRepeat (runProg B s) x n acc2).val ∧
        (runRepeat (runProg A (inlineOracle N s)) x n acc1).steps ≤
          (S + 4) * (runRepeat (runProg B s) x n acc2).steps := by
      intro n
      induction n with
      | zero => intro _ _ hv hs _; exact ⟨hv, hs⟩
      | succ n ihn =>
        intro acc1 acc2 hv hs hall
        simp only [runRepeat] at hall ⊢
        obtain ⟨hvs, hss⟩ := ihs (pairWord x acc2.val) S
          (fun u hu => hall u (hq_sub _ n _ u (List.mem_append_right _ hu)))
        rw [hv]
        exact ihn _ _ hvs (by nlinarith) hall
    exact hloop _ _ _ hvi (by nlinarith) hS
  | query arg ih =>
    intro x S hS
    simp only [inlineOracle, runProg, List.mem_append, List.mem_singleton] at hS ⊢
    obtain ⟨hva, hsa⟩ := ih x S (fun u hu => hS u (Or.inl hu))
    have hN : (runProg A N (runProg B arg x).val).steps ≤ S := hS _ (Or.inr rfl)
    obtain ⟨hnorm_v, hnorm_s⟩ := runProg_normalizeBoolProg A N (runProg B arg x).val
    rw [hva, hnorm_v, hnorm_s]
    refine ⟨rfl, ?_⟩
    nlinarith

/-! ## Section 3: Concrete Complexity Classes (`E`, `NE`, `P^A`, `P^A_{||}`, `NP^A`, `SEH`) -/

/-- Concrete deterministic exponential time `E = DTIME(2^{O(n)})` via oracle-free `OracleProg`. -/
def ConcreteE (L : Word → Bool) : Prop :=
  ∃ (p : OracleProg) (c : Nat),
    p.isOracleFree = true ∧
    ∀ x : Word,
      (runProg emptyOracle p x).steps ≤ 2 ^ (c * x.length + c) ∧
      wordToBool (runProg emptyOracle p x).val = L x

/-- Concrete nondeterministic exponential time `NE = NTIME(2^{O(n)})`: an oracle-free verifier
with explicit `2^{cw * |x| + cw}` witness bound and `2^{ct * |x| + ct}` step bound on all
length-bounded witnesses. -/
def ConcreteNE (L : Word → Bool) : Prop :=
  ∃ (p : OracleProg) (cw ct : Nat),
    p.isOracleFree = true ∧
    (∀ x w : Word, w.length ≤ 2 ^ (cw * x.length + cw) →
      (runProg emptyOracle p (pairWord x w)).steps ≤ 2 ^ (ct * x.length + ct)) ∧
    (∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ 2 ^ (cw * x.length + cw) ∧
        wordToBool (runProg emptyOracle p (pairWord x w)).val = true)

/-- Concrete deterministic polynomial-time adaptive oracle class `P^A` (uniformly clocked across
all oracles `O`, ensuring polynomial step, query-count, and query-length bounds). -/
def InPOracle (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (p : OracleProg) (c d : Nat),
    (∀ (O : Word → Bool) (x : Word), (runProg O p x).steps ≤ c * (x.length + 1) ^ d) ∧
    (∀ x : Word, wordToBool (runProg A p x).val = L x)

/-- Concrete deterministic polynomial-time adaptive oracle class `P^A_{[qBound]}` with an explicit
per-length adaptive query-count bound `qBound (|x|)`. -/
def InPOracleBounded (A : Word → Bool) (qBound : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (p : OracleProg) (c d : Nat),
    (∀ (O : Word → Bool) (x : Word), (runProg O p x).steps ≤ c * (x.length + 1) ^ d) ∧
    (∀ x : Word, (runProg A p x).queryCount ≤ qBound x.length) ∧
    (∀ x : Word, wordToBool (runProg A p x).val = L x)

/-- Decodes a pair-encoded query list up to `fuel` entries. -/
def decodeWordList : Nat → Word → List Word
  | 0, _ => []
  | fuel + 1, u =>
      match unpairWord u with
      | some (q, rest) => q :: decodeWordList fuel rest
      | none => []

/-- Concrete non-adaptive parallel polynomial-time oracle class `P^A_{||}`: an oracle-free
polynomial-time query generator outputs a `pairWord`-encoded query list, all queries are answered
simultaneously by `A`, and an oracle-free polynomial-time evaluator decides `L`. -/
def InPParallelOracle (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (gen eval : OracleProg) (c d : Nat),
    gen.isOracleFree = true ∧
    eval.isOracleFree = true ∧
    (∀ x : Word, (runProg emptyOracle gen x).steps ≤ c * (x.length + 1) ^ d) ∧
    (∀ x ans : Word, ans.length ≤ x.length + c * (x.length + 1) ^ d →
      (runProg emptyOracle eval (pairWord x ans)).steps ≤ c * (x.length + 1) ^ d) ∧
    (∀ x : Word,
      let raw := (runProg emptyOracle gen x).val
      let qs := decodeWordList raw.length raw
      let ans := qs.map A
      wordToBool (runProg emptyOracle eval (pairWord x ans)).val = L x)

/-- Concrete polynomial-time nondeterministic oracle machine specification. -/
structure ConcreteNPOracleMachine where
  -- Verifier oracle program invoked on `pairWord x w`.
  prog : OracleProg
  -- Witness-length polynomial constant.
  wConst : Nat
  -- Witness-length polynomial degree.
  wDeg : Nat
  -- Step-count polynomial constant.
  tConst : Nat
  -- Step-count polynomial degree.
  tDeg : Nat

/-- Witness length bound `wConst * (n + 1) ^ wDeg` of a `ConcreteNPOracleMachine`. -/
def ConcreteNPOracleMachine.wBound (M : ConcreteNPOracleMachine) (n : Nat) : Nat :=
  M.wConst * (n + 1) ^ M.wDeg

/-- Step (and query-length) bound `tConst * (n + 1) ^ tDeg` of a `ConcreteNPOracleMachine`. -/
def ConcreteNPOracleMachine.tBound (M : ConcreteNPOracleMachine) (n : Nat) : Nat :=
  M.tConst * (n + 1) ^ M.tDeg

/-- Uniform-over-all-oracles polynomial clock certificate for a `ConcreteNPOracleMachine`. -/
def ConcreteNPOracleMachine.WellClocked (M : ConcreteNPOracleMachine) : Prop :=
  ∀ (O : Word → Bool) (x w : Word),
    w.length ≤ M.wBound x.length →
    (runProg O M.prog (pairWord x w)).steps ≤ M.tBound x.length

/-- Nondeterministic acceptance predicate of `M` relative to oracle `A`. -/
def ConcreteNPOracleMachine.accepts (M : ConcreteNPOracleMachine) (A : Word → Bool) (x : Word) : Prop :=
  ∃ w : Word, w.length ≤ M.wBound x.length ∧
    wordToBool (runProg A M.prog (pairWord x w)).val = true

/-- Concrete nondeterministic polynomial-time oracle class `NP^A`. -/
def InNPOracle (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ M : ConcreteNPOracleMachine, M.WellClocked ∧ ∀ x : Word, L x = true ↔ M.accepts A x

/-- Class-relativized deterministic polynomial time `P^𝒞`. -/
def InPClass (𝒞 : (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  ∃ A : Word → Bool, 𝒞 A ∧ InPOracle A L

/-- Class-relativized nondeterministic polynomial time `NP^𝒞`. -/
def InNPClass (𝒞 : (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  ∃ A : Word → Bool, 𝒞 A ∧ InNPOracle A L

/-- `P^{NE}`: polynomial-time deterministic oracle access to an `NE` oracle. -/
abbrev InP_NE := InPClass ConcreteNE

/-- `NP^{NE}`: polynomial-time nondeterministic oracle access to an `NE` oracle. -/
abbrev InNP_NE := InNPClass ConcreteNE

/-- Concrete Strong Exponential Hierarchy `SEH_k`:
`SEH_0 = E`, `SEH_1 = NE`, `SEH_2 = P^{NE}`, `SEH_3 = NP^{NE}`, and `SEH_{k+1} = NP^{SEH_k}`
for all `k ≥ 3` (and unconditionally `SEH_3 = NP^{SEH_2}` as proved in `seh_three_eq_np_p_ne`). -/
def SEH : Nat → (Word → Bool) → Prop
  | 0 => ConcreteE
  | 1 => ConcreteNE
  | 2 => InP_NE
  | 3 => InNP_NE
  | k + 4 => InNPClass (SEH (k + 3))

/-- The full Strong Exponential Hierarchy `SEH := ⋃_k SEH_k`. -/
def InSEH (L : Word → Bool) : Prop := ∃ k : Nat, SEH k L

/-! ### Non-Vacuity of `ConcreteE` (Injective Program Encoding & Diagonalization) -/

/-- Injective encoding of binary words into `Nat`. -/
def encodeWordNat : Word → Nat
  | [] => 0
  | false :: xs => 2 * encodeWordNat xs + 1
  | true :: xs => 2 * encodeWordNat xs + 2

private theorem encodeWordNat_injective : Function.Injective encodeWordNat := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons b bs => cases b <;> simp [encodeWordNat] at h
  | cons a as ih =>
    intro v h
    cases v with
    | nil => cases a <;> simp [encodeWordNat] at h
    | cons b bs =>
      cases a <;> cases b <;> simp only [encodeWordNat] at h
      · exact congrArg (false :: ·) (ih (by omega))
      · omega
      · omega
      · exact congrArg (true :: ·) (ih (by omega))

/-- Injective Gödel numbering `OracleProg → Nat` via `Nat.pair`, certifying countability. -/
def encodeProg : OracleProg → Nat
  | .const w => Nat.pair 0 (encodeWordNat w)
  | .id => Nat.pair 1 0
  | .cons b p => Nat.pair 2 (Nat.pair (if b then 1 else 0) (encodeProg p))
  | .isNil p => Nat.pair 3 (encodeProg p)
  | .head p => Nat.pair 4 (encodeProg p)
  | .tail p => Nat.pair 5 (encodeProg p)
  | .lenUnary p => Nat.pair 6 (encodeProg p)
  | .append p q => Nat.pair 7 (Nat.pair (encodeProg p) (encodeProg q))
  | .pair p q => Nat.pair 8 (Nat.pair (encodeProg p) (encodeProg q))
  | .fst p => Nat.pair 9 (encodeProg p)
  | .snd p => Nat.pair 10 (encodeProg p)
  | .isPair p => Nat.pair 11 (encodeProg p)
  | .eqWord p q => Nat.pair 12 (Nat.pair (encodeProg p) (encodeProg q))
  | .ltWord p q => Nat.pair 13 (Nat.pair (encodeProg p) (encodeProg q))
  | .lenLe p q => Nat.pair 14 (Nat.pair (encodeProg p) (encodeProg q))
  | .notB p => Nat.pair 15 (encodeProg p)
  | .andB p q => Nat.pair 16 (Nat.pair (encodeProg p) (encodeProg q))
  | .binInc p => Nat.pair 17 (encodeProg p)
  | .binDec p => Nat.pair 18 (encodeProg p)
  | .binMidUp p q => Nat.pair 19 (Nat.pair (encodeProg p) (encodeProg q))
  | .lenLeExp c b t => Nat.pair 20 (Nat.pair c (Nat.pair (encodeProg b) (encodeProg t)))
  | .comp g f => Nat.pair 21 (Nat.pair (encodeProg g) (encodeProg f))
  | .ite c t e => Nat.pair 22 (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg e)))
  | .iter b i s => Nat.pair 23 (Nat.pair (encodeProg b) (Nat.pair (encodeProg i) (encodeProg s)))
  | .query arg => Nat.pair 24 (encodeProg arg)

private theorem pair_eq_iff {a b c d : Nat} : Nat.pair a b = Nat.pair c d ↔ a = c ∧ b = d :=
  ⟨fun h => by
    have hu := congrArg Nat.unpair h
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hu
    exact hu,
   fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- `encodeProg` is injective on all `OracleProg` programs. -/
theorem encodeProg_injective : Function.Injective encodeProg := by
  intro p
  induction p with
  | const w =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg OracleProg.const (encodeWordNat_injective h)
  | id =>
    intro q h; cases q <;> simp [encodeProg] at h
    rfl
  | cons b p ih =>
    intro q h; cases q <;> simp [encodeProg] at h
    rename_i b' p'
    have hb : b = b' := by cases b <;> cases b' <;> simp at h ⊢
    exact hb ▸ congrArg (OracleProg.cons b) (ih h.2)
  | isNil p ih =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg OracleProg.isNil (ih h)
  | head p ih =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg OracleProg.head (ih h)
  | tail p ih =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg OracleProg.tail (ih h)
  | lenUnary p ih =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg OracleProg.lenUnary (ih h)
  | append p₁ p₂ ih₁ ih₂ =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg₂ OracleProg.append (ih₁ h.1) (ih₂ h.2)
  | pair p₁ p₂ ih₁ ih₂ =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg₂ OracleProg.pair (ih₁ h.1) (ih₂ h.2)
  | fst p ih =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg OracleProg.fst (ih h)
  | snd p ih =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg OracleProg.snd (ih h)
  | isPair p ih =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg OracleProg.isPair (ih h)
  | eqWord p₁ p₂ ih₁ ih₂ =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg₂ OracleProg.eqWord (ih₁ h.1) (ih₂ h.2)
  | ltWord p₁ p₂ ih₁ ih₂ =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg₂ OracleProg.ltWord (ih₁ h.1) (ih₂ h.2)
  | lenLe p₁ p₂ ih₁ ih₂ =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg₂ OracleProg.lenLe (ih₁ h.1) (ih₂ h.2)
  | notB p ih =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg OracleProg.notB (ih h)
  | andB p₁ p₂ ih₁ ih₂ =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg₂ OracleProg.andB (ih₁ h.1) (ih₂ h.2)
  | binInc p ih =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg OracleProg.binInc (ih h)
  | binDec p ih =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg OracleProg.binDec (ih h)
  | binMidUp p₁ p₂ ih₁ ih₂ =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg₂ OracleProg.binMidUp (ih₁ h.1) (ih₂ h.2)
  | lenLeExp c b t ihb iht =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact h.1 ▸ congrArg₂ (OracleProg.lenLeExp c) (ihb h.2.1) (iht h.2.2)
  | comp g f ihg ihf =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg₂ OracleProg.comp (ihg h.1) (ihf h.2)
  | ite c t e ihc iht ihe =>
    intro q h; cases q <;> simp [encodeProg] at h
    rw [ihc h.1, iht h.2.1, ihe h.2.2]
  | iter b i s ihb ihi ihs =>
    intro q h; cases q <;> simp [encodeProg] at h
    rw [ihb h.1, ihi h.2.1, ihs h.2.2]
  | query arg ih =>
    intro q h; cases q <;> simp [encodeProg] at h
    exact congrArg OracleProg.query (ih h)

/-- Diagonal language against all oracle-free `OracleProg` deciders. -/
noncomputable def diagConcreteE (x : Word) : Bool :=
  open Classical in
  if h : ∃ p : OracleProg, encodeProg p = bitsToNat x then
    !(wordToBool (runProg emptyOracle (Classical.choose h) x).val)
  else
    false

/-- **Non-Vacuity of `ConcreteE`:** `diagConcreteE` cannot be decided by any oracle-free
`OracleProg`, so `ConcreteE` is strictly non-vacuous. -/
theorem concreteE_non_vacuous : ∃ L : Word → Bool, ¬ ConcreteE L := by
  refine ⟨diagConcreteE, ?_⟩
  rintro ⟨p, c, _, hdec⟩
  let x := natToBits (encodeProg p)
  have hx := (hdec x).2
  have hex : ∃ p' : OracleProg, encodeProg p' = bitsToNat x := ⟨p, by simp [x]⟩
  have hch : Classical.choose hex = p :=
    encodeProg_injective ((Classical.choose_spec hex).trans (by simp [x]))
  have hdiag : diagConcreteE x = !(wordToBool (runProg emptyOracle p x).val) := by
    simp only [diagConcreteE, hex, ↓reduceDIte, hch]
  rw [hdiag] at hx
  cases hb : wordToBool (runProg emptyOracle p x).val <;> rw [hb] at hx <;> cases hx

/-! ### Unconditional Structural Inclusions and Closure Properties -/

/-- `E ⊆ NE`: every deterministic exponential-time language is in `NE` by ignoring the witness. -/
theorem concreteE_subset_concreteNE {L : Word → Bool} (h : ConcreteE L) : ConcreteNE L := by
  obtain ⟨p, c, hfree, hrun⟩ := h
  refine ⟨.comp p (.fst .id), 0, c + 4, by simp [OracleProg.isOracleFree, hfree], ?_, ?_⟩
  · intro x w hw
    have hw1 : w.length ≤ 1 := by simpa using hw
    have hsteps := (hrun x).1
    simp only [runProg, unpairWord_pairWord, pairWord_length]
    have hlin : 2 * x.length + w.length + 1 + 1 + 1 + 1 ≤ 2 ^ (x.length + 3) := by
      have hpow : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
      have hmul : 2 ^ (x.length + 3) = 8 * 2 ^ x.length := by
        rw [Nat.pow_add]; ring
      omega
    have hpow1 : 2 ^ (c * x.length + c) ≤ 2 ^ ((c + 3) * x.length + (c + 3)) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hpow2 : 2 ^ (x.length + 3) ≤ 2 ^ ((c + 3) * x.length + (c + 3)) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hpow3 : 2 ^ ((c + 3) * x.length + (c + 3)) + 2 ^ ((c + 3) * x.length + (c + 3)) ≤
        2 ^ ((c + 4) * x.length + (c + 4)) := by
      have : 2 ^ ((c + 3) * x.length + (c + 3) + 1) ≤ 2 ^ ((c + 4) * x.length + (c + 4)) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith)
      rw [Nat.pow_succ] at this
      omega
    omega
  · intro x
    simp only [runProg, unpairWord_pairWord, (hrun x).2]
    exact ⟨fun hL => ⟨[], by simp, hL⟩, fun ⟨_, _, hL⟩ => hL⟩

/-- Every oracle `A` is decided in `P^A` with 1 query (`.query .id`). -/
theorem self_in_inPOracle (A : Word → Bool) : InPOracle A A := by
  refine ⟨.query .id, 2, 1, ?_, ?_⟩
  · intro O x
    simp only [runProg, Nat.pow_one]
    omega
  · intro x
    simp [runProg]

/-- `NE ⊆ P^{NE}`. -/
theorem concreteNE_subset_p_ne {L : Word → Bool} (h : ConcreteNE L) : InP_NE L :=
  ⟨L, h, self_in_inPOracle L⟩

/-- `P^A ⊆ NP^A`: every deterministic polynomial-time oracle language is in `NP^A`. -/
theorem inPOracle_subset_inNPOracle {A L : Word → Bool} (h : InPOracle A L) : InNPOracle A L := by
  obtain ⟨p, c, d, hsteps, hdec⟩ := h
  refine ⟨⟨.comp p (.fst .id), 0, 0, c + 4, d + 1⟩, ?_, ?_⟩
  · intro O x w hw
    have hw0 : w.length = 0 := by simpa [ConcreteNPOracleMachine.wBound] using hw
    have hp := hsteps O x
    simp only [ConcreteNPOracleMachine.tBound, runProg, unpairWord_pairWord, pairWord_length, hw0]
    have hpow : (x.length + 1) ^ d ≤ (x.length + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)
    have hlin : x.length + 1 ≤ (x.length + 1) ^ (d + 1) := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.succ_pos d)
    nlinarith
  · intro x
    simp only [ConcreteNPOracleMachine.accepts, ConcreteNPOracleMachine.wBound,
      runProg, unpairWord_pairWord, hdec x]
    exact ⟨fun hL => ⟨[], by simp, hL⟩, fun ⟨_, _, hL⟩ => hL⟩

/-- `P^{NE} ⊆ NP^{NE}`. -/
theorem p_ne_subset_np_ne {L : Word → Bool} (h : InP_NE L) : InNP_NE L :=
  let ⟨A, hA, hP⟩ := h; ⟨A, hA, inPOracle_subset_inNPOracle hP⟩

/-- `P^A` is closed under complement. -/
theorem p_oracle_compl_closed {A L : Word → Bool} (h : InPOracle A L) :
    InPOracle A (fun x => !L x) := by
  obtain ⟨p, c, d, hsteps, hdec⟩ := h
  refine ⟨.notB p, c + 1, d, ?_, ?_⟩
  · intro O x
    have hp := hsteps O x
    have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
    simp only [runProg]
    nlinarith
  · intro x
    simp [runProg, hdec x]

/-- `P^{NE}` is closed under complement (`co-P^{NE} = P^{NE}`). -/
theorem p_ne_compl_closed {L : Word → Bool} (h : InP_NE L) : InP_NE (fun x => !L x) :=
  let ⟨A, hA, hP⟩ := h; ⟨A, hA, p_oracle_compl_closed hP⟩

/-- `P^A_{||} ⊆ P^A`: any parallel polynomial-time oracle machine can be simulated adaptively by
querying each generated query sequentially in a bounded `repeat` loop. -/
theorem inPParallelOracle_subset_inPOracle {A L : Word → Bool} (h : InPParallelOracle A L) :
    InPOracle A L := by
  obtain ⟨gen, eval, c, d, hgenFree, hevalFree, hgenSteps, hevalSteps, hdec⟩ := h
  let remExpr : OracleProg := .fst (.snd .id)
  let revExpr : OracleProg := .snd (.snd .id)
  let stepPeel : OracleProg :=
    .ite (.isPair remExpr)
      (.pair (.snd remExpr)
        (.ite (.query (.fst remExpr)) (.cons true revExpr) (.cons false revExpr)))
      (.snd .id)
  let stepRev : OracleProg :=
    .ite (.isNil (.fst (.snd .id)))
      (.snd .id)
      (.pair (.tail (.fst (.snd .id)))
        (.ite (.head (.fst (.snd .id)))
          (.cons true (.snd (.snd .id)))
          (.cons false (.snd (.snd .id)))))
  let collectRev : OracleProg :=
    .snd (.iter gen (.pair gen (.const [])) stepPeel)
  let collectAns : OracleProg :=
    .snd (.iter gen (.pair collectRev (.const [])) stepRev)
  let simProg : OracleProg :=
    .comp eval (.pair .id collectAns)
  have hpeel_spec : ∀ (O : Word → Bool) (x : Word) (n : Nat) (rem rev : Word) (acc : ProgResult),
      acc.val = pairWord rem rev →
      ∃ rem',
        (runRepeat (runProg O stepPeel) x n acc).val =
          pairWord rem' (((decodeWordList n rem).map O).reverse ++ rev) ∧
        (runRepeat (runProg O stepPeel) x n acc).steps ≤
          acc.steps + n * (16 * x.length + 30 * (rem.length + rev.length + n) + 60) := by
    intro O x n
    induction n with
    | zero =>
      intro rem rev acc hacc
      exact ⟨rem, by simp [runRepeat, decodeWordList, hacc], by simp [runRepeat]⟩
    | succ n ih =>
      intro rem rev acc hacc
      simp only [runRepeat, decodeWordList]
      let acc' : ProgResult :=
        { val := (runProg O stepPeel (pairWord x acc.val)).val
          steps := acc.steps + (runProg O stepPeel (pairWord x acc.val)).steps + 2 * x.length + 1
          queries := acc.queries ++ (runProg O stepPeel (pairWord x acc.val)).queries }
      cases hu : unpairWord rem with
      | none =>
        have hstep_val : acc'.val = pairWord rem rev := by
          simp [acc', stepPeel, remExpr, runProg, hacc, hu]
        have hstep_steps : (runProg O stepPeel (pairWord x acc.val)).steps ≤
            14 * x.length + 26 * (rem.length + rev.length) + 50 := by
          simp only [stepPeel, remExpr, runProg, hacc, unpairWord_pairWord, hu, Option.isSome_none,
            wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, pairWord_length]
          omega
        obtain ⟨rem', hval', hst'⟩ := ih rem rev acc' hstep_val
        have hzero : decodeWordList n rem = [] := by cases n <;> simp [decodeWordList, hu]
        refine ⟨rem', ?_, ?_⟩
        · simpa [acc', hzero] using hval'
        · have hmul : n * (16 * x.length + 30 * (rem.length + rev.length + n) + 60) ≤
              n * (16 * x.length + 30 * (rem.length + rev.length + (n + 1)) + 60) :=
            Nat.mul_le_mul_left n (by omega)
          have h1 : (n + 1) * (16 * x.length + 30 * (rem.length + rev.length + (n + 1)) + 60) =
              n * (16 * x.length + 30 * (rem.length + rev.length + (n + 1)) + 60) +
              (16 * x.length + 30 * (rem.length + rev.length + (n + 1)) + 60) := by
            rw [Nat.add_mul, Nat.one_mul]
          dsimp only [acc'] at hst'
          omega
      | some qr =>
        rcases qr with ⟨q, rest⟩
        have hqlen : q.length ≤ rem.length := unpairWord_fst_len_le hu
        have hrestlen : rest.length ≤ rem.length := unpairWord_snd_len_le hu
        have hstep_val : acc'.val = pairWord rest (O q :: rev) := by
          cases hOq : O q <;>
            simp [acc', stepPeel, remExpr, revExpr, runProg, hacc, hu, hOq]
        have hstep_steps : (runProg O stepPeel (pairWord x acc.val)).steps ≤
            14 * x.length + 26 * (rem.length + rev.length) + 50 := by
          cases hOq : O q <;>
            simp only [stepPeel, remExpr, revExpr, runProg, hacc, unpairWord_pairWord, hu,
              Option.isSome_some, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, hOq,
              pairWord_length, List.length_cons] <;>
            omega
        obtain ⟨rem', hval', hst'⟩ := ih rest (O q :: rev) acc' hstep_val
        refine ⟨rem', ?_, ?_⟩
        · simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact hval'
        · dsimp only [acc'] at hst'
          simp only [List.length_cons] at hst'
          have hmul : n * (16 * x.length + 30 * (rest.length + (rev.length + 1) + n) + 60) ≤
              n * (16 * x.length + 30 * (rem.length + rev.length + (n + 1)) + 60) :=
            Nat.mul_le_mul_left n (by omega)
          have h1 : (n + 1) * (16 * x.length + 30 * (rem.length + rev.length + (n + 1)) + 60) =
              n * (16 * x.length + 30 * (rem.length + rev.length + (n + 1)) + 60) +
              (16 * x.length + 30 * (rem.length + rev.length + (n + 1)) + 60) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
  have hrev_spec : ∀ (O : Word → Bool) (x : Word) (n : Nat) (src dst : Word) (acc : ProgResult),
      acc.val = pairWord src dst →
      src.length ≤ n →
      (runRepeat (runProg O stepRev) x n acc).val = pairWord [] (src.reverse ++ dst) ∧
      (runRepeat (runProg O stepRev) x n acc).steps ≤
        acc.steps + n * (16 * x.length + 30 * (src.length + dst.length + n) + 60) := by
    intro O x n
    induction n with
    | zero =>
      intro src dst acc hacc hlen
      have hs : src = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hs
      exact ⟨by simp [runRepeat, hacc], by simp [runRepeat]⟩
    | succ n ih =>
      intro src dst acc hacc hlen
      simp only [runRepeat]
      let acc' : ProgResult :=
        { val := (runProg O stepRev (pairWord x acc.val)).val
          steps := acc.steps + (runProg O stepRev (pairWord x acc.val)).steps + 2 * x.length + 1
          queries := acc.queries ++ (runProg O stepRev (pairWord x acc.val)).queries }
      cases src with
      | nil =>
        have hstep_val : acc'.val = pairWord [] dst := by
          simp [acc', stepRev, runProg, hacc]
        have hstep_steps : (runProg O stepRev (pairWord x acc.val)).steps ≤
            14 * x.length + 26 * dst.length + 50 := by
          simp only [stepRev, runProg, hacc, unpairWord_pairWord, List.isEmpty_nil,
            wordToBool_singleton, ↓reduceIte, pairWord_length, List.length_nil]
          omega
        obtain ⟨hval', hst'⟩ := ih [] dst acc' hstep_val (Nat.zero_le n)
        refine ⟨hval', ?_⟩
        dsimp only [acc'] at hst'
        simp only [List.length_nil] at hst' ⊢
        have hmul : n * (16 * x.length + 30 * (0 + dst.length + n) + 60) ≤
            n * (16 * x.length + 30 * (0 + dst.length + (n + 1)) + 60) :=
          Nat.mul_le_mul_left n (by omega)
        have h1 : (n + 1) * (16 * x.length + 30 * (0 + dst.length + (n + 1)) + 60) =
            n * (16 * x.length + 30 * (0 + dst.length + (n + 1)) + 60) +
            (16 * x.length + 30 * (0 + dst.length + (n + 1)) + 60) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      | cons b bs =>
        have hstep_val : acc'.val = pairWord bs (b :: dst) := by
          cases b <;> simp [acc', stepRev, runProg, hacc]
        have hstep_steps : (runProg O stepRev (pairWord x acc.val)).steps ≤
            14 * x.length + 26 * ((b :: bs).length + dst.length) + 50 := by
          cases b <;>
            simp only [stepRev, runProg, hacc, unpairWord_pairWord, List.isEmpty_cons,
              wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
              pairWord_length, List.length_cons] <;>
            omega
        have hblen : bs.length ≤ n := by simp at hlen; omega
        obtain ⟨hval', hst'⟩ := ih bs (b :: dst) acc' hstep_val hblen
        refine ⟨?_, ?_⟩
        · simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          exact hval'
        · dsimp only [acc'] at hst'
          simp only [List.length_cons] at hst' hstep_steps ⊢
          have hmul : n * (16 * x.length + 30 * (bs.length + (dst.length + 1) + n) + 60) ≤
              n * (16 * x.length + 30 * (bs.length + 1 + dst.length + (n + 1)) + 60) :=
            Nat.mul_le_mul_left n (by omega)
          have h1 : (n + 1) * (16 * x.length + 30 * (bs.length + 1 + dst.length + (n + 1)) + 60) =
              n * (16 * x.length + 30 * (bs.length + 1 + dst.length + (n + 1)) + 60) +
              (16 * x.length + 30 * (bs.length + 1 + dst.length + (n + 1)) + 60) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
  have hdecode_len : ∀ (n : Nat) (u : Word), (decodeWordList n u).length ≤ n := by
    intro n
    induction n with
    | zero => intro _; simp [decodeWordList]
    | succ n ih =>
      intro u
      simp only [decodeWordList]
      cases unpairWord u with
      | none => simp
      | some qr => simp only [List.length_cons]; exact Nat.succ_le_succ (ih qr.2)
  let K := 4000 * (c + 1) ^ 2 + 4000
  refine ⟨simProg, K, 2 * d + 2, ?_, ?_⟩
  · intro O x
    have hgf := (runProg_oracleFree_eq hgenFree O emptyOracle x).1
    have hgs : (runProg O gen x).steps ≤ c * (x.length + 1) ^ d := by rw [hgf]; exact hgenSteps x
    have hraw_le : (runProg O gen x).val.length ≤ x.length + c * (x.length + 1) ^ d :=
      Nat.le_trans (runProg_val_length_le O gen x) (by omega)
    let raw := (runProg O gen x).val
    let revAns := ((decodeWordList raw.length raw).map O).reverse
    let acc1 : ProgResult :=
      ⟨pairWord raw [],
        (runProg O gen x).steps + ((runProg O gen x).steps + (0 + 1) + 2 * raw.length + 0 + 2) + 1,
        (runProg O gen x).queries ++ ((runProg O gen x).queries ++ [])⟩
    obtain ⟨rem', hpeel_v, hpeel_s⟩ := hpeel_spec O x raw.length raw [] acc1 rfl
    have hrev_val : (runProg O collectRev x).val = revAns := by
      change (match unpairWord (runRepeat (runProg O stepPeel) x raw.length acc1).val with
        | some (_, b) => b | none => []) = revAns
      rw [hpeel_v, unpairWord_pairWord, List.append_nil]
    have hrevAns_len : revAns.length ≤ raw.length := by
      simp only [revAns, List.length_reverse, List.length_map]
      exact hdecode_len raw.length raw
    have hcr_steps : (runProg O collectRev x).steps ≤
        2 * (acc1.steps + raw.length * (16 * x.length + 60 * raw.length + 60)) + x.length + 1 := by
      have hvl : (runRepeat (runProg O stepPeel) x raw.length acc1).val.length ≤
          x.length + (runRepeat (runProg O stepPeel) x raw.length acc1).steps :=
        runProg_val_length_le O (.iter gen (.pair gen (.const [])) stepPeel) x
      change (runRepeat (runProg O stepPeel) x raw.length acc1).steps +
        (runRepeat (runProg O stepPeel) x raw.length acc1).val.length + 1 ≤ _
      simp only [List.length_nil, Nat.add_zero] at hpeel_s
      have hmul : raw.length * (16 * x.length + 30 * (raw.length + raw.length) + 60) ≤
          raw.length * (16 * x.length + 60 * raw.length + 60) :=
        Nat.mul_le_mul_left raw.length (by omega)
      omega
    let acc2 : ProgResult :=
      ⟨pairWord (runProg O collectRev x).val [],
        (runProg O gen x).steps +
          ((runProg O collectRev x).steps + (0 + 1) + 2 * (runProg O collectRev x).val.length + 0 + 2) + 1,
        (runProg O gen x).queries ++ ((runProg O collectRev x).queries ++ [])⟩
    obtain ⟨hrev_v2, hrev_s2⟩ := hrev_spec O x raw.length revAns [] acc2 (by simp [acc2, hrev_val]) hrevAns_len
    have hca_val : (runProg O collectAns x).val = (decodeWordList raw.length raw).map O := by
      change (match unpairWord (runRepeat (runProg O stepRev) x raw.length acc2).val with
        | some (_, b) => b | none => []) = _
      rw [hrev_v2, unpairWord_pairWord, List.append_nil]
      simp [revAns]
    have hca_steps : (runProg O collectAns x).steps ≤
        2 * (acc2.steps + raw.length * (16 * x.length + 60 * raw.length + 60)) + x.length + 1 := by
      have hvl : (runRepeat (runProg O stepRev) x raw.length acc2).val.length ≤
          x.length + (runRepeat (runProg O stepRev) x raw.length acc2).steps :=
        runProg_val_length_le O (.iter gen (.pair collectRev (.const [])) stepRev) x
      change (runRepeat (runProg O stepRev) x raw.length acc2).steps +
        (runRepeat (runProg O stepRev) x raw.length acc2).val.length + 1 ≤ _
      have hmul : raw.length * (16 * x.length + 30 * (revAns.length + 0 + raw.length) + 60) ≤
          raw.length * (16 * x.length + 60 * raw.length + 60) :=
        Nat.mul_le_mul_left raw.length (by omega)
      simp only [List.length_nil] at hrev_s2
      omega
    have hans_len : (runProg O collectAns x).val.length ≤ x.length + c * (x.length + 1) ^ d := by
      rw [hca_val, List.length_map]
      exact Nat.le_trans (hdecode_len raw.length raw) hraw_le
    have hef := (runProg_oracleFree_eq hevalFree O emptyOracle (pairWord x (runProg O collectAns x).val)).1
    have hes : (runProg O eval (pairWord x (runProg O collectAns x).val)).steps ≤
        c * (x.length + 1) ^ d := by
      rw [hef]; exact hevalSteps x _ hans_len
    simp only [simProg, runProg]
    let N := x.length + 1
    let P := (c + 1) * N ^ (d + 1)
    have hN_pow : N ^ d ≤ N ^ (d + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_succ d)
    have hN_le : N ≤ N ^ (d + 1) := by
      have h1 : N ^ 1 ≤ N ^ (d + 1) := Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.succ_pos d)
      simpa using h1
    have hN_le_P : N ≤ P := by
      dsimp only [P]
      calc N ≤ 1 * N ^ (d + 1) := by simpa using hN_le
        _ ≤ (c + 1) * N ^ (d + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos c)
    have hP_pos : 1 ≤ P := Nat.le_trans (Nat.succ_pos _) hN_le_P
    have hx_le_P : x.length ≤ P := by dsimp only [N] at hN_le_P; omega
    have hcd_le_P : c * N ^ d ≤ P := by
      dsimp only [P]
      exact Nat.mul_le_mul (Nat.le_succ c) hN_pow
    have hgs_P : (runProg O gen x).steps ≤ P := Nat.le_trans hgs hcd_le_P
    have hes_P : (runProg O eval (pairWord x (runProg O collectAns x).val)).steps ≤ P :=
      Nat.le_trans hes hcd_le_P
    have hraw_P : raw.length ≤ 2 * P := by
      have : raw.length ≤ x.length + c * N ^ d := hraw_le
      omega
    have hP_le_P2 : P ≤ P * P := Nat.le_mul_of_pos_left P hP_pos
    have hquad : raw.length * (16 * x.length + 60 * raw.length + 60) ≤ 400 * (P * P) := by
      have h1 : 16 * x.length + 60 * raw.length + 60 ≤ 200 * P := by omega
      calc raw.length * (16 * x.length + 60 * raw.length + 60)
          ≤ (2 * P) * (200 * P) := Nat.mul_le_mul hraw_P h1
        _ = 400 * (P * P) := by ring
    have hacc1_P : acc1.steps ≤ 10 * P := by
      dsimp only [acc1]; omega
    have hcr_P : (runProg O collectRev x).steps ≤ 900 * (P * P) := by omega
    have hacc2_P : acc2.steps ≤ 920 * (P * P) := by
      dsimp only [acc2]; rw [hrev_val]; omega
    have hca_P : (runProg O collectAns x).steps ≤ 2700 * (P * P) := by omega
    have hans_P : (runProg O collectAns x).val.length ≤ 2 * P := by
      have : (runProg O collectAns x).val.length ≤ x.length + c * N ^ d := hans_len
      omega
    have hP2_eq : P * P = (c + 1) ^ 2 * N ^ (2 * d + 2) := by
      dsimp only [P]
      calc ((c + 1) * N ^ (d + 1)) * ((c + 1) * N ^ (d + 1))
          = (c + 1) ^ 2 * (N ^ (d + 1) * N ^ (d + 1)) := by ring
        _ = (c + 1) ^ 2 * N ^ (2 * d + 2) := by rw [← pow_add, show d + 1 + (d + 1) = 2 * d + 2 by omega]
    have htot : (1 + (runProg O collectAns x).steps + 2 * x.length + (runProg O collectAns x).val.length + 2) +
        (runProg O eval (pairWord x (runProg O collectAns x).val)).steps + 1 ≤ 4000 * (P * P) := by
      omega
    have hfinal : 4000 * (P * P) ≤ K * N ^ (2 * d + 2) := by
      rw [hP2_eq]
      dsimp only [K]
      have h1 : 4000 * ((c + 1) ^ 2 * N ^ (2 * d + 2)) = (4000 * (c + 1) ^ 2) * N ^ (2 * d + 2) := by ring
      rw [h1]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans htot hfinal
  · intro x
    have hgf := (runProg_oracleFree_eq hgenFree A emptyOracle x).1
    let raw := (runProg A gen x).val
    let revAns := ((decodeWordList raw.length raw).map A).reverse
    let acc1 : ProgResult :=
      ⟨pairWord raw [],
        (runProg A gen x).steps + ((runProg A gen x).steps + (0 + 1) + 2 * raw.length + 0 + 2) + 1,
        (runProg A gen x).queries ++ ((runProg A gen x).queries ++ [])⟩
    obtain ⟨rem', hpeel_v, _⟩ := hpeel_spec A x raw.length raw [] acc1 rfl
    have hrev_val : (runProg A collectRev x).val = revAns := by
      change (match unpairWord (runRepeat (runProg A stepPeel) x raw.length acc1).val with
        | some (_, b) => b | none => []) = revAns
      rw [hpeel_v, unpairWord_pairWord, List.append_nil]
    have hrevAns_len : revAns.length ≤ raw.length := by
      simp only [revAns, List.length_reverse, List.length_map]
      exact hdecode_len raw.length raw
    let acc2 : ProgResult :=
      ⟨pairWord (runProg A collectRev x).val [],
        (runProg A gen x).steps +
          ((runProg A collectRev x).steps + (0 + 1) + 2 * (runProg A collectRev x).val.length + 0 + 2) + 1,
        (runProg A gen x).queries ++ ((runProg A collectRev x).queries ++ [])⟩
    obtain ⟨hrev_v2, _⟩ := hrev_spec A x raw.length revAns [] acc2 (by simp [acc2, hrev_val]) hrevAns_len
    have hca_val : (runProg A collectAns x).val = (decodeWordList raw.length raw).map A := by
      change (match unpairWord (runRepeat (runProg A stepRev) x raw.length acc2).val with
        | some (_, b) => b | none => []) = _
      rw [hrev_v2, unpairWord_pairWord, List.append_nil]
      simp [revAns]
    have hef := (runProg_oracleFree_eq hevalFree A emptyOracle (pairWord x ((decodeWordList raw.length raw).map A))).1
    simp only [simProg, runProg, hca_val, hef]
    have hraw_eq : raw = (runProg emptyOracle gen x).val := by simp [raw, hgf]
    rw [hraw_eq]
    exact hdec x

/-- Disjoint union `A ⊕ B` of two languages: `false :: x ↦ A x`, `true :: x ↦ B x`, `[] ↦ false`. -/
def disjointUnion (A B : Word → Bool) : Word → Bool
  | [] => false
  | false :: x => A x
  | true :: x => B x

/-- `NE` is closed under disjoint union: if `A, B ∈ NE`, then `A ⊕ B ∈ NE`. -/
theorem concreteNE_disjointUnion {A B : Word → Bool} (hA : ConcreteNE A) (hB : ConcreteNE B) :
    ConcreteNE (disjointUnion A B) := by
  obtain ⟨pA, cwA, ctA, hfA, hsA, hdA⟩ := hA
  obtain ⟨pB, cwB, ctB, hfB, hsB, hdB⟩ := hB
  let cw := max cwA cwB
  let ct := max ctA ctB + cw + 9
  let prog : OracleProg :=
    .ite (.isNil (.fst .id))
      (.const [false])
      (.ite (.head (.fst .id))
        (.ite (.lenLeExp cwB (.tail (.fst .id)) (.snd .id))
          (.comp pB (.pair (.tail (.fst .id)) (.snd .id)))
          (.const [false]))
        (.ite (.lenLeExp cwA (.tail (.fst .id)) (.snd .id))
          (.comp pA (.pair (.tail (.fst .id)) (.snd .id)))
          (.const [false])))
  refine ⟨prog, cw, ct, by simp [prog, OracleProg.isOracleFree, hfA, hfB], ?_, ?_⟩
  · intro x w hw
    have hpow_helper : ∀ a b : Nat, a ≤ b → 2 ^ a ≤ 2 ^ b := fun _ _ h => Nat.pow_le_pow_right (by decide) h
    cases x with
    | nil =>
      simp only [prog, runProg, unpairWord_pairWord, List.isEmpty_nil, wordToBool, ↓reduceIte,
        pairWord_length, List.length_nil, List.length_singleton, Nat.mul_zero, Nat.zero_add]
      dsimp only [cw, ct] at hw ⊢
      have h1 : w.length ≤ 2 ^ max cwA cwB := by simpa using hw
      have hp : 2 ^ (max cwA cwB + 4) ≤ 2 ^ (max ctA ctB + max cwA cwB + 9) :=
        hpow_helper _ _ (by omega)
      have hp2 : 2 ^ (max cwA cwB + 4) = 16 * 2 ^ max cwA cwB := by rw [Nat.pow_add]; ring
      have hpos : 1 ≤ 2 ^ max cwA cwB := Nat.one_le_two_pow
      omega
    | cons b xs =>
      dsimp only [cw, ct] at hw ⊢
      let c0 := max ctA ctB + max cwA cwB + 1
      have hcw_le_c0 : max cwA cwB ≤ c0 := by dsimp only [c0]; omega
      have hctA_le_c0 : ctA ≤ c0 := by dsimp only [c0]; have := Nat.le_max_left ctA ctB; omega
      have hctB_le_c0 : ctB ≤ c0 := by dsimp only [c0]; have := Nat.le_max_right ctA ctB; omega
      have hwl : w.length ≤ 2 ^ (max cwA cwB * (xs.length + 1) + max cwA cwB) := by simpa using hw
      have hxs_pow : xs.length + 1 ≤ 2 ^ (xs.length + 1) := by
        have := Nat.lt_two_pow_self (n := xs.length + 1); omega
      have hbase_le : 2 ^ (max cwA cwB * (xs.length + 1) + max cwA cwB) ≤
          2 ^ (c0 * (xs.length + 1) + c0) :=
        hpow_helper _ _ (Nat.add_le_add (Nat.mul_le_mul_right _ hcw_le_c0) hcw_le_c0)
      have hxs_le : 2 ^ (xs.length + 1) ≤ 2 ^ (c0 * (xs.length + 1) + c0) :=
        hpow_helper _ _ (by
          have h1 : 1 ≤ c0 := by dsimp only [c0]; omega
          have h2 : 1 * (xs.length + 1) ≤ c0 * (xs.length + 1) := Nat.mul_le_mul_right _ h1
          omega)
      have hctA_le : 2 ^ (ctA * xs.length + ctA) ≤ 2 ^ (c0 * (xs.length + 1) + c0) :=
        hpow_helper _ _ (by
          have h1 : ctA * xs.length ≤ c0 * (xs.length + 1) :=
            Nat.mul_le_mul hctA_le_c0 (Nat.le_succ _)
          omega)
      have hctB_le : 2 ^ (ctB * xs.length + ctB) ≤ 2 ^ (c0 * (xs.length + 1) + c0) :=
        hpow_helper _ _ (by
          have h1 : ctB * xs.length ≤ c0 * (xs.length + 1) :=
            Nat.mul_le_mul hctB_le_c0 (Nat.le_succ _)
          omega)
      have hmul256 : 256 * 2 ^ (c0 * (xs.length + 1) + c0) ≤
          2 ^ ((max ctA ctB + max cwA cwB + 9) * (xs.length + 1) +
               (max ctA ctB + max cwA cwB + 9)) := by
        have hstep : 2 ^ (c0 * (xs.length + 1) + c0 + 8) ≤
            2 ^ ((max ctA ctB + max cwA cwB + 9) * (xs.length + 1) +
                 (max ctA ctB + max cwA cwB + 9)) :=
          hpow_helper _ _ (by
            have h1 : c0 * (xs.length + 1) ≤ (max ctA ctB + max cwA cwB + 9) * (xs.length + 1) :=
              Nat.mul_le_mul_right _ (by dsimp only [c0]; omega)
            dsimp only [c0] at h1 ⊢
            omega)
        rw [Nat.pow_add] at hstep
        simpa [Nat.mul_comm] using hstep
      have hpos_m : 1 ≤ 2 ^ (c0 * (xs.length + 1) + c0) := Nat.one_le_two_pow
      cases b
      · simp only [prog, runProg, unpairWord_pairWord, List.isEmpty_cons, wordToBool_singleton,
          Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, pairWord_length,
          List.length_cons, decide_eq_true_eq]
        split_ifs with hle
        · have hs := hsA xs w hle
          dsimp only
          omega
        · dsimp only
          simp only [List.length_nil]
          omega
      · simp only [prog, runProg, unpairWord_pairWord, List.isEmpty_cons, wordToBool_singleton,
          Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, pairWord_length,
          List.length_cons, decide_eq_true_eq]
        split_ifs with hle
        · have hs := hsB xs w hle
          dsimp only
          omega
        · dsimp only
          simp only [List.length_nil]
          omega
  · intro x
    cases x with
    | nil =>
      simp [disjointUnion, prog, runProg, unpairWord_pairWord, wordToBool]
    | cons b xs =>
      cases b
      · simp only [disjointUnion, hdA xs, prog, runProg, unpairWord_pairWord, List.isEmpty_cons,
          wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
          List.length_cons, decide_eq_true_eq]
        constructor
        · rintro ⟨w, hw, hacc⟩
          have hcw : cwA ≤ cw := Nat.le_max_left cwA cwB
          refine ⟨w, Nat.le_trans hw (Nat.pow_le_pow_right (by decide) (by nlinarith)), ?_⟩
          simp [hw, hacc]
        · rintro ⟨w, _, hacc⟩
          split_ifs at hacc with hle
          · exact ⟨w, hle, hacc⟩
          · simp [wordToBool] at hacc
      · simp only [disjointUnion, hdB xs, prog, runProg, unpairWord_pairWord, List.isEmpty_cons,
          wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
          List.length_cons, decide_eq_true_eq]
        constructor
        · rintro ⟨w, hw, hacc⟩
          have hcw : cwB ≤ cw := Nat.le_max_right cwA cwB
          refine ⟨w, Nat.le_trans hw (Nat.pow_le_pow_right (by decide) (by nlinarith)), ?_⟩
          simp [hw, hacc]
        · rintro ⟨w, _, hacc⟩
          split_ifs at hacc with hle
          · exact ⟨w, hle, hacc⟩
          · simp [wordToBool] at hacc

/-- `P^{P^A} ⊆ P^A`: oracle transitivity via syntactic inlining `inlineOracle`. -/
theorem inPOracle_trans {A B L : Word → Bool} (hB : InPOracle A B) (hL : InPOracle B L) :
    InPOracle A L := by
  obtain ⟨pN, cN, dN, hNsteps, hNdec⟩ := hB
  obtain ⟨pM, cM, dM, hMsteps, hMdec⟩ := hL
  let K := (cN * (cM + 1) ^ dN + 4) * cM + 1
  refine ⟨inlineOracle pN pM, K, dM * dN + dM, ?_, ?_⟩
  · intro O x
    let B' : Word → Bool := fun q => wordToBool (runProg O pN q).val
    have hM := hMsteps B' x
    let S := cN * (cM * (x.length + 1) ^ dM + 1) ^ dN
    have hqS : ∀ q ∈ (runProg B' pM x).queries, (runProg O pN q).steps ≤ S := by
      intro q hq
      have hql : q.length ≤ cM * (x.length + 1) ^ dM :=
        Nat.le_trans (runProg_query_length_le B' pM x q hq) hM
      exact Nat.le_trans (hNsteps O q)
        (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left (by omega) dN))
    have hsteps := (runProg_inlineOracle O pN pM x S hqS).2
    have hbase : cM * (x.length + 1) ^ dM + 1 ≤ (cM + 1) * (x.length + 1) ^ dM := by
      have h1 : 1 ≤ (x.length + 1) ^ dM := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have hS_le : S ≤ cN * (cM + 1) ^ dN * (x.length + 1) ^ (dM * dN) := by
      calc S ≤ cN * ((cM + 1) * (x.length + 1) ^ dM) ^ dN :=
            Nat.mul_le_mul_left cN (Nat.pow_le_pow_left hbase dN)
        _ = cN * (cM + 1) ^ dN * (x.length + 1) ^ (dM * dN) := by
            rw [mul_pow, ← pow_mul]; ring
    have h1 : 1 ≤ (x.length + 1) ^ (dM * dN) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hS4 : S + 4 ≤ (cN * (cM + 1) ^ dN + 4) * (x.length + 1) ^ (dM * dN) := by nlinarith
    calc (runProg O (inlineOracle pN pM) x).steps
        ≤ (S + 4) * (runProg B' pM x).steps := hsteps
      _ ≤ ((cN * (cM + 1) ^ dN + 4) * (x.length + 1) ^ (dM * dN)) * (cM * (x.length + 1) ^ dM) :=
          Nat.mul_le_mul hS4 hM
      _ = (cN * (cM + 1) ^ dN + 4) * cM * (x.length + 1) ^ (dM * dN + dM) := by
          rw [pow_add]; ring
      _ ≤ K * (x.length + 1) ^ (dM * dN + dM) :=
          Nat.mul_le_mul_right _ (by omega)
  · intro x
    have hBeq : (fun q => wordToBool (runProg A pN q).val) = B := funext hNdec
    have hval := (runProg_inlineOracle A pN pM x
      (cN * ((runProg B pM x).steps + 1) ^ dN)
      (fun q hq => by
        rw [hBeq] at hq
        have hql := runProg_query_length_le B pM x q hq
        exact Nat.le_trans (hNsteps A q) (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left (by omega) dN)))).1
    rw [hBeq] at hval
    rw [hval, hMdec x]

/-- `NP^{P^A} ⊆ NP^A`: oracle composition inside a nondeterministic polynomial-time verifier. -/
theorem inNPOracle_comp_inPOracle {A B L : Word → Bool}
    (hB : InPOracle A B) (hL : InNPOracle B L) : InNPOracle A L := by
  obtain ⟨pN, cN, dN, hNsteps, hNdec⟩ := hB
  obtain ⟨M, hMclk, hMdec⟩ := hL
  let K := (cN * (M.tConst + 1) ^ dN + 4) * M.tConst + 1
  refine ⟨⟨inlineOracle pN M.prog, M.wConst, M.wDeg, K, M.tDeg * dN + M.tDeg⟩, ?_, ?_⟩
  · intro O x w hw
    let B' : Word → Bool := fun q => wordToBool (runProg O pN q).val
    have hM := hMclk B' x w hw
    let S := cN * (M.tConst * (x.length + 1) ^ M.tDeg + 1) ^ dN
    have hqS : ∀ q ∈ (runProg B' M.prog (pairWord x w)).queries, (runProg O pN q).steps ≤ S := by
      intro q hq
      have hql : q.length ≤ M.tConst * (x.length + 1) ^ M.tDeg :=
        Nat.le_trans (runProg_query_length_le B' M.prog (pairWord x w) q hq) hM
      exact Nat.le_trans (hNsteps O q)
        (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left (by omega) dN))
    have hsteps := (runProg_inlineOracle O pN M.prog (pairWord x w) S hqS).2
    have hbase : M.tConst * (x.length + 1) ^ M.tDeg + 1 ≤ (M.tConst + 1) * (x.length + 1) ^ M.tDeg := by
      have h1 : 1 ≤ (x.length + 1) ^ M.tDeg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have hS_le : S ≤ cN * (M.tConst + 1) ^ dN * (x.length + 1) ^ (M.tDeg * dN) := by
      calc S ≤ cN * ((M.tConst + 1) * (x.length + 1) ^ M.tDeg) ^ dN :=
            Nat.mul_le_mul_left cN (Nat.pow_le_pow_left hbase dN)
        _ = cN * (M.tConst + 1) ^ dN * (x.length + 1) ^ (M.tDeg * dN) := by
            rw [mul_pow, ← pow_mul]; ring
    have h1 : 1 ≤ (x.length + 1) ^ (M.tDeg * dN) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hS4 : S + 4 ≤ (cN * (M.tConst + 1) ^ dN + 4) * (x.length + 1) ^ (M.tDeg * dN) := by nlinarith
    calc (runProg O (inlineOracle pN M.prog) (pairWord x w)).steps
        ≤ (S + 4) * (runProg B' M.prog (pairWord x w)).steps := hsteps
      _ ≤ ((cN * (M.tConst + 1) ^ dN + 4) * (x.length + 1) ^ (M.tDeg * dN)) *
            (M.tConst * (x.length + 1) ^ M.tDeg) := Nat.mul_le_mul hS4 hM
      _ = (cN * (M.tConst + 1) ^ dN + 4) * M.tConst * (x.length + 1) ^ (M.tDeg * dN + M.tDeg) := by
          rw [pow_add]; ring
      _ ≤ K * (x.length + 1) ^ (M.tDeg * dN + M.tDeg) :=
          Nat.mul_le_mul_right _ (by omega)
  · intro x
    rw [hMdec x]
    have hBeq : (fun q => wordToBool (runProg A pN q).val) = B := funext hNdec
    simp only [ConcreteNPOracleMachine.accepts, ConcreteNPOracleMachine.wBound]
    constructor <;> rintro ⟨w, hw, hacc⟩ <;> refine ⟨w, hw, ?_⟩
    · have hval := (runProg_inlineOracle A pN M.prog (pairWord x w)
        (cN * ((runProg B M.prog (pairWord x w)).steps + 1) ^ dN)
        (fun q hq => by
          rw [hBeq] at hq
          have hql := runProg_query_length_le B M.prog (pairWord x w) q hq
          exact Nat.le_trans (hNsteps A q) (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left (by omega) dN)))).1
      rw [hBeq] at hval
      rwa [hval]
    · have hval := (runProg_inlineOracle A pN M.prog (pairWord x w)
        (cN * ((runProg B M.prog (pairWord x w)).steps + 1) ^ dN)
        (fun q hq => by
          rw [hBeq] at hq
          have hql := runProg_query_length_le B M.prog (pairWord x w) q hq
          exact Nat.le_trans (hNsteps A q) (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left (by omega) dN)))).1
      rw [hBeq] at hval
      rwa [← hval]

/-- Every oracle `A` is in `NP^A`. -/
theorem self_in_inNPOracle (A : Word → Bool) : InNPOracle A A :=
  inPOracle_subset_inNPOracle (self_in_inPOracle A)

/-- `SEH 3 = NP^{SEH 2}` (`NP^{NE} = NP^{P^{NE}}`), matching the inductive definition `SEH_{k+1} = NP^{SEH_k}`
at `k = 2` as well as all `k ≥ 3`. -/
theorem seh_three_eq_np_p_ne (L : Word → Bool) : SEH 3 L ↔ InNPClass (SEH 2) L := by
  constructor
  · rintro ⟨A, hA, hNP⟩
    exact ⟨A, concreteNE_subset_p_ne hA, hNP⟩
  · rintro ⟨B, ⟨A, hA, hP⟩, hNP⟩
    exact ⟨A, hA, inNPOracle_comp_inPOracle hP hNP⟩

/-- Single-step monotonicity `SEH k ⊆ SEH (k + 1)` for every `k : Nat`. -/
theorem seh_mono_step (k : Nat) {L : Word → Bool} (h : SEH k L) : SEH (k + 1) L := by
  match k with
  | 0 => exact concreteE_subset_concreteNE h
  | 1 => exact concreteNE_subset_p_ne h
  | 2 => exact p_ne_subset_np_ne h
  | k + 3 => exact ⟨L, h, self_in_inNPOracle L⟩

/-- Full monotonicity `j ≤ k → SEH j ⊆ SEH k`. -/
theorem seh_mono {j k : Nat} (hjk : j ≤ k) {L : Word → Bool} (h : SEH j L) : SEH k L := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact seh_mono_step _ ih

/-! ## Section 4: Exact Census Function and Census-Table Characterization -/

/-- `wordsUpTo m` has no duplicate words. -/
theorem wordsUpTo_nodup (m : Nat) : (wordsUpTo m).Nodup := by
  induction m with
  | zero => simp [wordsUpTo]
  | succ m ih =>
    simp only [wordsUpTo, List.nodup_append]
    refine ⟨ih, wordsOfLen_nodup (m + 1), ?_⟩
    intro u hu v hv heq
    subst heq
    have h1 : u.length ≤ m := (mem_wordsUpTo_iff m u).mp hu
    have h2 : u.length = m + 1 := (mem_wordsOfLen_iff (m + 1) u).mp hv
    omega

/-- Concrete duplicate-free list of all `YES`-instances of oracle `A` of length `≤ m`. -/
def oracleYesList (A : Word → Bool) (m : Nat) : List Word :=
  (wordsUpTo m).filter (fun y => A y)

/-- `oracleYesList A m` has no duplicates. -/
theorem oracleYesList_nodup (A : Word → Bool) (m : Nat) : (oracleYesList A m).Nodup :=
  (wordsUpTo_nodup m).filter _

/-- Membership characterization of `oracleYesList A m`. -/
theorem mem_oracleYesList_iff (A : Word → Bool) (m : Nat) (y : Word) :
    y ∈ oracleYesList A m ↔ y.length ≤ m ∧ A y = true := by
  simp [oracleYesList, mem_wordsUpTo_iff]

/-- Finite set of all `YES`-instances of oracle `A` of length `≤ m`. -/
def oracleYesFinset (A : Word → Bool) (m : Nat) : Finset Word :=
  (oracleYesList A m).toFinset

/-- Membership characterization of `oracleYesFinset A m`. -/
theorem mem_oracleYesFinset_iff (A : Word → Bool) (m : Nat) (y : Word) :
    y ∈ oracleYesFinset A m ↔ y.length ≤ m ∧ A y = true := by
  simp [oracleYesFinset, mem_oracleYesList_iff]

/-- Exact census function `census(A, m) := |{ y : |y| ≤ m ∧ A y = true }|`. -/
def oracleCensus (A : Word → Bool) (m : Nat) : Nat :=
  (oracleYesList A m).length

/-- `oracleCensus A m` equals `(oracleYesFinset A m).card`. -/
theorem oracleCensus_eq_card (A : Word → Bool) (m : Nat) :
    oracleCensus A m = (oracleYesFinset A m).card := by
  unfold oracleCensus oracleYesFinset
  exact (List.toFinset_card_of_nodup (oracleYesList_nodup A m)).symm

/-- Exact upper bound `oracleCensus A m < 2 ^ (m + 1)` (since there are `2 ^ (m + 1) - 1` words
of length `≤ m`). -/
theorem oracleCensus_lt_two_pow (A : Word → Bool) (m : Nat) :
    oracleCensus A m < 2 ^ (m + 1) :=
  Nat.lt_of_le_of_lt (List.length_filter_le _ _) (wordsUpTo_length_lt m)

/-- `oracleCensus A m ≤ 2 ^ (m + 1) - 1`. -/
theorem oracleCensus_le_two_pow_sub_one (A : Word → Bool) (m : Nat) :
    oracleCensus A m ≤ 2 ^ (m + 1) - 1 := by
  have h := oracleCensus_lt_two_pow A m
  omega

/-- `oracleCensus A m ≤ 2 ^ (m + 1)`. -/
theorem oracleCensus_le_two_pow (A : Word → Bool) (m : Nat) :
    oracleCensus A m ≤ 2 ^ (m + 1) :=
  Nat.le_of_lt (oracleCensus_lt_two_pow A m)

/-- **Exact Census-Table Characterization Lemma:**
For any subset `T ⊆ oracleYesFinset A m`, `T.card = oracleCensus A m` holds if and only if
`T = oracleYesFinset A m`. Once `C = oracleCensus A m` distinct `YES`-instances of length `≤ m`
are certified, every remaining string of length `≤ m` is guaranteed to be a `NO`-instance —
requiring zero negative oracle queries. -/
theorem census_table_characterization {A : Word → Bool} {m : Nat} {T : Finset Word}
    (hsub : T ⊆ oracleYesFinset A m) :
    T.card = oracleCensus A m ↔ T = oracleYesFinset A m := by
  rw [oracleCensus_eq_card]
  exact ⟨fun hcard => Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm),
         fun heq => by rw [heq]⟩

/-- List-level corollary: any duplicate-free list `T` of `oracleCensus A m` certified
`YES`-instances of `A` of length `≤ m` decides `A` on ALL words of length `≤ m` (both positive
and negative). -/
theorem census_table_decides_all_queries {A : Word → Bool} {m : Nat} {T : List Word}
    (hnd : T.Nodup)
    (hvalid : ∀ y ∈ T, y.length ≤ m ∧ A y = true)
    (hcard : T.length = oracleCensus A m) :
    ∀ q : Word, q.length ≤ m → (decide (q ∈ T) = A q) := by
  have hsub : T.toFinset ⊆ oracleYesFinset A m := by
    intro y hy
    exact (mem_oracleYesFinset_iff A m y).mpr (hvalid y (List.mem_toFinset.mp hy))
  have hfc : T.toFinset.card = oracleCensus A m := by
    rw [List.toFinset_card_of_nodup hnd, hcard]
  have heq : T.toFinset = oracleYesFinset A m :=
    (census_table_characterization hsub).mp hfc
  intro q hq
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, ← List.mem_toFinset, heq, mem_oracleYesFinset_iff]
  exact ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩

end PNP.Hema87

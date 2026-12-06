/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OracleCircuit
import PNP.OracleComplexityClasses
import PNP.ConstructiveKarpLipton
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Immerman–Mahaney (1989): Concrete Multi-Oracle Programs & Two-Stage Composition Engine

This module develops the concrete clocked multi-oracle computational model and oracle-composition
machinery underlying Neil Immerman and Stephen R. Mahaney, *"Relativizing relativized
computations"*, *Theoretical Computer Science* **68**(3):267–276 (November 1989),
`doi:10.1016/0304-3975(89)90164-3`:

1. **Section 1 (Words, Polynomial Bounds, Sparsity, Tally Sets, and Oracle Join):**
   Defines binary words `Word`, languages `Lang`, oracles `Oracle`, explicit polynomial bounds
   `PolyBound`, lexicographic word ordering `wordLexLe`, self-delimiting word-list codecs
   (`encodeWordList`, `decodeWordList`, `memEncodedWordList`), exact census counts (`censusAt`,
   `censusUpTo`), `IsTally`, `IsSparse`, and the tagged disjoint oracle join `joinOracle A S`.
2. **Section 2 (Concrete Clocked `OracleWordProg` and `TwoOracleWordProg` Machines):**
   Defines step-charged, fuel-bounded single-oracle (`OracleWordProg`) and two-oracle
   (`TwoOracleWordProg`) ASTs with exact execution (`evalFuel`, `RunsInEnv`, `RunsIn`), query
   transcripts (`evalQueries`), fuel additivity (`evalFuel_add`), query count/length bounds
   (`evalQueries_bounds`), oracle agreement locality (`evalFuel_congr_of_agree_on_queries`),
   big-step composition rules, and surjective numeric coding (`encodeProg` / `decodeProg`).
3. **Section 3 (Relativized Complexity Classes & Concrete Program Library):**
   Defines `InPRel`, `InNPRel`, `InCoNPRel`, `InSigmaKRel`, `InPiKRel`, `InSigma2Rel`, `InPi2Rel`,
   `InPHRel`, `InPSPACERel`, `InPPolyRel`, and `PolyManyOneRedRel`, along with verified
   polynomial-time programs for unary multiplication (`unaryMulProg`), polynomial unary bounds
   (`polyBoundProg`), and word-list membership (`memEncodedWordListProg`).
4. **Section 4 (Immerman–Mahaney Two-Stage Oracle Composition Engine):**
   Constructs `compileTwoToJoin`, `substOracle` (`im89_oracle_substitution`),
   `inlineSecondOracleTable` (`inPRel_joinSparse_imp_inPPolyRel`), `adviceToTally`
   (`inPPolyRel_imp_exists_tally_join`), and the unified two-stage relativized transfer engine
   (`im89_relativize_relativized_transfer`).
-/

set_option autoImplicit false

namespace PNP.IM89

open PNP.OracleCircuit (Word)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord
  unpairWord_sound unpairWord_eq_some_iff pairWord_injective)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup
  wordsUpTo mem_wordsUpTo_iff wordsUpTo_length_succ)

/-! ## Section 1: Words, Polynomial Bounds, Sparsity, Tally Sets, and Oracle Join -/

/-- Binary decision language `Word → Bool`. -/
abbrev Lang := Word → Bool

/-- Boolean oracle `Word → Bool`. -/
abbrev Oracle := Word → Bool

/-- Pointwise Boolean complement of a decision language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Double complement cancels pointwise. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by
  funext x; simp [complLang]

/-- Canonical unary word `1^k` consisting of `k` copies of `true`. -/
def unary1 (k : Nat) : Word := List.replicate k true

/-- Length of `unary1 k` is `k`. -/
@[simp] theorem unary1_length (k : Nat) : (unary1 k).length = k := List.length_replicate

/-- `unary1` is injective. -/
theorem unary1_injective : Function.Injective unary1 := by
  intro a b h
  have := congrArg List.length h
  simpa [unary1] using this

/-- `unary1 (a + b) = unary1 a ++ unary1 b`. -/
theorem unary1_add (a b : Nat) : unary1 (a + b) = unary1 a ++ unary1 b :=
  List.replicate_add ..

/-- Every bit of `unary1 k` is `true`. -/
@[simp] theorem all_true_unary1 (k : Nat) : (unary1 k).all (· == true) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [unary1, List.replicate_succ]

/-- A word whose bits are all `true` equals `unary1 w.length`. -/
theorem eq_unary1_of_all_true :
    ∀ {w : Word}, w.all (· == true) = true → w = unary1 w.length
  | [], _ => rfl
  | b :: bs, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hbs⟩
    simp only [List.length_cons, unary1, List.replicate_succ]
    exact congrArg (List.cons true) (eq_unary1_of_all_true hbs)

/-- Explicit polynomial bound `n ↦ coeff * (n + 1) ^ deg` with leading coefficient `coeff`
and exponent `deg`. -/
structure PolyBound where
  coeff : Nat
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input size `n`: `coeff * (n + 1) ^ deg`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat := p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `n ↦ c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Sum dominating `p.eval n + q.eval n`. -/
def PolyBound.add (p q : PolyBound) : PolyBound := ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Product dominating `p.eval n * q.eval n`. -/
def PolyBound.mul (p q : PolyBound) : PolyBound := ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Composition dominating `p.eval (q.eval n)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, p.deg * q.deg⟩

/-- `PolyBound.eval` is monotone in its argument `n`. -/
theorem PolyBound.eval_mono (p : PolyBound) {m n : Nat} (h : m ≤ n) :
    p.eval m ≤ p.eval n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)

/-- `p.add q` dominates `p.eval n + q.eval n`. -/
theorem PolyBound.eval_add_ge (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.add PolyBound.eval; dsimp only; rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)))

/-- `(p.mul q).eval n = p.eval n * q.eval n`. -/
theorem PolyBound.eval_mul_eq (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  unfold PolyBound.mul PolyBound.eval; dsimp only; rw [Nat.pow_add]; ring

/-- `p.comp q` dominates `p.eval (q.eval n)`. -/
theorem PolyBound.eval_comp_ge (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.comp PolyBound.eval; dsimp only
  have h1 : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hbase : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left h1 _
  have hpow : (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg ≤
      ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg := Nat.pow_le_pow_left hbase _
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm q.deg p.deg] at hpow
  calc
    p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
        ≤ p.coeff * ((q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg)) :=
          Nat.mul_le_mul_left _ hpow
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg) := by ring

/-- Lexicographic `≤` comparison on binary words (`false < true`; prefix is smaller). -/
def wordLexLe : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a = b then wordLexLe xs ys else (!a && b)

/-- Strict lexicographic `<` comparison on binary words. -/
def wordLexLt (x y : Word) : Bool := wordLexLe x y && decide (x ≠ y)

/-- Reflexivity of `wordLexLe`. -/
@[simp] theorem wordLexLe_refl (w : Word) : wordLexLe w w = true := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [wordLexLe, ih]

/-- Antisymmetry of `wordLexLe`. -/
theorem wordLexLe_antisymm :
    ∀ {x y : Word}, wordLexLe x y = true → wordLexLe y x = true → x = y
  | [], [], _, _ => rfl
  | [], _ :: _, _, h2 => by simp [wordLexLe] at h2
  | _ :: _, [], h1, _ => by simp [wordLexLe] at h1
  | a :: xs, b :: ys, h1, h2 => by
    simp only [wordLexLe] at h1 h2
    cases a <;> cases b <;> simp at h1 h2
    · exact congrArg (List.cons false) (wordLexLe_antisymm h1 h2)
    · exact congrArg (List.cons true) (wordLexLe_antisymm h1 h2)

/-- Transitivity of `wordLexLe`. -/
theorem wordLexLe_trans :
    ∀ {x y z : Word}, wordLexLe x y = true → wordLexLe y z = true → wordLexLe x z = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [wordLexLe] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [wordLexLe] at h2
  | a :: xs, b :: ys, c :: zs, h1, h2 => by
    simp only [wordLexLe] at h1 h2 ⊢
    cases a <;> cases b <;> cases c <;> simp at h1 h2 ⊢
    · exact wordLexLe_trans h1 h2
    · exact wordLexLe_trans h1 h2

/-- Totality of `wordLexLe`. -/
theorem wordLexLe_total :
    ∀ x y : Word, wordLexLe x y = true ∨ wordLexLe y x = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: xs, b :: ys => by
    cases a <;> cases b
    · simpa [wordLexLe] using wordLexLe_total xs ys
    · exact Or.inl (by simp [wordLexLe])
    · exact Or.inr (by simp [wordLexLe])
    · simpa [wordLexLe] using wordLexLe_total xs ys

/-- Prefix congruence for `wordLexLe`: prepending a common prefix preserves order. -/
theorem wordLexLe_append_left (p x y : Word) :
    wordLexLe (p ++ x) (p ++ y) = wordLexLe x y := by
  induction p with
  | nil => rfl
  | cons a ps ih => simp [wordLexLe, ih]

/-- Equal-length strict prefix order implies every extension of the smaller prefix is strictly
smaller than every extension of the larger prefix. -/
theorem wordLexLt_append_of_len_eq {u v x y : Word}
    (hlen : u.length = v.length) (hlt : wordLexLt u v = true) :
    wordLexLt (u ++ x) (v ++ y) = true := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [wordLexLt] at hlt
    | cons _ _ => simp at hlen
  | cons a us ih =>
    cases v with
    | nil => simp at hlen
    | cons b vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases a <;> cases b
      · simp only [wordLexLt, wordLexLe, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, ne_eq,
          List.cons.injEq, true_and, List.cons_append] at hlt ⊢
        have ih' := ih hlen (by simp [wordLexLt, hlt.1, hlt.2])
        simp only [wordLexLt, Bool.and_eq_true, decide_eq_true_eq, ne_eq] at ih'
        exact ⟨ih'.1, ih'.2⟩
      · simp [wordLexLt, wordLexLe]
      · simp [wordLexLt, wordLexLe] at hlt
      · simp only [wordLexLt, wordLexLe, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, ne_eq,
          List.cons.injEq, true_and, List.cons_append] at hlt ⊢
        have ih' := ih hlen (by simp [wordLexLt, hlt.1, hlt.2])
        simp only [wordLexLt, Bool.and_eq_true, decide_eq_true_eq, ne_eq] at ih'
        exact ⟨ih'.1, ih'.2⟩

/-- Self-delimiting encoding of a list of binary words using nested `pairWord`. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- Decodes a self-delimiting encoded word list back to `List Word`. -/
def decodeWordList : Word → List Word
  | [] => []
  | b :: bs =>
    match _h : unpairWord (b :: bs) with
    | none => []
    | some (w, rest) => w :: decodeWordList rest
termination_by z => z.length
decreasing_by
  have hl := congrArg List.length (unpairWord_sound _h)
  rw [pairWord_length] at hl; omega

/-- Round-trip law for `decodeWordList ∘ encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws := by
  induction ws with
  | nil => simp [encodeWordList, decodeWordList]
  | cons w ws ih =>
    have hne : pairWord w (encodeWordList ws) ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [pairWord_length, List.length_nil] at this; omega
    cases hz : pairWord w (encodeWordList ws) with
    | nil => exact absurd hz hne
    | cons b bs =>
      unfold encodeWordList; rw [hz, decodeWordList]
      have hunp : unpairWord (b :: bs) = some (w, encodeWordList ws) := by
        rw [← hz]; exact unpairWord_pairWord w (encodeWordList ws)
      rw [hunp]; exact congrArg (List.cons w) ih

/-- Membership test inside an encoded word list `tab`. -/
def memEncodedWordList (tab w : Word) : Bool :=
  decide (w ∈ decodeWordList tab)

/-- `memEncodedWordList (encodeWordList ws) w = true` iff `w ∈ ws`. -/
@[simp] theorem memEncodedWordList_encodeWordList (ws : List Word) (w : Word) :
    memEncodedWordList (encodeWordList ws) w = decide (w ∈ ws) := by
  unfold memEncodedWordList; rw [decodeWordList_encodeWordList]

/-- Upper bound on `(encodeWordList ws).length` given a per-word length bound `L`. -/
theorem encodeWordList_length_le (ws : List Word) (L : Nat)
    (hL : ∀ w ∈ ws, w.length ≤ L) :
    (encodeWordList ws).length ≤ ws.length * (2 * L + 1) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
    have hw : w.length ≤ L := hL w (List.mem_cons_self ..)
    have hws := ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
    simp only [encodeWordList, pairWord_length, List.length_cons]; nlinarith

/-- All words of exact length `n` accepted by oracle `S`. -/
def sliceWords (S : Oracle) (n : Nat) : List Word := (wordsOfLen n).filter fun w => S w

/-- Per-length census `|S ∩ {0,1}^n|`. -/
def censusAt (S : Oracle) (n : Nat) : Nat := (sliceWords S n).length

/-- All words of length `≤ m` accepted by oracle `S`. -/
def sliceWordsUpTo (S : Oracle) (m : Nat) : List Word := (wordsUpTo m).filter fun w => S w

/-- Cumulative census `|S ∩ {0,1}^{≤ m}|`. -/
def censusUpTo (S : Oracle) (m : Nat) : Nat := (sliceWordsUpTo S m).length

/-- A word `w` lies in `sliceWordsUpTo S m` iff `w.length ≤ m ∧ S w = true`. -/
theorem mem_sliceWordsUpTo_iff (S : Oracle) (m : Nat) (w : Word) :
    w ∈ sliceWordsUpTo S m ↔ w.length ≤ m ∧ S w = true := by
  simp [sliceWordsUpTo, mem_wordsUpTo_iff]

/-- A language `T` is **tally** iff every accepted string lies in `{true}^*`. -/
def IsTally (T : Oracle) : Prop :=
  ∀ w : Word, T w = true → w.all (· == true) = true

/-- A language `S` is **sparse** iff its per-length census is bounded by a polynomial. -/
def IsSparse (S : Oracle) : Prop :=
  ∃ B : PolyBound, ∀ n : Nat, censusAt S n ≤ B.eval n

/-- Disjoint tagged oracle join `A ⊕ S`: `false :: w ↦ A w`, `true :: w ↦ S w`, `[] ↦ false`. -/
def joinOracle (A S : Oracle) : Oracle
  | [] => false
  | false :: w => A w
  | true :: w => S w

private theorem nodup_length_le_of_subset {α : Type} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
    have hsub' : ∀ x ∈ t, x ∈ u ++ v := by
      intro x hx
      have hx2 := hsub x (List.mem_cons_of_mem _ hx)
      simp only [List.mem_append, List.mem_cons] at hx2 ⊢
      rcases hx2 with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd hx hnd.1
      · exact Or.inr h2
    have hle := ih hnd.2 hsub'
    simp only [List.length_cons, List.length_append] at hle ⊢; omega

/-- Every tally set has per-length census at most `1`. -/
theorem censusAt_tally_le_one {T : Oracle} (hT : IsTally T) (n : Nat) : censusAt T n ≤ 1 := by
  have hnd : (sliceWords T n).Nodup := (wordsOfLen_nodup n).filter _
  have hsub : ∀ w ∈ sliceWords T n, w ∈ [unary1 n] := by
    intro w hw
    simp only [sliceWords, List.mem_filter, mem_wordsOfLen_iff] at hw
    simp only [List.mem_singleton]
    rw [eq_unary1_of_all_true (hT w hw.2), hw.1]
  exact nodup_length_le_of_subset hnd hsub

/-- Every tally set is sparse (`1`-sparse). -/
theorem isTally_to_isSparse {T : Oracle} (hT : IsTally T) : IsSparse T :=
  ⟨PolyBound.const 1, fun n => by
    simpa [PolyBound.const, PolyBound.eval] using censusAt_tally_le_one hT n⟩

/-- Cumulative census satisfies `censusUpTo S (m + 1) = censusUpTo S m + censusAt S (m + 1)`. -/
theorem censusUpTo_succ (S : Oracle) (m : Nat) :
    censusUpTo S (m + 1) = censusUpTo S m + censusAt S (m + 1) := by
  simp [censusUpTo, sliceWordsUpTo, censusAt, sliceWords, wordsUpTo, List.filter_append]

/-- Cumulative census of a sparse set is bounded by `(m + 1) * B.eval m`. -/
theorem censusUpTo_le_of_sparse {S : Oracle} {B : PolyBound}
    (hS : ∀ n, censusAt S n ≤ B.eval n) (m : Nat) :
    censusUpTo S m ≤ (m + 1) * B.eval m := by
  induction m with
  | zero =>
    have h0 := hS 0
    simpa [censusUpTo, sliceWordsUpTo, censusAt, sliceWords, wordsUpTo, wordsOfLen] using h0
  | succ m ih =>
    rw [censusUpTo_succ]
    have h1 := Nat.le_trans ih (Nat.mul_le_mul_left (m + 1) (B.eval_mono (Nat.le_succ m)))
    have h2 := hS (m + 1); nlinarith

/-- Per-length census of `joinOracle S₁ S₂` at length `n + 1` is at most
`censusAt S₁ n + censusAt S₂ n`. -/
theorem censusAt_joinOracle_le (S₁ S₂ : Oracle) (n : Nat) :
    censusAt (joinOracle S₁ S₂) (n + 1) ≤ censusAt S₁ n + censusAt S₂ n := by
  have hnd : (sliceWords (joinOracle S₁ S₂) (n + 1)).Nodup := (wordsOfLen_nodup (n + 1)).filter _
  let target : List Word :=
    (sliceWords S₁ n).map (List.cons false) ++ (sliceWords S₂ n).map (List.cons true)
  have hsub : ∀ w ∈ sliceWords (joinOracle S₁ S₂) (n + 1), w ∈ target := by
    intro w hw
    simp only [sliceWords, List.mem_filter, mem_wordsOfLen_iff] at hw
    cases w with
    | nil => simp at hw
    | cons b ws =>
      simp only [List.length_cons, Nat.succ.injEq] at hw
      cases b with
      | false =>
        simp only [target, List.mem_append, List.mem_map, sliceWords, List.mem_filter,
          mem_wordsOfLen_iff]
        exact Or.inl ⟨ws, ⟨hw.1, hw.2⟩, rfl⟩
      | true =>
        simp only [target, List.mem_append, List.mem_map, sliceWords, List.mem_filter,
          mem_wordsOfLen_iff]
        exact Or.inr ⟨ws, ⟨hw.1, hw.2⟩, rfl⟩
  simpa [target, censusAt] using nodup_length_le_of_subset hnd hsub

/-- The disjoint join of two sparse oracles is sparse. -/
theorem isSparse_joinOracle {S₁ S₂ : Oracle} (h₁ : IsSparse S₁) (h₂ : IsSparse S₂) :
    IsSparse (joinOracle S₁ S₂) := by
  obtain ⟨B₁, hB₁⟩ := h₁; obtain ⟨B₂, hB₂⟩ := h₂
  refine ⟨B₁.add B₂, fun n => ?_⟩
  cases n with
  | zero => simp [censusAt, sliceWords, wordsOfLen, joinOracle]
  | succ m =>
    have h1 := censusAt_joinOracle_le S₁ S₂ m
    have h2 := Nat.le_trans (hB₁ m) (B₁.eval_mono (Nat.le_succ m))
    have h3 := Nat.le_trans (hB₂ m) (B₂.eval_mono (Nat.le_succ m))
    have h4 := B₁.eval_add_ge B₂ (m + 1)
    rw [Nat.succ_eq_add_one] at h2 h3; omega

/-- Encoded sparse table of all strings in `S` of length at most `m`. -/
def sparseTableWord (S : Oracle) (m : Nat) : Word := encodeWordList (sliceWordsUpTo S m)

/-- Lookup in `sparseTableWord S m` agrees with `S` on all words of length at most `m`. -/
theorem memEncodedWordList_sparseTableWord (S : Oracle) (m : Nat) (w : Word)
    (hw : w.length ≤ m) :
    memEncodedWordList (sparseTableWord S m) w = S w := by
  rw [sparseTableWord, memEncodedWordList_encodeWordList]
  apply Bool.eq_iff_iff.mpr; simp [mem_sliceWordsUpTo_iff, hw]

/-- Polynomial length bound on `sparseTableWord S m` for sparse `S`. -/
theorem sparseTableWord_length_le {S : Oracle} {B : PolyBound}
    (hS : ∀ n, censusAt S n ≤ B.eval n) (m : Nat) :
    (sparseTableWord S m).length ≤ (⟨2 * B.coeff + 1, B.deg + 2⟩ : PolyBound).eval m := by
  have h1 : (sparseTableWord S m).length ≤ (sliceWordsUpTo S m).length * (2 * m + 1) :=
    encodeWordList_length_le (sliceWordsUpTo S m) m
      (fun w hw => ((mem_sliceWordsUpTo_iff S m w).mp hw).1)
  have h2 : (sliceWordsUpTo S m).length ≤ (m + 1) * B.eval m := censusUpTo_le_of_sparse hS m
  have h4 : (sliceWordsUpTo S m).length * (2 * m + 1) ≤ (m + 1) * B.eval m * (2 * (m + 1)) :=
    Nat.mul_le_mul h2 (by omega)
  have h5 : (m + 1) * B.eval m * (2 * (m + 1)) = 2 * B.coeff * (m + 1) ^ (B.deg + 2) := by
    unfold PolyBound.eval; rw [Nat.pow_succ, Nat.pow_succ]; ring
  unfold PolyBound.eval; dsimp only
  have h6 : 2 * B.coeff * (m + 1) ^ (B.deg + 2) ≤ (2 * B.coeff + 1) * (m + 1) ^ (B.deg + 2) :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  omega

/-! ## Section 2: Concrete Clocked `OracleWordProg` and `TwoOracleWordProg` Machines -/

/-- Unary primitive word operations for `OracleWordProg`. -/
inductive UnOp where
  | headBit | tail | isNil | lenUnary | notBit | allTrue | pairFst | pairSnd | isValidPair | repFalse
  deriving DecidableEq, Repr

/-- Semantic evaluation of a `UnOp`. -/
def evalUnOp : UnOp → Word → Word
  | .headBit, w => [w.headD false]
  | .tail, w => w.tail
  | .isNil, w => [w.isEmpty]
  | .lenUnary, w => unary1 w.length
  | .notBit, w => [!(w.headD false)]
  | .allTrue, w => [w.all (· == true)]
  | .pairFst, w => (unpairWord w).map Prod.fst |>.getD []
  | .pairSnd, w => (unpairWord w).map Prod.snd |>.getD []
  | .isValidPair, w => [(unpairWord w).isSome]
  | .repFalse, w => List.replicate w.length false

/-- Output length bound for `evalUnOp`: always `≤ w.length + 1`. -/
theorem evalUnOp_length_le (op : UnOp) (w : Word) :
    (evalUnOp op w).length ≤ w.length + 1 := by
  cases op with
  | pairFst =>
    simp only [evalUnOp]
    cases hu : unpairWord w with
    | none => simp
    | some p =>
      have hl := congrArg List.length (unpairWord_sound hu); rw [pairWord_length] at hl
      simp only [Option.map_some, Option.getD_some]; omega
  | pairSnd =>
    simp only [evalUnOp]
    cases hu : unpairWord w with
    | none => simp
    | some p =>
      have hl := congrArg List.length (unpairWord_sound hu); rw [pairWord_length] at hl
      simp only [Option.map_some, Option.getD_some]; omega
  | _ => simp [evalUnOp]; try omega

/-- Binary primitive word operations for `OracleWordProg`. -/
inductive BinOp where
  | concat | andBit | orBit | eqWord | lexLe | pair | unarySub | unaryLe
  deriving DecidableEq, Repr

/-- Semantic evaluation of a `BinOp`. -/
def evalBinOp : BinOp → Word → Word → Word
  | .concat, w₁, w₂ => w₁ ++ w₂
  | .andBit, w₁, w₂ => [w₁.headD false && w₂.headD false]
  | .orBit, w₁, w₂ => [w₁.headD false || w₂.headD false]
  | .eqWord, w₁, w₂ => [decide (w₁ = w₂)]
  | .lexLe, w₁, w₂ => [wordLexLe w₁ w₂]
  | .pair, w₁, w₂ => pairWord w₁ w₂
  | .unarySub, w₁, w₂ => unary1 (w₁.length - w₂.length)
  | .unaryLe, w₁, w₂ => [decide (w₁.length ≤ w₂.length)]

/-- Output length bound for `evalBinOp`: always `≤ 2 * w₁.length + w₂.length + 1`. -/
theorem evalBinOp_length_le (op : BinOp) (w₁ w₂ : Word) :
    (evalBinOp op w₁ w₂).length ≤ 2 * w₁.length + w₂.length + 1 := by
  cases op <;> (simp [evalBinOp, pairWord_length]; try omega)

/-- Concrete clocked single-oracle word program AST with explicit bit-length and query charges. -/
inductive OracleWordProg where
  | var (idx : Nat)
  | const (w : Word)
  | unOp (op : UnOp) (e : OracleWordProg)
  | binOp (op : BinOp) (e₁ e₂ : OracleWordProg)
  | ifBit (c t f : OracleWordProg)
  | letIn (e₁ e₂ : OracleWordProg)
  | iter (cnt init step : OracleWordProg)
  | call (callee arg : OracleWordProg)
  | query (e : OracleWordProg)
  deriving DecidableEq, Repr

/-- Concrete clocked two-oracle word program AST with separate ports `queryA` and `queryS`. -/
inductive TwoOracleWordProg where
  | var (idx : Nat)
  | const (w : Word)
  | unOp (op : UnOp) (e : TwoOracleWordProg)
  | binOp (op : BinOp) (e₁ e₂ : TwoOracleWordProg)
  | ifBit (c t f : TwoOracleWordProg)
  | letIn (e₁ e₂ : TwoOracleWordProg)
  | iter (cnt init step : TwoOracleWordProg)
  | call (callee arg : TwoOracleWordProg)
  | queryA (e : TwoOracleWordProg)
  | queryS (e : TwoOracleWordProg)
  deriving DecidableEq, Repr

/-- Generic bounded iteration helper returning `(finalWord, remainingFuel)`. -/
def evalIter (runStep : Word → Nat → Nat → Option (Word × Nat)) :
    Nat → Nat → Word → Nat → Option (Word × Nat)
  | _, 0, acc, f => some (acc, f)
  | _, _ + 1, _, 0 => none
  | idx, rem + 1, acc, f + 1 =>
    match runStep acc idx f with
    | none => none
    | some (acc', f') => evalIter runStep (idx + 1) rem acc' f'

/-- Generic bounded iteration helper collecting chronological query transcripts. -/
def evalIterQueries (runStep : Word → Nat → Nat → Option (Word × Nat))
    (stepQueries : Word → Nat → Nat → List Word) :
    Nat → Nat → Word → Nat → List Word
  | _, 0, _, _ => []
  | _, _ + 1, _, 0 => []
  | idx, rem + 1, acc, f + 1 =>
    let qs := stepQueries acc idx f
    match runStep acc idx f with
    | none => qs
    | some (acc', f') => qs ++ evalIterQueries runStep stepQueries (idx + 1) rem acc' f'

private theorem evalIter_add_gen
    {runStep : Word → Nat → Nat → Option (Word × Nat)}
    (hstep : ∀ acc idx f w r Δ, runStep acc idx f = some (w, r) →
      runStep acc idx (f + Δ) = some (w, r + Δ))
    (Δ : Nat) :
    ∀ k idx acc out f r,
      evalIter runStep idx k acc f = some (out, r) →
      evalIter runStep idx k acc (f + Δ) = some (out, r + Δ) := by
  intro k; induction k with
  | zero =>
    intro idx acc out f r h; simp only [evalIter, Option.some.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by omega⟩
  | succ k ih =>
    intro idx acc out f r h; cases f with
    | zero => simp [evalIter] at h
    | succ f' =>
      simp only [evalIter] at h
      cases hs : runStep acc idx f' with
      | none => simp [hs] at h
      | some rp =>
        rcases rp with ⟨w, f₁⟩; simp only [hs] at h
        have hs' := hstep acc idx f' w f₁ Δ hs
        simp only [Nat.succ_add, evalIter, hs']
        exact ih (idx + 1) w out f₁ r h

/-- Step-charged fuel evaluator for `OracleWordProg` relative to oracle `O`. -/
def evalFuel (O : Oracle) : OracleWordProg → Nat → List Word → Option (Word × Nat)
  | _, 0, _ => none
  | .var i, fuel + 1, env =>
    let w := env.getD i []
    if w.length ≤ fuel then some (w, fuel - w.length) else none
  | .const w, fuel + 1, _ =>
    if w.length ≤ fuel then some (w, fuel - w.length) else none
  | .unOp op e, fuel + 1, env =>
    match evalFuel O e fuel env with
    | none => none
    | some (w, f₁) => if w.length ≤ f₁ then some (evalUnOp op w, f₁ - w.length) else none
  | .binOp op e₁ e₂, fuel + 1, env =>
    match evalFuel O e₁ fuel env with
    | none => none
    | some (w₁, f₁) =>
      match evalFuel O e₂ f₁ env with
      | none => none
      | some (w₂, f₂) =>
        let c := w₁.length + w₂.length
        if c ≤ f₂ then some (evalBinOp op w₁ w₂, f₂ - c) else none
  | .ifBit c t f, fuel + 1, env =>
    match evalFuel O c fuel env with
    | none => none
    | some (wc, f₁) => if wc.headD false then evalFuel O t f₁ env else evalFuel O f f₁ env
  | .letIn e₁ e₂, fuel + 1, env =>
    match evalFuel O e₁ fuel env with
    | none => none
    | some (v, f₁) => evalFuel O e₂ f₁ (v :: env)
  | .iter cnt init step, fuel + 1, env =>
    match evalFuel O cnt fuel env with
    | none => none
    | some (wc, f₁) =>
      match evalFuel O init f₁ env with
      | none => none
      | some (acc₀, f₂) =>
        evalIter (fun acc idx f => evalFuel O step f (acc :: unary1 idx :: env)) 0 wc.length acc₀ f₂
  | .call callee arg, fuel + 1, env =>
    match evalFuel O arg fuel env with
    | none => none
    | some (v, f₁) => evalFuel O callee f₁ [v]
  | .query e, fuel + 1, env =>
    match evalFuel O e fuel env with
    | none => none
    | some (q, f₁) => if q.length + 1 ≤ f₁ then some ([O q], f₁ - (q.length + 1)) else none

/-- Chronological list of oracle queries issued by `evalFuel O p fuel env`. -/
def evalQueries (O : Oracle) : OracleWordProg → Nat → List Word → List Word
  | _, 0, _ => []
  | .var _, _ + 1, _ => []
  | .const _, _ + 1, _ => []
  | .unOp _ e, fuel + 1, env => evalQueries O e fuel env
  | .binOp _ e₁ e₂, fuel + 1, env =>
    let qs₁ := evalQueries O e₁ fuel env
    match evalFuel O e₁ fuel env with
    | none => qs₁
    | some (_, f₁) => qs₁ ++ evalQueries O e₂ f₁ env
  | .ifBit c t f, fuel + 1, env =>
    let qsc := evalQueries O c fuel env
    match evalFuel O c fuel env with
    | none => qsc
    | some (wc, f₁) =>
      qsc ++ (if wc.headD false then evalQueries O t f₁ env else evalQueries O f f₁ env)
  | .letIn e₁ e₂, fuel + 1, env =>
    let qs₁ := evalQueries O e₁ fuel env
    match evalFuel O e₁ fuel env with
    | none => qs₁
    | some (v, f₁) => qs₁ ++ evalQueries O e₂ f₁ (v :: env)
  | .iter cnt init step, fuel + 1, env =>
    let qsc := evalQueries O cnt fuel env
    match evalFuel O cnt fuel env with
    | none => qsc
    | some (wc, f₁) =>
      let qsi := evalQueries O init f₁ env
      match evalFuel O init f₁ env with
      | none => qsc ++ qsi
      | some (acc₀, f₂) =>
        qsc ++ qsi ++ evalIterQueries
          (fun acc idx f => evalFuel O step f (acc :: unary1 idx :: env))
          (fun acc idx f => evalQueries O step f (acc :: unary1 idx :: env))
          0 wc.length acc₀ f₂
  | .call callee arg, fuel + 1, env =>
    let qsa := evalQueries O arg fuel env
    match evalFuel O arg fuel env with
    | none => qsa
    | some (v, f₁) => qsa ++ evalQueries O callee f₁ [v]
  | .query e, fuel + 1, env =>
    let qse := evalQueries O e fuel env
    match evalFuel O e fuel env with
    | none => qse
    | some (q, f₁) => if q.length + 1 ≤ f₁ then qse ++ [q] else qse

/-- Joint remaining-fuel and output-length invariant for `evalFuel`. -/
theorem evalFuel_rem_and_len_le (O : Oracle) :
    ∀ (fuel : Nat) (p : OracleWordProg) (env : List Word) (out : Word) (rem : Nat),
      evalFuel O p fuel env = some (out, rem) → rem ≤ fuel ∧ out.length ≤ 2 * fuel := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro p env out rem h
    cases fuel with
    | zero => simp [evalFuel] at h
    | succ f =>
      cases p with
      | var i => simp only [evalFuel] at h; split at h <;> cases h; omega
      | const w => simp only [evalFuel] at h; split at h <;> cases h; omega
      | unOp op e =>
        simp only [evalFuel] at h
        cases he : evalFuel O e f env with
        | none => simp [he] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he] at h
          obtain ⟨hr₁, _⟩ := ih f (Nat.lt_succ_self f) e env w₁ f₁ he
          split at h
          · cases h; have := evalUnOp_length_le op w₁; omega
          · cases h
      | binOp op e₁ e₂ =>
        simp only [evalFuel] at h
        cases he₁ : evalFuel O e₁ f env with
        | none => simp [he₁] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he₁] at h
          obtain ⟨hr₁, _⟩ := ih f (Nat.lt_succ_self f) e₁ env w₁ f₁ he₁
          cases he₂ : evalFuel O e₂ f₁ env with
          | none => simp [he₂] at h
          | some r₂ =>
            rcases r₂ with ⟨w₂, f₂⟩; simp only [he₂] at h
            obtain ⟨hr₂, _⟩ := ih f₁ (Nat.lt_succ_of_le hr₁) e₂ env w₂ f₂ he₂
            split at h
            · cases h; have := evalBinOp_length_le op w₁ w₂; omega
            · cases h
      | ifBit c t fe =>
        simp only [evalFuel] at h
        cases hc : evalFuel O c f env with
        | none => simp [hc] at h
        | some rc =>
          rcases rc with ⟨wc, f₁⟩; simp only [hc] at h
          obtain ⟨hrc, _⟩ := ih f (Nat.lt_succ_self f) c env wc f₁ hc
          split at h
          · obtain ⟨a, b⟩ := ih f₁ (Nat.lt_succ_of_le hrc) t env out rem h; omega
          · obtain ⟨a, b⟩ := ih f₁ (Nat.lt_succ_of_le hrc) fe env out rem h; omega
      | letIn e₁ e₂ =>
        simp only [evalFuel] at h
        cases he₁ : evalFuel O e₁ f env with
        | none => simp [he₁] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he₁] at h
          obtain ⟨hr₁, _⟩ := ih f (Nat.lt_succ_self f) e₁ env w₁ f₁ he₁
          obtain ⟨a, b⟩ := ih f₁ (Nat.lt_succ_of_le hr₁) e₂ (w₁ :: env) out rem h; omega
      | iter cnt init step =>
        simp only [evalFuel] at h
        cases hc : evalFuel O cnt f env with
        | none => simp [hc] at h
        | some rc =>
          rcases rc with ⟨wc, f₁⟩; simp only [hc] at h
          obtain ⟨hrc, _⟩ := ih f (Nat.lt_succ_self f) cnt env wc f₁ hc
          cases hi : evalFuel O init f₁ env with
          | none => simp [hi] at h
          | some ri =>
            rcases ri with ⟨wi, f₂⟩; simp only [hi] at h
            obtain ⟨hri, hwi⟩ := ih f₁ (Nat.lt_succ_of_le hrc) init env wi f₂ hi
            have hiter : ∀ (idx remSteps : Nat) (acc : Word) (fb : Nat),
                fb ≤ f → acc.length ≤ 2 * f →
                evalIter (fun a i fu => evalFuel O step fu (a :: unary1 i :: env))
                  idx remSteps acc fb = some (out, rem) → rem ≤ fb ∧ out.length ≤ 2 * f := by
              intro idx remSteps
              induction remSteps generalizing idx with
              | zero =>
                intro acc fb _ hacc hEq
                simp only [evalIter, Option.some.injEq, Prod.mk.injEq] at hEq
                exact ⟨by omega, hEq.1 ▸ hacc⟩
              | succ rs ihs =>
                intro acc fb hfb _ hEq
                cases fb with
                | zero => simp [evalIter] at hEq
                | succ fb' =>
                  simp only [evalIter] at hEq
                  cases hst : evalFuel O step fb' (acc :: unary1 idx :: env) with
                  | none => simp [hst] at hEq
                  | some r' =>
                    rcases r' with ⟨w', f'⟩; simp only [hst] at hEq
                    obtain ⟨hr', hw'⟩ := ih fb' (by omega) step (acc :: unary1 idx :: env) w' f' hst
                    obtain ⟨ha, hb⟩ := ihs (idx + 1) w' f' (by omega) (by omega) hEq
                    exact ⟨by omega, hb⟩
            obtain ⟨ha, hb⟩ := hiter 0 wc.length wi f₂ (Nat.le_trans hri hrc) (by omega) h
            omega
      | call callee arg =>
        simp only [evalFuel] at h
        cases ha : evalFuel O arg f env with
        | none => simp [ha] at h
        | some ra =>
          rcases ra with ⟨wa, f₁⟩; simp only [ha] at h
          obtain ⟨hra, _⟩ := ih f (Nat.lt_succ_self f) arg env wa f₁ ha
          obtain ⟨a, b⟩ := ih f₁ (Nat.lt_succ_of_le hra) callee [wa] out rem h; omega
      | query e =>
        simp only [evalFuel] at h
        cases he : evalFuel O e f env with
        | none => simp [he] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he] at h
          obtain ⟨hr₁, _⟩ := ih f (Nat.lt_succ_self f) e env w₁ f₁ he
          split at h
          · cases h; simp only [List.length_singleton]; omega
          · cases h

/-- Remaining fuel never exceeds the starting fuel budget. -/
theorem evalFuel_rem_le (O : Oracle) (fuel : Nat) (p : OracleWordProg) (env : List Word)
    (out : Word) (rem : Nat) (h : evalFuel O p fuel env = some (out, rem)) : rem ≤ fuel :=
  (evalFuel_rem_and_len_le O fuel p env out rem h).1

/-- Every halting execution outputs a word of length at most `2 * fuel`. -/
theorem evalFuel_output_len_le (O : Oracle) (fuel : Nat) (p : OracleWordProg) (env : List Word)
    (out : Word) (rem : Nat) (h : evalFuel O p fuel env = some (out, rem)) : out.length ≤ 2 * fuel :=
  (evalFuel_rem_and_len_le O fuel p env out rem h).2

/-- Exact fuel-additivity invariant for `OracleWordProg`. -/
theorem evalFuel_add (O : Oracle) :
    ∀ (fuel : Nat) (p : OracleWordProg) (env : List Word) (out : Word) (rem Δ : Nat),
      evalFuel O p fuel env = some (out, rem) →
      evalFuel O p (fuel + Δ) env = some (out, rem + Δ) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro p env out rem Δ h
    cases fuel with
    | zero => simp [evalFuel] at h
    | succ f =>
      cases p with
      | var i =>
        simp only [evalFuel] at h; split at h
        · cases h; have hle : (env.getD i []).length ≤ f + Δ := by omega
          simp only [Nat.succ_add, evalFuel, hle, ↓reduceIte]; congr 1; congr 1; omega
        · cases h
      | const w =>
        simp only [evalFuel] at h; split at h
        · cases h; have hle : out.length ≤ f + Δ := by omega
          simp only [Nat.succ_add, evalFuel, hle, ↓reduceIte]; congr 1; congr 1; omega
        · cases h
      | unOp op e =>
        simp only [evalFuel] at h
        cases he : evalFuel O e f env with
        | none => simp [he] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he] at h
          have he' := ih f (Nat.lt_succ_self f) e env w₁ f₁ Δ he
          split at h
          · cases h; have hle : w₁.length ≤ f₁ + Δ := by omega
            simp only [Nat.succ_add, evalFuel, he', hle, ↓reduceIte]; congr 1; congr 1; omega
          · cases h
      | binOp op e₁ e₂ =>
        simp only [evalFuel] at h
        cases he₁ : evalFuel O e₁ f env with
        | none => simp [he₁] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he₁] at h
          have hr₁ := evalFuel_rem_le O f e₁ env w₁ f₁ he₁
          have he₁' := ih f (Nat.lt_succ_self f) e₁ env w₁ f₁ Δ he₁
          cases he₂ : evalFuel O e₂ f₁ env with
          | none => simp [he₂] at h
          | some r₂ =>
            rcases r₂ with ⟨w₂, f₂⟩; simp only [he₂] at h
            have he₂' := ih f₁ (Nat.lt_succ_of_le hr₁) e₂ env w₂ f₂ Δ he₂
            split at h
            · cases h; have hle : w₁.length + w₂.length ≤ f₂ + Δ := by omega
              simp only [Nat.succ_add, evalFuel, he₁', he₂', hle, ↓reduceIte]
              congr 1; congr 1; omega
            · cases h
      | ifBit c t fe =>
        simp only [evalFuel] at h
        cases hc : evalFuel O c f env with
        | none => simp [hc] at h
        | some rc =>
          rcases rc with ⟨wc, f₁⟩; simp only [hc] at h
          have hrc := evalFuel_rem_le O f c env wc f₁ hc
          have hc' := ih f (Nat.lt_succ_self f) c env wc f₁ Δ hc
          simp only [Nat.succ_add, evalFuel, hc']
          split at h
          · next ht => simp only [ht, ↓reduceIte]; exact ih f₁ (Nat.lt_succ_of_le hrc) t env out rem Δ h
          · next hf => simp only [hf]; exact ih f₁ (Nat.lt_succ_of_le hrc) fe env out rem Δ h
      | letIn e₁ e₂ =>
        simp only [evalFuel] at h
        cases he₁ : evalFuel O e₁ f env with
        | none => simp [he₁] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he₁] at h
          have hr₁ := evalFuel_rem_le O f e₁ env w₁ f₁ he₁
          have he₁' := ih f (Nat.lt_succ_self f) e₁ env w₁ f₁ Δ he₁
          simp only [Nat.succ_add, evalFuel, he₁']
          exact ih f₁ (Nat.lt_succ_of_le hr₁) e₂ (w₁ :: env) out rem Δ h
      | iter cnt init step =>
        simp only [evalFuel] at h
        cases hc : evalFuel O cnt f env with
        | none => simp [hc] at h
        | some rc =>
          rcases rc with ⟨wc, f₁⟩; simp only [hc] at h
          have hrc := evalFuel_rem_le O f cnt env wc f₁ hc
          have hc' := ih f (Nat.lt_succ_self f) cnt env wc f₁ Δ hc
          cases hi : evalFuel O init f₁ env with
          | none => simp [hi] at h
          | some ri =>
            rcases ri with ⟨wi, f₂⟩; simp only [hi] at h
            have hri := evalFuel_rem_le O f₁ init env wi f₂ hi
            have hi' := ih f₁ (Nat.lt_succ_of_le hrc) init env wi f₂ Δ hi
            simp only [Nat.succ_add, evalFuel, hc', hi']
            have hiter_add : ∀ (idx remSteps : Nat) (acc : Word) (fb : Nat), fb ≤ f →
                evalIter (fun a i fu => evalFuel O step fu (a :: unary1 i :: env))
                  idx remSteps acc fb = some (out, rem) →
                evalIter (fun a i fu => evalFuel O step fu (a :: unary1 i :: env))
                  idx remSteps acc (fb + Δ) = some (out, rem + Δ) := by
              intro idx remSteps; induction remSteps generalizing idx with
              | zero =>
                intro acc fb _ hEq; simp only [evalIter, Option.some.injEq, Prod.mk.injEq] at hEq ⊢
                exact ⟨hEq.1, by omega⟩
              | succ rs ihs =>
                intro acc fb hfb hEq; cases fb with
                | zero => simp [evalIter] at hEq
                | succ fb' =>
                  simp only [evalIter] at hEq
                  cases hst : evalFuel O step fb' (acc :: unary1 idx :: env) with
                  | none => simp [hst] at hEq
                  | some r' =>
                    rcases r' with ⟨w', f'⟩; simp only [hst] at hEq
                    have hr' := evalFuel_rem_le O fb' step (acc :: unary1 idx :: env) w' f' hst
                    have hst' := ih fb' (by omega) step (acc :: unary1 idx :: env) w' f' Δ hst
                    simp only [Nat.succ_add, evalIter, hst']
                    exact ihs (idx + 1) w' f' (by omega) hEq
            exact hiter_add 0 wc.length wi f₂ (Nat.le_trans hri hrc) h
      | call callee arg =>
        simp only [evalFuel] at h
        cases ha : evalFuel O arg f env with
        | none => simp [ha] at h
        | some ra =>
          rcases ra with ⟨wa, f₁⟩; simp only [ha] at h
          have hra := evalFuel_rem_le O f arg env wa f₁ ha
          have ha' := ih f (Nat.lt_succ_self f) arg env wa f₁ Δ ha
          simp only [Nat.succ_add, evalFuel, ha']
          exact ih f₁ (Nat.lt_succ_of_le hra) callee [wa] out rem Δ h
      | query e =>
        simp only [evalFuel] at h
        cases he : evalFuel O e f env with
        | none => simp [he] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he] at h
          have he' := ih f (Nat.lt_succ_self f) e env w₁ f₁ Δ he
          split at h
          · cases h; have hle : w₁.length + 1 ≤ f₁ + Δ := by omega
            simp only [Nat.succ_add, evalFuel, he', hle, ↓reduceIte]; congr 1; congr 1; omega
          · cases h

/-- Fuel monotonicity: if `p` halts within `t₁ ≤ t₂` steps, it yields the same word within `t₂`. -/
theorem evalFuel_mono {O : Oracle} {p : OracleWordProg} {env : List Word}
    {t₁ t₂ : Nat} {out : Word} {rem : Nat}
    (hle : t₁ ≤ t₂) (h : evalFuel O p t₁ env = some (out, rem)) :
    evalFuel O p t₂ env = some (out, rem + (t₂ - t₁)) := by
  have hadd := evalFuel_add O t₁ p env out rem (t₂ - t₁) h
  rwa [Nat.add_sub_of_le hle] at hadd

/-- Exact query-count and query-length invariant for `evalQueries`. -/
theorem evalQueries_bounds (O : Oracle) :
    ∀ (fuel : Nat) (p : OracleWordProg) (env : List Word),
      (evalQueries O p fuel env).length ≤ fuel ∧
      (∀ out rem, evalFuel O p fuel env = some (out, rem) →
        (evalQueries O p fuel env).length + rem ≤ fuel) ∧
      (∀ q ∈ evalQueries O p fuel env, q.length < fuel) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro p env
    cases fuel with
    | zero =>
      exact ⟨by simp [evalQueries], fun _ _ h => by simp [evalFuel] at h,
        fun _ hq => by simp [evalQueries] at hq⟩
    | succ f =>
      cases p with
      | var i =>
        refine ⟨Nat.zero_le _, fun out rem h => ?_, fun _ hq => by simp [evalQueries] at hq⟩
        have := evalFuel_rem_le O (f + 1) (.var i) env out rem h; simp [evalQueries]; omega
      | const w =>
        refine ⟨Nat.zero_le _, fun out rem h => ?_, fun _ hq => by simp [evalQueries] at hq⟩
        have := evalFuel_rem_le O (f + 1) (.const w) env out rem h; simp [evalQueries]; omega
      | unOp op e =>
        obtain ⟨hl, hrem, hql⟩ := ih f (Nat.lt_succ_self f) e env
        refine ⟨by simp [evalQueries]; omega, fun out rem h => ?_, fun q hq => ?_⟩
        · simp only [evalFuel] at h
          cases he : evalFuel O e f env with
          | none => simp [he] at h
          | some r₁ =>
            rcases r₁ with ⟨w₁, f₁⟩; simp only [he] at h
            have h1 := hrem w₁ f₁ he; split at h <;> cases h; simp only [evalQueries]; omega
        · simp only [evalQueries] at hq; exact Nat.lt_succ_of_lt (hql q hq)
      | binOp op e₁ e₂ =>
        obtain ⟨hl₁, hrem₁, hql₁⟩ := ih f (Nat.lt_succ_self f) e₁ env
        cases he₁ : evalFuel O e₁ f env with
        | none =>
          refine ⟨by simp [evalQueries, he₁]; omega,
            fun _ _ h => by simp [evalFuel, he₁] at h,
            fun q hq => by simp only [evalQueries, he₁] at hq; exact Nat.lt_succ_of_lt (hql₁ q hq)⟩
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩
          have hr₁ := evalFuel_rem_le O f e₁ env w₁ f₁ he₁
          have h1 := hrem₁ w₁ f₁ he₁
          obtain ⟨hl₂, hrem₂, hql₂⟩ := ih f₁ (Nat.lt_succ_of_le hr₁) e₂ env
          refine ⟨by simp [evalQueries, he₁]; omega, fun out rem h => ?_, fun q hq => ?_⟩
          · simp only [evalFuel, he₁] at h
            cases he₂ : evalFuel O e₂ f₁ env with
            | none => simp [he₂] at h
            | some r₂ =>
              rcases r₂ with ⟨w₂, f₂⟩; simp only [he₂] at h
              have h2 := hrem₂ w₂ f₂ he₂
              split at h <;> cases h; simp only [evalQueries, he₁, List.length_append]; omega
          · simp only [evalQueries, he₁, List.mem_append] at hq
            rcases hq with hq | hq
            · exact Nat.lt_succ_of_lt (hql₁ q hq)
            · exact Nat.lt_of_lt_of_le (hql₂ q hq) (Nat.le_trans hr₁ (Nat.le_succ f))
      | ifBit c t fe =>
        obtain ⟨hlc, hremc, hqlc⟩ := ih f (Nat.lt_succ_self f) c env
        cases hc : evalFuel O c f env with
        | none =>
          refine ⟨by simp [evalQueries, hc]; omega,
            fun _ _ h => by simp [evalFuel, hc] at h,
            fun q hq => by simp only [evalQueries, hc] at hq; exact Nat.lt_succ_of_lt (hqlc q hq)⟩
        | some rc =>
          rcases rc with ⟨wc, f₁⟩
          have hrc := evalFuel_rem_le O f c env wc f₁ hc
          have h1 := hremc wc f₁ hc
          by_cases hb : wc.headD false = true
          · obtain ⟨hlt, hremt, hqlt⟩ := ih f₁ (Nat.lt_succ_of_le hrc) t env
            refine ⟨by simp only [evalQueries, hc, hb, ↓reduceIte, List.length_append]; omega,
              fun out rem h => ?_, fun q hq => ?_⟩
            · simp only [evalFuel, hc, hb, ↓reduceIte] at h
              have h2 := hremt out rem h
              simp only [evalQueries, hc, hb, ↓reduceIte, List.length_append]; omega
            · simp only [evalQueries, hc, hb, ↓reduceIte, List.mem_append] at hq
              rcases hq with hq | hq
              · exact Nat.lt_succ_of_lt (hqlc q hq)
              · exact Nat.lt_of_lt_of_le (hqlt q hq) (Nat.le_trans hrc (Nat.le_succ f))
          · have hbf : wc.headD false = false := Bool.eq_false_iff.mpr hb
            obtain ⟨hlf, hremf, hqlf⟩ := ih f₁ (Nat.lt_succ_of_le hrc) fe env
            refine ⟨by
              simp only [evalQueries, hc, hbf, Bool.false_eq_true, ↓reduceIte, List.length_append]
              omega, fun out rem h => ?_, fun q hq => ?_⟩
            · simp only [evalFuel, hc, hbf, Bool.false_eq_true, ↓reduceIte] at h
              have h2 := hremf out rem h
              simp only [evalQueries, hc, hbf, Bool.false_eq_true, ↓reduceIte, List.length_append]
              omega
            · simp only [evalQueries, hc, hbf, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hq
              rcases hq with hq | hq
              · exact Nat.lt_succ_of_lt (hqlc q hq)
              · exact Nat.lt_of_lt_of_le (hqlf q hq) (Nat.le_trans hrc (Nat.le_succ f))
      | letIn e₁ e₂ =>
        obtain ⟨hl₁, hrem₁, hql₁⟩ := ih f (Nat.lt_succ_self f) e₁ env
        cases he₁ : evalFuel O e₁ f env with
        | none =>
          refine ⟨by simp [evalQueries, he₁]; omega,
            fun _ _ h => by simp [evalFuel, he₁] at h,
            fun q hq => by simp only [evalQueries, he₁] at hq; exact Nat.lt_succ_of_lt (hql₁ q hq)⟩
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩
          have hr₁ := evalFuel_rem_le O f e₁ env w₁ f₁ he₁
          have h1 := hrem₁ w₁ f₁ he₁
          obtain ⟨hl₂, hrem₂, hql₂⟩ := ih f₁ (Nat.lt_succ_of_le hr₁) e₂ (w₁ :: env)
          refine ⟨by simp [evalQueries, he₁]; omega, fun out rem h => ?_, fun q hq => ?_⟩
          · simp only [evalFuel, he₁] at h
            have h2 := hrem₂ out rem h
            simp only [evalQueries, he₁, List.length_append]; omega
          · simp only [evalQueries, he₁, List.mem_append] at hq
            rcases hq with hq | hq
            · exact Nat.lt_succ_of_lt (hql₁ q hq)
            · exact Nat.lt_of_lt_of_le (hql₂ q hq) (Nat.le_trans hr₁ (Nat.le_succ f))
      | iter cnt init step =>
        obtain ⟨hlc, hremc, hqlc⟩ := ih f (Nat.lt_succ_self f) cnt env
        cases hc : evalFuel O cnt f env with
        | none =>
          refine ⟨by simp [evalQueries, hc]; omega,
            fun _ _ h => by simp [evalFuel, hc] at h,
            fun q hq => by simp only [evalQueries, hc] at hq; exact Nat.lt_succ_of_lt (hqlc q hq)⟩
        | some rc =>
          rcases rc with ⟨wc, f₁⟩
          have hrc := evalFuel_rem_le O f cnt env wc f₁ hc
          have h1 := hremc wc f₁ hc
          obtain ⟨hli, hremi, hqli⟩ := ih f₁ (Nat.lt_succ_of_le hrc) init env
          cases hi : evalFuel O init f₁ env with
          | none =>
            refine ⟨by simp [evalQueries, hc, hi]; omega,
              fun _ _ h => by simp [evalFuel, hc, hi] at h, fun q hq => ?_⟩
            simp only [evalQueries, hc, hi, List.mem_append] at hq
            rcases hq with hq | hq
            · exact Nat.lt_succ_of_lt (hqlc q hq)
            · exact Nat.lt_of_lt_of_le (hqli q hq) (Nat.le_trans hrc (Nat.le_succ f))
          | some ri =>
            rcases ri with ⟨wi, f₂⟩
            have hri := evalFuel_rem_le O f₁ init env wi f₂ hi
            have h2 := hremi wi f₂ hi
            have hiter_b : ∀ (idx remSteps : Nat) (acc : Word) (fb : Nat), fb ≤ f →
                (evalIterQueries
                  (fun a i fu => evalFuel O step fu (a :: unary1 i :: env))
                  (fun a i fu => evalQueries O step fu (a :: unary1 i :: env))
                  idx remSteps acc fb).length ≤ fb ∧
                (∀ out rem,
                  evalIter (fun a i fu => evalFuel O step fu (a :: unary1 i :: env))
                    idx remSteps acc fb = some (out, rem) →
                  (evalIterQueries
                    (fun a i fu => evalFuel O step fu (a :: unary1 i :: env))
                    (fun a i fu => evalQueries O step fu (a :: unary1 i :: env))
                    idx remSteps acc fb).length + rem ≤ fb) ∧
                (∀ q ∈ evalIterQueries
                  (fun a i fu => evalFuel O step fu (a :: unary1 i :: env))
                  (fun a i fu => evalQueries O step fu (a :: unary1 i :: env))
                  idx remSteps acc fb, q.length < fb) := by
              intro idx remSteps; induction remSteps generalizing idx with
              | zero =>
                intro acc fb _
                refine ⟨Nat.zero_le _, fun out rem hEq => ?_,
                  fun _ hq => by simp [evalIterQueries] at hq⟩
                simp only [evalIter, Option.some.injEq, Prod.mk.injEq] at hEq
                simp [evalIterQueries]; omega
              | succ rs ihs =>
                intro acc fb hfb; cases fb with
                | zero =>
                  exact ⟨Nat.le_refl 0, fun _ _ h => by simp [evalIter] at h,
                    fun _ hq => by simp [evalIterQueries] at hq⟩
                | succ fb' =>
                  obtain ⟨hls, hrems, hqls⟩ := ih fb' (by omega) step (acc :: unary1 idx :: env)
                  cases hst : evalFuel O step fb' (acc :: unary1 idx :: env) with
                  | none =>
                    refine ⟨by simp [evalIterQueries, hst]; omega,
                      fun _ _ h => by simp [evalIter, hst] at h, fun q hq => by
                        simp only [evalIterQueries, hst] at hq; exact Nat.lt_succ_of_lt (hqls q hq)⟩
                  | some r' =>
                    rcases r' with ⟨w', f'⟩
                    have hr' := evalFuel_rem_le O fb' step (acc :: unary1 idx :: env) w' f' hst
                    have h3 := hrems w' f' hst
                    obtain ⟨hlr, hremr, hqlr⟩ := ihs (idx + 1) w' f' (by omega)
                    refine ⟨by simp [evalIterQueries, hst]; omega, fun out rem hEq => ?_,
                      fun q hq => ?_⟩
                    · simp only [evalIter, hst] at hEq
                      have h4 := hremr out rem hEq
                      simp only [evalIterQueries, hst, List.length_append]; omega
                    · simp only [evalIterQueries, hst, List.mem_append] at hq
                      rcases hq with hq | hq
                      · exact Nat.lt_succ_of_lt (hqls q hq)
                      · exact Nat.lt_of_lt_of_le (hqlr q hq) (Nat.le_trans hr' (Nat.le_succ fb'))
            obtain ⟨hlit, hremit, hqlit⟩ := hiter_b 0 wc.length wi f₂ (Nat.le_trans hri hrc)
            refine ⟨by simp [evalQueries, hc, hi]; omega, fun out rem h => ?_, fun q hq => ?_⟩
            · simp only [evalFuel, hc, hi] at h
              have h3 := hremit out rem h; simp only [evalQueries, hc, hi, List.length_append]; omega
            · simp only [evalQueries, hc, hi, List.mem_append] at hq
              rcases hq with (hq | hq) | hq
              · exact Nat.lt_succ_of_lt (hqlc q hq)
              · exact Nat.lt_of_lt_of_le (hqli q hq) (Nat.le_trans hrc (Nat.le_succ f))
              · exact Nat.lt_of_lt_of_le (hqlit q hq)
                  (Nat.le_trans (Nat.le_trans hri hrc) (Nat.le_succ f))
      | call callee arg =>
        obtain ⟨hla, hrema, hqla⟩ := ih f (Nat.lt_succ_self f) arg env
        cases ha : evalFuel O arg f env with
        | none =>
          refine ⟨by simp [evalQueries, ha]; omega,
            fun _ _ h => by simp [evalFuel, ha] at h,
            fun q hq => by simp only [evalQueries, ha] at hq; exact Nat.lt_succ_of_lt (hqla q hq)⟩
        | some ra =>
          rcases ra with ⟨wa, f₁⟩
          have hra := evalFuel_rem_le O f arg env wa f₁ ha
          have h1 := hrema wa f₁ ha
          obtain ⟨hlc, hremc, hqlc⟩ := ih f₁ (Nat.lt_succ_of_le hra) callee [wa]
          refine ⟨by simp [evalQueries, ha]; omega, fun out rem h => ?_, fun q hq => ?_⟩
          · simp only [evalFuel, ha] at h
            have h2 := hremc out rem h; simp only [evalQueries, ha, List.length_append]; omega
          · simp only [evalQueries, ha, List.mem_append] at hq
            rcases hq with hq | hq
            · exact Nat.lt_succ_of_lt (hqla q hq)
            · exact Nat.lt_of_lt_of_le (hqlc q hq) (Nat.le_trans hra (Nat.le_succ f))
      | query e =>
        obtain ⟨hle, hreme, hqle⟩ := ih f (Nat.lt_succ_self f) e env
        cases he : evalFuel O e f env with
        | none =>
          refine ⟨by simp [evalQueries, he]; omega,
            fun _ _ h => by simp [evalFuel, he] at h,
            fun q hq => by simp only [evalQueries, he] at hq; exact Nat.lt_succ_of_lt (hqle q hq)⟩
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩
          have hr₁ := evalFuel_rem_le O f e env w₁ f₁ he
          have h1 := hreme w₁ f₁ he
          by_cases hfit : w₁.length + 1 ≤ f₁
          · refine ⟨by simp [evalQueries, he, hfit]; omega, fun out rem h => ?_, fun q hq => ?_⟩
            · simp only [evalFuel, he, hfit, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              simp only [evalQueries, he, hfit, ↓reduceIte, List.length_append,
                List.length_singleton]; omega
            · simp only [evalQueries, he, hfit, ↓reduceIte, List.mem_append,
                List.mem_singleton] at hq
              rcases hq with hq | rfl
              · exact Nat.lt_succ_of_lt (hqle q hq)
              · omega
          · refine ⟨by simp [evalQueries, he, hfit]; omega,
              fun _ _ h => by simp [evalFuel, he, hfit] at h, fun q hq => by
                simp only [evalQueries, he, hfit, ↓reduceIte] at hq
                exact Nat.lt_succ_of_lt (hqle q hq)⟩

/-- Query count never exceeds the fuel budget `fuel`. -/
theorem evalQueries_length_le (O : Oracle) (p : OracleWordProg) (fuel : Nat) (env : List Word) :
    (evalQueries O p fuel env).length ≤ fuel := (evalQueries_bounds O fuel p env).1

/-- Every query issued within `fuel` steps has length strictly less than `fuel`. -/
theorem evalQueries_word_length_lt (O : Oracle) (p : OracleWordProg) (fuel : Nat) (env : List Word)
    (q : Word) (hq : q ∈ evalQueries O p fuel env) : q.length < fuel :=
  (evalQueries_bounds O fuel p env).2.2 q hq

/-- **Oracle Agreement Locality:** If `O₁` and `O₂` agree on every query issued by `p` under `O₁`
within `fuel` steps, then `p` produces the exact same result and query trace under `O₂`. -/
theorem evalFuel_congr_of_agree_on_queries (O₁ O₂ : Oracle) :
    ∀ (fuel : Nat) (p : OracleWordProg) (env : List Word),
      (∀ q ∈ evalQueries O₁ p fuel env, O₁ q = O₂ q) →
      evalFuel O₁ p fuel env = evalFuel O₂ p fuel env ∧
      evalQueries O₁ p fuel env = evalQueries O₂ p fuel env := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro p env hag
    cases fuel with
    | zero => simp [evalFuel, evalQueries]
    | succ f =>
      cases p with
      | var i => simp [evalFuel, evalQueries]
      | const w => simp [evalFuel, evalQueries]
      | unOp op e =>
        simp only [evalQueries] at hag
        obtain ⟨hf, hq⟩ := ih f (Nat.lt_succ_self f) e env hag
        simp [evalFuel, evalQueries, hf, hq]
      | binOp op e₁ e₂ =>
        have hag₁ : ∀ q ∈ evalQueries O₁ e₁ f env, O₁ q = O₂ q := by
          intro q hq; apply hag; simp only [evalQueries]
          cases evalFuel O₁ e₁ f env with
          | none => exact hq
          | some _ => exact List.mem_append_left _ hq
        obtain ⟨hf₁, hq₁⟩ := ih f (Nat.lt_succ_self f) e₁ env hag₁
        cases he₁ : evalFuel O₁ e₁ f env with
        | none =>
          have he₁' : evalFuel O₂ e₁ f env = none := hf₁.symm.trans he₁
          simp [evalFuel, evalQueries, he₁, he₁', hq₁]
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩
          have hr₁ := evalFuel_rem_le O₁ f e₁ env w₁ f₁ he₁
          have he₁' : evalFuel O₂ e₁ f env = some (w₁, f₁) := hf₁.symm.trans he₁
          have hag₂ : ∀ q ∈ evalQueries O₁ e₂ f₁ env, O₁ q = O₂ q := by
            intro q hq; apply hag; simp only [evalQueries, he₁]; exact List.mem_append_right _ hq
          obtain ⟨hf₂, hq₂⟩ := ih f₁ (Nat.lt_succ_of_le hr₁) e₂ env hag₂
          simp [evalFuel, evalQueries, he₁, he₁', hf₂, hq₁, hq₂]
      | ifBit c t fe =>
        have hagc : ∀ q ∈ evalQueries O₁ c f env, O₁ q = O₂ q := by
          intro q hq; apply hag; simp only [evalQueries]
          cases evalFuel O₁ c f env with
          | none => exact hq
          | some _ => exact List.mem_append_left _ hq
        obtain ⟨hfc, hqc⟩ := ih f (Nat.lt_succ_self f) c env hagc
        cases hc : evalFuel O₁ c f env with
        | none =>
          have hc' : evalFuel O₂ c f env = none := hfc.symm.trans hc
          simp [evalFuel, evalQueries, hc, hc', hqc]
        | some rc =>
          rcases rc with ⟨wc, f₁⟩
          have hrc := evalFuel_rem_le O₁ f c env wc f₁ hc
          have hc' : evalFuel O₂ c f env = some (wc, f₁) := hfc.symm.trans hc
          by_cases hb : wc.headD false = true
          · have hagt : ∀ q ∈ evalQueries O₁ t f₁ env, O₁ q = O₂ q := by
              intro q hq; apply hag; simp only [evalQueries, hc, hb, ↓reduceIte]
              exact List.mem_append_right _ hq
            obtain ⟨hft, hqt⟩ := ih f₁ (Nat.lt_succ_of_le hrc) t env hagt
            simp only [evalFuel, evalQueries, hc, hc', hb, ↓reduceIte, hqc, hft, hqt, and_self]
          · have hbf : wc.headD false = false := Bool.eq_false_iff.mpr hb
            have hagf : ∀ q ∈ evalQueries O₁ fe f₁ env, O₁ q = O₂ q := by
              intro q hq; apply hag; simp only [evalQueries, hc, hbf, Bool.false_eq_true, ↓reduceIte]
              exact List.mem_append_right _ hq
            obtain ⟨hff, hqf⟩ := ih f₁ (Nat.lt_succ_of_le hrc) fe env hagf
            simp only [evalFuel, evalQueries, hc, hc', hbf, Bool.false_eq_true, ↓reduceIte,
              hqc, hff, hqf, and_self]
      | letIn e₁ e₂ =>
        have hag₁ : ∀ q ∈ evalQueries O₁ e₁ f env, O₁ q = O₂ q := by
          intro q hq; apply hag; simp only [evalQueries]
          cases evalFuel O₁ e₁ f env with
          | none => exact hq
          | some _ => exact List.mem_append_left _ hq
        obtain ⟨hf₁, hq₁⟩ := ih f (Nat.lt_succ_self f) e₁ env hag₁
        cases he₁ : evalFuel O₁ e₁ f env with
        | none =>
          have he₁' : evalFuel O₂ e₁ f env = none := hf₁.symm.trans he₁
          simp [evalFuel, evalQueries, he₁, he₁', hq₁]
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩
          have hr₁ := evalFuel_rem_le O₁ f e₁ env w₁ f₁ he₁
          have he₁' : evalFuel O₂ e₁ f env = some (w₁, f₁) := hf₁.symm.trans he₁
          have hag₂ : ∀ q ∈ evalQueries O₁ e₂ f₁ (w₁ :: env), O₁ q = O₂ q := by
            intro q hq; apply hag; simp only [evalQueries, he₁]; exact List.mem_append_right _ hq
          obtain ⟨hf₂, hq₂⟩ := ih f₁ (Nat.lt_succ_of_le hr₁) e₂ (w₁ :: env) hag₂
          simp [evalFuel, evalQueries, he₁, he₁', hf₂, hq₁, hq₂]
      | iter cnt init step =>
        have hagc : ∀ q ∈ evalQueries O₁ cnt f env, O₁ q = O₂ q := by
          intro q hq; apply hag; simp only [evalQueries]
          cases evalFuel O₁ cnt f env with
          | none => exact hq
          | some rc =>
            rcases rc with ⟨_, f₁⟩; dsimp only
            cases evalFuel O₁ init f₁ env with
            | none => exact List.mem_append_left _ hq
            | some _ => exact List.mem_append_left _ (List.mem_append_left _ hq)
        obtain ⟨hfc, hqc⟩ := ih f (Nat.lt_succ_self f) cnt env hagc
        cases hc : evalFuel O₁ cnt f env with
        | none =>
          have hc' : evalFuel O₂ cnt f env = none := hfc.symm.trans hc
          simp [evalFuel, evalQueries, hc, hc', hqc]
        | some rc =>
          rcases rc with ⟨wc, f₁⟩
          have hrc := evalFuel_rem_le O₁ f cnt env wc f₁ hc
          have hc' : evalFuel O₂ cnt f env = some (wc, f₁) := hfc.symm.trans hc
          have hagi : ∀ q ∈ evalQueries O₁ init f₁ env, O₁ q = O₂ q := by
            intro q hq; apply hag; simp only [evalQueries, hc]
            cases evalFuel O₁ init f₁ env with
            | none => exact List.mem_append_right _ hq
            | some _ => exact List.mem_append_left _ (List.mem_append_right _ hq)
          obtain ⟨hfi, hqi⟩ := ih f₁ (Nat.lt_succ_of_le hrc) init env hagi
          cases hi : evalFuel O₁ init f₁ env with
          | none =>
            have hi' : evalFuel O₂ init f₁ env = none := hfi.symm.trans hi
            simp [evalFuel, evalQueries, hc, hc', hi, hi', hqc, hqi]
          | some ri =>
            rcases ri with ⟨wi, f₂⟩
            have hri := evalFuel_rem_le O₁ f₁ init env wi f₂ hi
            have hi' : evalFuel O₂ init f₁ env = some (wi, f₂) := hfi.symm.trans hi
            have hagit : ∀ q ∈ evalIterQueries
                (fun a i fu => evalFuel O₁ step fu (a :: unary1 i :: env))
                (fun a i fu => evalQueries O₁ step fu (a :: unary1 i :: env))
                0 wc.length wi f₂, O₁ q = O₂ q := by
              intro q hq; apply hag; simp only [evalQueries, hc, hi]
              exact List.mem_append_right _ hq
            have hiter_eq : ∀ (idx remSteps : Nat) (acc : Word) (fb : Nat), fb ≤ f →
                (∀ q ∈ evalIterQueries
                  (fun a i fu => evalFuel O₁ step fu (a :: unary1 i :: env))
                  (fun a i fu => evalQueries O₁ step fu (a :: unary1 i :: env))
                  idx remSteps acc fb, O₁ q = O₂ q) →
                evalIter (fun a i fu => evalFuel O₁ step fu (a :: unary1 i :: env))
                  idx remSteps acc fb =
                evalIter (fun a i fu => evalFuel O₂ step fu (a :: unary1 i :: env))
                  idx remSteps acc fb ∧
                evalIterQueries
                  (fun a i fu => evalFuel O₁ step fu (a :: unary1 i :: env))
                  (fun a i fu => evalQueries O₁ step fu (a :: unary1 i :: env))
                  idx remSteps acc fb =
                evalIterQueries
                  (fun a i fu => evalFuel O₂ step fu (a :: unary1 i :: env))
                  (fun a i fu => evalQueries O₂ step fu (a :: unary1 i :: env))
                  idx remSteps acc fb := by
              intro idx remSteps; induction remSteps generalizing idx with
              | zero => intro acc fb _ _; simp [evalIter, evalIterQueries]
              | succ rs ihs =>
                intro acc fb hfb hags; cases fb with
                | zero => simp [evalIter, evalIterQueries]
                | succ fb' =>
                  have hags₁ : ∀ q ∈ evalQueries O₁ step fb' (acc :: unary1 idx :: env),
                      O₁ q = O₂ q := by
                    intro q hq; apply hags; simp only [evalIterQueries]
                    cases evalFuel O₁ step fb' (acc :: unary1 idx :: env) with
                    | none => exact hq
                    | some _ => exact List.mem_append_left _ hq
                  obtain ⟨hfs, hqs⟩ := ih fb' (by omega) step (acc :: unary1 idx :: env) hags₁
                  cases hst : evalFuel O₁ step fb' (acc :: unary1 idx :: env) with
                  | none =>
                    have hst' : evalFuel O₂ step fb' (acc :: unary1 idx :: env) = none :=
                      hfs.symm.trans hst
                    simp [evalIter, evalIterQueries, hst, hst', hqs]
                  | some r' =>
                    rcases r' with ⟨w', f'⟩
                    have hr' := evalFuel_rem_le O₁ fb' step (acc :: unary1 idx :: env) w' f' hst
                    have hst' : evalFuel O₂ step fb' (acc :: unary1 idx :: env) = some (w', f') :=
                      hfs.symm.trans hst
                    have hags₂ : ∀ q ∈ evalIterQueries
                        (fun a i fu => evalFuel O₁ step fu (a :: unary1 i :: env))
                        (fun a i fu => evalQueries O₁ step fu (a :: unary1 i :: env))
                        (idx + 1) rs w' f', O₁ q = O₂ q := by
                      intro q hq; apply hags; simp only [evalIterQueries, hst]
                      exact List.mem_append_right _ hq
                    obtain ⟨hfr, hqr⟩ := ihs (idx + 1) w' f' (by omega) hags₂
                    simp [evalIter, evalIterQueries, hst, hst', hqs, hfr, hqr]
            obtain ⟨hfit, hqit⟩ := hiter_eq 0 wc.length wi f₂ (Nat.le_trans hri hrc) hagit
            simp [evalFuel, evalQueries, hc, hc', hi, hi', hqc, hqi, hfit, hqit]
      | call callee arg =>
        have haga : ∀ q ∈ evalQueries O₁ arg f env, O₁ q = O₂ q := by
          intro q hq; apply hag; simp only [evalQueries]
          cases evalFuel O₁ arg f env with
          | none => exact hq
          | some _ => exact List.mem_append_left _ hq
        obtain ⟨hfa, hqa⟩ := ih f (Nat.lt_succ_self f) arg env haga
        cases ha : evalFuel O₁ arg f env with
        | none =>
          have ha' : evalFuel O₂ arg f env = none := hfa.symm.trans ha
          simp [evalFuel, evalQueries, ha, ha', hqa]
        | some ra =>
          rcases ra with ⟨wa, f₁⟩
          have hra := evalFuel_rem_le O₁ f arg env wa f₁ ha
          have ha' : evalFuel O₂ arg f env = some (wa, f₁) := hfa.symm.trans ha
          have hagc : ∀ q ∈ evalQueries O₁ callee f₁ [wa], O₁ q = O₂ q := by
            intro q hq; apply hag; simp only [evalQueries, ha]; exact List.mem_append_right _ hq
          obtain ⟨hfc, hqc⟩ := ih f₁ (Nat.lt_succ_of_le hra) callee [wa] hagc
          simp [evalFuel, evalQueries, ha, ha', hqa, hfc, hqc]
      | query e =>
        have hage : ∀ q ∈ evalQueries O₁ e f env, O₁ q = O₂ q := by
          intro q hq; apply hag; simp only [evalQueries]
          cases evalFuel O₁ e f env with
          | none => exact hq
          | some r₁ =>
            by_cases hfit : r₁.1.length + 1 ≤ r₁.2
            · simp only [hfit, ↓reduceIte]; exact List.mem_append_left _ hq
            · simp only [hfit, ↓reduceIte]; exact hq
        obtain ⟨hfe, hqe⟩ := ih f (Nat.lt_succ_self f) e env hage
        cases he : evalFuel O₁ e f env with
        | none =>
          have he' : evalFuel O₂ e f env = none := hfe.symm.trans he
          simp [evalFuel, evalQueries, he, he', hqe]
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩
          have he' : evalFuel O₂ e f env = some (w₁, f₁) := hfe.symm.trans he
          by_cases hfit : w₁.length + 1 ≤ f₁
          · have hqeq : O₁ w₁ = O₂ w₁ := by apply hag; simp [evalQueries, he, hfit]
            simp [evalFuel, evalQueries, he, he', hfit, hqe, hqeq]
          · simp [evalFuel, evalQueries, he, he', hfit, hqe]

/-- Environment-indexed big-step execution predicate: `p` in `env` outputs `v` within `t` steps. -/
def RunsInEnv (O : Oracle) (p : OracleWordProg) (env : List Word) (v : Word) (t : Nat) : Prop :=
  ∃ rem : Nat, evalFuel O p t env = some (v, rem)

/-- Exact big-step execution predicate: program `p` with oracle `O` on input `x` outputs `v`
within `t` charged steps. -/
def RunsIn (O : Oracle) (p : OracleWordProg) (x v : Word) (t : Nat) : Prop :=
  RunsInEnv O p [x] v t

/-- Monotonicity of `RunsInEnv` in the step budget `t`. -/
theorem RunsInEnv.mono {O : Oracle} {p : OracleWordProg} {env : List Word} {v : Word}
    {t₁ t₂ : Nat} (h : RunsInEnv O p env v t₁) (hle : t₁ ≤ t₂) : RunsInEnv O p env v t₂ := by
  obtain ⟨rem, hrem⟩ := h; exact ⟨rem + (t₂ - t₁), evalFuel_mono hle hrem⟩

/-- Monotonicity of `RunsIn` in the step budget `t`. -/
theorem RunsIn.mono {O : Oracle} {p : OracleWordProg} {x v : Word} {t₁ t₂ : Nat}
    (h : RunsIn O p x v t₁) (hle : t₁ ≤ t₂) : RunsIn O p x v t₂ := RunsInEnv.mono h hle

/-- Determinism of `RunsInEnv`. -/
theorem RunsInEnv.unique {O : Oracle} {p : OracleWordProg} {env : List Word} {v₁ v₂ : Word}
    {t₁ t₂ : Nat} (h₁ : RunsInEnv O p env v₁ t₁) (h₂ : RunsInEnv O p env v₂ t₂) : v₁ = v₂ := by
  obtain ⟨r₁, hr₁⟩ := h₁; obtain ⟨r₂, hr₂⟩ := h₂
  have hm₁ := evalFuel_mono (Nat.le_max_left t₁ t₂) hr₁
  have hm₂ := evalFuel_mono (Nat.le_max_right t₁ t₂) hr₂
  rw [hm₁] at hm₂; exact (Prod.mk.inj (Option.some.inj hm₂)).1

/-- Determinism of `RunsIn`. -/
theorem RunsIn.unique {O : Oracle} {p : OracleWordProg} {x v₁ v₂ : Word} {t₁ t₂ : Nat}
    (h₁ : RunsIn O p x v₁ t₁) (h₂ : RunsIn O p x v₂ t₂) : v₁ = v₂ := RunsInEnv.unique h₁ h₂

/-- Big-step rule for `.var i`. -/
theorem RunsInEnv.var (O : Oracle) (i : Nat) (env : List Word) :
    RunsInEnv O (.var i) env (env.getD i []) ((env.getD i []).length + 1) :=
  ⟨0, by simp [evalFuel]⟩

/-- Big-step rule for `.const w`. -/
theorem RunsInEnv.const (O : Oracle) (w : Word) (env : List Word) :
    RunsInEnv O (.const w) env w (w.length + 1) :=
  ⟨0, by simp [evalFuel]⟩

/-- Big-step rule for `.unOp op e`. -/
theorem RunsInEnv.unOp {O : Oracle} {e : OracleWordProg} {env : List Word} {w : Word} {t : Nat}
    (op : UnOp) (he : RunsInEnv O e env w t) :
    RunsInEnv O (.unOp op e) env (evalUnOp op w) (t + w.length + 1) := by
  obtain ⟨r, hr⟩ := he; refine ⟨r, ?_⟩
  have hadd := evalFuel_add O t e env w r w.length hr
  simp only [evalFuel, hadd, Nat.le_add_left, ↓reduceIte]; congr 2; omega

/-- Big-step rule for `.binOp op e₁ e₂`. -/
theorem RunsInEnv.binOp {O : Oracle} {e₁ e₂ : OracleWordProg} {env : List Word}
    {w₁ w₂ : Word} {t₁ t₂ : Nat} (op : BinOp)
    (h₁ : RunsInEnv O e₁ env w₁ t₁) (h₂ : RunsInEnv O e₂ env w₂ t₂) :
    RunsInEnv O (.binOp op e₁ e₂) env (evalBinOp op w₁ w₂)
      (t₁ + t₂ + w₁.length + w₂.length + 1) := by
  obtain ⟨r₁, hr₁⟩ := h₁; obtain ⟨r₂, hr₂⟩ := h₂; refine ⟨r₁ + r₂, ?_⟩
  have h1 := evalFuel_add O t₁ e₁ env w₁ r₁ (t₂ + w₁.length + w₂.length) hr₁
  have h2 := evalFuel_add O t₂ e₂ env w₂ r₂ (r₁ + w₁.length + w₂.length) hr₂
  have e1 : t₁ + t₂ + w₁.length + w₂.length = t₁ + (t₂ + w₁.length + w₂.length) := by omega
  have e2 : r₁ + (t₂ + w₁.length + w₂.length) = t₂ + (r₁ + w₁.length + w₂.length) := by omega
  simp only [evalFuel, e1, h1, e2, h2]
  have hle : w₁.length + w₂.length ≤ r₂ + (r₁ + w₁.length + w₂.length) := by omega
  simp only [hle, ↓reduceIte]; congr 2; omega

/-- Big-step rule for `.ifBit c t f` on the `true` branch. -/
theorem RunsInEnv.ifBit_true {O : Oracle} {c t f : OracleWordProg} {env : List Word}
    {wc v : Word} {tc tt : Nat}
    (hc : RunsInEnv O c env wc tc) (hb : wc.headD false = true) (ht : RunsInEnv O t env v tt) :
    RunsInEnv O (.ifBit c t f) env v (tc + tt + 1) := by
  obtain ⟨rc, hrc⟩ := hc; obtain ⟨rt, hrt⟩ := ht; refine ⟨rc + rt, ?_⟩
  have h1 := evalFuel_add O tc c env wc rc tt hrc
  have h2 := evalFuel_add O tt t env v rt rc hrt
  have heq : rc + tt = tt + rc := Nat.add_comm ..
  simp only [evalFuel, h1, hb, ↓reduceIte, heq, h2]; congr 2; omega

/-- Big-step rule for `.ifBit c t f` on the `false` branch. -/
theorem RunsInEnv.ifBit_false {O : Oracle} {c t f : OracleWordProg} {env : List Word}
    {wc v : Word} {tc tf : Nat}
    (hc : RunsInEnv O c env wc tc) (hb : wc.headD false = false) (hf : RunsInEnv O f env v tf) :
    RunsInEnv O (.ifBit c t f) env v (tc + tf + 1) := by
  obtain ⟨rc, hrc⟩ := hc; obtain ⟨rf, hrf⟩ := hf; refine ⟨rc + rf, ?_⟩
  have h1 := evalFuel_add O tc c env wc rc tf hrc
  have h2 := evalFuel_add O tf f env v rf rc hrf
  have heq : rc + tf = tf + rc := Nat.add_comm ..
  simp only [evalFuel, h1, hb, Bool.false_eq_true, ↓reduceIte, heq, h2]; congr 2; omega

/-- Big-step rule for `.letIn e₁ e₂`. -/
theorem RunsInEnv.letIn {O : Oracle} {e₁ e₂ : OracleWordProg} {env : List Word}
    {v w : Word} {t₁ t₂ : Nat}
    (h₁ : RunsInEnv O e₁ env v t₁) (h₂ : RunsInEnv O e₂ (v :: env) w t₂) :
    RunsInEnv O (.letIn e₁ e₂) env w (t₁ + t₂ + 1) := by
  obtain ⟨r₁, hr₁⟩ := h₁; obtain ⟨r₂, hr₂⟩ := h₂; refine ⟨r₁ + r₂, ?_⟩
  have h1 := evalFuel_add O t₁ e₁ env v r₁ t₂ hr₁
  have h2 := evalFuel_add O t₂ e₂ (v :: env) w r₂ r₁ hr₂
  have heq : r₁ + t₂ = t₂ + r₁ := Nat.add_comm ..
  simp only [evalFuel, h1, heq, h2]; congr 2; omega

/-- Big-step rule for `.call callee arg`. -/
theorem RunsInEnv.call {O : Oracle} {callee arg : OracleWordProg} {env : List Word}
    {v w : Word} {ta tc : Nat}
    (ha : RunsInEnv O arg env v ta) (hc : RunsInEnv O callee [v] w tc) :
    RunsInEnv O (.call callee arg) env w (ta + tc + 1) := by
  obtain ⟨ra, hra⟩ := ha; obtain ⟨rc, hrc⟩ := hc; refine ⟨ra + rc, ?_⟩
  have h1 := evalFuel_add O ta arg env v ra tc hra
  have h2 := evalFuel_add O tc callee [v] w rc ra hrc
  have heq : ra + tc = tc + ra := Nat.add_comm ..
  simp only [evalFuel, h1, heq, h2]; congr 2; omega

/-- Big-step rule for `.query e`. -/
theorem RunsInEnv.query {O : Oracle} {e : OracleWordProg} {env : List Word} {q : Word} {t : Nat}
    (he : RunsInEnv O e env q t) :
    RunsInEnv O (.query e) env [O q] (t + q.length + 2) := by
  obtain ⟨r, hr⟩ := he; refine ⟨r, ?_⟩
  have h1 := evalFuel_add O t e env q r (q.length + 1) hr
  have heq : t + q.length + 1 = t + (q.length + 1) := by omega
  simp only [evalFuel, heq, h1, Nat.le_add_left, ↓reduceIte]; congr 2; omega

/-- Big-step rule for `.iter cnt init step` with uniform per-iteration budget `s`. -/
theorem RunsInEnv.iter {O : Oracle} {cnt init step : OracleWordProg} {env : List Word}
    {wc : Word} {tc ti s : Nat} (seq : Nat → Word)
    (hc : RunsInEnv O cnt env wc tc) (hi : RunsInEnv O init env (seq 0) ti)
    (hstep : ∀ idx < wc.length,
      RunsInEnv O step (seq idx :: unary1 idx :: env) (seq (idx + 1)) s) :
    RunsInEnv O (.iter cnt init step) env (seq wc.length)
      (tc + ti + wc.length * (s + 1) + 1) := by
  have hadd := fun Δ => evalIter_add_gen
    (runStep := fun a i fu => evalFuel O step fu (a :: unary1 i :: env))
    (fun a i fu w r d h => evalFuel_add O fu step (a :: unary1 i :: env) w r d h) Δ
  have hiter : ∀ (remSteps idx : Nat), idx + remSteps = wc.length →
      ∃ rem, evalIter (fun a i fu => evalFuel O step fu (a :: unary1 i :: env))
        idx remSteps (seq idx) (remSteps * (s + 1)) = some (seq wc.length, rem) := by
    intro remSteps; induction remSteps with
    | zero =>
      intro idx hidx; rw [Nat.add_zero] at hidx; subst hidx; exact ⟨0, by simp [evalIter]⟩
    | succ rs ih =>
      intro idx hidx
      obtain ⟨r₁, hr₁⟩ := hstep idx (by omega)
      obtain ⟨r₂, hr₂⟩ := ih (idx + 1) (by omega)
      have hfuel : (rs + 1) * (s + 1) = (s + rs * (s + 1)) + 1 := by ring
      rw [hfuel, evalIter]
      rw [evalFuel_add O s step (seq idx :: unary1 idx :: env) (seq (idx + 1)) r₁ (rs * (s + 1)) hr₁]
      rw [Nat.add_comm r₁ (rs * (s + 1))]
      exact ⟨r₂ + r₁, hadd r₁ rs (idx + 1) (seq (idx + 1)) (seq wc.length) (rs * (s + 1)) r₂ hr₂⟩
  obtain ⟨rc, hrc⟩ := hc; obtain ⟨ri, hri⟩ := hi
  obtain ⟨rit, hrit⟩ := hiter wc.length 0 (Nat.zero_add _)
  have h1 := evalFuel_add O tc cnt env wc rc (ti + wc.length * (s + 1)) hrc
  have h2 := evalFuel_add O ti init env (seq 0) ri (rc + wc.length * (s + 1)) hri
  have h3 := hadd (rc + ri) wc.length 0 (seq 0) (seq wc.length) (wc.length * (s + 1)) rit hrit
  refine ⟨rit + (rc + ri), ?_⟩
  have e1 : tc + ti + wc.length * (s + 1) = tc + (ti + wc.length * (s + 1)) := by omega
  have e2 : rc + (ti + wc.length * (s + 1)) = ti + (rc + wc.length * (s + 1)) := by omega
  have e3 : ri + (rc + wc.length * (s + 1)) = wc.length * (s + 1) + (rc + ri) := by omega
  simp only [evalFuel, e1, h1, e2, h2, e3, h3]

/-- Program `p` decides language `L` relative to oracle `O` within polynomial bound `B`. -/
def DecidesIn (O : Oracle) (p : OracleWordProg) (L : Lang) (B : PolyBound) : Prop :=
  ∀ x : Word, RunsIn O p x [L x] (B.eval x.length)

/-- Step-charged fuel evaluator for `TwoOracleWordProg` with separate ports `(A, S)`. -/
def evalTwoFuel (A S : Oracle) : TwoOracleWordProg → Nat → List Word → Option (Word × Nat)
  | _, 0, _ => none
  | .var i, fuel + 1, env =>
    let w := env.getD i []
    if w.length ≤ fuel then some (w, fuel - w.length) else none
  | .const w, fuel + 1, _ =>
    if w.length ≤ fuel then some (w, fuel - w.length) else none
  | .unOp op e, fuel + 1, env =>
    match evalTwoFuel A S e fuel env with
    | none => none
    | some (w, f₁) => if w.length ≤ f₁ then some (evalUnOp op w, f₁ - w.length) else none
  | .binOp op e₁ e₂, fuel + 1, env =>
    match evalTwoFuel A S e₁ fuel env with
    | none => none
    | some (w₁, f₁) =>
      match evalTwoFuel A S e₂ f₁ env with
      | none => none
      | some (w₂, f₂) =>
        let c := w₁.length + w₂.length
        if c ≤ f₂ then some (evalBinOp op w₁ w₂, f₂ - c) else none
  | .ifBit c t f, fuel + 1, env =>
    match evalTwoFuel A S c fuel env with
    | none => none
    | some (wc, f₁) => if wc.headD false then evalTwoFuel A S t f₁ env else evalTwoFuel A S f f₁ env
  | .letIn e₁ e₂, fuel + 1, env =>
    match evalTwoFuel A S e₁ fuel env with
    | none => none
    | some (v, f₁) => evalTwoFuel A S e₂ f₁ (v :: env)
  | .iter cnt init step, fuel + 1, env =>
    match evalTwoFuel A S cnt fuel env with
    | none => none
    | some (wc, f₁) =>
      match evalTwoFuel A S init f₁ env with
      | none => none
      | some (acc₀, f₂) =>
        evalIter (fun acc idx f => evalTwoFuel A S step f (acc :: unary1 idx :: env))
          0 wc.length acc₀ f₂
  | .call callee arg, fuel + 1, env =>
    match evalTwoFuel A S arg fuel env with
    | none => none
    | some (v, f₁) => evalTwoFuel A S callee f₁ [v]
  | .queryA e, fuel + 1, env =>
    match evalTwoFuel A S e fuel env with
    | none => none
    | some (q, f₁) => if q.length + 1 ≤ f₁ then some ([A q], f₁ - (q.length + 1)) else none
  | .queryS e, fuel + 1, env =>
    match evalTwoFuel A S e fuel env with
    | none => none
    | some (q, f₁) => if q.length + 1 ≤ f₁ then some ([S q], f₁ - (q.length + 1)) else none

/-- Exact big-step execution predicate for `TwoOracleWordProg` relative to `(A, S)`. -/
def TwoRunsIn (A S : Oracle) (p : TwoOracleWordProg) (x v : Word) (t : Nat) : Prop :=
  ∃ rem : Nat, evalTwoFuel A S p t [x] = some (v, rem)

/-! ### Explicit Surjective Numeric Coding of `OracleWordProg` -/

/-- Encodes `UnOp` into `{0, ..., 9}`. -/
def encodeUnOp : UnOp → Nat
  | .headBit => 0 | .tail => 1 | .isNil => 2 | .lenUnary => 3 | .notBit => 4
  | .allTrue => 5 | .pairFst => 6 | .pairSnd => 7 | .isValidPair => 8 | .repFalse => 9

/-- Decodes `Nat` into `UnOp`. -/
def decodeUnOp : Nat → UnOp
  | 0 => .headBit | 1 => .tail | 2 => .isNil | 3 => .lenUnary | 4 => .notBit
  | 5 => .allTrue | 6 => .pairFst | 7 => .pairSnd | 8 => .isValidPair | _ => .repFalse

/-- Round-trip law for `decodeUnOp ∘ encodeUnOp`. -/
@[simp] theorem decodeUnOp_encodeUnOp (op : UnOp) : decodeUnOp (encodeUnOp op) = op := by
  cases op <;> rfl

/-- Encodes `BinOp` into `{0, ..., 7}`. -/
def encodeBinOp : BinOp → Nat
  | .concat => 0 | .andBit => 1 | .orBit => 2 | .eqWord => 3
  | .lexLe => 4 | .pair => 5 | .unarySub => 6 | .unaryLe => 7

/-- Decodes `Nat` into `BinOp`. -/
def decodeBinOp : Nat → BinOp
  | 0 => .concat | 1 => .andBit | 2 => .orBit | 3 => .eqWord
  | 4 => .lexLe | 5 => .pair | 6 => .unarySub | _ => .unaryLe

/-- Round-trip law for `decodeBinOp ∘ encodeBinOp`. -/
@[simp] theorem decodeBinOp_encodeBinOp (op : BinOp) : decodeBinOp (encodeBinOp op) = op := by
  cases op <;> rfl

/-- Encodes an `OracleWordProg` into a natural number via `Nat.pair` and `Encodable.encode`. -/
def encodeProg : OracleWordProg → Nat
  | .var i => Nat.pair 0 i
  | .const w => Nat.pair 1 (Encodable.encode w)
  | .unOp op e => Nat.pair 2 (Nat.pair (encodeUnOp op) (encodeProg e))
  | .binOp op e₁ e₂ =>
    Nat.pair 3 (Nat.pair (encodeBinOp op) (Nat.pair (encodeProg e₁) (encodeProg e₂)))
  | .ifBit c t f => Nat.pair 4 (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)))
  | .letIn e₁ e₂ => Nat.pair 5 (Nat.pair (encodeProg e₁) (encodeProg e₂))
  | .iter c i s => Nat.pair 6 (Nat.pair (encodeProg c) (Nat.pair (encodeProg i) (encodeProg s)))
  | .call c a => Nat.pair 7 (Nat.pair (encodeProg c) (encodeProg a))
  | .query e => Nat.pair 8 (encodeProg e)

private theorem unpair_snd_lt_of_pair_ge_two {n : Nat} (h : 2 ≤ n.unpair.1) : n.unpair.2 < n := by
  have hle := Nat.unpair_right_le n
  by_contra hge
  have heq : n.unpair.2 = n := by omega
  have hp := Nat.pair_unpair n; rw [heq] at hp
  unfold Nat.pair at hp; split_ifs at hp <;> nlinarith

/-- Decodes a natural number into an `OracleWordProg`, forming a left inverse to `encodeProg`. -/
def decodeProg (n : Nat) : OracleWordProg :=
  if _h0 : n.unpair.1 = 0 then .var n.unpair.2
  else if _h1 : n.unpair.1 = 1 then .const ((Encodable.decode (α := Word) n.unpair.2).getD [])
  else if _h2 : n.unpair.1 = 2 then
    let p := n.unpair.2.unpair; .unOp (decodeUnOp p.1) (decodeProg p.2)
  else if _h3 : n.unpair.1 = 3 then
    let p := n.unpair.2.unpair; let q := p.2.unpair
    .binOp (decodeBinOp p.1) (decodeProg q.1) (decodeProg q.2)
  else if _h4 : n.unpair.1 = 4 then
    let p := n.unpair.2.unpair; let q := p.2.unpair
    .ifBit (decodeProg p.1) (decodeProg q.1) (decodeProg q.2)
  else if _h5 : n.unpair.1 = 5 then
    let p := n.unpair.2.unpair; .letIn (decodeProg p.1) (decodeProg p.2)
  else if _h6 : n.unpair.1 = 6 then
    let p := n.unpair.2.unpair; let q := p.2.unpair
    .iter (decodeProg p.1) (decodeProg q.1) (decodeProg q.2)
  else if _h7 : n.unpair.1 = 7 then
    let p := n.unpair.2.unpair; .call (decodeProg p.1) (decodeProg p.2)
  else if _h8 : n.unpair.1 = 8 then .query (decodeProg n.unpair.2)
  else .const []
termination_by n
decreasing_by
  all_goals
    have hlt2 : n.unpair.2 < n := unpair_snd_lt_of_pair_ge_two (by omega)
    have ha := Nat.unpair_left_le n.unpair.2; have hb := Nat.unpair_right_le n.unpair.2
    have hc := Nat.unpair_left_le n.unpair.2.unpair.2
    have hd := Nat.unpair_right_le n.unpair.2.unpair.2
    omega

/-- Round-trip law: `decodeProg (encodeProg p) = p` for every `OracleWordProg`. -/
@[simp] theorem decodeProg_encodeProg (p : OracleWordProg) : decodeProg (encodeProg p) = p := by
  induction p with
  | var i => rw [encodeProg, decodeProg]; simp [Nat.unpair_pair]
  | const w => rw [encodeProg, decodeProg]; simp [Nat.unpair_pair]
  | unOp op e ih => rw [encodeProg, decodeProg]; simp [Nat.unpair_pair, ih]
  | binOp op e₁ e₂ ih₁ ih₂ => rw [encodeProg, decodeProg]; simp [Nat.unpair_pair, ih₁, ih₂]
  | ifBit c t f ihc iht ihf => rw [encodeProg, decodeProg]; simp [Nat.unpair_pair, ihc, iht, ihf]
  | letIn e₁ e₂ ih₁ ih₂ => rw [encodeProg, decodeProg]; simp [Nat.unpair_pair, ih₁, ih₂]
  | iter c i s ihc ihi ihs => rw [encodeProg, decodeProg]; simp [Nat.unpair_pair, ihc, ihi, ihs]
  | call c a ihc iha => rw [encodeProg, decodeProg]; simp [Nat.unpair_pair, ihc, iha]
  | query e ihe => rw [encodeProg, decodeProg]; simp [Nat.unpair_pair, ihe]

/-! ## Section 3: Relativized Complexity Classes & Concrete Program Library -/

/-- Relativized deterministic polynomial time `P^A`. -/
def InPRel (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleWordProg) (B : PolyBound), DecidesIn A p L B

/-- Relativized nondeterministic polynomial time `NP^A`, with a total polynomial-time verifier. -/
def InNPRel (A : Oracle) (L : Lang) : Prop :=
  ∃ (V : OracleWordProg) (B_w B_t : PolyBound),
    (∀ z : Word, ∃ b : Bool, RunsIn A V z [b] (B_t.eval z.length)) ∧
    (∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ B_w.eval x.length ∧
        RunsIn A V (pairWord x w) [true] (B_t.eval (pairWord x w).length))

/-- Relativized co-nondeterministic polynomial time `coNP^A`. -/
def InCoNPRel (A : Oracle) (L : Lang) : Prop := InNPRel A (complLang L)

/-- Relativized `k`-th existential level `Σ_k^{P,A}` of the polynomial hierarchy. -/
def InSigmaKRel (A : Oracle) : Nat → Lang → Prop
  | 0, L => InPRel A L
  | k + 1, L =>
    ∃ (L' : Lang) (B_w : PolyBound),
      InSigmaKRel A k (complLang L') ∧
      ∀ x : Word, L x = true ↔
        ∃ w : Word, w.length ≤ B_w.eval x.length ∧ L' (pairWord x w) = true

/-- Relativized `k`-th universal level `Π_k^{P,A}` of the polynomial hierarchy. -/
def InPiKRel (A : Oracle) (k : Nat) (L : Lang) : Prop := InSigmaKRel A k (complLang L)

/-- Relativized second existential level `Σ_2^{P,A}`. -/
def InSigma2Rel (A : Oracle) (L : Lang) : Prop := InSigmaKRel A 2 L

/-- Relativized second universal level `Π_2^{P,A}`. -/
def InPi2Rel (A : Oracle) (L : Lang) : Prop := InPiKRel A 2 L

/-- Relativized polynomial hierarchy `PH^A = ⋃_k Σ_k^{P,A}`. -/
def InPHRel (A : Oracle) (L : Lang) : Prop := ∃ k : Nat, InSigmaKRel A k L

/-- Finite-depth alternating bit-game evaluation over a clocked `OracleWordProg` verifier `V`. -/
def evalAltGame (A : Oracle) (V : OracleWordProg) (tBound : Nat) (x : Word) :
    Nat → Bool → Word → Prop
  | 0, _, hist => RunsIn A V (pairWord x hist) [true] tBound
  | d + 1, true, hist =>
    evalAltGame A V tBound x d false (hist ++ [false]) ∨
    evalAltGame A V tBound x d false (hist ++ [true])
  | d + 1, false, hist =>
    evalAltGame A V tBound x d true (hist ++ [false]) ∧
    evalAltGame A V tBound x d true (hist ++ [true])

/-- Relativized `PSPACE^A` via polynomial-depth alternating games (`APTIME^A = PSPACE^A`). -/
def InPSPACERel (A : Oracle) (L : Lang) : Prop :=
  ∃ (V : OracleWordProg) (D B_t : PolyBound),
    ∀ x : Word, L x = true ↔ evalAltGame A V (B_t.eval x.length) x (D.eval x.length) true []

/-- Relativized non-uniform polynomial advice class `P^A/poly`. -/
def InPPolyRel (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleWordProg) (B_adv B_t : PolyBound) (adv : Nat → Word),
    (∀ n : Nat, (adv n).length ≤ B_adv.eval n) ∧
    (∀ x : Word, RunsIn A p (pairWord x (adv x.length)) [L x] (B_t.eval x.length))

/-- Relativized polynomial-time many-one reduction `L₁ ≤_m^{p,A} L₂`. -/
def PolyManyOneRedRel (A : Oracle) (L₁ L₂ : Lang) : Prop :=
  ∃ (f : OracleWordProg) (B : PolyBound),
    ∀ x : Word, ∃ y : Word, RunsIn A f x y (B.eval x.length) ∧ L₁ x = L₂ y

/-- `InPRel A` is closed under Boolean complementation. -/
theorem inPRel_compl {A : Oracle} {L : Lang} (hL : InPRel A L) : InPRel A (complLang L) := by
  obtain ⟨p, B, hp⟩ := hL
  refine ⟨.unOp .notBit p, ⟨B.coeff + 2, B.deg⟩, fun x => ?_⟩
  have hrun := RunsInEnv.unOp .notBit (hp x)
  have h1 : B.eval x.length + 1 + 1 ≤ (⟨B.coeff + 2, B.deg⟩ : PolyBound).eval x.length := by
    unfold PolyBound.eval; dsimp only
    have hp1 : 1 ≤ (x.length + 1) ^ B.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  exact RunsIn.mono hrun (by simpa using h1)

/-- `InPRel A L` implies `InNPRel A L` via the first-projection verifier ignoring its witness. -/
theorem inPRel_imp_inNPRel {A : Oracle} {L : Lang} (hL : InPRel A L) : InNPRel A L := by
  obtain ⟨p, B, hp⟩ := hL
  let V : OracleWordProg := .call p (.unOp .pairFst (.var 0))
  let B_t : PolyBound := ⟨B.coeff + 4, max B.deg 1⟩
  have hrunV : ∀ z : Word, RunsIn A V z [L (evalUnOp .pairFst z)] (B_t.eval z.length) := by
    intro z
    set u := evalUnOp .pairFst z
    have hulen : u.length ≤ z.length := by
      simp only [u, evalUnOp]
      cases hu : unpairWord z with
      | none => simp
      | some pr =>
        have hl := congrArg List.length (unpairWord_sound hu); rw [pairWord_length] at hl
        simp only [Option.map_some, Option.getD_some]; omega
    have harg := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 [z])
    simp only [List.getD_cons_zero] at harg
    have hcall := RunsInEnv.call harg (hp u)
    have hbu : B.eval u.length ≤ B.eval z.length := B.eval_mono hulen
    refine RunsIn.mono hcall ?_
    unfold B_t PolyBound.eval; dsimp only
    have hd1 : (z.length + 1) ^ B.deg ≤ (z.length + 1) ^ max B.deg 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hd2 : z.length + 1 ≤ (z.length + 1) ^ max B.deg 1 := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos z.length) (le_max_right B.deg 1)
    have hbu' : B.eval u.length ≤ B.coeff * (z.length + 1) ^ max B.deg 1 :=
      Nat.le_trans hbu (Nat.mul_le_mul_left _ hd1)
    unfold PolyBound.eval at hbu'
    nlinarith
  refine ⟨V, PolyBound.const 0, B_t, fun z => ⟨L (evalUnOp .pairFst z), hrunV z⟩, fun x => ?_⟩
  have hfst : evalUnOp .pairFst (pairWord x []) = x := by simp [evalUnOp]
  constructor
  · intro hLx; refine ⟨[], by simp [PolyBound.const, PolyBound.eval], ?_⟩
    have hv := hrunV (pairWord x []); rwa [hfst, hLx] at hv
  · rintro ⟨w, hw, hrun⟩
    have hw0 : w = [] := by
      simp only [PolyBound.const, PolyBound.eval, Nat.pow_zero, Nat.mul_one, Nat.le_zero,
        List.length_eq_zero_iff] at hw; exact hw
    subst hw0
    have hv := hrunV (pairWord x []); rw [hfst] at hv
    exact (List.cons.inj (RunsIn.unique hv hrun)).1

/-- `InPRel A L` implies `InPSPACERel A L` with a depth-0 alternating game. -/
theorem inPRel_imp_inPSPACERel {A : Oracle} {L : Lang} (hL : InPRel A L) : InPSPACERel A L := by
  obtain ⟨p, B, hp⟩ := hL
  let V : OracleWordProg := .call p (.unOp .pairFst (.var 0))
  let B_t : PolyBound := ⟨B.coeff + 10, max B.deg 1⟩
  refine ⟨V, PolyBound.const 0, B_t, fun x => ?_⟩
  simp only [PolyBound.const, PolyBound.eval, Nat.pow_zero, Nat.mul_one, evalAltGame]
  have hpx : (pairWord x []).length = 2 * x.length + 1 := by simp [pairWord_length]
  have harg := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 [pairWord x []])
  simp only [List.getD_cons_zero, evalUnOp, unpairWord_pairWord, Option.map_some,
    Option.getD_some, hpx] at harg
  have hcall := RunsInEnv.call harg (hp x)
  have hstep : 2 * x.length + 1 + 1 + (2 * x.length + 1) + 1 + B.eval x.length + 1 ≤
      B_t.eval x.length := by
    unfold B_t PolyBound.eval; dsimp only
    have hd1 : (x.length + 1) ^ B.deg ≤ (x.length + 1) ^ max B.deg 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hd2 : x.length + 1 ≤ (x.length + 1) ^ max B.deg 1 := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right B.deg 1)
    have hb1 : B.eval x.length ≤ B.coeff * (x.length + 1) ^ max B.deg 1 :=
      Nat.mul_le_mul_left _ hd1
    nlinarith
  have hrun : RunsIn A V (pairWord x []) [L x] (B_t.eval x.length) := RunsIn.mono hcall hstep
  constructor
  · intro hLx; rwa [hLx] at hrun
  · intro htrue; exact (List.cons.inj (RunsIn.unique hrun htrue)).1

/-- Characterization of `InSigmaKRel A 1 L`: equals `InNPRel A L`. -/
theorem inSigmaKRel_one_iff_inNPRel (A : Oracle) (L : Lang) :
    InSigmaKRel A 1 L ↔ InNPRel A L := by
  constructor
  · rintro ⟨L', B_w, hL'c, hiff⟩
    have hL' : InPRel A L' := by
      have h1 := inPRel_compl hL'c; rwa [complLang_complLang] at h1
    obtain ⟨p, B_p, hp⟩ := hL'
    refine ⟨p, B_w, B_p, fun z => ⟨L' z, hp z⟩, fun x => ?_⟩
    rw [hiff x]
    constructor
    · rintro ⟨w, hw, hLw⟩; exact ⟨w, hw, hLw ▸ hp (pairWord x w)⟩
    · rintro ⟨w, hw, hrun⟩
      exact ⟨w, hw, (List.cons.inj (RunsIn.unique (hp (pairWord x w)) hrun)).1⟩
  · rintro ⟨V, B_w, B_t, htot, hiff⟩
    let L' : Lang := fun z =>
      match evalFuel A V (B_t.eval z.length) [z] with
      | some ([true], _) => true
      | _ => false
    have hL' : InPRel A L' := by
      refine ⟨V, B_t, fun z => ?_⟩
      obtain ⟨b, rem, hrem⟩ := htot z
      have hLz : L' z = b := by cases b <;> (dsimp only [L']; rw [hrem])
      rw [hLz]; exact ⟨rem, hrem⟩
    refine ⟨L', B_w, inPRel_compl hL', fun x => ?_⟩
    rw [hiff x]
    constructor
    · rintro ⟨w, hw, ⟨rem, hrem⟩⟩; exact ⟨w, hw, by dsimp only [L']; rw [hrem]⟩
    · rintro ⟨w, hw, hLw⟩
      obtain ⟨b, rem, hrem⟩ := htot (pairWord x w)
      cases b
      · dsimp only [L'] at hLw; rw [hrem] at hLw; cases hLw
      · exact ⟨w, hw, rem, hrem⟩

/-- Universal quantifier characterization of `InPiKRel A (k + 1) L`. -/
theorem inPiKRel_succ_iff (A : Oracle) (k : Nat) (L : Lang) :
    InPiKRel A (k + 1) L ↔
      ∃ (L' : Lang) (B_w : PolyBound),
        InSigmaKRel A k L' ∧
        ∀ x : Word, L x = true ↔
          ∀ w : Word, w.length ≤ B_w.eval x.length → L' (pairWord x w) = true := by
  change InSigmaKRel A (k + 1) (complLang L) ↔ _
  simp only [InSigmaKRel]
  constructor
  · rintro ⟨L₁, B_w, hL₁, hiff⟩
    refine ⟨complLang L₁, B_w, hL₁, fun x => ?_⟩
    have hx := hiff x; simp only [complLang, Bool.not_eq_true'] at hx ⊢
    constructor
    · intro hLx w hw; by_contra hne
      have h2 := hx.mpr ⟨w, hw, Bool.eq_true_of_not_eq_false hne⟩
      rw [hLx] at h2; cases h2
    · intro hall; by_contra hne
      obtain ⟨w, hw, hLw⟩ := hx.mp (Bool.eq_false_iff.mpr hne)
      have h2 := hall w hw; rw [hLw] at h2; cases h2
  · rintro ⟨L', B_w, hL', hiff⟩
    refine ⟨complLang L', B_w, by rwa [complLang_complLang], fun x => ?_⟩
    have hx := hiff x; simp only [complLang, Bool.not_eq_true']
    constructor
    · intro hLf; by_contra hno; push Not at hno
      have hLt := hx.mpr fun w hw => Bool.eq_true_of_not_eq_false (hno w hw)
      rw [hLt] at hLf; cases hLf
    · rintro ⟨w, hw, hLf⟩; by_contra hne
      have h2 := hx.mp (Bool.eq_true_of_not_eq_false hne) w hw
      rw [h2] at hLf; cases hLf

/-! ### Reusable Verified `OracleWordProg` Subroutines -/

/-- Unary multiplication program: given `pairWord a b`, outputs `unary1 (a.length * b.length)`. -/
def unaryMulProg : OracleWordProg :=
  .letIn (.unOp .pairFst (.var 0))
    (.letIn (.unOp .pairSnd (.var 1))
      (.iter (.var 1) (.const []) (.binOp .concat (.var 0) (.unOp .lenUnary (.var 2)))))

/-- Step-bound correctness of `unaryMulProg` relative to any oracle `O`. -/
theorem runsIn_unaryMulProg (O : Oracle) (a b : Word) :
    RunsIn O unaryMulProg (pairWord a b) (unary1 (a.length * b.length))
      ((a.length + 1) * (2 * (a.length * b.length) + 3 * b.length + 10) +
        12 * a.length + 12 * b.length + 30) := by
  have hplen : (pairWord a b).length = 2 * a.length + b.length + 1 := pairWord_length a b
  have h1 := RunsInEnv.unOp .pairFst (RunsInEnv.var O 0 [pairWord a b])
  simp only [List.getD_cons_zero, evalUnOp, unpairWord_pairWord, Option.map_some,
    Option.getD_some] at h1
  have h2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var O 1 [a, pairWord a b])
  simp only [List.getD_cons_succ, List.getD_cons_zero, evalUnOp, unpairWord_pairWord,
    Option.map_some, Option.getD_some] at h2
  let env2 := [b, a, pairWord a b]
  let seq : Nat → Word := fun k => unary1 (b.length * k)
  let s := 2 * (a.length * b.length) + 3 * b.length + 9
  have hiter := RunsInEnv.iter (O := O) (env := env2) (s := s) seq
    (RunsInEnv.var O 1 env2) (RunsInEnv.const O [] env2) (fun idx hidx => by
      simp only [env2, List.getD_cons_succ, List.getD_cons_zero] at hidx
      have ha := RunsInEnv.var O 0 (seq idx :: unary1 idx :: env2)
      have hb := RunsInEnv.unOp .lenUnary (RunsInEnv.var O 2 (seq idx :: unary1 idx :: env2))
      have hc := RunsInEnv.binOp .concat ha hb
      simp only [List.getD_cons_zero, List.getD_cons_succ, env2, evalUnOp, evalBinOp] at hc
      have hseq : seq idx ++ unary1 b.length = seq (idx + 1) := by
        simp only [seq, ← unary1_add]; congr 1
      rw [hseq] at hc
      refine RunsInEnv.mono hc ?_
      have hle : b.length * idx ≤ a.length * b.length := by
        rw [Nat.mul_comm b.length idx]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hidx)
      simp only [seq, unary1_length, s]; omega)
  have hfin : seq (env2.getD 1 []).length = unary1 (a.length * b.length) := by
    simp only [env2, List.getD_cons_succ, List.getD_cons_zero, seq, Nat.mul_comm]
  rw [hfin] at hiter
  have hbody := RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hiter)
  refine RunsIn.mono hbody ?_
  simp only [env2, List.getD_cons_succ, List.getD_cons_zero, List.length_nil, hplen, s]; nlinarith

/-- Polynomial-length unary generator: on input `x`, computes `unary1 (B.eval x.length)`. -/
def polyBoundProg : PolyBound → OracleWordProg
  | ⟨c, 0⟩ => .const (unary1 c)
  | ⟨c, d + 1⟩ =>
    .call unaryMulProg
      (.binOp .pair (polyBoundProg ⟨c, d⟩)
        (.binOp .concat (.unOp .lenUnary (.var 0)) (.const [true])))

/-- Explicit polynomial step budget for `polyBoundProg B`. -/
def polyBoundProgBudget : PolyBound → PolyBound
  | ⟨c, 0⟩ => ⟨c + 2, 0⟩
  | ⟨c, d + 1⟩ =>
    let prev := polyBoundProgBudget ⟨c, d⟩
    ⟨prev.coeff + 2 * (c + 1) * (c + 1) + 60 * (c + 1) + 80, max prev.deg (2 * d + 3)⟩

/-- `polyBoundProg B` outputs `unary1 (B.eval x.length)` in `(polyBoundProgBudget B).eval x.length`
steps relative to any oracle `O`. -/
theorem runsIn_polyBoundProg (O : Oracle) (B : PolyBound) (x : Word) :
    RunsIn O (polyBoundProg B) x (unary1 (B.eval x.length))
      ((polyBoundProgBudget B).eval x.length) := by
  rcases B with ⟨c, d⟩
  induction d with
  | zero =>
    simp only [polyBoundProg, polyBoundProgBudget, PolyBound.eval, Nat.pow_zero, Nat.mul_one]
    exact RunsIn.mono (RunsInEnv.const O (unary1 c) [x]) (by simp)
  | succ d ih =>
    simp only [polyBoundProg]
    have h1 := RunsInEnv.unOp .lenUnary (RunsInEnv.var O 0 [x])
    have h2 := RunsInEnv.const O [true] [x]
    have hlen := RunsInEnv.binOp .concat h1 h2
    simp only [List.getD_cons_zero, evalUnOp, evalBinOp, unary1_length, List.length_singleton] at hlen
    have hcat : unary1 x.length ++ [true] = unary1 (x.length + 1) := (unary1_add x.length 1).symm
    rw [hcat] at hlen
    have hpair := RunsInEnv.binOp .pair ih hlen
    have hmul := runsIn_unaryMulProg O (unary1 ((⟨c, d⟩ : PolyBound).eval x.length))
      (unary1 (x.length + 1))
    have hcall := RunsInEnv.call hpair hmul
    have heq : unary1 ((unary1 ((⟨c, d⟩ : PolyBound).eval x.length)).length *
        (unary1 (x.length + 1)).length) = unary1 ((⟨c, d + 1⟩ : PolyBound).eval x.length) := by
      simp only [unary1_length, PolyBound.eval, Nat.pow_succ]; congr 1; ring
    rw [heq] at hcall
    refine RunsIn.mono hcall ?_
    set n := x.length + 1
    set prev := polyBoundProgBudget ⟨c, d⟩
    set D := max prev.deg (2 * d + 3)
    have hn1 : 1 ≤ n := Nat.succ_pos _
    have hpow_prev : prev.eval x.length ≤ prev.coeff * n ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left _ _))
    have hD2 : 2 * d + 3 ≤ D := le_max_right _ _
    have hpow_1 : 1 ≤ n ^ D := Nat.one_le_pow _ _ hn1
    have hpow_n : n ≤ n ^ D := by simpa using Nat.pow_le_pow_right hn1 (by omega : 1 ≤ D)
    have hpow_d : n ^ d ≤ n ^ D := Nat.pow_le_pow_right hn1 (by omega)
    have hpow_d1 : n ^ (d + 1) ≤ n ^ D := Nat.pow_le_pow_right hn1 (by omega)
    have hpow_2d1 : n ^ (2 * d + 1) ≤ n ^ D := Nat.pow_le_pow_right hn1 (by omega)
    have hval_eq : (unary1 ((⟨c, d⟩ : PolyBound).eval x.length)).length = c * n ^ d := by
      simp [PolyBound.eval, n]
    have hmul_sq : (c * n ^ d + 1) * (2 * (c * n ^ d * n) + 3 * n + 10) ≤
        (2 * (c + 1) * (c + 1) + 20 * (c + 1) + 20) * n ^ D := by
      have ha : c * n ^ d * n = c * n ^ (d + 1) := by rw [Nat.pow_succ]; ring
      rw [ha]
      have hb : c * n ^ d * (2 * (c * n ^ (d + 1))) = 2 * c * c * n ^ (2 * d + 1) := by
        have hp : n ^ d * n ^ (d + 1) = n ^ (2 * d + 1) := by rw [← Nat.pow_add]; congr 1; omega
        calc c * n ^ d * (2 * (c * n ^ (d + 1))) = 2 * c * c * (n ^ d * n ^ (d + 1)) := by ring
          _ = 2 * c * c * n ^ (2 * d + 1) := by rw [hp]
      have h1 : 2 * c * c * n ^ (2 * d + 1) ≤ 2 * (c + 1) * (c + 1) * n ^ D :=
        Nat.mul_le_mul (by nlinarith) hpow_2d1
      have h2 : c * n ^ d * (3 * n) = 3 * c * n ^ (d + 1) := by rw [Nat.pow_succ]; ring
      have h3 : 3 * c * n ^ (d + 1) ≤ 3 * (c + 1) * n ^ D := Nat.mul_le_mul (by omega) hpow_d1
      have h4 : c * n ^ d * 10 ≤ 10 * (c + 1) * n ^ D := by
        have := Nat.mul_le_mul (by omega : 10 * c ≤ 10 * (c + 1)) hpow_d; linarith
      have h5 : 2 * (c * n ^ (d + 1)) ≤ 2 * (c + 1) * n ^ D := by
        have := Nat.mul_le_mul (by omega : 2 * c ≤ 2 * (c + 1)) hpow_d1; linarith
      nlinarith
    have hcx : c * n ^ d ≤ (c + 1) * n ^ D := Nat.mul_le_mul (by omega) hpow_d
    have hmul_c : 13 * (c * n ^ d) ≤ 13 * (c + 1) * n ^ D := by
      have := Nat.mul_le_mul_left 13 hcx; linarith
    have hmul_n : 16 * n ≤ 16 * n ^ D := Nat.mul_le_mul_left 16 hpow_n
    have hmul_k : 40 ≤ 40 * n ^ D := Nat.le_mul_of_pos_right 40 (by omega)
    have h40c : 13 * (c + 1) * n ^ D ≤ 40 * (c + 1) * n ^ D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hcoeff_split : (prev.coeff + 2 * (c + 1) * (c + 1) + 60 * (c + 1) + 80) * n ^ D =
        prev.coeff * n ^ D + (2 * (c + 1) * (c + 1) + 20 * (c + 1) + 20) * n ^ D +
          40 * (c + 1) * n ^ D + 60 * n ^ D := by ring
    have hx_le : x.length ≤ n := by omega
    simp only [unary1_length, polyBoundProgBudget, PolyBound.eval]
    change (prev.eval x.length + (x.length + 1 + x.length + 1 + (1 + 1) + x.length + 1 + 1) +
        c * n ^ d + n + 1 +
        ((c * n ^ d + 1) * (2 * (c * n ^ d * n) + 3 * n + 10) + 12 * (c * n ^ d) + 12 * n + 30) +
        1) ≤ (prev.coeff + 2 * (c + 1) * (c + 1) + 60 * (c + 1) + 80) * n ^ D
    rw [hcoeff_split]
    linarith only [hpow_prev, hmul_sq, hmul_c, hmul_n, hmul_k, h40c, hx_le, hpow_1]

private def memListStep (target : Word) : Nat → Word → Bool × Word
  | 0, tab => (false, tab)
  | j + 1, tab =>
    let st := memListStep target j tab
    if (unpairWord st.2).isSome then
      (st.1 || decide (evalUnOp .pairFst st.2 = target), evalUnOp .pairSnd st.2)
    else (st.1, [])

private theorem memListStep_nil (target : Word) : ∀ j : Nat, memListStep target j [] = (false, [])
  | 0 => rfl
  | j + 1 => by
    have hu : (unpairWord []).isSome = false := by decide
    simp [memListStep, memListStep_nil target j, hu]

private theorem memListStep_rest_le (target : Word) (tab : Word) :
    ∀ j : Nat, (memListStep target j tab).2.length ≤ tab.length
  | 0 => Nat.le_refl _
  | j + 1 => by
    have ih := memListStep_rest_le target tab j
    simp only [memListStep]; split_ifs with h
    · cases hu : unpairWord (memListStep target j tab).2 with
      | none => simp [hu] at h
      | some pr =>
        have hl := congrArg List.length (unpairWord_sound hu); rw [pairWord_length] at hl
        simp only [evalUnOp, hu, Option.map_some, Option.getD_some]; omega
    · simp

private theorem memListStep_shift (target : Word) (tab : Word) :
    ∀ k : Nat, (unpairWord tab).isSome = true →
      memListStep target (k + 1) tab =
        let r := memListStep target k (evalUnOp .pairSnd tab)
        (decide (evalUnOp .pairFst tab = target) || r.1, r.2)
  | 0, h => by simp [memListStep, h]; rfl
  | k + 1, h => by
    have ih := memListStep_shift target tab k h
    unfold memListStep
    rw [ih]; dsimp only
    split_ifs <;> simp [Bool.or_assoc]

private theorem decodeWordList_cons_none {b : Bool} {bs : List Bool}
    (h : unpairWord (b :: bs) = none) : decodeWordList (b :: bs) = [] := by
  rw [decodeWordList]; split
  · rfl
  · next h' => rw [h] at h'; cases h'

private theorem decodeWordList_cons_some {b : Bool} {bs w rest : Word}
    (h : unpairWord (b :: bs) = some (w, rest)) :
    decodeWordList (b :: bs) = w :: decodeWordList rest := by
  rw [decodeWordList]; split
  · next h' => rw [h] at h'; cases h'
  · next w' rest' h' =>
    rw [h] at h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h'); rfl

private theorem memListStep_spec (target : Word) :
    ∀ (n : Nat) (tab : Word) (j : Nat),
      tab.length ≤ n → tab.length ≤ j →
      (memListStep target j tab).1 = memEncodedWordList tab target := by
  intro n; induction n with
  | zero =>
    intro tab j hlen _
    have hnil : tab = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil; rw [memListStep_nil]; simp [memEncodedWordList, decodeWordList]
  | succ n ih =>
    intro tab j hlen hj
    cases tab with
    | nil => rw [memListStep_nil]; simp [memEncodedWordList, decodeWordList]
    | cons b bs =>
      cases hu : unpairWord (b :: bs) with
      | none =>
        have hstep1 : memListStep target 1 (b :: bs) = (false, []) := by
          simp [memListStep, hu]
        have hnone : ∀ m : Nat, memListStep target (m + 1) (b :: bs) = (false, []) := by
          intro m; induction m with
          | zero => exact hstep1
          | succ m ihm =>
            have hu0 : (unpairWord []).isSome = false := by decide
            unfold memListStep; rw [ihm]; simp [hu0]
        cases j with
        | zero => simp at hj
        | succ k =>
          rw [hnone k]
          simp [memEncodedWordList, decodeWordList_cons_none hu]
      | some pr =>
        rcases pr with ⟨w, rest⟩
        cases j with
        | zero => simp at hj
        | succ k =>
          rw [memListStep_shift target (b :: bs) k (by simp [hu])]
          have hl := congrArg List.length (unpairWord_sound hu); rw [pairWord_length] at hl
          have hsnd : evalUnOp .pairSnd (b :: bs) = rest := by simp [evalUnOp, hu]
          have hfst : evalUnOp .pairFst (b :: bs) = w := by simp [evalUnOp, hu]
          dsimp only
          rw [hsnd, hfst, ih rest k (by simp at hlen hl; omega) (by simp at hj hl; omega)]
          simp [memEncodedWordList, decodeWordList_cons_some hu, eq_comm]

/-- Concrete oracle-free `OracleWordProg` deciding `memEncodedWordList tab target` on input
`pairWord tab target`. -/
def memEncodedWordListProg : OracleWordProg :=
  .letIn (.unOp .pairFst (.var 0))
    (.letIn (.unOp .pairSnd (.var 1))
      (.unOp .pairFst
        (.iter (.var 1) (.binOp .pair (.const [false]) (.var 1))
          (.letIn (.unOp .pairSnd (.var 0))
            (.ifBit (.unOp .isValidPair (.var 0))
              (.binOp .pair
                (.binOp .orBit (.unOp .pairFst (.var 1))
                  (.binOp .eqWord (.unOp .pairFst (.var 0)) (.var 3)))
                (.unOp .pairSnd (.var 0)))
              (.binOp .pair (.unOp .pairFst (.var 1)) (.const [])))))))

/-- Step-bound correctness of `memEncodedWordListProg` relative to any oracle `O`. -/
theorem runsIn_memEncodedWordListProg (O : Oracle) (tab target : Word) :
    RunsIn O memEncodedWordListProg (pairWord tab target) [memEncodedWordList tab target]
      (20 * (tab.length + 1) * (tab.length + target.length + 5) + 40) := by
  have hplen : (pairWord tab target).length = 2 * tab.length + target.length + 1 :=
    pairWord_length tab target
  have h1 := RunsInEnv.unOp .pairFst (RunsInEnv.var O 0 [pairWord tab target])
  simp only [List.getD_cons_zero, evalUnOp, unpairWord_pairWord, Option.map_some,
    Option.getD_some] at h1
  have h2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var O 1 [tab, pairWord tab target])
  simp only [List.getD_cons_succ, List.getD_cons_zero, evalUnOp, unpairWord_pairWord,
    Option.map_some, Option.getD_some] at h2
  let env2 := [target, tab, pairWord tab target]
  let seq : Nat → Word := fun j => let st := memListStep target j tab; pairWord [st.1] st.2
  have hinit := RunsInEnv.mono
    (RunsInEnv.binOp .pair (RunsInEnv.const O [false] env2) (RunsInEnv.var O 1 env2))
    (by simp [env2]; omega : _ ≤ 2 * tab.length + 6)
  let s := 16 * (tab.length + target.length + 5)
  have hiter := RunsInEnv.iter (O := O) (env := env2) (s := s) seq
    (RunsInEnv.var O 1 env2) hinit (fun idx _ => by
      set st := memListStep target idx tab
      have hrl : st.2.length ≤ tab.length := memListStep_rest_le target tab idx
      have haccl : (seq idx).length = st.2.length + 3 := by
        change (pairWord [st.1] st.2).length = st.2.length + 3
        rw [pairWord_length, List.length_singleton]; omega
      let e0 := seq idx :: unary1 idx :: env2
      have hsnd0 := RunsInEnv.unOp .pairSnd (RunsInEnv.var O 0 e0)
      have hsnd0' : RunsInEnv O (.unOp .pairSnd (.var 0)) e0 st.2
          ((seq idx).length + 1 + (seq idx).length + 1) := by
        simpa [e0, seq, st, evalUnOp, unpairWord_pairWord] using hsnd0
      let e1 := st.2 :: e0
      have hvis := RunsInEnv.unOp .isValidPair (RunsInEnv.var O 0 e1)
      have hfst1 := RunsInEnv.unOp .pairFst (RunsInEnv.var O 1 e1)
      have hfst1' : RunsInEnv O (.unOp .pairFst (.var 1)) e1 [st.1]
          ((seq idx).length + 1 + (seq idx).length + 1) := by
        simpa [e1, e0, seq, st, evalUnOp, unpairWord_pairWord] using hfst1
      simp only [e1, List.getD_cons_zero, evalUnOp] at hvis
      by_cases hv : (unpairWord st.2).isSome = true
      · have hfst0 := RunsInEnv.unOp .pairFst (RunsInEnv.var O 0 e1)
        have heq := RunsInEnv.binOp .eqWord hfst0 (RunsInEnv.var O 3 e1)
        have hor := RunsInEnv.binOp .orBit hfst1' heq
        have hsnd1 := RunsInEnv.unOp .pairSnd (RunsInEnv.var O 0 e1)
        have hpr := RunsInEnv.binOp .pair hor hsnd1
        have hif := RunsInEnv.ifBit_true (f := .binOp .pair (.unOp .pairFst (.var 1)) (.const []))
          hvis (by simp [hv]) hpr
        have hlet := RunsInEnv.letIn hsnd0' hif
        have hval : evalBinOp .pair
            (evalBinOp .orBit [st.1] (evalBinOp .eqWord (evalUnOp .pairFst st.2) target))
            (evalUnOp .pairSnd st.2) = seq (idx + 1) := by
          simp [seq, memListStep, st, hv, evalBinOp]
        have hfl := evalUnOp_length_le .pairFst st.2
        have hsl := evalUnOp_length_le .pairSnd st.2
        rw [show e1.getD 3 [] = target from rfl, show e1.getD 0 [] = st.2 from rfl, hval] at hlet
        refine RunsInEnv.mono hlet ?_
        simp only [evalBinOp, List.length_singleton, s] at *; omega
      · have hvf : (unpairWord st.2).isSome = false := Bool.eq_false_iff.mpr hv
        have hpr := RunsInEnv.binOp .pair hfst1' (RunsInEnv.const O [] e1)
        have hif := RunsInEnv.ifBit_false
          (t := .binOp .pair (.binOp .orBit (.unOp .pairFst (.var 1))
            (.binOp .eqWord (.unOp .pairFst (.var 0)) (.var 3))) (.unOp .pairSnd (.var 0)))
          hvis (by simp [hvf]) hpr
        have hlet := RunsInEnv.letIn hsnd0' hif
        have hval : evalBinOp .pair [st.1] [] = seq (idx + 1) := by
          simp [seq, memListStep, st, hvf, evalBinOp]
        rw [hval] at hlet
        refine RunsInEnv.mono hlet ?_
        simp only [List.length_singleton, List.length_nil, s] at *; omega)
  have hout := RunsInEnv.unOp .pairFst hiter
  have hspec : evalUnOp .pairFst (seq tab.length) = [memEncodedWordList tab target] := by
    simp only [seq, evalUnOp, unpairWord_pairWord, Option.map_some, Option.getD_some]
    rw [memListStep_spec target tab.length tab tab.length (Nat.le_refl _) (Nat.le_refl _)]
  rw [show env2.getD 1 [] = tab from rfl, hspec] at hout
  have hbody := RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hout)
  have hseqlen : (seq tab.length).length ≤ tab.length + 3 := by
    have := memListStep_rest_le target tab tab.length
    simp only [seq, pairWord_length, List.length_singleton]; omega
  refine RunsIn.mono hbody ?_
  simp only [hplen, s] at *; nlinarith

/-! ## Section 4: Immerman–Mahaney Two-Stage Oracle Composition Engine -/

private theorem sub_mul_le_scaled {a b c S : Nat} (_h1 : a ≤ b) (h2 : b * S ≤ c) (hS : 1 ≤ S) :
    (b - a) * S ≤ c - a := by
  have ha : a ≤ a * S := Nat.le_mul_of_pos_right a hS
  rw [Nat.sub_mul]; omega

/-- Compiles a two-oracle program `TwoOracleWordProg` into a single-oracle `OracleWordProg`
querying the tagged disjoint join `joinOracle A S`. -/
def compileTwoToJoin : TwoOracleWordProg → OracleWordProg
  | .var i => .var i
  | .const w => .const w
  | .unOp op e => .unOp op (compileTwoToJoin e)
  | .binOp op e₁ e₂ => .binOp op (compileTwoToJoin e₁) (compileTwoToJoin e₂)
  | .ifBit c t f => .ifBit (compileTwoToJoin c) (compileTwoToJoin t) (compileTwoToJoin f)
  | .letIn e₁ e₂ => .letIn (compileTwoToJoin e₁) (compileTwoToJoin e₂)
  | .iter c i s => .iter (compileTwoToJoin c) (compileTwoToJoin i) (compileTwoToJoin s)
  | .call c a => .call (compileTwoToJoin c) (compileTwoToJoin a)
  | .queryA e => .query (.binOp .concat (.const [false]) (compileTwoToJoin e))
  | .queryS e => .query (.binOp .concat (.const [true]) (compileTwoToJoin e))

/-- Exact step-scaled soundness of `compileTwoToJoin` with constant overhead factor `6`. -/
theorem compileTwoToJoin_sound (A S : Oracle) :
    ∀ (fuel : Nat) (p : TwoOracleWordProg) (env : List Word) (v : Word) (rem : Nat),
      evalTwoFuel A S p fuel env = some (v, rem) →
      rem ≤ fuel ∧ ∃ rem', rem * 6 ≤ rem' ∧
        evalFuel (joinOracle A S) (compileTwoToJoin p) (fuel * 6) env = some (v, rem') := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro p env v rem h
    cases fuel with
    | zero => simp [evalTwoFuel] at h
    | succ f =>
      have hf6 : (f + 1) * 6 = (f * 6 + 5) + 1 := by omega
      cases p with
      | var i =>
        simp only [evalTwoFuel] at h; split at h
        · cases h
          have hle : (env.getD i []).length ≤ f * 6 + 5 := by omega
          exact ⟨by omega, f * 6 + 5 - (env.getD i []).length, by omega, by
            rw [hf6]; simp only [compileTwoToJoin, evalFuel, hle, ↓reduceIte]⟩
        · cases h
      | const w =>
        simp only [evalTwoFuel] at h; split at h
        · cases h
          have hle : v.length ≤ f * 6 + 5 := by omega
          exact ⟨by omega, f * 6 + 5 - v.length, by omega, by
            rw [hf6]; simp only [compileTwoToJoin, evalFuel, hle, ↓reduceIte]⟩
        · cases h
      | unOp op e =>
        simp only [evalTwoFuel] at h
        cases he : evalTwoFuel A S e f env with
        | none => simp [he] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he] at h
          obtain ⟨hrf₁, r₁', hr₁', he'⟩ := ih f (Nat.lt_succ_self f) e env w₁ f₁ he
          split at h
          · cases h
            have he2 := evalFuel_add (joinOracle A S) (f * 6) (compileTwoToJoin e) env w₁ r₁' 5 he'
            have hle : w₁.length ≤ r₁' + 5 := by omega
            exact ⟨by omega, r₁' + 5 - w₁.length, by omega, by
              rw [hf6]; simp only [compileTwoToJoin, evalFuel, he2, hle, ↓reduceIte]⟩
          · cases h
      | binOp op e₁ e₂ =>
        simp only [evalTwoFuel] at h
        cases he₁ : evalTwoFuel A S e₁ f env with
        | none => simp [he₁] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he₁] at h
          obtain ⟨hrf₁, r₁', hr₁', he₁'⟩ := ih f (Nat.lt_succ_self f) e₁ env w₁ f₁ he₁
          cases he₂ : evalTwoFuel A S e₂ f₁ env with
          | none => simp [he₂] at h
          | some r₂ =>
            rcases r₂ with ⟨w₂, f₂⟩; simp only [he₂] at h
            obtain ⟨hrf₂, r₂', hr₂', he₂'⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) e₂ env w₂ f₂ he₂
            split at h
            · cases h
              have he₁a := evalFuel_add (joinOracle A S) (f * 6) (compileTwoToJoin e₁) env w₁ r₁' 5 he₁'
              have he₂a := evalFuel_mono (by omega : f₁ * 6 ≤ r₁' + 5) he₂'
              have hle : w₁.length + w₂.length ≤ r₂' + (r₁' + 5 - f₁ * 6) := by omega
              exact ⟨by omega, r₂' + (r₁' + 5 - f₁ * 6) - (w₁.length + w₂.length), by omega, by
                rw [hf6]; simp only [compileTwoToJoin, evalFuel, he₁a, he₂a, hle, ↓reduceIte]⟩
            · cases h
      | ifBit c t fe =>
        simp only [evalTwoFuel] at h
        cases hc : evalTwoFuel A S c f env with
        | none => simp [hc] at h
        | some rc =>
          rcases rc with ⟨wc, f₁⟩; simp only [hc] at h
          obtain ⟨hrf₁, r₁', hr₁', hc'⟩ := ih f (Nat.lt_succ_self f) c env wc f₁ hc
          have hca := evalFuel_add (joinOracle A S) (f * 6) (compileTwoToJoin c) env wc r₁' 5 hc'
          split at h
          · next hb =>
            obtain ⟨hrf₂, r₂', hr₂', ht'⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) t env v rem h
            have hta := evalFuel_mono (by omega : f₁ * 6 ≤ r₁' + 5) ht'
            exact ⟨by omega, r₂' + (r₁' + 5 - f₁ * 6), by omega, by
              rw [hf6]; simp only [compileTwoToJoin, evalFuel, hca, hb, ↓reduceIte, hta]⟩
          · next hbf =>
            obtain ⟨hrf₂, r₂', hr₂', hfe'⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) fe env v rem h
            have hfea := evalFuel_mono (by omega : f₁ * 6 ≤ r₁' + 5) hfe'
            exact ⟨by omega, r₂' + (r₁' + 5 - f₁ * 6), by omega, by
              rw [hf6]; simp only [compileTwoToJoin, evalFuel, hca, hbf, Bool.false_eq_true,
                ↓reduceIte, hfea]⟩
      | letIn e₁ e₂ =>
        simp only [evalTwoFuel] at h
        cases he₁ : evalTwoFuel A S e₁ f env with
        | none => simp [he₁] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he₁] at h
          obtain ⟨hrf₁, r₁', hr₁', he₁'⟩ := ih f (Nat.lt_succ_self f) e₁ env w₁ f₁ he₁
          obtain ⟨hrf₂, r₂', hr₂', he₂'⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) e₂ (w₁ :: env) v rem h
          have he₁a := evalFuel_add (joinOracle A S) (f * 6) (compileTwoToJoin e₁) env w₁ r₁' 5 he₁'
          have he₂a := evalFuel_mono (by omega : f₁ * 6 ≤ r₁' + 5) he₂'
          exact ⟨by omega, r₂' + (r₁' + 5 - f₁ * 6), by omega, by
            rw [hf6]; simp only [compileTwoToJoin, evalFuel, he₁a, he₂a]⟩
      | iter cnt init step =>
        simp only [evalTwoFuel] at h
        cases hc : evalTwoFuel A S cnt f env with
        | none => simp [hc] at h
        | some rc =>
          rcases rc with ⟨wc, f₁⟩; simp only [hc] at h
          obtain ⟨hrf₁, r₁', hr₁', hc'⟩ := ih f (Nat.lt_succ_self f) cnt env wc f₁ hc
          cases hi : evalTwoFuel A S init f₁ env with
          | none => simp [hi] at h
          | some ri =>
            rcases ri with ⟨wi, f₂⟩; simp only [hi] at h
            obtain ⟨hrf₂, r₂', hr₂', hi'⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) init env wi f₂ hi
            have hadd := fun Δ => evalIter_add_gen
              (runStep := fun a i fu =>
                evalFuel (joinOracle A S) (compileTwoToJoin step) fu (a :: unary1 i :: env))
              (fun a i fu w r d h0 => evalFuel_add _ fu _ _ w r d h0) Δ
            have hiter_sc : ∀ (idx remSteps : Nat) (acc : Word) (fb : Nat), fb ≤ f →
                evalIter (fun a i fu => evalTwoFuel A S step fu (a :: unary1 i :: env))
                  idx remSteps acc fb = some (v, rem) →
                rem ≤ fb ∧ ∃ rem', rem * 6 ≤ rem' ∧
                  evalIter (fun a i fu => evalFuel (joinOracle A S) (compileTwoToJoin step) fu
                    (a :: unary1 i :: env)) idx remSteps acc (fb * 6) = some (v, rem') := by
              intro idx remSteps; induction remSteps generalizing idx with
              | zero =>
                intro acc fb _ hEq; simp only [evalIter, Option.some.injEq, Prod.mk.injEq] at hEq
                exact ⟨by omega, fb * 6, by rw [hEq.2], by simp [evalIter, hEq.1]⟩
              | succ rs ihs =>
                intro acc fb hfb hEq; cases fb with
                | zero => simp [evalIter] at hEq
                | succ fb' =>
                  simp only [evalIter] at hEq
                  cases hst : evalTwoFuel A S step fb' (acc :: unary1 idx :: env) with
                  | none => simp [hst] at hEq
                  | some rp =>
                    rcases rp with ⟨w', f'⟩; simp only [hst] at hEq
                    obtain ⟨hr', r', hr'6, hst2⟩ :=
                      ih fb' (by omega) step (acc :: unary1 idx :: env) w' f' hst
                    obtain ⟨hremle, rem', hrem', hrest⟩ := ihs (idx + 1) w' f' (by omega) hEq
                    have hfb6 : (fb' + 1) * 6 = (fb' * 6 + 5) + 1 := by omega
                    rw [hfb6, evalIter, evalFuel_add _ (fb' * 6) _ _ w' r' 5 hst2]
                    have hrest' := hadd (r' + 5 - f' * 6) rs (idx + 1) w' v (f' * 6) rem' hrest
                    rw [Nat.add_sub_of_le (by omega : f' * 6 ≤ r' + 5)] at hrest'
                    exact ⟨by omega, rem' + (r' + 5 - f' * 6), by omega, hrest'⟩
            obtain ⟨hremle, rem', hrem', hit'⟩ :=
              hiter_sc 0 wc.length wi f₂ (Nat.le_trans hrf₂ hrf₁) h
            have hca := evalFuel_add (joinOracle A S) (f * 6) (compileTwoToJoin cnt) env wc r₁' 5 hc'
            have hia := evalFuel_mono (by omega : f₁ * 6 ≤ r₁' + 5) hi'
            have hita := hadd (r₂' + (r₁' + 5 - f₁ * 6) - f₂ * 6) wc.length 0 wi v (f₂ * 6) rem' hit'
            rw [Nat.add_sub_of_le (by omega : f₂ * 6 ≤ r₂' + (r₁' + 5 - f₁ * 6))] at hita
            exact ⟨by omega, rem' + (r₂' + (r₁' + 5 - f₁ * 6) - f₂ * 6), by omega, by
              rw [hf6]; simp only [compileTwoToJoin, evalFuel, hca, hia, hita]⟩
      | call callee arg =>
        simp only [evalTwoFuel] at h
        cases ha : evalTwoFuel A S arg f env with
        | none => simp [ha] at h
        | some ra =>
          rcases ra with ⟨wa, f₁⟩; simp only [ha] at h
          obtain ⟨hrf₁, r₁', hr₁', ha'⟩ := ih f (Nat.lt_succ_self f) arg env wa f₁ ha
          obtain ⟨hrf₂, r₂', hr₂', hc'⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) callee [wa] v rem h
          have haa := evalFuel_add (joinOracle A S) (f * 6) (compileTwoToJoin arg) env wa r₁' 5 ha'
          have hca := evalFuel_mono (by omega : f₁ * 6 ≤ r₁' + 5) hc'
          exact ⟨by omega, r₂' + (r₁' + 5 - f₁ * 6), by omega, by
            rw [hf6]; simp only [compileTwoToJoin, evalFuel, haa, hca]⟩
      | queryA e =>
        simp only [evalTwoFuel] at h
        cases he : evalTwoFuel A S e f env with
        | none => simp [he] at h
        | some r₁ =>
          rcases r₁ with ⟨q, f₁⟩; simp only [he] at h
          obtain ⟨hrf₁, r₁', hr₁', he'⟩ := ih f (Nat.lt_succ_self f) e env q f₁ he
          split at h
          · cases h
            have hinner := evalFuel_add (joinOracle A S) (f * 6) (compileTwoToJoin e) env q r₁' 2 he'
            have hcat : evalFuel (joinOracle A S)
                (.binOp .concat (.const [false]) (compileTwoToJoin e)) (f * 6 + 5) env =
                some (false :: q, r₁' + 2 - (1 + q.length)) := by
              have hle1 : 1 ≤ f * 6 + 3 := by omega
              have hsub1 : f * 6 + 3 - 1 = f * 6 + 2 := by omega
              have hle2 : 1 + q.length ≤ r₁' + 2 := by omega
              simp only [evalFuel, List.length_singleton, hle1, ↓reduceIte, hsub1, hinner, hle2,
                evalBinOp, List.singleton_append]
            have hqfit : (false :: q).length + 1 ≤ r₁' + 2 - (1 + q.length) := by simp; omega
            exact ⟨by omega, r₁' + 2 - (1 + q.length) - ((false :: q).length + 1), by simp; omega, by
              rw [hf6, compileTwoToJoin, evalFuel, hcat]; simp only [hqfit, ↓reduceIte, joinOracle]⟩
          · cases h
      | queryS e =>
        simp only [evalTwoFuel] at h
        cases he : evalTwoFuel A S e f env with
        | none => simp [he] at h
        | some r₁ =>
          rcases r₁ with ⟨q, f₁⟩; simp only [he] at h
          obtain ⟨hrf₁, r₁', hr₁', he'⟩ := ih f (Nat.lt_succ_self f) e env q f₁ he
          split at h
          · cases h
            have hinner := evalFuel_add (joinOracle A S) (f * 6) (compileTwoToJoin e) env q r₁' 2 he'
            have hcat : evalFuel (joinOracle A S)
                (.binOp .concat (.const [true]) (compileTwoToJoin e)) (f * 6 + 5) env =
                some (true :: q, r₁' + 2 - (1 + q.length)) := by
              have hle1 : 1 ≤ f * 6 + 3 := by omega
              have hsub1 : f * 6 + 3 - 1 = f * 6 + 2 := by omega
              have hle2 : 1 + q.length ≤ r₁' + 2 := by omega
              simp only [evalFuel, List.length_singleton, hle1, ↓reduceIte, hsub1, hinner, hle2,
                evalBinOp, List.singleton_append]
            have hqfit : (true :: q).length + 1 ≤ r₁' + 2 - (1 + q.length) := by simp; omega
            exact ⟨by omega, r₁' + 2 - (1 + q.length) - ((true :: q).length + 1), by simp; omega, by
              rw [hf6, compileTwoToJoin, evalFuel, hcat]; simp only [hqfit, ↓reduceIte, joinOracle]⟩
          · cases h

/-- Substitutes a closed oracle-implementing program `F` for every `.query` in `p`. -/
def substOracle (F : OracleWordProg) : OracleWordProg → OracleWordProg
  | .var i => .var i
  | .const w => .const w
  | .unOp op e => .unOp op (substOracle F e)
  | .binOp op e₁ e₂ => .binOp op (substOracle F e₁) (substOracle F e₂)
  | .ifBit c t f => .ifBit (substOracle F c) (substOracle F t) (substOracle F f)
  | .letIn e₁ e₂ => .letIn (substOracle F e₁) (substOracle F e₂)
  | .iter c i s => .iter (substOracle F c) (substOracle F i) (substOracle F s)
  | .call c a => .call (substOracle F c) (substOracle F a)
  | .query e => .call F (substOracle F e)

/-- **Immerman–Mahaney Oracle Substitution (`im89_oracle_substitution`):**
If program `F` computes oracle `O'` relative to oracle `B` on every query `q` of length `< T`
within uniform budget `K`, then `substOracle F p` simulates `p` with oracle `O'` relative to `B`
with multiplicative step overhead `K + 3`. -/
theorem im89_oracle_substitution (B O' : Oracle) (F : OracleWordProg) (T K : Nat)
    (hF : ∀ q : Word, q.length < T → RunsIn B F q [O' q] K) :
    ∀ (fuel : Nat) (p : OracleWordProg) (env : List Word) (v : Word) (rem : Nat),
      fuel ≤ T →
      evalFuel O' p fuel env = some (v, rem) →
      ∃ rem', rem * (K + 3) ≤ rem' ∧
        evalFuel B (substOracle F p) (fuel * (K + 3)) env = some (v, rem') := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro p env v rem hT h
    cases fuel with
    | zero => simp [evalFuel] at h
    | succ f =>
      set S := K + 3
      have hfS : (f + 1) * S = (f * S + (S - 1)) + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
      cases p with
      | var i =>
        simp only [evalFuel] at h; split at h
        · next hfit =>
          cases h
          have hle : (env.getD i []).length ≤ f * S + (S - 1) := by
            have := Nat.le_mul_of_pos_right f (by omega : 1 ≤ S); omega
          exact ⟨f * S + (S - 1) - (env.getD i []).length,
            sub_mul_le_scaled hfit (by omega) (by omega), by
            rw [hfS]; simp only [substOracle, evalFuel, hle, ↓reduceIte]⟩
        · cases h
      | const w =>
        simp only [evalFuel] at h; split at h
        · next hfit =>
          cases h
          have hle : v.length ≤ f * S + (S - 1) := by
            have := Nat.le_mul_of_pos_right f (by omega : 1 ≤ S); omega
          exact ⟨f * S + (S - 1) - v.length,
            sub_mul_le_scaled hfit (by omega) (by omega), by
            rw [hfS]; simp only [substOracle, evalFuel, hle, ↓reduceIte]⟩
        · cases h
      | unOp op e =>
        simp only [evalFuel] at h
        cases he : evalFuel O' e f env with
        | none => simp [he] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he] at h
          obtain ⟨r₁', hr₁', he'⟩ := ih f (Nat.lt_succ_self f) e env w₁ f₁ (by omega) he
          split at h
          · next hfit =>
            cases h
            have he2 := evalFuel_add B (f * S) (substOracle F e) env w₁ r₁' (S - 1) he'
            have hle : w₁.length ≤ r₁' + (S - 1) := by
              have := Nat.le_mul_of_pos_right f₁ (by omega : 1 ≤ S); omega
            exact ⟨r₁' + (S - 1) - w₁.length,
              sub_mul_le_scaled hfit (by omega) (by omega), by
              rw [hfS]; simp only [substOracle, evalFuel, he2, hle, ↓reduceIte]⟩
          · cases h
      | binOp op e₁ e₂ =>
        simp only [evalFuel] at h
        cases he₁ : evalFuel O' e₁ f env with
        | none => simp [he₁] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he₁] at h
          have hrf₁ := evalFuel_rem_le O' f e₁ env w₁ f₁ he₁
          obtain ⟨r₁', hr₁', he₁'⟩ := ih f (Nat.lt_succ_self f) e₁ env w₁ f₁ (by omega) he₁
          cases he₂ : evalFuel O' e₂ f₁ env with
          | none => simp [he₂] at h
          | some r₂ =>
            rcases r₂ with ⟨w₂, f₂⟩; simp only [he₂] at h
            obtain ⟨r₂', hr₂', he₂'⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) e₂ env w₂ f₂ (by omega) he₂
            split at h
            · next hfit =>
              cases h
              have he₁a := evalFuel_add B (f * S) (substOracle F e₁) env w₁ r₁' (S - 1) he₁'
              have he₂a := evalFuel_mono (by omega : f₁ * S ≤ r₁' + (S - 1)) he₂'
              have hle : w₁.length + w₂.length ≤ r₂' + (r₁' + (S - 1) - f₁ * S) := by
                have := Nat.le_mul_of_pos_right f₂ (by omega : 1 ≤ S); omega
              exact ⟨r₂' + (r₁' + (S - 1) - f₁ * S) - (w₁.length + w₂.length),
                sub_mul_le_scaled hfit (by omega) (by omega), by
                rw [hfS]; simp only [substOracle, evalFuel, he₁a, he₂a, hle, ↓reduceIte]⟩
            · cases h
      | ifBit c t fe =>
        simp only [evalFuel] at h
        cases hc : evalFuel O' c f env with
        | none => simp [hc] at h
        | some rc =>
          rcases rc with ⟨wc, f₁⟩; simp only [hc] at h
          have hrf₁ := evalFuel_rem_le O' f c env wc f₁ hc
          obtain ⟨r₁', hr₁', hc'⟩ := ih f (Nat.lt_succ_self f) c env wc f₁ (by omega) hc
          have hca := evalFuel_add B (f * S) (substOracle F c) env wc r₁' (S - 1) hc'
          split at h
          · next hb =>
            obtain ⟨r₂', hr₂', ht'⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) t env v rem (by omega) h
            have hta := evalFuel_mono (by omega : f₁ * S ≤ r₁' + (S - 1)) ht'
            exact ⟨r₂' + (r₁' + (S - 1) - f₁ * S), by omega, by
              rw [hfS]; simp only [substOracle, evalFuel, hca, hb, ↓reduceIte, hta]⟩
          · next hbf =>
            obtain ⟨r₂', hr₂', hfe'⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) fe env v rem (by omega) h
            have hfea := evalFuel_mono (by omega : f₁ * S ≤ r₁' + (S - 1)) hfe'
            exact ⟨r₂' + (r₁' + (S - 1) - f₁ * S), by omega, by
              rw [hfS]; simp only [substOracle, evalFuel, hca, hbf, Bool.false_eq_true,
                ↓reduceIte, hfea]⟩
      | letIn e₁ e₂ =>
        simp only [evalFuel] at h
        cases he₁ : evalFuel O' e₁ f env with
        | none => simp [he₁] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he₁] at h
          have hrf₁ := evalFuel_rem_le O' f e₁ env w₁ f₁ he₁
          obtain ⟨r₁', hr₁', he₁'⟩ := ih f (Nat.lt_succ_self f) e₁ env w₁ f₁ (by omega) he₁
          obtain ⟨r₂', hr₂', he₂'⟩ :=
            ih f₁ (Nat.lt_succ_of_le hrf₁) e₂ (w₁ :: env) v rem (by omega) h
          have he₁a := evalFuel_add B (f * S) (substOracle F e₁) env w₁ r₁' (S - 1) he₁'
          have he₂a := evalFuel_mono (by omega : f₁ * S ≤ r₁' + (S - 1)) he₂'
          exact ⟨r₂' + (r₁' + (S - 1) - f₁ * S), by omega, by
            rw [hfS]; simp only [substOracle, evalFuel, he₁a, he₂a]⟩
      | iter cnt init step =>
        simp only [evalFuel] at h
        cases hc : evalFuel O' cnt f env with
        | none => simp [hc] at h
        | some rc =>
          rcases rc with ⟨wc, f₁⟩; simp only [hc] at h
          have hrf₁ := evalFuel_rem_le O' f cnt env wc f₁ hc
          obtain ⟨r₁', hr₁', hc'⟩ := ih f (Nat.lt_succ_self f) cnt env wc f₁ (by omega) hc
          cases hi : evalFuel O' init f₁ env with
          | none => simp [hi] at h
          | some ri =>
            rcases ri with ⟨wi, f₂⟩; simp only [hi] at h
            have hrf₂ := evalFuel_rem_le O' f₁ init env wi f₂ hi
            obtain ⟨r₂', hr₂', hi'⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) init env wi f₂ (by omega) hi
            have hadd := fun Δ => evalIter_add_gen
              (runStep := fun a i fu => evalFuel B (substOracle F step) fu (a :: unary1 i :: env))
              (fun a i fu w r d h0 => evalFuel_add B fu _ _ w r d h0) Δ
            have hiter_sc : ∀ (idx remSteps : Nat) (acc : Word) (fb : Nat), fb ≤ f →
                evalIter (fun a i fu => evalFuel O' step fu (a :: unary1 i :: env))
                  idx remSteps acc fb = some (v, rem) →
                ∃ rem', rem * S ≤ rem' ∧
                  evalIter (fun a i fu => evalFuel B (substOracle F step) fu (a :: unary1 i :: env))
                    idx remSteps acc (fb * S) = some (v, rem') := by
              intro idx remSteps; induction remSteps generalizing idx with
              | zero =>
                intro acc fb _ hEq; simp only [evalIter, Option.some.injEq, Prod.mk.injEq] at hEq
                exact ⟨fb * S, by rw [hEq.2], by simp [evalIter, hEq.1]⟩
              | succ rs ihs =>
                intro acc fb hfb hEq; cases fb with
                | zero => simp [evalIter] at hEq
                | succ fb' =>
                  simp only [evalIter] at hEq
                  cases hst : evalFuel O' step fb' (acc :: unary1 idx :: env) with
                  | none => simp [hst] at hEq
                  | some rp =>
                    rcases rp with ⟨w', f'⟩; simp only [hst] at hEq
                    have hr' := evalFuel_rem_le O' fb' step (acc :: unary1 idx :: env) w' f' hst
                    obtain ⟨r', hr's, hst2⟩ :=
                      ih fb' (by omega) step (acc :: unary1 idx :: env) w' f' (by omega) hst
                    obtain ⟨rem', hrem', hrest⟩ := ihs (idx + 1) w' f' (by omega) hEq
                    have hfbS : (fb' + 1) * S = (fb' * S + (S - 1)) + 1 := by
                      rw [Nat.add_mul, Nat.one_mul]; omega
                    rw [hfbS, evalIter, evalFuel_add B (fb' * S) _ _ w' r' (S - 1) hst2]
                    have hrest' := hadd (r' + (S - 1) - f' * S) rs (idx + 1) w' v (f' * S) rem' hrest
                    rw [Nat.add_sub_of_le (by omega : f' * S ≤ r' + (S - 1))] at hrest'
                    exact ⟨rem' + (r' + (S - 1) - f' * S), by omega, hrest'⟩
            obtain ⟨rem', hrem', hit'⟩ := hiter_sc 0 wc.length wi f₂ (Nat.le_trans hrf₂ hrf₁) h
            have hca := evalFuel_add B (f * S) (substOracle F cnt) env wc r₁' (S - 1) hc'
            have hia := evalFuel_mono (by omega : f₁ * S ≤ r₁' + (S - 1)) hi'
            have hita := hadd (r₂' + (r₁' + (S - 1) - f₁ * S) - f₂ * S) wc.length 0 wi v
              (f₂ * S) rem' hit'
            rw [Nat.add_sub_of_le (by omega : f₂ * S ≤ r₂' + (r₁' + (S - 1) - f₁ * S))] at hita
            exact ⟨rem' + (r₂' + (r₁' + (S - 1) - f₁ * S) - f₂ * S), by omega, by
              rw [hfS]; simp only [substOracle, evalFuel, hca, hia, hita]⟩
      | call callee arg =>
        simp only [evalFuel] at h
        cases ha : evalFuel O' arg f env with
        | none => simp [ha] at h
        | some ra =>
          rcases ra with ⟨wa, f₁⟩; simp only [ha] at h
          have hrf₁ := evalFuel_rem_le O' f arg env wa f₁ ha
          obtain ⟨r₁', hr₁', ha'⟩ := ih f (Nat.lt_succ_self f) arg env wa f₁ (by omega) ha
          obtain ⟨r₂', hr₂', hc'⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) callee [wa] v rem (by omega) h
          have haa := evalFuel_add B (f * S) (substOracle F arg) env wa r₁' (S - 1) ha'
          have hca := evalFuel_mono (by omega : f₁ * S ≤ r₁' + (S - 1)) hc'
          exact ⟨r₂' + (r₁' + (S - 1) - f₁ * S), by omega, by
            rw [hfS]; simp only [substOracle, evalFuel, haa, hca]⟩
      | query e =>
        simp only [evalFuel] at h
        cases he : evalFuel O' e f env with
        | none => simp [he] at h
        | some r₁ =>
          rcases r₁ with ⟨q, f₁⟩; simp only [he] at h
          have hrf₁ := evalFuel_rem_le O' f e env q f₁ he
          obtain ⟨r₁', hr₁', he'⟩ := ih f (Nat.lt_succ_self f) e env q f₁ (by omega) he
          split at h
          · cases h
            obtain ⟨rF, hrF⟩ := hF q (by omega)
            have hea := evalFuel_add B (f * S) (substOracle F e) env q r₁' (S - 1) he'
            have hFa := evalFuel_mono (by omega : K ≤ r₁' + (S - 1)) hrF
            have hrem_bound : (f₁ - (q.length + 1)) * S ≤ rF + (r₁' + (S - 1) - K) := by
              have h1 : (f₁ - (q.length + 1)) * S + (q.length + 1) * S = f₁ * S := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              have h2 : S ≤ (q.length + 1) * S := Nat.le_mul_of_pos_left S (by omega)
              omega
            exact ⟨rF + (r₁' + (S - 1) - K), hrem_bound, by
              rw [hfS]; simp only [substOracle, evalFuel, hea, hFa]⟩
          · cases h

/-- Transitivity of `InPRel` under polynomial-time oracle substitution: `O' ∈ P^B` and `L ∈ P^{O'}`
imply `L ∈ P^B`. -/
theorem inPRel_oracle_subst {B O' L : Oracle} (hO' : InPRel B O') (hL : InPRel O' L) :
    InPRel B L := by
  obtain ⟨F, B_F, hF⟩ := hO'; obtain ⟨P, B_P, hP⟩ := hL
  let B_sub : PolyBound := (B_F.comp B_P).add (PolyBound.const 3)
  refine ⟨substOracle F P, B_P.mul B_sub, fun x => ?_⟩
  obtain ⟨rem, hrem⟩ := hP x
  have hF_dom : ∀ q : Word, q.length < B_P.eval x.length →
      RunsIn B F q [O' q] ((B_F.comp B_P).eval x.length) := fun q hq =>
    RunsIn.mono (hF q) (Nat.le_trans (B_F.eval_mono (Nat.le_of_lt hq)) (B_F.eval_comp_ge B_P x.length))
  obtain ⟨rem', _, hrun⟩ :=
    im89_oracle_substitution B O' F (B_P.eval x.length) ((B_F.comp B_P).eval x.length)
      hF_dom (B_P.eval x.length) P [x] [L x] rem (Nat.le_refl _) hrem
  refine RunsIn.mono ⟨rem', hrun⟩ ?_
  rw [B_P.eval_mul_eq B_sub x.length]
  have hsub := (B_F.comp B_P).eval_add_ge (PolyBound.const 3) x.length
  simp only [PolyBound.const, PolyBound.eval, Nat.pow_zero, Nat.mul_one] at hsub
  exact Nat.mul_le_mul_left _ hsub

/-- Unpacks `pairWord arg tab` into `[arg, tab, pairWord arg tab]` for `call` inside
`inlineSecondOracleTable`. -/
def unwrapPairForCall (body : OracleWordProg) : OracleWordProg :=
  .letIn (.unOp .pairSnd (.var 0)) (.letIn (.unOp .pairFst (.var 1)) body)

/-- Depth-indexed transformation replacing `true :: u` queries to `joinOracle A S` by calls to
`memEncodedWordListProg` against the dynamic encoded table stored at environment index `depth`,
while keeping `false :: u` queries live against oracle `A`. -/
def substSecondDepth (depth : Nat) : OracleWordProg → OracleWordProg
  | .var i => if i < depth then .var i else .const []
  | .const w => .const w
  | .unOp op e => .unOp op (substSecondDepth depth e)
  | .binOp op e₁ e₂ => .binOp op (substSecondDepth depth e₁) (substSecondDepth depth e₂)
  | .ifBit c t f =>
    .ifBit (substSecondDepth depth c) (substSecondDepth depth t) (substSecondDepth depth f)
  | .letIn e₁ e₂ => .letIn (substSecondDepth depth e₁) (substSecondDepth (depth + 1) e₂)
  | .iter c i s =>
    .iter (substSecondDepth depth c) (substSecondDepth depth i) (substSecondDepth (depth + 2) s)
  | .call c a =>
    .call (unwrapPairForCall (substSecondDepth 1 c))
      (.binOp .pair (substSecondDepth depth a) (.var depth))
  | .query e =>
    .letIn (substSecondDepth depth e)
      (.ifBit (.unOp .isNil (.var 0)) (.const [false])
        (.ifBit (.unOp .headBit (.var 0))
          (.call memEncodedWordListProg (.binOp .pair (.var (depth + 1)) (.unOp .tail (.var 0))))
          (.query (.unOp .tail (.var 0)))))

/-- Compiles a `joinOracle A S` program `M` into an `A`-only program taking `pairWord x tab` and
simulating `S`-queries via `memEncodedWordList tab`. -/
def inlineSecondOracleTable (M : OracleWordProg) : OracleWordProg :=
  unwrapPairForCall (substSecondDepth 1 M)

/-- Uniform per-step scaling constant for `inlineSecondOracleTable`. -/
def inlineTableScale (T L_tab : Nat) : Nat :=
  20 * (L_tab + 1) * (L_tab + 2 * T + 5) + 40 * L_tab + 40 * T + 120

private theorem substSecondDepth_sound (A : Oracle) (tab : Word) (T : Nat) :
    ∀ (fuel : Nat) (p : OracleWordProg) (depth : Nat) (env env' : List Word) (v : Word) (rem : Nat),
      fuel ≤ T → env.length ≤ depth →
      (∀ i < depth, env'.getD i [] = env.getD i []) → env'.getD depth [] = tab →
      evalFuel (joinOracle A (memEncodedWordList tab)) p fuel env = some (v, rem) →
      ∃ rem', rem * inlineTableScale T tab.length ≤ rem' ∧
        evalFuel A (substSecondDepth depth p) (fuel * inlineTableScale T tab.length) env' =
          some (v, rem') := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro p depth env env' v rem hT hlen hag htab h
    cases fuel with
    | zero => simp [evalFuel] at h
    | succ f =>
      set S := inlineTableScale T tab.length
      have hS_ge : 40 * tab.length + 40 * T + 120 ≤ S := by simp only [S, inlineTableScale]; omega
      have hfS : (f + 1) * S = (f * S + (S - 1)) + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
      cases p with
      | var i =>
        simp only [evalFuel] at h; split at h
        · next hfit =>
          cases h
          by_cases hi : i < depth
          · have heq := hag i hi
            have hle : (env.getD i []).length ≤ f * S + (S - 1) := by
              have := Nat.le_mul_of_pos_right f (by omega : 1 ≤ S); omega
            exact ⟨f * S + (S - 1) - (env.getD i []).length,
              sub_mul_le_scaled hfit (by omega) (by omega), by
              rw [hfS]; simp only [substSecondDepth, hi, ↓reduceIte, evalFuel, heq, hle, ↓reduceIte]⟩
          · have hnil : env.getD i [] = [] := List.getD_eq_default _ _ (by omega)
            rw [hnil]
            exact ⟨f * S + (S - 1), by simp only [List.length_nil, Nat.sub_zero]; omega, by
              rw [hfS]; simp only [substSecondDepth, hi, ↓reduceIte, evalFuel, List.length_nil,
                Nat.zero_le, Nat.sub_zero]⟩
        · cases h
      | const w =>
        simp only [evalFuel] at h; split at h
        · next hfit =>
          cases h
          have hle : v.length ≤ f * S + (S - 1) := by
            have := Nat.le_mul_of_pos_right f (by omega : 1 ≤ S); omega
          exact ⟨f * S + (S - 1) - v.length,
            sub_mul_le_scaled hfit (by omega) (by omega), by
            rw [hfS]; simp only [substSecondDepth, evalFuel, hle, ↓reduceIte]⟩
        · cases h
      | unOp op e =>
        simp only [evalFuel] at h
        cases he : evalFuel (joinOracle A (memEncodedWordList tab)) e f env with
        | none => simp [he] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he] at h
          obtain ⟨r₁', hr₁', he'⟩ :=
            ih f (Nat.lt_succ_self f) e depth env env' w₁ f₁ (by omega) hlen hag htab he
          split at h
          · next hfit =>
            cases h
            have he2 := evalFuel_add A (f * S) (substSecondDepth depth e) env' w₁ r₁' (S - 1) he'
            have hle : w₁.length ≤ r₁' + (S - 1) := by
              have := Nat.le_mul_of_pos_right f₁ (by omega : 1 ≤ S); omega
            exact ⟨r₁' + (S - 1) - w₁.length,
              sub_mul_le_scaled hfit (by omega) (by omega), by
              rw [hfS]; simp only [substSecondDepth, evalFuel, he2, hle, ↓reduceIte]⟩
          · cases h
      | binOp op e₁ e₂ =>
        simp only [evalFuel] at h
        cases he₁ : evalFuel (joinOracle A (memEncodedWordList tab)) e₁ f env with
        | none => simp [he₁] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he₁] at h
          have hrf₁ := evalFuel_rem_le _ f e₁ env w₁ f₁ he₁
          obtain ⟨r₁', hr₁', he₁'⟩ :=
            ih f (Nat.lt_succ_self f) e₁ depth env env' w₁ f₁ (by omega) hlen hag htab he₁
          cases he₂ : evalFuel (joinOracle A (memEncodedWordList tab)) e₂ f₁ env with
          | none => simp [he₂] at h
          | some r₂ =>
            rcases r₂ with ⟨w₂, f₂⟩; simp only [he₂] at h
            obtain ⟨r₂', hr₂', he₂'⟩ :=
              ih f₁ (Nat.lt_succ_of_le hrf₁) e₂ depth env env' w₂ f₂ (by omega) hlen hag htab he₂
            split at h
            · next hfit =>
              cases h
              have he₁a := evalFuel_add A (f * S) (substSecondDepth depth e₁) env' w₁ r₁' (S - 1) he₁'
              have he₂a := evalFuel_mono (by omega : f₁ * S ≤ r₁' + (S - 1)) he₂'
              have hle : w₁.length + w₂.length ≤ r₂' + (r₁' + (S - 1) - f₁ * S) := by
                have := Nat.le_mul_of_pos_right f₂ (by omega : 1 ≤ S); omega
              exact ⟨r₂' + (r₁' + (S - 1) - f₁ * S) - (w₁.length + w₂.length),
                sub_mul_le_scaled hfit (by omega) (by omega), by
                rw [hfS]; simp only [substSecondDepth, evalFuel, he₁a, he₂a, hle, ↓reduceIte]⟩
            · cases h
      | ifBit c t fe =>
        simp only [evalFuel] at h
        cases hc : evalFuel (joinOracle A (memEncodedWordList tab)) c f env with
        | none => simp [hc] at h
        | some rc =>
          rcases rc with ⟨wc, f₁⟩; simp only [hc] at h
          have hrf₁ := evalFuel_rem_le _ f c env wc f₁ hc
          obtain ⟨r₁', hr₁', hc'⟩ :=
            ih f (Nat.lt_succ_self f) c depth env env' wc f₁ (by omega) hlen hag htab hc
          have hca := evalFuel_add A (f * S) (substSecondDepth depth c) env' wc r₁' (S - 1) hc'
          split at h
          · next hb =>
            obtain ⟨r₂', hr₂', ht'⟩ :=
              ih f₁ (Nat.lt_succ_of_le hrf₁) t depth env env' v rem (by omega) hlen hag htab h
            have hta := evalFuel_mono (by omega : f₁ * S ≤ r₁' + (S - 1)) ht'
            exact ⟨r₂' + (r₁' + (S - 1) - f₁ * S), by omega, by
              rw [hfS]; simp only [substSecondDepth, evalFuel, hca, hb, ↓reduceIte, hta]⟩
          · next hbf =>
            obtain ⟨r₂', hr₂', hfe'⟩ :=
              ih f₁ (Nat.lt_succ_of_le hrf₁) fe depth env env' v rem (by omega) hlen hag htab h
            have hfea := evalFuel_mono (by omega : f₁ * S ≤ r₁' + (S - 1)) hfe'
            exact ⟨r₂' + (r₁' + (S - 1) - f₁ * S), by omega, by
              rw [hfS]; simp only [substSecondDepth, evalFuel, hca, hbf, Bool.false_eq_true,
                ↓reduceIte, hfea]⟩
      | letIn e₁ e₂ =>
        simp only [evalFuel] at h
        cases he₁ : evalFuel (joinOracle A (memEncodedWordList tab)) e₁ f env with
        | none => simp [he₁] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he₁] at h
          have hrf₁ := evalFuel_rem_le _ f e₁ env w₁ f₁ he₁
          obtain ⟨r₁', hr₁', he₁'⟩ :=
            ih f (Nat.lt_succ_self f) e₁ depth env env' w₁ f₁ (by omega) hlen hag htab he₁
          have hag' : ∀ i < depth + 1, (w₁ :: env').getD i [] = (w₁ :: env).getD i [] := by
            intro i hi; cases i with | zero => rfl | succ j => exact hag j (by omega)
          obtain ⟨r₂', hr₂', he₂'⟩ :=
            ih f₁ (Nat.lt_succ_of_le hrf₁) e₂ (depth + 1) (w₁ :: env) (w₁ :: env') v rem
              (by omega) (by simp; omega) hag' htab h
          have he₁a := evalFuel_add A (f * S) (substSecondDepth depth e₁) env' w₁ r₁' (S - 1) he₁'
          have he₂a := evalFuel_mono (by omega : f₁ * S ≤ r₁' + (S - 1)) he₂'
          exact ⟨r₂' + (r₁' + (S - 1) - f₁ * S), by omega, by
            rw [hfS]; simp only [substSecondDepth, evalFuel, he₁a, he₂a]⟩
      | iter cnt init step =>
        simp only [evalFuel] at h
        cases hc : evalFuel (joinOracle A (memEncodedWordList tab)) cnt f env with
        | none => simp [hc] at h
        | some rc =>
          rcases rc with ⟨wc, f₁⟩; simp only [hc] at h
          have hrf₁ := evalFuel_rem_le _ f cnt env wc f₁ hc
          obtain ⟨r₁', hr₁', hc'⟩ :=
            ih f (Nat.lt_succ_self f) cnt depth env env' wc f₁ (by omega) hlen hag htab hc
          cases hi : evalFuel (joinOracle A (memEncodedWordList tab)) init f₁ env with
          | none => simp [hi] at h
          | some ri =>
            rcases ri with ⟨wi, f₂⟩; simp only [hi] at h
            have hrf₂ := evalFuel_rem_le _ f₁ init env wi f₂ hi
            obtain ⟨r₂', hr₂', hi'⟩ :=
              ih f₁ (Nat.lt_succ_of_le hrf₁) init depth env env' wi f₂ (by omega) hlen hag htab hi
            have hadd := fun Δ => evalIter_add_gen
              (runStep := fun a i fu =>
                evalFuel A (substSecondDepth (depth + 2) step) fu (a :: unary1 i :: env'))
              (fun a i fu w r d h0 => evalFuel_add A fu _ _ w r d h0) Δ
            have hiter_sc : ∀ (idx remSteps : Nat) (acc : Word) (fb : Nat), fb ≤ f →
                evalIter (fun a i fu =>
                    evalFuel (joinOracle A (memEncodedWordList tab)) step fu (a :: unary1 i :: env))
                  idx remSteps acc fb = some (v, rem) →
                ∃ rem', rem * S ≤ rem' ∧
                  evalIter (fun a i fu =>
                      evalFuel A (substSecondDepth (depth + 2) step) fu (a :: unary1 i :: env'))
                    idx remSteps acc (fb * S) = some (v, rem') := by
              intro idx remSteps; induction remSteps generalizing idx with
              | zero =>
                intro acc fb _ hEq; simp only [evalIter, Option.some.injEq, Prod.mk.injEq] at hEq
                exact ⟨fb * S, by rw [hEq.2], by simp [evalIter, hEq.1]⟩
              | succ rs ihs =>
                intro acc fb hfb hEq; cases fb with
                | zero => simp [evalIter] at hEq
                | succ fb' =>
                  simp only [evalIter] at hEq
                  cases hst : evalFuel (joinOracle A (memEncodedWordList tab)) step fb'
                      (acc :: unary1 idx :: env) with
                  | none => simp [hst] at hEq
                  | some rp =>
                    rcases rp with ⟨w', f'⟩; simp only [hst] at hEq
                    have hr' := evalFuel_rem_le _ fb' step (acc :: unary1 idx :: env) w' f' hst
                    have hag2 : ∀ i < depth + 2,
                        (acc :: unary1 idx :: env').getD i [] =
                        (acc :: unary1 idx :: env).getD i [] := by
                      intro i hi; cases i with
                      | zero => rfl
                      | succ j => cases j with | zero => rfl | succ k => exact hag k (by omega)
                    obtain ⟨r', hr's, hst2⟩ := ih fb' (by omega) step (depth + 2)
                      (acc :: unary1 idx :: env) (acc :: unary1 idx :: env') w' f'
                      (by omega) (by simp; omega) hag2 htab hst
                    obtain ⟨rem', hrem', hrest⟩ := ihs (idx + 1) w' f' (by omega) hEq
                    have hfbS : (fb' + 1) * S = (fb' * S + (S - 1)) + 1 := by
                      rw [Nat.add_mul, Nat.one_mul]; omega
                    rw [hfbS, evalIter, evalFuel_add A (fb' * S) _ _ w' r' (S - 1) hst2]
                    have hrest' := hadd (r' + (S - 1) - f' * S) rs (idx + 1) w' v (f' * S) rem' hrest
                    rw [Nat.add_sub_of_le (by omega : f' * S ≤ r' + (S - 1))] at hrest'
                    exact ⟨rem' + (r' + (S - 1) - f' * S), by omega, hrest'⟩
            obtain ⟨rem', hrem', hit'⟩ := hiter_sc 0 wc.length wi f₂ (Nat.le_trans hrf₂ hrf₁) h
            have hca := evalFuel_add A (f * S) (substSecondDepth depth cnt) env' wc r₁' (S - 1) hc'
            have hia := evalFuel_mono (by omega : f₁ * S ≤ r₁' + (S - 1)) hi'
            have hita := hadd (r₂' + (r₁' + (S - 1) - f₁ * S) - f₂ * S) wc.length 0 wi v
              (f₂ * S) rem' hit'
            rw [Nat.add_sub_of_le (by omega : f₂ * S ≤ r₂' + (r₁' + (S - 1) - f₁ * S))] at hita
            exact ⟨rem' + (r₂' + (r₁' + (S - 1) - f₁ * S) - f₂ * S), by omega, by
              rw [hfS]; simp only [substSecondDepth, evalFuel, hca, hia, hita]⟩
      | call callee arg =>
        simp only [evalFuel] at h
        cases ha : evalFuel (joinOracle A (memEncodedWordList tab)) arg f env with
        | none => simp [ha] at h
        | some ra =>
          rcases ra with ⟨wa, f₁⟩; simp only [ha] at h
          have hrf₁ := evalFuel_rem_le _ f arg env wa f₁ ha
          have hwalen : wa.length ≤ 2 * f := evalFuel_output_len_le _ f arg env wa f₁ ha
          obtain ⟨r₁', hr₁', ha'⟩ :=
            ih f (Nat.lt_succ_self f) arg depth env env' wa f₁ (by omega) hlen hag htab ha
          let envc' := [wa, tab, pairWord wa tab]
          have hagc : ∀ i < 1, envc'.getD i [] = [wa].getD i [] := by
            intro i hi; cases i with | zero => rfl | succ _ => omega
          obtain ⟨r₂', hr₂', hc'⟩ :=
            ih f₁ (Nat.lt_succ_of_le hrf₁) callee 1 [wa] envc' v rem (by omega)
              (by simp) hagc rfl h
          have hplen : (pairWord wa tab).length = 2 * wa.length + tab.length + 1 :=
            pairWord_length wa tab
          have harg1 := evalFuel_add A (f * S) (substSecondDepth depth arg) env' wa r₁' (S - 2) ha'
          have hvar_fit : tab.length ≤ r₁' + (S - 2) - 1 := by omega
          have hpair_fit : wa.length + tab.length ≤ r₁' + (S - 2) - 1 - tab.length := by omega
          have harg_pair : evalFuel A (.binOp .pair (substSecondDepth depth arg) (.var depth))
              (f * S + (S - 1)) env' =
              some (pairWord wa tab,
                r₁' + (S - 2) - 1 - tab.length - (wa.length + tab.length)) := by
            have e0 : f * S + (S - 1) = (f * S + (S - 2)) + 1 := by omega
            have hvar : evalFuel A (.var depth) (r₁' + (S - 2)) env' =
                some (tab, r₁' + (S - 2) - 1 - tab.length) := by
              have e1 : r₁' + (S - 2) = (r₁' + (S - 2) - 1) + 1 := by omega
              conv_lhs => rw [e1]
              simp only [evalFuel, htab, hvar_fit, ↓reduceIte]
            conv_lhs => rw [e0, evalFuel, harg1]
            dsimp only; rw [hvar]; simp only [hpair_fit, ↓reduceIte, evalBinOp]
          set f_call := r₁' + (S - 2) - 1 - tab.length - (wa.length + tab.length)
          have hunwrap_exact : evalFuel A (unwrapPairForCall (substSecondDepth 1 callee)) f_call
              [pairWord wa tab] =
              some (v, r₂' + (f_call - (4 * (pairWord wa tab).length + 6) - f₁ * S)) := by
            set P := pairWord wa tab
            have h1 : P.length ≤ f_call - 3 := by omega
            have h2 : P.length ≤ f_call - 3 - P.length := by omega
            have hsnd : evalFuel A (.unOp .pairSnd (.var 0)) (f_call - 1) [P] =
                some (tab, f_call - 3 - P.length - P.length) := by
              have e1 : f_call - 1 = (f_call - 2) + 1 := by omega
              have hvar : evalFuel A (.var 0) (f_call - 2) [P] = some (P, f_call - 3 - P.length) := by
                have e2 : f_call - 2 = (f_call - 3) + 1 := by omega
                conv_lhs => rw [e2]
                simp only [evalFuel, List.getD_cons_zero, h1, ↓reduceIte]
              conv_lhs => rw [e1, evalFuel, hvar]
              simp only [h2, ↓reduceIte, evalUnOp, P, unpairWord_pairWord, Option.map_some, Option.getD_some]
            set fc1 := f_call - 3 - P.length - P.length
            have h3 : P.length ≤ fc1 - 3 := by omega
            have h4 : P.length ≤ fc1 - 3 - P.length := by omega
            have hfst : evalFuel A (.unOp .pairFst (.var 1)) (fc1 - 1) [tab, P] =
                some (wa, fc1 - 3 - P.length - P.length) := by
              have e4 : fc1 - 1 = (fc1 - 2) + 1 := by omega
              have hvar : evalFuel A (.var 1) (fc1 - 2) [tab, P] = some (P, fc1 - 3 - P.length) := by
                have e5 : fc1 - 2 = (fc1 - 3) + 1 := by omega
                conv_lhs => rw [e5]
                simp only [evalFuel, List.getD_cons_succ, List.getD_cons_zero, h3, ↓reduceIte]
              conv_lhs => rw [e4, evalFuel, hvar]
              simp only [h4, ↓reduceIte, evalUnOp, P, unpairWord_pairWord, Option.map_some, Option.getD_some]
            have hbody_eq : fc1 - 3 - P.length - P.length = f_call - (4 * P.length + 6) := by omega
            have e0 : f_call = (f_call - 1) + 1 := by omega
            have e3 : fc1 = (fc1 - 1) + 1 := by omega
            conv_lhs => rw [unwrapPairForCall, e0, evalFuel, hsnd]
            dsimp only
            conv_lhs => rw [e3, evalFuel, hfst, hbody_eq]
            dsimp only
            exact evalFuel_mono (by omega : f₁ * S ≤ f_call - (4 * P.length + 6)) hc'
          exact ⟨r₂' + (f_call - (4 * (pairWord wa tab).length + 6) - f₁ * S), by omega, by
            conv_lhs => rw [hfS, substSecondDepth, evalFuel, harg_pair]
            dsimp only; exact hunwrap_exact⟩
      | query e =>
        simp only [evalFuel] at h
        cases he : evalFuel (joinOracle A (memEncodedWordList tab)) e f env with
        | none => simp [he] at h
        | some r₁ =>
          rcases r₁ with ⟨q, f₁⟩; simp only [he] at h
          have hrf₁ := evalFuel_rem_le _ f e env q f₁ he
          obtain ⟨r₁', hr₁', he'⟩ :=
            ih f (Nat.lt_succ_self f) e depth env env' q f₁ (by omega) hlen hag htab he
          split at h
          · cases h
            have hqlt : q.length < T := by omega
            have hea := evalFuel_add A (f * S) (substSecondDepth depth e) env' q r₁' (S - 1) he'
            let e_in := q :: env'
            have htab_in : e_in.getD (depth + 1) [] = tab := htab
            have hbranch : RunsInEnv A
                (.ifBit (.unOp .isNil (.var 0)) (.const [false])
                  (.ifBit (.unOp .headBit (.var 0))
                    (.call memEncodedWordListProg
                      (.binOp .pair (.var (depth + 1)) (.unOp .tail (.var 0))))
                    (.query (.unOp .tail (.var 0)))))
                e_in [joinOracle A (memEncodedWordList tab) q] S := by
              have hisNil := RunsInEnv.unOp .isNil (RunsInEnv.var A 0 e_in)
              let innerIf : OracleWordProg :=
                .ifBit (.unOp .headBit (.var 0))
                  (.call memEncodedWordListProg
                    (.binOp .pair (.var (depth + 1)) (.unOp .tail (.var 0))))
                  (.query (.unOp .tail (.var 0)))
              cases q with
              | nil =>
                have hif := RunsInEnv.ifBit_true (f := innerIf) hisNil (by simp [e_in, evalUnOp])
                  (RunsInEnv.const A [false] e_in)
                exact RunsInEnv.mono hif (by simp [e_in]; omega)
              | cons b u =>
                have hhb := RunsInEnv.unOp .headBit (RunsInEnv.var A 0 e_in)
                have htl := RunsInEnv.unOp .tail (RunsInEnv.var A 0 e_in)
                cases b with
                | false =>
                  have hqA := RunsInEnv.query htl
                  have hif2 := RunsInEnv.ifBit_false
                    (t := .call memEncodedWordListProg
                      (.binOp .pair (.var (depth + 1)) (.unOp .tail (.var 0))))
                    hhb (by simp [e_in, evalUnOp]) hqA
                  have hif1 := RunsInEnv.ifBit_false (t := .const [false]) hisNil
                    (by simp [e_in, evalUnOp]) hif2
                  refine RunsInEnv.mono hif1 ?_
                  simp only [e_in, List.getD_cons_zero, evalUnOp, List.tail_cons,
                    List.length_cons] at hqlt ⊢; omega
                | true =>
                  have hvtab := RunsInEnv.var A (depth + 1) e_in; rw [htab_in] at hvtab
                  have hpr := RunsInEnv.binOp .pair hvtab htl
                  have hcall := RunsInEnv.call hpr (runsIn_memEncodedWordListProg A tab u)
                  have hif2 := RunsInEnv.ifBit_true (f := .query (.unOp .tail (.var 0)))
                    hhb (by simp [e_in, evalUnOp]) hcall
                  have hif1 := RunsInEnv.ifBit_false (t := .const [false]) hisNil
                    (by simp [e_in, evalUnOp]) hif2
                  refine RunsInEnv.mono hif1 ?_
                  simp only [e_in, List.getD_cons_zero, evalUnOp, List.tail_cons,
                    List.length_cons, S, inlineTableScale] at hqlt ⊢
                  have hmul : 20 * (tab.length + 1) * (tab.length + u.length + 5) ≤
                      20 * (tab.length + 1) * (tab.length + 2 * T + 5) :=
                    Nat.mul_le_mul_left _ (by omega)
                  omega
            obtain ⟨rb, hrb⟩ := hbranch
            have hf1S : S ≤ f₁ * S := by simpa using Nat.mul_le_mul_right S (by omega : 1 ≤ f₁)
            have hba := evalFuel_mono (by omega : S ≤ r₁' + (S - 1)) hrb
            have hrem_ge : (f₁ - (q.length + 1)) * S ≤ rb + (r₁' + (S - 1) - S) := by
              have h1 : (f₁ - (q.length + 1)) * S + (q.length + 1) * S = f₁ * S := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              have h2 : S ≤ (q.length + 1) * S := Nat.le_mul_of_pos_left S (by omega)
              omega
            exact ⟨rb + (r₁' + (S - 1) - S), hrem_ge, by
              rw [hfS]; simp only [substSecondDepth, evalFuel, hea]; exact hba⟩
          · cases h

/-- Top-level soundness of `inlineSecondOracleTable M`: on input `pairWord x tab`, simulates `M`
with oracle `joinOracle A (memEncodedWordList tab)` using ONLY oracle `A`. -/
theorem inlineSecondOracleTable_sound (A : Oracle) (M : OracleWordProg) (x tab v : Word) (t : Nat)
    (h : RunsIn (joinOracle A (memEncodedWordList tab)) M x v t) :
    RunsIn A (inlineSecondOracleTable M) (pairWord x tab) v
      (4 * (pairWord x tab).length + 6 + t * inlineTableScale t tab.length) := by
  obtain ⟨rem, hrem⟩ := h
  have hag : ∀ i < 1, ([x, tab, pairWord x tab] : List Word).getD i [] = [x].getD i [] := by
    intro i hi; cases i with | zero => rfl | succ _ => omega
  obtain ⟨rem', _, hsub⟩ :=
    substSecondDepth_sound A tab t t M 1 [x] [x, tab, pairWord x tab] v rem
      (Nat.le_refl _) (by simp) hag rfl hrem
  have hsnd := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 0 [pairWord x tab])
  have hfst := RunsInEnv.unOp .pairFst (RunsInEnv.var A 1 [tab, pairWord x tab])
  simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnOp, unpairWord_pairWord,
    Option.map_some, Option.getD_some] at hsnd hfst
  exact RunsIn.mono (RunsInEnv.letIn hsnd (RunsInEnv.letIn hfst ⟨rem', hsub⟩)) (by omega)

/-- **Sparse Oracle to Advice (`inPRel_joinSparse_imp_inPPolyRel`):**
For every oracle `A` and sparse oracle `S`, `P^{A ⊕ S} ⊆ P^A/poly`. -/
theorem inPRel_joinSparse_imp_inPPolyRel {A S L : Oracle}
    (hS : IsSparse S) (hL : InPRel (joinOracle A S) L) : InPPolyRel A L := by
  obtain ⟨B_S, hBS⟩ := hS; obtain ⟨M, B_M, hM⟩ := hL
  let adv : Nat → Word := fun n => sparseTableWord S (B_M.eval n)
  let B_tab : PolyBound := (⟨2 * B_S.coeff + 1, B_S.deg + 2⟩ : PolyBound).comp B_M
  have hadv_len : ∀ n : Nat, (adv n).length ≤ B_tab.eval n := fun n =>
    Nat.le_trans (sparseTableWord_length_le hBS (B_M.eval n)) (PolyBound.eval_comp_ge _ B_M n)
  let d_max := max (max B_M.deg B_tab.deg) 1
  let C_big := B_M.coeff + B_tab.coeff + 10
  let B_tot : PolyBound := ⟨120 * C_big * C_big * C_big + 500, 3 * d_max⟩
  refine ⟨inlineSecondOracleTable M, B_tab, B_tot, adv, hadv_len, fun x => ?_⟩
  obtain ⟨rem, hrem⟩ := hM x
  have hag : ∀ q ∈ evalQueries (joinOracle A S) M (B_M.eval x.length) [x],
      joinOracle A S q = joinOracle A (memEncodedWordList (adv x.length)) q := by
    intro q hq
    have hqlt := evalQueries_word_length_lt (joinOracle A S) M (B_M.eval x.length) [x] q hq
    cases q with
    | nil => rfl
    | cons b u =>
      cases b with
      | false => rfl
      | true =>
        simp only [joinOracle, adv]
        exact (memEncodedWordList_sparseTableWord S (B_M.eval x.length) u
          (by simp at hqlt; omega)).symm
  have hcongr := (evalFuel_congr_of_agree_on_queries
    (joinOracle A S) (joinOracle A (memEncodedWordList (adv x.length)))
    (B_M.eval x.length) M [x] hag).1
  have hinline := inlineSecondOracleTable_sound A M x (adv x.length) [L x] (B_M.eval x.length)
    ⟨rem, hcongr.symm.trans hrem⟩
  refine RunsIn.mono hinline ?_
  set n := x.length + 1; set t := B_M.eval x.length; set lt := (adv x.length).length
  have hn1 : 1 ≤ n := Nat.succ_pos _
  have ht_le : t ≤ C_big * n ^ d_max :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hn1 (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hlt_le : lt ≤ C_big * n ^ d_max := Nat.le_trans (hadv_len x.length)
    (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hn1 (le_trans (le_max_right _ _) (le_max_left _ _))))
  have hx_le : x.length ≤ C_big * n ^ d_max := by
    have hd1 : 1 ≤ d_max := le_max_right _ _
    have h1 : n ≤ n ^ d_max := by simpa using Nat.pow_le_pow_right hn1 hd1
    have h2 : 1 ≤ C_big := by omega
    have h3 : x.length ≤ n := by omega
    nlinarith
  have hpow1 : 1 ≤ n ^ d_max := Nat.one_le_pow _ _ hn1
  have hpow3 : (n ^ d_max) * (n ^ d_max) * (n ^ d_max) = n ^ (3 * d_max) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hpow_le3 : n ^ d_max ≤ n ^ (3 * d_max) := Nat.pow_le_pow_right hn1 (by omega)
  have h1le3 : 1 ≤ n ^ (3 * d_max) := Nat.one_le_pow _ _ hn1
  set M1 := C_big * n ^ d_max
  have hM1_ge : 10 ≤ M1 := Nat.le_trans (by omega : 10 ≤ C_big) (Nat.le_mul_of_pos_right _ hpow1)
  have hsc_le : inlineTableScale t lt ≤ 90 * M1 * M1 + 120 := by
    unfold inlineTableScale
    have h1 : (lt + 1) * (lt + 2 * t + 5) ≤ 4 * M1 * M1 := by nlinarith
    have h2 : 20 * (lt + 1) * (lt + 2 * t + 5) ≤ 80 * M1 * M1 := by
      have := Nat.mul_le_mul_left 20 h1; linarith
    have h3 : 40 * lt + 40 * t ≤ 10 * M1 * M1 := by nlinarith
    linarith
  rw [pairWord_length]
  have hprod : t * inlineTableScale t lt ≤ M1 * (90 * M1 * M1 + 120) := Nat.mul_le_mul ht_le hsc_le
  have hM3 : M1 * M1 * M1 = C_big * C_big * C_big * n ^ (3 * d_max) := by
    calc M1 * M1 * M1 = C_big * C_big * C_big * ((n ^ d_max) * (n ^ d_max) * (n ^ d_max)) := by
          simp only [M1]; ring
      _ = C_big * C_big * C_big * n ^ (3 * d_max) := by rw [hpow3]
  have hC10 : 10 ≤ C_big := by omega
  have hM1_le : M1 ≤ C_big * C_big * C_big * n ^ (3 * d_max) :=
    Nat.mul_le_mul (by nlinarith) hpow_le3
  have hlt_eq : (adv x.length).length = lt := rfl
  rw [hlt_eq]
  change 4 * (2 * x.length + lt + 1) + 6 + t * inlineTableScale t lt ≤
    (120 * C_big * C_big * C_big + 500) * n ^ (3 * d_max)
  nlinarith only [hprod, hM3, hM1_le, h1le3, hM1_ge, hx_le, hlt_le]

/-- Disjoint closed-form starting slot `2 * (c + 1) * (n + 1)^(d + 1)` for encoding polynomial
advice of length `≤ c * (n + 1)^d` into a tally oracle. -/
def polySlot (B : PolyBound) (n : Nat) : Nat := 2 * (B.coeff + 1) * (n + 1) ^ (B.deg + 1)

/-- Adjacent advice slots never overlap: `polySlot B n + 2 * B.eval n + 2 ≤ polySlot B (n + 1)`. -/
theorem polySlot_disjoint (B : PolyBound) (n : Nat) :
    polySlot B n + 2 * B.eval n + 2 ≤ polySlot B (n + 1) := by
  unfold polySlot PolyBound.eval
  have hpow : (n + 1) ^ (B.deg + 1) + (n + 1) ^ B.deg ≤ (n + 2) ^ (B.deg + 1) := by
    rw [Nat.pow_succ (n + 2), Nat.pow_succ (n + 1)]
    have hle : (n + 1) ^ B.deg ≤ (n + 2) ^ B.deg := Nat.pow_le_pow_left (by omega) _
    nlinarith
  have h1 : 1 ≤ (n + 1) ^ B.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hn2 : n + 1 + 1 = n + 2 := by omega
  rw [hn2]
  nlinarith

/-- Strict monotonicity of `polySlot B`. -/
theorem polySlot_strictMono (B : PolyBound) {m n : Nat} (h : m < n) :
    polySlot B m + 2 * B.eval m + 2 ≤ polySlot B n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hmk : m = k
    · subst hmk; exact polySlot_disjoint B m
    · have h1 := ih (by omega); have h2 := polySlot_disjoint B k; omega

/-- Encodes any polynomial-length advice function `adv` into a tally oracle `T ⊆ 1^*`. -/
def adviceToTally (B : PolyBound) (adv : Nat → Word) : Oracle := fun u =>
  if u.all (· == true) then
    let m := u.length
    (List.range (m + 1)).any fun n =>
      let base := polySlot B n; let len := (adv n).length
      if base ≤ m ∧ m < base + 2 * len then
        if (m - base) % 2 = 0 then true else (adv n).getD ((m - base) / 2) false
      else false
  else false

/-- `adviceToTally B adv` is always a tally language. -/
theorem adviceToTally_isTally (B : PolyBound) (adv : Nat → Word) :
    IsTally (adviceToTally B adv) := by
  intro w hw; unfold adviceToTally at hw; split_ifs at hw with h; exact h

/-- Exact bit-existence query on `adviceToTally B adv`. -/
theorem adviceToTally_present (B : PolyBound) (adv : Nat → Word)
    (hlen : ∀ n, (adv n).length ≤ B.eval n) (n j : Nat) (hj : j < B.eval n) :
    adviceToTally B adv (unary1 (polySlot B n + 2 * j)) = decide (j < (adv n).length) := by
  unfold adviceToTally
  simp only [all_true_unary1, ↓reduceIte, unary1_length]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, _, hk⟩
    have hkn : k = n := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hd := polySlot_strictMono B hlt; have hlk := hlen k; split_ifs at hk <;> omega
      · have hd := polySlot_strictMono B hgt; split_ifs at hk <;> omega
    rcases hkn with rfl; split_ifs at hk <;> omega
  · intro hlt
    have hn_le : n < polySlot B n + 2 * j + 1 := by
      unfold polySlot
      have h1 : n + 1 ≤ (n + 1) ^ (B.deg + 1) := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.succ_pos B.deg)
      nlinarith
    refine ⟨n, hn_le, ?_⟩
    have h1 : polySlot B n ≤ polySlot B n + 2 * j ∧
        polySlot B n + 2 * j < polySlot B n + 2 * (adv n).length := by omega
    simp [h1]

/-- Exact bit-value query on `adviceToTally B adv` when `j < (adv n).length`. -/
theorem adviceToTally_bit (B : PolyBound) (adv : Nat → Word)
    (hlen : ∀ n, (adv n).length ≤ B.eval n) (n j : Nat) (hj : j < (adv n).length) :
    adviceToTally B adv (unary1 (polySlot B n + 2 * j + 1)) = (adv n).getD j false := by
  unfold adviceToTally
  simp only [all_true_unary1, ↓reduceIte, unary1_length]
  apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
  have hjb : j < B.eval n := Nat.lt_of_lt_of_le hj (hlen n)
  constructor
  · rintro ⟨k, _, hk⟩
    have hkn : k = n := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hd := polySlot_strictMono B hlt; have hlk := hlen k; split_ifs at hk <;> omega
      · have hd := polySlot_strictMono B hgt; split_ifs at hk <;> omega
    rcases hkn.symm with rfl
    have h1 : polySlot B n ≤ polySlot B n + 2 * j + 1 ∧
        polySlot B n + 2 * j + 1 < polySlot B n + 2 * (adv n).length := by omega
    have h2 : ¬ (polySlot B n + 2 * j + 1 - polySlot B n) % 2 = 0 := by omega
    have h3 : (polySlot B n + 2 * j + 1 - polySlot B n) / 2 = j := by omega
    simp only [h1, and_self, ↓reduceIte, h2, h3] at hk; exact hk
  · intro hbit
    have hn_le : n < polySlot B n + 2 * j + 1 + 1 := by
      unfold polySlot
      have h1 : n + 1 ≤ (n + 1) ^ (B.deg + 1) := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.succ_pos B.deg)
      nlinarith
    refine ⟨n, hn_le, ?_⟩
    have h1 : polySlot B n ≤ polySlot B n + 2 * j + 1 ∧
        polySlot B n + 2 * j + 1 < polySlot B n + 2 * (adv n).length := by omega
    have h2 : ¬ (polySlot B n + 2 * j + 1 - polySlot B n) % 2 = 0 := by omega
    have h3 : (polySlot B n + 2 * j + 1 - polySlot B n) / 2 = j := by omega
    simp only [h1, and_self, ↓reduceIte, h2, h3, hbit]

/-- **Advice to Tally Oracle (`inPPolyRel_imp_exists_tally_join`):**
Every `P^A/poly` language is decided in `P^{A ⊕ T}` for an explicit tally (`1`-sparse) oracle `T`. -/
theorem inPPolyRel_imp_exists_tally_join {A L : Oracle} (hL : InPPolyRel A L) :
    ∃ T : Oracle, IsTally T ∧ InPRel (joinOracle A T) L := by
  obtain ⟨p, B_adv, B_t, adv, hadv, hp⟩ := hL
  let T := adviceToTally B_adv adv
  refine ⟨T, adviceToTally_isTally B_adv adv, ?_⟩
  let pLift : OracleWordProg := substOracle (.query (.binOp .concat (.const [false]) (.var 0))) p
  let baseProg : OracleWordProg := polyBoundProg ⟨2 * (B_adv.coeff + 1), B_adv.deg + 1⟩
  let cntProg : OracleWordProg := polyBoundProg B_adv
  let recAdvProg : OracleWordProg :=
    .letIn baseProg
      (.iter (.call cntProg (.var 1)) (.const [])
        (.letIn (.binOp .concat (.var 2) (.binOp .concat (.var 1) (.var 1)))
          (.ifBit (.query (.binOp .concat (.const [true]) (.var 0)))
            (.binOp .concat (.var 1)
              (.query (.binOp .concat (.const [true]) (.binOp .concat (.var 0) (.const [true])))))
            (.var 1))))
  let fullProg : OracleWordProg := .call pLift (.binOp .pair (.var 0) recAdvProg)
  have hrec : ∃ B_rec : PolyBound, ∀ x : Word,
      RunsIn (joinOracle A T) recAdvProg x (adv x.length) (B_rec.eval x.length) := by
    let Bb := polyBoundProgBudget ⟨2 * (B_adv.coeff + 1), B_adv.deg + 1⟩
    let Bc := polyBoundProgBudget B_adv
    let dM := max (max Bb.deg Bc.deg) (B_adv.deg + 1)
    let C := Bb.coeff + Bc.coeff + 6 * (B_adv.coeff + 1) + 40
    refine ⟨⟨64 * C * C + 100, 2 * dM⟩, fun x => ?_⟩
    set n := x.length
    have hbase : RunsInEnv (joinOracle A T) baseProg [x] (unary1 (polySlot B_adv n)) (Bb.eval n) :=
      runsIn_polyBoundProg (joinOracle A T) ⟨2 * (B_adv.coeff + 1), B_adv.deg + 1⟩ x
    have hcnt : RunsInEnv (joinOracle A T) (.call cntProg (.var 1))
        [unary1 (polySlot B_adv n), x] (unary1 (B_adv.eval n)) (n + 1 + Bc.eval n + 1) :=
      RunsInEnv.call (RunsInEnv.var (joinOracle A T) 1 [unary1 (polySlot B_adv n), x])
        (runsIn_polyBoundProg (joinOracle A T) B_adv x)
    let seq : Nat → Word := fun k => (adv n).take k
    let s := 16 * (polySlot B_adv n + 2 * B_adv.eval n + 20)
    have hiter := RunsInEnv.iter (O := joinOracle A T)
      (env := [unary1 (polySlot B_adv n), x]) (s := s) seq hcnt
      (RunsInEnv.const (joinOracle A T) [] _) (fun idx hidx => by
        rw [unary1_length] at hidx
        let e0 := [seq idx, unary1 idx, unary1 (polySlot B_adv n), x]
        have h2j := RunsInEnv.binOp .concat (RunsInEnv.var (joinOracle A T) 1 e0)
          (RunsInEnv.var (joinOracle A T) 1 e0)
        have hpos := RunsInEnv.binOp .concat (RunsInEnv.var (joinOracle A T) 2 e0) h2j
        have hpos_eq : evalBinOp .concat (unary1 (polySlot B_adv n))
            (evalBinOp .concat (unary1 idx) (unary1 idx)) =
            unary1 (polySlot B_adv n + 2 * idx) := by
          simp [evalBinOp, ← unary1_add]; congr 1; omega
        rw [show e0.getD 1 [] = unary1 idx from rfl,
          show e0.getD 2 [] = unary1 (polySlot B_adv n) from rfl, hpos_eq] at hpos
        let posW := unary1 (polySlot B_adv n + 2 * idx)
        let e1 := posW :: e0
        have hq1 := RunsInEnv.query (RunsInEnv.binOp .concat
          (RunsInEnv.const (joinOracle A T) [true] e1) (RunsInEnv.var (joinOracle A T) 0 e1))
        have hq1_val : joinOracle A T (evalBinOp .concat [true] posW) =
            decide (idx < (adv n).length) := by
          simp only [evalBinOp, List.singleton_append, joinOracle, T, posW]
          exact adviceToTally_present B_adv adv hadv n idx hidx
        rw [show e1.getD 0 [] = posW from rfl, hq1_val] at hq1
        by_cases hlt : idx < (adv n).length
        · have hpos1 := RunsInEnv.binOp .concat (RunsInEnv.var (joinOracle A T) 0 e1)
            (RunsInEnv.const (joinOracle A T) [true] e1)
          have hq2 := RunsInEnv.query (RunsInEnv.binOp .concat
            (RunsInEnv.const (joinOracle A T) [true] e1) hpos1)
          have hq2_val : joinOracle A T
              (evalBinOp .concat [true] (evalBinOp .concat posW [true])) =
              (adv n).getD idx false := by
            have hpeq : evalBinOp .concat posW [true] = unary1 (polySlot B_adv n + 2 * idx + 1) :=
              (unary1_add (polySlot B_adv n + 2 * idx) 1).symm
            simp only [evalBinOp, List.singleton_append, joinOracle, T]
            rw [show posW ++ [true] = unary1 (polySlot B_adv n + 2 * idx + 1) from hpeq]
            exact adviceToTally_bit B_adv adv hadv n idx hlt
          rw [show e1.getD 0 [] = posW from rfl, hq2_val] at hq2
          have hcat := RunsInEnv.binOp .concat (RunsInEnv.var (joinOracle A T) 1 e1) hq2
          have htake : evalBinOp .concat (seq idx) [(adv n).getD idx false] = seq (idx + 1) := by
            simp only [evalBinOp, seq, List.take_add_one, List.getElem?_eq_getElem hlt,
              Option.toList_some, List.getD_eq_getElem?_getD, Option.getD_some]
          rw [show e1.getD 1 [] = seq idx from rfl, htake] at hcat
          have hlet := RunsInEnv.letIn hpos
            (RunsInEnv.ifBit_true (f := .var 1) hq1 (by simp [hlt]) hcat)
          refine RunsInEnv.mono hlet ?_
          have hseql : (seq idx).length ≤ B_adv.eval n := by
            have := hadv n; simp only [seq, List.length_take]; omega
          simp only [posW, unary1_length, evalBinOp, List.length_append, List.length_singleton, s] at *
          omega
        · have hvar1 := RunsInEnv.var (joinOracle A T) 1 e1
          have htake : seq idx = seq (idx + 1) := by
            simp only [seq, List.take_of_length_le (by omega : (adv n).length ≤ idx),
              List.take_of_length_le (by omega : (adv n).length ≤ idx + 1)]
          rw [show e1.getD 1 [] = seq idx from rfl, htake] at hvar1
          have hlet := RunsInEnv.letIn hpos
            (RunsInEnv.ifBit_false
              (t := .binOp .concat (.var 1)
                (.query (.binOp .concat (.const [true]) (.binOp .concat (.var 0) (.const [true])))))
              hq1 (by simp [hlt]) hvar1)
          refine RunsInEnv.mono hlet ?_
          have hseql : (seq idx).length ≤ B_adv.eval n := by
            have := hadv n; simp only [seq, List.length_take]; omega
          have hseql1 : (seq (idx + 1)).length ≤ B_adv.eval n := by
            have := hadv n; simp only [seq, List.length_take]; omega
          simp only [posW, unary1_length, evalBinOp, List.length_append, List.length_singleton, s] at *
          omega)
    have hfin : seq (B_adv.eval n) = adv n := List.take_of_length_le (hadv n)
    rw [unary1_length, hfin] at hiter
    refine RunsIn.mono (RunsInEnv.letIn hbase hiter) ?_
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos _
    have hpow2 : (n + 1) ^ dM * (n + 1) ^ dM = (n + 1) ^ (2 * dM) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h1le : 1 ≤ (n + 1) ^ dM := Nat.one_le_pow _ _ hn1
    have hM_ge : (n + 1) ^ dM ≤ (n + 1) ^ (2 * dM) := Nat.pow_le_pow_right hn1 (by omega)
    have h1le2 : 1 ≤ (n + 1) ^ (2 * dM) := Nat.one_le_pow _ _ hn1
    have hpow_1 : n + 1 ≤ (n + 1) ^ dM := by
      simpa using Nat.pow_le_pow_right hn1 (le_trans (Nat.succ_pos _) (le_max_right _ _))
    have hBb : Bb.eval n ≤ C * (n + 1) ^ dM := Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right hn1 (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hBc : Bc.eval n ≤ C * (n + 1) ^ dM := Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right hn1 (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hBa : B_adv.eval n ≤ C * (n + 1) ^ dM := Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right hn1 (le_trans (Nat.le_succ _) (le_max_right _ _)))
    have hslot : polySlot B_adv n ≤ C * (n + 1) ^ dM := by
      unfold polySlot; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hn1 (le_max_right _ _))
    have hs_le : s + 1 ≤ 58 * C * (n + 1) ^ dM := by
      have hC40 : 40 ≤ C := by omega
      simp only [s]; nlinarith
    have hmul : B_adv.eval n * (s + 1) ≤ 58 * C * C * (n + 1) ^ (2 * dM) := by
      calc B_adv.eval n * (s + 1) ≤ C * (n + 1) ^ dM * (58 * C * (n + 1) ^ dM) :=
            Nat.mul_le_mul hBa hs_le
        _ = 58 * C * C * ((n + 1) ^ dM * (n + 1) ^ dM) := by ring
        _ = 58 * C * C * (n + 1) ^ (2 * dM) := by rw [hpow2]
    have hC1 : C ≤ C * C := by nlinarith
    have hC_ge : 40 ≤ C := by omega
    have hBb2 : Bb.eval n ≤ C * C * (n + 1) ^ (2 * dM) :=
      Nat.le_trans hBb (Nat.mul_le_mul hC1 hM_ge)
    have hBc2 : Bc.eval n ≤ C * C * (n + 1) ^ (2 * dM) :=
      Nat.le_trans hBc (Nat.mul_le_mul hC1 hM_ge)
    have hn2 : n + 1 ≤ C * C * (n + 1) ^ (2 * dM) := by nlinarith
    simp only [List.length_nil]
    change Bb.eval n + (n + 1 + Bc.eval n + 1 + (0 + 1) + B_adv.eval n * (s + 1) + 1) + 1 ≤
      (64 * C * C + 100) * (n + 1) ^ (2 * dM)
    nlinarith
  obtain ⟨B_rec, hBrec⟩ := hrec
  let B_sub_k : PolyBound := ⟨4 * (B_t.coeff + 2), B_t.deg⟩
  let B_full : PolyBound :=
    (B_rec.add (B_adv.add ⟨4, 1⟩)).add (B_t.mul (B_sub_k.add (PolyBound.const 10)))
  refine ⟨fullProg, ⟨B_full.coeff + 50, max B_full.deg 1⟩, fun x => ?_⟩
  obtain ⟨rem, hrem⟩ := hp x
  have hF_lift : ∀ q : Word, q.length < B_t.eval x.length →
      RunsIn (joinOracle A T) (.query (.binOp .concat (.const [false]) (.var 0))) q [A q]
        (3 * B_t.eval x.length + 10) := fun q hq => by
    have h2 := RunsInEnv.query (RunsInEnv.binOp .concat
      (RunsInEnv.const (joinOracle A T) [false] [q]) (RunsInEnv.var (joinOracle A T) 0 [q]))
    simp only [List.getD_cons_zero, evalBinOp, List.singleton_append, joinOracle,
      List.length_cons, List.length_nil] at h2
    exact RunsIn.mono h2 (by omega)
  obtain ⟨rem', _, hpLift⟩ := im89_oracle_substitution (joinOracle A T) A
    (.query (.binOp .concat (.const [false]) (.var 0))) (B_t.eval x.length)
    (3 * B_t.eval x.length + 10) hF_lift (B_t.eval x.length) p
    [pairWord x (adv x.length)] [L x] rem (Nat.le_refl _) hrem
  have harg := RunsInEnv.binOp .pair (RunsInEnv.var (joinOracle A T) 0 [x]) (hBrec x)
  refine RunsIn.mono (RunsInEnv.call harg ⟨rem', hpLift⟩) ?_
  have h1 := B_rec.eval_add_ge (B_adv.add ⟨4, 1⟩) x.length
  have h2 := B_adv.eval_add_ge ⟨4, 1⟩ x.length
  have h3 := B_sub_k.eval_add_ge (PolyBound.const 10) x.length
  have h4 := B_t.eval_mul_eq (B_sub_k.add (PolyBound.const 10)) x.length
  have h5 := (B_rec.add (B_adv.add ⟨4, 1⟩)).eval_add_ge
    (B_t.mul (B_sub_k.add (PolyBound.const 10))) x.length
  have hadv_x := hadv x.length
  have hBk : 3 * B_t.eval x.length + 10 + 3 ≤ (B_sub_k.add (PolyBound.const 10)).eval x.length := by
    have hsk : 3 * B_t.eval x.length + 3 ≤ B_sub_k.eval x.length := by
      unfold B_sub_k PolyBound.eval; dsimp only
      have := Nat.one_le_pow B_t.deg (x.length + 1) (Nat.succ_pos _); nlinarith
    have h10 : (PolyBound.const 10).eval x.length = 10 := by simp [PolyBound.const, PolyBound.eval]
    omega
  have hmul_bt : B_t.eval x.length * (3 * B_t.eval x.length + 10 + 3) ≤
      (B_t.mul (B_sub_k.add (PolyBound.const 10))).eval x.length := by
    rw [h4]; exact Nat.mul_le_mul_left _ hBk
  have h4x : 4 * (x.length + 1) = (⟨4, 1⟩ : PolyBound).eval x.length := by simp [PolyBound.eval]
  have hfull_le : B_full.eval x.length + 50 ≤
      (⟨B_full.coeff + 50, max B_full.deg 1⟩ : PolyBound).eval x.length := by
    unfold PolyBound.eval; dsimp only
    have := Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_left B_full.deg 1)
    have := Nat.one_le_pow (max B_full.deg 1) (x.length + 1) (Nat.succ_pos _); nlinarith
  have hpair_ge : (B_rec.eval x.length + (B_adv.eval x.length + 4 * (x.length + 1))) +
      B_t.eval x.length * (3 * B_t.eval x.length + 10 + 3) ≤ B_full.eval x.length := by
    change _ ≤ ((B_rec.add (B_adv.add ⟨4, 1⟩)).add (B_t.mul (B_sub_k.add (PolyBound.const 10)))).eval
      x.length
    omega
  simp only [List.getD_cons_zero] at *; omega

/-- **Immerman–Mahaney Relativized Transfer Engine (`im89_relativize_relativized_transfer`):**
Unites two-stage `TwoOracleWordProg` compilation into `joinOracle A S`, polynomial-time oracle
substitution (`InPRel B O' → InPRel O' L → InPRel B L`), and the exact relativized advice
characterization `P^A/poly = ⋃_{S sparse} P^{A ⊕ S} = ⋃_{T tally} P^{A ⊕ T}` for every base
oracle `A`. -/
theorem im89_relativize_relativized_transfer (A : Oracle) :
    (∀ (S : Oracle) (p : TwoOracleWordProg) (x v : Word) (t : Nat),
      TwoRunsIn A S p x v t → RunsIn (joinOracle A S) (compileTwoToJoin p) x v (t * 6)) ∧
    (∀ (O' L : Oracle), InPRel A O' → InPRel O' L → InPRel A L) ∧
    (∀ L : Lang,
      (InPPolyRel A L ↔ ∃ S : Oracle, IsSparse S ∧ InPRel (joinOracle A S) L) ∧
      (InPPolyRel A L ↔ ∃ T : Oracle, IsTally T ∧ InPRel (joinOracle A T) L)) := by
  refine ⟨fun S p x v t ⟨rem, hrem⟩ => ?_, fun O' L hO' hL => inPRel_oracle_subst hO' hL,
    fun L => ?_⟩
  · obtain ⟨_, rem', _, h⟩ := compileTwoToJoin_sound A S t p [x] v rem hrem
    exact ⟨rem', h⟩
  · refine ⟨⟨fun h => ?_, fun ⟨S, hS, hL⟩ => inPRel_joinSparse_imp_inPPolyRel hS hL⟩,
      ⟨fun h => inPPolyRel_imp_exists_tally_join h,
        fun ⟨T, hT, hL⟩ => inPRel_joinSparse_imp_inPPolyRel (isTally_to_isSparse hT) hL⟩⟩
    obtain ⟨T, hT, hL⟩ := inPPolyRel_imp_exists_tally_join h
    exact ⟨T, isTally_to_isSparse hT, hL⟩

end PNP.IM89

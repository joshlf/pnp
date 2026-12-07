/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OracleCircuit
import PNP.OracleComplexityClasses
import PNP.ConstructiveKarpLipton
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Sparse Oracles, Polynomial Advice, and Relativized Low/High Hierarchies (BBS 1986 Core)

This module lays the concrete computational foundation for Balcázar, Book, and Schöning,
*"Sparse Sets, Lowness and Highness"*, *SIAM Journal on Computing* **15**(3):739–747 (1986),
`doi:10.1137/0215053`, and Schöning's (1983) low and high hierarchies within `NP`:

1. **Sparse Sets, Tally Sets, and Closure Properties (Section 1):**
   Defines polynomial sparsity (`IsSparse S`: `∃ c d, ∀ n, |S ∩ {0,1}^n| ≤ c * n^d + c`),
   tally sets (`IsTally T`), finite sets (`IsFiniteSet S`), union and marked oracle join
   (`oracleJoin`), proving `isTally_to_isSparse`, `isFinite_to_isSparse`, union/join/subset
   closure, and the cumulative census bound `censusUpTo_le_poly`.
2. **Exact Sparse-Table Codec & Advice-to-Oracle Encoding (Sections 2–3):**
   Constructs a self-delimiting word-list codec (`encodeWordList` / `decodeWordList`),
   polynomial-length sparse table encoding (`encodeSparseTable S m`, `encode_len_poly`,
   `decodeSparse_iff`), and the linear-sparsity advice-to-oracle map
   (`adviceToSparseOracle a`, `isSparse_adviceToSparseOracle`, exact recovery).
3. **Concrete Uniform Polynomial-Time Oracle Programs (Section 4):**
   Defines a concrete, countable, uniform inductive syntax (`OracleWordOp`, `OracleBoolOp`)
   with explicit step counters (`stepsW`, `stepsB`), query traces (`queriesW`, `queriesB`),
   automatic syntactic polynomial bounds on output length, runtime, and query length
   (`poly_bounds_W_and_B`), oracle-agreement locality (`evalB_congr_of_agree_upto`), and
   environment-passing oracle substitution (`substW`, `substB`, `evalB_substB`).
4. **Relativized Polynomial Hierarchy & Advice Equivalence (Section 5):**
   Builds `OracleAltMachine`, `InSigmaP`, `InPiP`, `InDeltaP`, `InPH`, and `InSigmaPAdvice`
   (`Σ_k^P/poly`), proving monotonicity (`inSigmaP_mono`), complementation
   (`inPiP_iff_complement_inSigmaP`), exact prefix-splitting (`inSigmaP_succ_iff`),
   Boolean and composition closures, `Σ_k^P(S) ⊆ Σ_k^P/poly` for every sparse `S`
   (`inSigmaP_sparse_subset_advice`), and conversely that every `Σ_k^P/poly` language
   (and every polynomial advice family) is captured by a sparse oracle
   (`inSigmaPAdvice_exists_sparse_oracle`).
5. **Low, Generalized Low, Extended Low, and High Hierarchies (Section 6):**
   Defines `InLow` (`L_k`), `InGenLow` (`GL_k`), `InExtLow` (`EL_k`), and `InHigh` (`H_k`),
   establishing level monotonicity (`inLow_mono`, `inGenLow_mono`, `inExtLow_mono`,
   `inHigh_mono`) and oracle-join transfer lemmas.
-/

set_option autoImplicit false

namespace PNP.BBS86

open PNP.OracleCircuit (Word unary parseUnary unary_length parseUnary_append parseUnary_sound)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord
  unpairWord_sound unpairWord_eq_some_iff pairWord_injective)
open PNP.ConstructiveKarpLipton (emptyOracle wordsOfLen wordsOfLen_length mem_wordsOfLen_iff
  wordsOfLen_nodup wordsUpTo mem_wordsUpTo_iff wordsUpTo_length_succ)

/-! ## Section 1: Sparse Sets, Tally Sets, and Closure Properties -/

/-- The list of all binary words of exact length `n` accepted by oracle `S`. -/
def sliceWords (S : Word → Bool) (n : Nat) : List Word :=
  (wordsOfLen n).filter fun w => S w

/-- Number of strings in `S` of exact length `n`: `|S ∩ {0,1}^n|`. -/
def censusAt (S : Word → Bool) (n : Nat) : Nat :=
  (sliceWords S n).length

/-- Number of strings in `S` of length at most `m`: `|S ∩ {0,1}^{≤ m}|`. -/
def censusUpTo (S : Word → Bool) (m : Nat) : Nat :=
  ((wordsUpTo m).filter fun w => S w).length

/-- A language `S : Word → Bool` is **sparse** iff its per-length census is polynomially
bounded: `∃ c d, ∀ n, |S ∩ {0,1}^n| ≤ c * n ^ d + c`. -/
def IsSparse (S : Word → Bool) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, censusAt S n ≤ c * n ^ d + c

/-- A language `T : Word → Bool` is **tally** iff every accepted word consists solely of
`true` bits (`T ⊆ {1}^*`). -/
def IsTally (T : Word → Bool) : Prop :=
  ∀ w : Word, T w = true → w.all (· == true) = true

/-- A language `S : Word → Bool` is **finite** iff all accepted words lie in some finite list. -/
def IsFiniteSet (S : Word → Bool) : Prop :=
  ∃ L : List Word, ∀ w : Word, S w = true → w ∈ L

/-- Pointwise union `S₁ ∪ S₂` of two Boolean languages. -/
def oracleUnion (S₁ S₂ : Word → Bool) : Word → Bool :=
  fun w => S₁ w || S₂ w

/-- Disjoint marked join `A ⊕ B`: `false :: w ↦ A w`, `true :: w ↦ B w`, `[] ↦ false`. -/
def oracleJoin (A B : Word → Bool) : Word → Bool
  | [] => false
  | false :: w => A w
  | true :: w => B w

/-- `wordsUpTo m` contains no duplicate words. -/
theorem wordsUpTo_nodup (m : Nat) : (wordsUpTo m).Nodup := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [wordsUpTo, List.nodup_append]
    refine ⟨ih, wordsOfLen_nodup (m + 1), ?_⟩
    intro u hu v hv heq
    subst heq
    have h1 := (mem_wordsUpTo_iff m u).mp hu
    have h2 := (mem_wordsOfLen_iff (m + 1) u).mp hv
    omega

/-- A word `w` with all bits `true` equals `List.replicate w.length true`. -/
theorem eq_replicate_true_of_all_true :
    ∀ {w : Word}, w.all (· == true) = true → w = List.replicate w.length true
  | [], _ => rfl
  | b :: bs, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hbs⟩
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (List.cons true) (eq_replicate_true_of_all_true hbs)

/-- Every word in `List.replicate n true` is `true`. -/
@[simp] theorem all_true_replicate (n : Nat) :
    (List.replicate n true).all (· == true) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ]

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
    simp only [List.length_cons, List.length_append] at hle ⊢
    omega

/-- Every tally language has at most one string of each length `n`. -/
theorem censusAt_tally_le_one {T : Word → Bool} (hT : IsTally T) (n : Nat) :
    censusAt T n ≤ 1 := by
  have hnd : (sliceWords T n).Nodup := (wordsOfLen_nodup n).filter _
  have hsub : ∀ w ∈ sliceWords T n, w ∈ [List.replicate n true] := by
    intro w hw
    simp only [sliceWords, List.mem_filter, mem_wordsOfLen_iff] at hw
    rcases hw with ⟨hlen, hTw⟩
    rw [List.mem_singleton, ← hlen]
    exact eq_replicate_true_of_all_true (hT w hTw)
  exact nodup_length_le_of_subset hnd hsub

/-- Every tally language is sparse (with explicit witness `c = 1, d = 0`). -/
theorem isTally_to_isSparse {T : Word → Bool} (hT : IsTally T) : IsSparse T := by
  refine ⟨1, 0, fun n => ?_⟩
  have h1 := censusAt_tally_le_one hT n
  omega

/-- Every finite language is sparse (with degree `d = 0`). -/
theorem isFinite_to_isSparse {S : Word → Bool} (hF : IsFiniteSet S) : IsSparse S := by
  obtain ⟨L, hL⟩ := hF
  refine ⟨L.length, 0, fun n => ?_⟩
  have hnd : (sliceWords S n).Nodup := (wordsOfLen_nodup n).filter _
  have hsub : ∀ w ∈ sliceWords S n, w ∈ L := by
    intro w hw
    simp only [sliceWords, List.mem_filter] at hw
    exact hL w hw.2
  have hle := nodup_length_le_of_subset hnd hsub
  simp only [censusAt, Nat.pow_zero, Nat.mul_one]
  omega

/-- The empty oracle `emptyOracle` is sparse. -/
theorem isSparse_emptyOracle : IsSparse emptyOracle := by
  refine ⟨0, 0, fun n => ?_⟩
  simp [censusAt, sliceWords, emptyOracle]

/-- Any subset of a sparse language is sparse. -/
theorem isSparse_subset {S₁ S₂ : Word → Bool}
    (hsub : ∀ w, S₁ w = true → S₂ w = true) (hS₂ : IsSparse S₂) : IsSparse S₁ := by
  obtain ⟨c, d, hbound⟩ := hS₂
  refine ⟨c, d, fun n => Nat.le_trans ?_ (hbound n)⟩
  have hnd : (sliceWords S₁ n).Nodup := (wordsOfLen_nodup n).filter _
  refine nodup_length_le_of_subset hnd fun w hw => ?_
  simp only [sliceWords, List.mem_filter] at hw ⊢
  exact ⟨hw.1, hsub w hw.2⟩

private theorem filter_or_length_le {α : Type} (p q : α → Bool) :
    ∀ xs : List α, (xs.filter fun x => p x || q x).length ≤
      (xs.filter p).length + (xs.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := filter_or_length_le p q xs
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

/-- Sparse sets are closed under union. -/
theorem isSparse_union {S₁ S₂ : Word → Bool} (h₁ : IsSparse S₁) (h₂ : IsSparse S₂) :
    IsSparse (oracleUnion S₁ S₂) := by
  obtain ⟨c₁, d₁, hb₁⟩ := h₁
  obtain ⟨c₂, d₂, hb₂⟩ := h₂
  refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
  have hle := filter_or_length_le S₁ S₂ (wordsOfLen n)
  have h1 := hb₁ n
  have h2 := hb₂ n
  cases n with
  | zero =>
    have hle0 : censusAt (oracleUnion S₁ S₂) 0 ≤ censusAt S₁ 0 + censusAt S₂ 0 :=
      filter_or_length_le S₁ S₂ (wordsOfLen 0)
    have hle1 : censusAt (oracleUnion S₁ S₂) 0 ≤ 1 := by
      unfold censusAt sliceWords wordsOfLen
      cases h : oracleUnion S₁ S₂ [] <;> simp [h]
    have h01 : censusAt S₁ 0 ≤ c₁ * 0 ^ d₁ + c₁ := hb₁ 0
    have h02 : censusAt S₂ 0 ≤ c₂ * 0 ^ d₂ + c₂ := hb₂ 0
    by_cases hc : c₁ + c₂ = 0
    · have hc1 : c₁ = 0 := by omega
      have hc2 : c₂ = 0 := by omega
      subst hc1; subst hc2
      simp only [Nat.zero_mul, Nat.zero_add] at h01 h02 ⊢
      omega
    · omega
  | succ k =>
    have hle' : censusAt (oracleUnion S₁ S₂) (k + 1) ≤
        censusAt S₁ (k + 1) + censusAt S₂ (k + 1) := hle
    have hpos : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hp1 : (k + 1) ^ d₁ ≤ (k + 1) ^ max d₁ d₂ := Nat.pow_le_pow_right hpos (le_max_left d₁ d₂)
    have hp2 : (k + 1) ^ d₂ ≤ (k + 1) ^ max d₁ d₂ := Nat.pow_le_pow_right hpos (le_max_right d₁ d₂)
    have hmul1 : c₁ * (k + 1) ^ d₁ ≤ c₁ * (k + 1) ^ max d₁ d₂ := Nat.mul_le_mul_left c₁ hp1
    have hmul2 : c₂ * (k + 1) ^ d₂ ≤ c₂ * (k + 1) ^ max d₁ d₂ := Nat.mul_le_mul_left c₂ hp2
    have hdist : (c₁ + c₂) * (k + 1) ^ max d₁ d₂ =
        c₁ * (k + 1) ^ max d₁ d₂ + c₂ * (k + 1) ^ max d₁ d₂ := Nat.add_mul ..
    omega

/-- Exact slice census of `oracleJoin A B` at length `n + 1`: `censusAt A n + censusAt B n`. -/
theorem censusAt_oracleJoin_succ (A B : Word → Bool) (n : Nat) :
    censusAt (oracleJoin A B) (n + 1) = censusAt A n + censusAt B n := by
  simp only [censusAt, sliceWords, wordsOfLen, List.filter_append, List.length_append,
    List.filter_map, List.length_map]
  rfl

/-- Sparse sets are closed under marked disjoint join `oracleJoin`. -/
theorem isSparse_oracleJoin {S₁ S₂ : Word → Bool} (h₁ : IsSparse S₁) (h₂ : IsSparse S₂) :
    IsSparse (oracleJoin S₁ S₂) := by
  obtain ⟨c₁, d₁, hb₁⟩ := h₁
  obtain ⟨c₂, d₂, hb₂⟩ := h₂
  refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
  cases n with
  | zero =>
    simp [censusAt, sliceWords, wordsOfLen, oracleJoin]
  | succ k =>
    rw [censusAt_oracleJoin_succ]
    have h1 := hb₁ k
    have h2 := hb₂ k
    have hpos : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hk1 : k ^ d₁ ≤ (k + 1) ^ max d₁ d₂ :=
      Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ k) d₁)
        (Nat.pow_le_pow_right hpos (le_max_left d₁ d₂))
    have hk2 : k ^ d₂ ≤ (k + 1) ^ max d₁ d₂ :=
      Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ k) d₂)
        (Nat.pow_le_pow_right hpos (le_max_right d₁ d₂))
    have hm1 := Nat.mul_le_mul_left c₁ hk1
    have hm2 := Nat.mul_le_mul_left c₂ hk2
    have hdist : (c₁ + c₂) * (k + 1) ^ max d₁ d₂ =
        c₁ * (k + 1) ^ max d₁ d₂ + c₂ * (k + 1) ^ max d₁ d₂ := Nat.add_mul ..
    omega

/-- Recurrence for cumulative census: `censusUpTo S (m + 1) = censusUpTo S m + censusAt S (m + 1)`. -/
theorem censusUpTo_succ (S : Word → Bool) (m : Nat) :
    censusUpTo S (m + 1) = censusUpTo S m + censusAt S (m + 1) := by
  simp [censusUpTo, censusAt, sliceWords, wordsUpTo, List.filter_append, List.length_append]

/-- Cumulative census of a sparse set up to length `m` is bounded by `(m + 1) * (c * m^d + c)`. -/
theorem censusUpTo_le_poly {S : Word → Bool} {c d : Nat}
    (hS : ∀ n, censusAt S n ≤ c * n ^ d + c) (m : Nat) :
    censusUpTo S m ≤ (m + 1) * (c * m ^ d + c) := by
  induction m with
  | zero =>
    have h0 := hS 0
    simpa [censusUpTo, censusAt, sliceWords, wordsUpTo, wordsOfLen] using h0
  | succ m ih =>
    rw [censusUpTo_succ]
    have hmono : m ^ d ≤ (m + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ m) d
    have hih : censusUpTo S m ≤ (m + 1) * (c * (m + 1) ^ d + c) :=
      Nat.le_trans ih (Nat.mul_le_mul_left (m + 1)
        (Nat.add_le_add_right (Nat.mul_le_mul_left c hmono) c))
    have hlast := hS (m + 1)
    have hstep : (m + 1 + 1) * (c * (m + 1) ^ d + c) =
        (m + 1) * (c * (m + 1) ^ d + c) + (c * (m + 1) ^ d + c) := by ring
    omega

/-! ## Section 2: Self-Delimiting Word-List Codec and Sparse Table Encoding -/

/-- Self-delimiting binary encoding of a list of words via iterated `pairWord`. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- Fuel-bounded decoder for `encodeWordList`. -/
def decodeWordListFuel : Nat → Word → List Word
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, b :: bs =>
    match unpairWord (b :: bs) with
    | some (w, rest) => w :: decodeWordListFuel fuel rest
    | none => []

/-- Exact inverse decoder for `encodeWordList`. -/
def decodeWordList (xs : Word) : List Word :=
  decodeWordListFuel xs.length xs

private theorem decodeWordListFuel_eq_of_le :
    ∀ (f₁ f₂ : Nat) (xs : Word), xs.length ≤ f₁ → xs.length ≤ f₂ →
      decodeWordListFuel f₁ xs = decodeWordListFuel f₂ xs
  | 0, _, xs, h1, _ => by
    cases xs with
    | nil => cases ‹Nat› <;> rfl
    | cons _ _ => simp at h1
  | _ + 1, 0, xs, _, h2 => by
    cases xs with
    | nil => rfl
    | cons _ _ => simp at h2
  | f₁ + 1, f₂ + 1, [], _, _ => rfl
  | f₁ + 1, f₂ + 1, b :: bs, h1, h2 => by
    simp only [decodeWordListFuel]
    cases hup : unpairWord (b :: bs) with
    | none => rfl
    | some p =>
      rcases p with ⟨w, rest⟩
      have hlen := congrArg List.length (unpairWord_sound hup)
      rw [pairWord_length] at hlen
      simp only [List.length_cons] at h1 h2 hlen
      exact congrArg (List.cons w)
        (decodeWordListFuel_eq_of_le f₁ f₂ rest (by omega) (by omega))

/-- `encodeWordList` is a monoid homomorphism on list concatenation. -/
theorem encodeWordList_append (ws₁ ws₂ : List Word) :
    encodeWordList (ws₁ ++ ws₂) = encodeWordList ws₁ ++ encodeWordList ws₂ := by
  induction ws₁ with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.cons_append, encodeWordList, pairWord, ih, List.append_assoc]

/-- Decoding a single `pairWord w rest` peels off `w` and recurses on `rest`. -/
@[simp] theorem decodeWordList_pairWord (w rest : Word) :
    decodeWordList (pairWord w rest) = w :: decodeWordList rest := by
  have hne : pairWord w rest ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [pairWord_length] at hlen; simp at hlen
  cases hxs : pairWord w rest with
  | nil => exact absurd hxs hne
  | cons b bs =>
    unfold decodeWordList
    have hup : unpairWord (b :: bs) = some (w, rest) := by
      rw [← hxs]; exact unpairWord_pairWord w rest
    have hlen : (b :: bs).length = 2 * w.length + rest.length + 1 := by
      rw [← hxs, pairWord_length]
    simp only [List.length_cons] at hlen ⊢
    rw [decodeWordListFuel, hup]
    exact congrArg (List.cons w)
      (decodeWordListFuel_eq_of_le bs.length rest.length rest (by omega) (Nat.le_refl _))

/-- Exact round-trip law: `decodeWordList (encodeWordList ws) = ws`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [encodeWordList, decodeWordList_pairWord, ih]

private theorem mem_decodeWordListFuel_length_lt :
    ∀ (fuel : Nat) (xs : Word) {w : Word},
      w ∈ decodeWordListFuel fuel xs → w.length < xs.length
  | 0, _, _, hw => by simp [decodeWordListFuel] at hw
  | _ + 1, [], _, hw => by simp [decodeWordListFuel] at hw
  | fuel + 1, b :: bs, w, hw => by
    simp only [decodeWordListFuel] at hw
    cases hup : unpairWord (b :: bs) with
    | none => simp [hup] at hw
    | some p =>
      rcases p with ⟨u, rest⟩
      simp only [hup, List.mem_cons] at hw
      have hlen := congrArg List.length (unpairWord_sound hup)
      rw [pairWord_length] at hlen
      rcases hw with rfl | hmem
      · omega
      · have ih := mem_decodeWordListFuel_length_lt fuel rest hmem
        omega

/-- Every decoded word has strictly smaller length than the encoded word list. -/
theorem mem_decodeWordList_length_lt (xs : Word) {w : Word}
    (hw : w ∈ decodeWordList xs) : w.length < xs.length :=
  mem_decodeWordListFuel_length_lt xs.length xs hw

private theorem decodeWordListFuel_length_le :
    ∀ (fuel : Nat) (xs : Word), (decodeWordListFuel fuel xs).length ≤ xs.length
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl 0
  | fuel + 1, b :: bs => by
    simp only [decodeWordListFuel]
    cases hup : unpairWord (b :: bs) with
    | none => exact Nat.zero_le _
    | some p =>
      rcases p with ⟨u, rest⟩
      have hlen := congrArg List.length (unpairWord_sound hup)
      rw [pairWord_length] at hlen
      have ih := decodeWordListFuel_length_le fuel rest
      simp only [List.length_cons] at hlen ⊢
      omega

/-- The number of decoded entries is at most the bit-length of the encoded word. -/
theorem decodeWordList_length_le (xs : Word) : (decodeWordList xs).length ≤ xs.length :=
  decodeWordListFuel_length_le xs.length xs

/-- Length bound on `encodeWordList ws` when every word in `ws` has length `≤ m`. -/
theorem encodeWordList_length_le (m : Nat) :
    ∀ (ws : List Word), (∀ w ∈ ws, w.length ≤ m) →
      (encodeWordList ws).length ≤ ws.length * (2 * m + 1)
  | [], _ => by simp [encodeWordList]
  | w :: ws, h => by
    have hw := h w (List.mem_cons_self ..)
    have hws := encodeWordList_length_le m ws fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [encodeWordList, pairWord_length, List.length_cons]
    have hmul : (ws.length + 1) * (2 * m + 1) = ws.length * (2 * m + 1) + (2 * m + 1) := by ring
    omega

/-- Explicit list of all strings in oracle `S` of length at most `m`. -/
def sparseTableList (S : Word → Bool) (m : Nat) : List Word :=
  (wordsUpTo m).filter fun w => S w

/-- Polynomial-size binary encoding of `S ∩ {0,1}^{≤ m}` as a single advice string. -/
def encodeSparseTable (S : Word → Bool) (m : Nat) : Word :=
  encodeWordList (sparseTableList S m)

/-- Decoding a sparse-table advice string back into its list of member words. -/
def decodeSparseTable (a : Word) : List Word :=
  decodeWordList a

/-- Exact membership decoding: for every `w` with `|w| ≤ m`, `w` lies in
`decodeSparseTable (encodeSparseTable S m)` iff `S w = true`. -/
theorem decodeSparse_iff (S : Word → Bool) {m : Nat} {w : Word} (hw : w.length ≤ m) :
    w ∈ decodeSparseTable (encodeSparseTable S m) ↔ S w = true := by
  simp only [decodeSparseTable, encodeSparseTable, decodeWordList_encodeWordList,
    sparseTableList, List.mem_filter, mem_wordsUpTo_iff, hw, true_and]

/-- Exact length bound for `encodeSparseTable S m` given a census bound on `S`. -/
theorem encodeSparseTable_length_le {S : Word → Bool} {c d : Nat}
    (hS : ∀ n, censusAt S n ≤ c * n ^ d + c) (m : Nat) :
    (encodeSparseTable S m).length ≤ (m + 1) * (c * m ^ d + c) * (2 * m + 1) := by
  have h1 : (encodeSparseTable S m).length ≤ (sparseTableList S m).length * (2 * m + 1) := by
    refine encodeWordList_length_le m (sparseTableList S m) fun w hw => ?_
    simp only [sparseTableList, List.mem_filter, mem_wordsUpTo_iff] at hw
    exact hw.1
  have h2 : (sparseTableList S m).length ≤ (m + 1) * (c * m ^ d + c) :=
    censusUpTo_le_poly hS m
  exact Nat.le_trans h1 (Nat.mul_le_mul_right (2 * m + 1) h2)

/-- Polynomial advice-length theorem (`encode_len_poly`): for every sparse oracle `S`,
`encodeSparseTable S m` has length bounded by a fixed polynomial `C * (m + 1) ^ D`. -/
theorem encode_len_poly {S : Word → Bool} (hS : IsSparse S) :
    ∃ C D : Nat, ∀ m : Nat, (encodeSparseTable S m).length ≤ C * (m + 1) ^ D := by
  obtain ⟨c, d, hb⟩ := hS
  refine ⟨4 * (c + 1), d + 2, fun m => ?_⟩
  have h1 := encodeSparseTable_length_le hb m
  have hpow : m ^ d ≤ (m + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ m) d
  have hcm2 : c * m ^ d + c ≤ 2 * (c + 1) * (m + 1) ^ d := by
    have h1p : 1 ≤ (m + 1) ^ d := Nat.one_le_pow d (m + 1) (Nat.succ_pos m)
    have hleft : c * m ^ d ≤ c * (m + 1) ^ d := Nat.mul_le_mul_left c hpow
    have hright : c ≤ c * (m + 1) ^ d := Nat.le_mul_of_pos_right c h1p
    nlinarith
  have h2m : 2 * m + 1 ≤ 2 * (m + 1) := by omega
  have hprod : (m + 1) * (c * m ^ d + c) * (2 * m + 1) ≤
      (m + 1) * (2 * (c + 1) * (m + 1) ^ d) * (2 * (m + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left (m + 1) hcm2) h2m
  have hrhs : (m + 1) * (2 * (c + 1) * (m + 1) ^ d) * (2 * (m + 1)) =
      4 * (c + 1) * (m + 1) ^ (d + 2) := by
    rw [pow_add, pow_two]
    ring
  omega

/-! ## Section 3: Encoding Arbitrary Advice Sequences into Sparse Oracles -/

/-- Safe index lookup helper avoiding parser precedence ambiguity on `(expr)[i]?`. -/
@[simp] def listAt? {α : Type} (xs : List α) (i : Nat) : Option α := xs[i]?

/-- Encodes any advice sequence `a : Nat → Word` into a sparse oracle `adviceToSparseOracle a`:
- `false :: pairWord (1^n) (1^i)` is accepted iff `i < (a n).length` (length indicator);
- `true :: pairWord (1^n) (1^i)` is accepted iff `(a n)[i]? = some true` (bit value). -/
def adviceToSparseOracle (a : Nat → Word) : Word → Bool
  | false :: rest =>
    match unpairWord rest with
    | some (u, v) =>
      if u.all (· == true) && v.all (· == true) then
        decide (v.length < (a u.length).length)
      else false
    | none => false
  | true :: rest =>
    match unpairWord rest with
    | some (u, v) =>
      if u.all (· == true) && v.all (· == true) then
        (listAt? (a u.length) v.length).getD false
      else false
    | none => false
  | [] => false

/-- Length-indicator query recovery for `adviceToSparseOracle a`. -/
@[simp] theorem adviceToSparseOracle_len_bit (a : Nat → Word) (n i : Nat) :
    adviceToSparseOracle a
      (false :: pairWord (List.replicate n true) (List.replicate i true)) =
      decide (i < (a n).length) := by
  simp [adviceToSparseOracle, unpairWord_pairWord]

/-- Bit-value query recovery for `adviceToSparseOracle a`. -/
@[simp] theorem adviceToSparseOracle_val_bit (a : Nat → Word) (n i : Nat) :
    adviceToSparseOracle a
      (true :: pairWord (List.replicate n true) (List.replicate i true)) =
      (listAt? (a n) i).getD false := by
  simp [adviceToSparseOracle, unpairWord_pairWord]

/-- For any advice sequence `a : Nat → Word`, `adviceToSparseOracle a` has at most `2 * L + 2`
strings of length `L`, hence is linearly sparse (`c = 2, d = 1`). -/
theorem isSparse_adviceToSparseOracle (a : Nat → Word) :
    IsSparse (adviceToSparseOracle a) := by
  refine ⟨2, 1, fun L => ?_⟩
  let cand (tag : Bool) : List Word :=
    (List.range (L + 1)).map fun n =>
      tag :: pairWord (List.replicate n true) (List.replicate (L - 2 - 2 * n) true)
  let pool : List Word := cand false ++ cand true
  have hpool_len : pool.length = 2 * L + 2 := by
    simp only [pool, cand, List.length_append, List.length_map, List.length_range]
    omega
  have hnd : (sliceWords (adviceToSparseOracle a) L).Nodup := (wordsOfLen_nodup L).filter _
  have hsub : ∀ w ∈ sliceWords (adviceToSparseOracle a) L, w ∈ pool := by
    intro w hw
    simp only [sliceWords, List.mem_filter, mem_wordsOfLen_iff] at hw
    rcases hw with ⟨hlen, hacc⟩
    cases w with
    | nil => simp [adviceToSparseOracle] at hacc
    | cons tag rest =>
      cases tag with
      | false =>
        simp only [adviceToSparseOracle] at hacc
        cases hup : unpairWord rest with
        | none => simp [hup] at hacc
        | some p =>
          rcases p with ⟨u, v⟩
          simp only [hup] at hacc
          split_ifs at hacc with hall
          rw [Bool.and_eq_true] at hall
          have hu := eq_replicate_true_of_all_true hall.1
          have hv := eq_replicate_true_of_all_true hall.2
          have hrest := unpairWord_sound hup
          have hL : 1 + (2 * u.length + v.length + 1) = L := by
            rw [← hlen, List.length_cons, hrest, pairWord_length]; omega
          have hn_lt : u.length < L + 1 := by omega
          have hvlen : v.length = L - 2 - 2 * u.length := by omega
          refine List.mem_append_left _ ?_
          simp only [cand, List.mem_map, List.mem_range]
          refine ⟨u.length, hn_lt, ?_⟩
          rw [hrest, ← hu, ← hvlen, ← hv]
      | true =>
        simp only [adviceToSparseOracle] at hacc
        cases hup : unpairWord rest with
        | none => simp [hup] at hacc
        | some p =>
          rcases p with ⟨u, v⟩
          simp only [hup] at hacc
          split_ifs at hacc with hall
          rw [Bool.and_eq_true] at hall
          have hu := eq_replicate_true_of_all_true hall.1
          have hv := eq_replicate_true_of_all_true hall.2
          have hrest := unpairWord_sound hup
          have hL : 1 + (2 * u.length + v.length + 1) = L := by
            rw [← hlen, List.length_cons, hrest, pairWord_length]; omega
          have hn_lt : u.length < L + 1 := by omega
          have hvlen : v.length = L - 2 - 2 * u.length := by omega
          refine List.mem_append_right _ ?_
          simp only [cand, List.mem_map, List.mem_range]
          refine ⟨u.length, hn_lt, ?_⟩
          rw [hrest, ← hu, ← hvlen, ← hv]
  have hle := nodup_length_le_of_subset hnd hsub
  rw [hpool_len] at hle
  simpa [censusAt, Nat.pow_one] using hle

/-- Reconstructs an advice string of length `≤ bound` from an oracle via `filterMap` over
indices `0 .. bound - 1`. -/
def recoverAdviceFromOracle (A : Word → Bool) (n bound : Nat) : Word :=
  (List.range bound).filterMap fun i =>
    if A (false :: pairWord (List.replicate n true) (List.replicate i true)) then
      some (A (true :: pairWord (List.replicate n true) (List.replicate i true)))
    else none

private theorem filterMap_range_getElem (xs : Word) :
    ∀ (bound : Nat), xs.length ≤ bound →
      (List.range bound).filterMap (fun i =>
        if decide (i < xs.length) then some (xs[i]?.getD false) else none) = xs := by
  intro bound hle
  have hsplit : List.range bound = List.range xs.length ++
      (List.range (bound - xs.length)).map (· + xs.length) := by
    have : bound = xs.length + (bound - xs.length) := (Nat.add_sub_of_le hle).symm
    conv_lhs => rw [this]
    rw [List.range_add]
    congr 1
    exact List.map_congr_left fun k _ => Nat.add_comm _ _
  rw [hsplit, List.filterMap_append]
  have htail : ((List.range (bound - xs.length)).map (· + xs.length)).filterMap
      (fun i => if decide (i < xs.length) then some (xs[i]?.getD false) else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    rcases hi with ⟨k, _, rfl⟩
    have hnot : ¬ (k + xs.length < xs.length) := by omega
    simp [hnot]
  rw [htail, List.append_nil]
  clear hsplit htail hle bound
  have hgen : ∀ (k : Nat), k ≤ xs.length →
      (List.range k).filterMap (fun i =>
        if decide (i < xs.length) then some (xs[i]?.getD false) else none) = xs.take k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < xs.length := by omega
      rw [List.range_succ, List.filterMap_append, ih (by omega)]
      simp only [List.filterMap_cons, List.filterMap_nil, hklt, decide_true, ↓reduceIte,
        List.getElem?_eq_getElem hklt, Option.getD_some]
      exact (List.take_succ_eq_append_getElem hklt).symm
  simpa using hgen xs.length (Nat.le_refl _)

/-- Exact advice recovery: whenever `(a n).length ≤ bound`, `recoverAdviceFromOracle`
recovers `a n` bit-for-bit from `adviceToSparseOracle a`. -/
theorem recoverAdviceFromOracle_eq (a : Nat → Word) {n bound : Nat}
    (hle : (a n).length ≤ bound) :
    recoverAdviceFromOracle (adviceToSparseOracle a) n bound = a n := by
  unfold recoverAdviceFromOracle
  simp only [adviceToSparseOracle_len_bit, adviceToSparseOracle_val_bit]
  exact filterMap_range_getElem (a n) bound hle

/-! ## Section 4: Concrete Uniform Polynomial-Time Oracle Programs -/

mutual
  /-- Concrete finite-syntax polynomial-time word-to-word oracle programs.
  Every program has syntactically provable polynomial bounds on output length,
  step count, and maximum oracle query length. -/
  inductive OracleWordOp : Type where
    -- Identity map `x ↦ x`.
    | id : OracleWordOp
    -- Constant word `x ↦ w`.
    | const : Word → OracleWordOp
    -- Prepend a fixed bit `b :: e(x)`.
    | cons : Bool → OracleWordOp → OracleWordOp
    -- Drop the leading bit `(e(x)).tail`.
    | tail : OracleWordOp → OracleWordOp
    -- Word concatenation `e₁(x) ++ e₂(x)`.
    | append : OracleWordOp → OracleWordOp → OracleWordOp
    -- Self-delimiting pairing `pairWord (e₁ x) (e₂ x)`.
    | pair : OracleWordOp → OracleWordOp → OracleWordOp
    -- First projection of `unpairWord (e x)` (defaulting to `[]`).
    | fst : OracleWordOp → OracleWordOp
    -- Second projection of `unpairWord (e x)` (defaulting to `[]`).
    | snd : OracleWordOp → OracleWordOp
    -- Truncate `e(x)` to length `|(eBound x)|`: `(e x).take (eBound x).length`.
    | takeLen : OracleWordOp → OracleWordOp → OracleWordOp
    -- Unary polynomial padding `1^{c * (|e(x)| + 1)^d}`.
    | polyPad : Nat → Nat → OracleWordOp → OracleWordOp
    -- Conditional branch `if b(x) then e₁(x) else e₂(x)`.
    | ite : OracleBoolOp → OracleWordOp → OracleWordOp → OracleWordOp
    -- Program composition `e₁(e₂(x))`.
    | comp : OracleWordOp → OracleWordOp → OracleWordOp
    -- Bounded index scan collecting `pBit(x, 1^i)` for all `i < |eBound(x)|` passing `pKeep(x, 1^i)`.
    | filterBits : OracleWordOp → OracleBoolOp → OracleBoolOp → OracleWordOp
    -- Return the `|eIdx(x)|`-th word of `decodeWordList (eTable x)` (defaulting to `[]`).
    | nthEntry : OracleWordOp → OracleWordOp → OracleWordOp
    -- Unary count `1^{|(decodeWordList (e x)).length|}` of entries in an encoded list.
    | listLen : OracleWordOp → OracleWordOp
    deriving DecidableEq

  /-- Concrete finite-syntax polynomial-time Boolean oracle predicates. -/
  inductive OracleBoolOp : Type where
    -- Constant Boolean predicate.
    | const : Bool → OracleBoolOp
    -- Exact word equality `e₁(x) == e₂(x)`.
    | eq : OracleWordOp → OracleWordOp → OracleBoolOp
    -- Word-length comparison `|e₁(x)| ≤ |e₂(x)|`.
    | leLen : OracleWordOp → OracleWordOp → OracleBoolOp
    -- Tally check `(e x).all (· == true)`.
    | isTally : OracleWordOp → OracleBoolOp
    -- Read bit `|eIdx(x)|` of `eBits(x)` (defaulting to `false`).
    | bitAt : OracleWordOp → OracleWordOp → OracleBoolOp
    -- Boolean negation `!p(x)`.
    | not : OracleBoolOp → OracleBoolOp
    -- Boolean conjunction `p₁(x) && p₂(x)`.
    | and : OracleBoolOp → OracleBoolOp → OracleBoolOp
    -- Boolean disjunction `p₁(x) || p₂(x)`.
    | or : OracleBoolOp → OracleBoolOp → OracleBoolOp
    -- Oracle query `A (e x)`.
    | query : OracleWordOp → OracleBoolOp
    -- Bounded existential scan over decoded entries of `eTable(x)`.
    | existsEntry : OracleWordOp → OracleBoolOp → OracleBoolOp
    -- Bounded universal scan over decoded entries of `eTable(x)`.
    | allEntries : OracleWordOp → OracleBoolOp → OracleBoolOp
    -- Distinctness check `(decodeWordList (eTable x)).Nodup`.
    | allDistinct : OracleWordOp → OracleBoolOp
    -- Precomposition `p(e(x))`.
    | comp : OracleBoolOp → OracleWordOp → OracleBoolOp
    deriving DecidableEq
end

mutual
  /-- Executable denotational evaluator for `OracleWordOp` relative to oracle `A`. -/
  def evalW (A : Word → Bool) : OracleWordOp → Word → Word
    | .id, x => x
    | .const w, _ => w
    | .cons b e, x => b :: evalW A e x
    | .tail e, x => (evalW A e x).tail
    | .append e₁ e₂, x => evalW A e₁ x ++ evalW A e₂ x
    | .pair e₁ e₂, x => pairWord (evalW A e₁ x) (evalW A e₂ x)
    | .fst e, x => ((unpairWord (evalW A e x)).map Prod.fst).getD []
    | .snd e, x => ((unpairWord (evalW A e x)).map Prod.snd).getD []
    | .takeLen eB e, x => (evalW A e x).take (evalW A eB x).length
    | .polyPad c d e, x => List.replicate (c * ((evalW A e x).length + 1) ^ d) true
    | .ite b e₁ e₂, x => if evalB A b x then evalW A e₁ x else evalW A e₂ x
    | .comp e₁ e₂, x => evalW A e₁ (evalW A e₂ x)
    | .filterBits eB pK pV, x =>
      (List.range (evalW A eB x).length).filterMap fun i =>
        if evalB A pK (pairWord x (List.replicate i true)) then
          some (evalB A pV (pairWord x (List.replicate i true)))
        else none
    | .nthEntry eT eI, x =>
      (listAt? (decodeWordList (evalW A eT x)) (evalW A eI x).length).getD []
    | .listLen e, x => List.replicate (decodeWordList (evalW A e x)).length true

  /-- Executable denotational evaluator for `OracleBoolOp` relative to oracle `A`. -/
  def evalB (A : Word → Bool) : OracleBoolOp → Word → Bool
    | .const b, _ => b
    | .eq e₁ e₂, x => evalW A e₁ x == evalW A e₂ x
    | .leLen e₁ e₂, x => decide ((evalW A e₁ x).length ≤ (evalW A e₂ x).length)
    | .isTally e, x => (evalW A e x).all (· == true)
    | .bitAt eBits eIdx, x =>
      (listAt? (evalW A eBits x) (evalW A eIdx x).length).getD false
    | .not p, x => !(evalB A p x)
    | .and p₁ p₂, x => evalB A p₁ x && evalB A p₂ x
    | .or p₁ p₂, x => evalB A p₁ x || evalB A p₂ x
    | .query e, x => A (evalW A e x)
    | .existsEntry eT p, x =>
      (decodeWordList (evalW A eT x)).any fun w => evalB A p (pairWord x w)
    | .allEntries eT p, x =>
      (decodeWordList (evalW A eT x)).all fun w => evalB A p (pairWord x w)
    | .allDistinct eT, x => decide (decodeWordList (evalW A eT x)).Nodup
    | .comp p e, x => evalB A p (evalW A e x)
end

mutual
  /-- Exact list of all oracle queries issued while evaluating `OracleWordOp`. -/
  def queriesW (A : Word → Bool) : OracleWordOp → Word → List Word
    | .id, _ => []
    | .const _, _ => []
    | .cons _ e, x => queriesW A e x
    | .tail e, x => queriesW A e x
    | .append e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .pair e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .fst e, x => queriesW A e x
    | .snd e, x => queriesW A e x
    | .takeLen eB e, x => queriesW A eB x ++ queriesW A e x
    | .polyPad _ _ e, x => queriesW A e x
    | .ite b e₁ e₂, x =>
      queriesB A b x ++ (if evalB A b x then queriesW A e₁ x else queriesW A e₂ x)
    | .comp e₁ e₂, x => queriesW A e₂ x ++ queriesW A e₁ (evalW A e₂ x)
    | .filterBits eB pK pV, x =>
      queriesW A eB x ++
        (List.range (evalW A eB x).length).flatMap fun i =>
          let inp := pairWord x (List.replicate i true)
          queriesB A pK inp ++ (if evalB A pK inp then queriesB A pV inp else [])
    | .nthEntry eT eI, x => queriesW A eT x ++ queriesW A eI x
    | .listLen e, x => queriesW A e x

  /-- Exact list of all oracle queries issued while evaluating `OracleBoolOp`. -/
  def queriesB (A : Word → Bool) : OracleBoolOp → Word → List Word
    | .const _, _ => []
    | .eq e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .leLen e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .isTally e, x => queriesW A e x
    | .bitAt eBits eIdx, x => queriesW A eBits x ++ queriesW A eIdx x
    | .not p, x => queriesB A p x
    | .and p₁ p₂, x => queriesB A p₁ x ++ queriesB A p₂ x
    | .or p₁ p₂, x => queriesB A p₁ x ++ queriesB A p₂ x
    | .query e, x => queriesW A e x ++ [evalW A e x]
    | .existsEntry eT p, x =>
      queriesW A eT x ++
        (decodeWordList (evalW A eT x)).flatMap fun w => queriesB A p (pairWord x w)
    | .allEntries eT p, x =>
      queriesW A eT x ++
        (decodeWordList (evalW A eT x)).flatMap fun w => queriesB A p (pairWord x w)
    | .allDistinct eT, x => queriesW A eT x
    | .comp p e, x => queriesW A e x ++ queriesB A p (evalW A e x)
end

mutual
  /-- Exact elementary step counter for `OracleWordOp`. -/
  def stepsW (A : Word → Bool) : OracleWordOp → Word → Nat
    | .id, x => x.length + 1
    | .const w, _ => w.length + 1
    | .cons _ e, x => stepsW A e x + 1
    | .tail e, x => stepsW A e x + 1
    | .append e₁ e₂, x => stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length + 1
    | .pair e₁ e₂, x => stepsW A e₁ x + stepsW A e₂ x + 2 * (evalW A e₁ x).length + 1
    | .fst e, x => stepsW A e x + (evalW A e x).length + 1
    | .snd e, x => stepsW A e x + (evalW A e x).length + 1
    | .takeLen eB e, x => stepsW A eB x + stepsW A e x + (evalW A eB x).length + 1
    | .polyPad c d e, x => stepsW A e x + c * ((evalW A e x).length + 1) ^ d + 1
    | .ite b e₁ e₂, x =>
      stepsB A b x + (if evalB A b x then stepsW A e₁ x else stepsW A e₂ x) + 1
    | .comp e₁ e₂, x => stepsW A e₂ x + stepsW A e₁ (evalW A e₂ x) + 1
    | .filterBits eB pK pV, x =>
      stepsW A eB x + 1 +
        ((List.range (evalW A eB x).length).map fun i =>
          let inp := pairWord x (List.replicate i true)
          stepsB A pK inp + stepsB A pV inp + 1).sum
    | .nthEntry eT eI, x =>
      stepsW A eT x + stepsW A eI x + (evalW A eT x).length + 1
    | .listLen e, x => stepsW A e x + (evalW A e x).length + 1

  /-- Exact elementary step counter for `OracleBoolOp`. -/
  def stepsB (A : Word → Bool) : OracleBoolOp → Word → Nat
    | .const _, _ => 1
    | .eq e₁ e₂, x =>
      stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length + (evalW A e₂ x).length + 1
    | .leLen e₁ e₂, x =>
      stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length + (evalW A e₂ x).length + 1
    | .isTally e, x => stepsW A e x + (evalW A e x).length + 1
    | .bitAt eBits eIdx, x =>
      stepsW A eBits x + stepsW A eIdx x + (evalW A eBits x).length + 1
    | .not p, x => stepsB A p x + 1
    | .and p₁ p₂, x => stepsB A p₁ x + stepsB A p₂ x + 1
    | .or p₁ p₂, x => stepsB A p₁ x + stepsB A p₂ x + 1
    | .query e, x => stepsW A e x + (evalW A e x).length + 1
    | .existsEntry eT p, x =>
      stepsW A eT x + 1 +
        ((decodeWordList (evalW A eT x)).map fun w => stepsB A p (pairWord x w) + 1).sum
    | .allEntries eT p, x =>
      stepsW A eT x + 1 +
        ((decodeWordList (evalW A eT x)).map fun w => stepsB A p (pairWord x w) + 1).sum
    | .allDistinct eT, x =>
      stepsW A eT x + (evalW A eT x).length * (evalW A eT x).length + 1
    | .comp p e, x => stepsW A e x + stepsB A p (evalW A e x) + 1
end

/-- Pointwise congruence for `List.any` over a fixed list. -/
theorem list_any_congr_bbs {α : Type} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.any f = xs.any g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.any_cons, h x (List.mem_cons_self ..),
      list_any_congr_bbs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Pointwise congruence for `List.all` over a fixed list. -/
theorem list_all_congr_bbs {α : Type} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.all f = xs.all g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x (List.mem_cons_self ..),
      list_all_congr_bbs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Oracle-agreement locality: if two oracles agree on every query in the trace of `e` (resp. `p`),
then they produce identical outputs. -/
theorem eval_congr_queries_mutual (A₁ A₂ : Word → Bool) :
    (∀ (e : OracleWordOp) (x : Word),
      (∀ q ∈ queriesW A₁ e x, A₁ q = A₂ q) → evalW A₁ e x = evalW A₂ e x) ∧
    (∀ (p : OracleBoolOp) (x : Word),
      (∀ q ∈ queriesB A₁ p x, A₁ q = A₂ q) → evalB A₁ p x = evalB A₂ p x) := by
  have hW : ∀ (e : OracleWordOp) (x : Word),
      (∀ q ∈ queriesW A₁ e x, A₁ q = A₂ q) → evalW A₁ e x = evalW A₂ e x := fun e =>
    OracleWordOp.rec
      (motive_1 := fun e => ∀ x, (∀ q ∈ queriesW A₁ e x, A₁ q = A₂ q) →
        evalW A₁ e x = evalW A₂ e x)
      (motive_2 := fun p => ∀ x, (∀ q ∈ queriesB A₁ p x, A₁ q = A₂ q) →
        evalB A₁ p x = evalB A₂ p x)
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun b _ ih x h => congrArg (List.cons b) (ih x h))
      (fun _ ih x h => congrArg List.tail (ih x h))
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        exact congrArg₂ (· ++ ·) (ih₁ x fun q hq => h q (Or.inl hq))
          (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        exact congrArg₂ pairWord (ih₁ x fun q hq => h q (Or.inl hq))
          (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ ih x h => by simp only [evalW, ih x h])
      (fun _ ih x h => by simp only [evalW, ih x h])
      (fun _ _ ihB ih x h => by
        simp only [queriesW, List.mem_append] at h
        simp only [evalW, ihB x fun q hq => h q (Or.inl hq), ih x fun q hq => h q (Or.inr hq)])
      (fun _ _ _ ih x h => by simp only [evalW, ih x h])
      (fun _ _ _ ihb ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        have hb := ihb x fun q hq => h q (Or.inl hq)
        simp only [evalW, ← hb]
        split_ifs with hc
        · exact ih₁ x fun q hq => h q (Or.inr (by simpa [hc] using hq))
        · exact ih₂ x fun q hq => h q (Or.inr (by simpa [hc] using hq)))
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        have h2 := ih₂ x fun q hq => h q (Or.inl hq)
        simp only [evalW, ← h2]
        exact ih₁ _ fun q hq => h q (Or.inr hq))
      (fun _ _ _ ihB ihK ihV x h => by
        simp only [queriesW, List.mem_append, List.mem_flatMap, List.mem_range] at h
        have hB := ihB x fun q hq => h q (Or.inl hq)
        simp only [evalW, ← hB]
        refine List.filterMap_congr fun i hi => ?_
        have hi' := List.mem_range.mp hi
        have hK := ihK _ fun q hq => h q (Or.inr ⟨i, hi', Or.inl hq⟩)
        rw [← hK]
        split_ifs with hk
        · rw [ihV _ fun q hq => h q (Or.inr ⟨i, hi', Or.inr (by simpa [hk] using hq)⟩)]
        · rfl)
      (fun _ _ ihT ihI x h => by
        simp only [queriesW, List.mem_append] at h
        simp only [evalW, ihT x fun q hq => h q (Or.inl hq), ihI x fun q hq => h q (Or.inr hq)])
      (fun _ ih x h => by simp only [evalW, ih x h])
      (fun _ _ _ => rfl)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h
        simp only [evalB, ih₁ x fun q hq => h q (Or.inl hq), ih₂ x fun q hq => h q (Or.inr hq)])
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h
        simp only [evalB, ih₁ x fun q hq => h q (Or.inl hq), ih₂ x fun q hq => h q (Or.inr hq)])
      (fun _ ih x h => by simp only [evalB, ih x h])
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h
        simp only [evalB, ih₁ x fun q hq => h q (Or.inl hq), ih₂ x fun q hq => h q (Or.inr hq)])
      (fun _ ih x h => congrArg Bool.not (ih x h))
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h
        exact congrArg₂ (· && ·) (ih₁ x fun q hq => h q (Or.inl hq))
          (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h
        exact congrArg₂ (· || ·) (ih₁ x fun q hq => h q (Or.inl hq))
          (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ ih x h => by
        simp only [queriesB, List.mem_append, List.mem_singleton] at h
        have he := ih x fun q hq => h q (Or.inl hq)
        simp only [evalB, ← he]
        exact h _ (Or.inr rfl))
      (fun _ _ ihT ihp x h => by
        simp only [queriesB, List.mem_append, List.mem_flatMap] at h
        have hT := ihT x fun q hq => h q (Or.inl hq)
        simp only [evalB, ← hT]
        exact list_any_congr_bbs fun w hw => ihp _ fun q hq => h q (Or.inr ⟨w, hw, hq⟩))
      (fun _ _ ihT ihp x h => by
        simp only [queriesB, List.mem_append, List.mem_flatMap] at h
        have hT := ihT x fun q hq => h q (Or.inl hq)
        simp only [evalB, ← hT]
        exact list_all_congr_bbs fun w hw => ihp _ fun q hq => h q (Or.inr ⟨w, hw, hq⟩))
      (fun _ ihT x h => by simp only [evalB, ihT x h])
      (fun _ _ ihp ihe x h => by
        simp only [queriesB, List.mem_append] at h
        have he := ihe x fun q hq => h q (Or.inl hq)
        simp only [evalB, ← he]
        exact ihp _ fun q hq => h q (Or.inr hq))
      e
  refine ⟨hW, fun p x h => ?_⟩
  have heq := hW (.ite p (.const [true]) (.const [false])) x (by
    intro q hq
    simp only [queriesW, List.mem_append] at hq
    rcases hq with hq | hq
    · exact h q hq
    · split_ifs at hq <;> simp at hq)
  simp only [evalW] at heq
  cases h1 : evalB A₁ p x <;> cases h2 : evalB A₂ p x <;> simp [h1, h2] at heq ⊢

/-- Boolean predicate oracle-agreement locality. -/
theorem evalB_congr_queries {A₁ A₂ : Word → Bool} {p : OracleBoolOp} {x : Word}
    (h : ∀ q ∈ queriesB A₁ p x, A₁ q = A₂ q) : evalB A₁ p x = evalB A₂ p x :=
  (eval_congr_queries_mutual A₁ A₂).2 p x h

/-- Helper lemma: composing two polynomial upper bounds yields a polynomial upper bound. -/
theorem poly_comp_le {c₁ d₁ c₂ d₂ n m : Nat} (hm : m ≤ c₂ * (n + 1) ^ d₂) :
    c₁ * (m + 1) ^ d₁ ≤ (c₁ * (c₂ + 1) ^ d₁) * (n + 1) ^ (d₂ * d₁) := by
  have h1 : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow d₂ (n + 1) (Nat.succ_pos n)
  have hm1 : m + 1 ≤ (c₂ + 1) * (n + 1) ^ d₂ := by
    have : (c₂ + 1) * (n + 1) ^ d₂ = c₂ * (n + 1) ^ d₂ + (n + 1) ^ d₂ := by ring
    omega
  have hpow := Nat.pow_le_pow_left hm1 d₁
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  calc c₁ * (m + 1) ^ d₁
      ≤ c₁ * ((c₂ + 1) ^ d₁ * (n + 1) ^ (d₂ * d₁)) := Nat.mul_le_mul_left c₁ hpow
    _ = (c₁ * (c₂ + 1) ^ d₁) * (n + 1) ^ (d₂ * d₁) := by ring

private theorem poly_mono_deg {c d₁ d₂ n : Nat} (hd : d₁ ≤ d₂) :
    c * (n + 1) ^ d₁ ≤ c * (n + 1) ^ d₂ :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos n) hd)

private theorem poly_mono_M (M : Nat) {a c d₁ d₂ n : Nat}
    (h : a ≤ c * (n + 1) ^ d₁) (hd : d₁ ≤ d₂) (hM : M = (n + 1) ^ d₂) :
    a ≤ c * M :=
  hM ▸ Nat.le_trans h (poly_mono_deg hd)

private theorem list_sum_map_le {α : Type} (f : α → Nat) (B : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ B) → (xs.map f).sum ≤ xs.length * B
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have hxs := list_sum_map_le f B xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hmul : (xs.length + 1) * B = xs.length * B + B := by ring
    omega

private theorem unpair_fst_length_le (xs : Word) :
    (((unpairWord xs).map Prod.fst).getD []).length ≤ xs.length := by
  cases h : unpairWord xs with
  | none => exact Nat.zero_le _
  | some p =>
    have hs := congrArg List.length (unpairWord_sound h)
    rw [pairWord_length] at hs
    simp only [Option.map_some, Option.getD_some]
    omega

private theorem unpair_snd_length_le (xs : Word) :
    (((unpairWord xs).map Prod.snd).getD []).length ≤ xs.length := by
  cases h : unpairWord xs with
  | none => exact Nat.zero_le _
  | some p =>
    have hs := congrArg List.length (unpairWord_sound h)
    rw [pairWord_length] at hs
    simp only [Option.map_some, Option.getD_some]
    omega

private theorem filterMap_length_le {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    cases f x <;> simp <;> omega

/-- Unified syntactic polynomial bound predicate for `OracleWordOp`. -/
def WordPolyBound (e : OracleWordOp) (c d : Nat) : Prop :=
  ∀ (A : Word → Bool) (x : Word),
    (evalW A e x).length ≤ c * (x.length + 1) ^ d ∧
    stepsW A e x ≤ c * (x.length + 1) ^ d ∧
    ∀ q ∈ queriesW A e x, q.length ≤ c * (x.length + 1) ^ d

/-- Unified syntactic polynomial bound predicate for `OracleBoolOp`. -/
def BoolPolyBound (p : OracleBoolOp) (c d : Nat) : Prop :=
  ∀ (A : Word → Bool) (x : Word),
    stepsB A p x ≤ c * (x.length + 1) ^ d ∧
    ∀ q ∈ queriesB A p x, q.length ≤ c * (x.length + 1) ^ d

/-- Automatic syntactic polynomial bounds: every `OracleWordOp` and `OracleBoolOp` has
explicit polynomial bounds on output length, runtime steps, and every oracle query length,
uniformly across all oracles `A`. -/
theorem poly_bounds_W_and_B :
    (∀ e : OracleWordOp, ∃ c d : Nat, WordPolyBound e c d) ∧
    (∀ p : OracleBoolOp, ∃ c d : Nat, BoolPolyBound p c d) := by
  have hrec : ∀ (e : OracleWordOp), ∃ c d : Nat, WordPolyBound e c d := fun e =>
    OracleWordOp.rec
      (motive_1 := fun e => ∃ c d, WordPolyBound e c d)
      (motive_2 := fun p => ∃ c d, BoolPolyBound p c d)
      ⟨1, 1, fun _ x => ⟨by simp [evalW], by simp [stepsW], fun _ h => by simp [queriesW] at h⟩⟩
      (fun w => ⟨w.length + 1, 0, fun _ x =>
        ⟨by simp [evalW], by simp [stepsW], fun _ h => by simp [queriesW] at h⟩⟩)
      (fun _ _ ⟨c, d, h⟩ => ⟨c + 1, d, fun A x => by
        obtain ⟨hl, hs, hq⟩ := h A x
        have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
        have hmul : (c + 1) * (x.length + 1) ^ d =
            c * (x.length + 1) ^ d + (x.length + 1) ^ d := by ring
        refine ⟨?_, ?_, fun q hqm => Nat.le_trans (hq q hqm) (by omega)⟩
        · simp only [evalW, List.length_cons]; omega
        · simp only [stepsW]; omega⟩)
      (fun _ ⟨c, d, h⟩ => ⟨c + 1, d, fun A x => by
        obtain ⟨hl, hs, hq⟩ := h A x
        have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
        have hmul : (c + 1) * (x.length + 1) ^ d =
            c * (x.length + 1) ^ d + (x.length + 1) ^ d := by ring
        refine ⟨?_, ?_, fun q hqm => Nat.le_trans (hq q hqm) (by omega)⟩
        · simp only [evalW, List.length_tail]; omega
        · simp only [stepsW]; omega⟩)
      (fun _ _ ⟨c₁, d₁, h₁⟩ ⟨c₂, d₂, h₂⟩ =>
        ⟨2 * c₁ + c₂ + 1, max d₁ d₂, fun A x => by
          obtain ⟨hl₁, hs₁, hq₁⟩ := h₁ A x
          obtain ⟨hl₂, hs₂, hq₂⟩ := h₂ A x
          set M := (x.length + 1) ^ max d₁ d₂
          have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hl₁' := poly_mono_M M hl₁ (le_max_left d₁ d₂) rfl
          have hs₁' := poly_mono_M M hs₁ (le_max_left d₁ d₂) rfl
          have hl₂' := poly_mono_M M hl₂ (le_max_right d₁ d₂) rfl
          have hs₂' := poly_mono_M M hs₂ (le_max_right d₁ d₂) rfl
          have hdist : (2 * c₁ + c₂ + 1) * M = 2 * (c₁ * M) + c₂ * M + M := by ring
          refine ⟨by simp only [evalW, List.length_append]; omega,
            by simp only [stepsW]; omega, fun q hqm => ?_⟩
          simp only [queriesW, List.mem_append] at hqm
          rcases hqm with hq | hq
          · have := poly_mono_M M (hq₁ q hq) (le_max_left d₁ d₂) rfl; omega
          · have := poly_mono_M M (hq₂ q hq) (le_max_right d₁ d₂) rfl; omega⟩)
      (fun _ _ ⟨c₁, d₁, h₁⟩ ⟨c₂, d₂, h₂⟩ =>
        ⟨3 * c₁ + c₂ + 1, max d₁ d₂, fun A x => by
          obtain ⟨hl₁, hs₁, hq₁⟩ := h₁ A x
          obtain ⟨hl₂, hs₂, hq₂⟩ := h₂ A x
          set M := (x.length + 1) ^ max d₁ d₂
          have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hl₁' := poly_mono_M M hl₁ (le_max_left d₁ d₂) rfl
          have hs₁' := poly_mono_M M hs₁ (le_max_left d₁ d₂) rfl
          have hl₂' := poly_mono_M M hl₂ (le_max_right d₁ d₂) rfl
          have hs₂' := poly_mono_M M hs₂ (le_max_right d₁ d₂) rfl
          have hdist : (3 * c₁ + c₂ + 1) * M = 3 * (c₁ * M) + c₂ * M + M := by ring
          refine ⟨by simp only [evalW, pairWord_length]; omega,
            by simp only [stepsW]; omega, fun q hqm => ?_⟩
          simp only [queriesW, List.mem_append] at hqm
          rcases hqm with hq | hq
          · have := poly_mono_M M (hq₁ q hq) (le_max_left d₁ d₂) rfl; omega
          · have := poly_mono_M M (hq₂ q hq) (le_max_right d₁ d₂) rfl; omega⟩)
      (fun e ⟨c, d, h⟩ => ⟨2 * c + 1, d, fun A x => by
        obtain ⟨hl, hs, hq⟩ := h A x
        set M := (x.length + 1) ^ d
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hdist : (2 * c + 1) * M = 2 * (c * M) + M := by ring
        have hfst := unpair_fst_length_le (evalW A e x)
        refine ⟨by simp only [evalW]; omega, by simp only [stepsW]; omega,
          fun q hqm => by have := hq q hqm; omega⟩⟩)
      (fun e ⟨c, d, h⟩ => ⟨2 * c + 1, d, fun A x => by
        obtain ⟨hl, hs, hq⟩ := h A x
        set M := (x.length + 1) ^ d
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hdist : (2 * c + 1) * M = 2 * (c * M) + M := by ring
        have hsnd := unpair_snd_length_le (evalW A e x)
        refine ⟨by simp only [evalW]; omega, by simp only [stepsW]; omega,
          fun q hqm => by have := hq q hqm; omega⟩⟩)
      (fun _ _ ⟨c₁, d₁, h₁⟩ ⟨c₂, d₂, h₂⟩ =>
        ⟨2 * c₁ + c₂ + 1, max d₁ d₂, fun A x => by
          obtain ⟨hl₁, hs₁, hq₁⟩ := h₁ A x
          obtain ⟨hl₂, hs₂, hq₂⟩ := h₂ A x
          set M := (x.length + 1) ^ max d₁ d₂
          have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hl₁' := poly_mono_M M hl₁ (le_max_left d₁ d₂) rfl
          have hs₁' := poly_mono_M M hs₁ (le_max_left d₁ d₂) rfl
          have hl₂' := poly_mono_M M hl₂ (le_max_right d₁ d₂) rfl
          have hs₂' := poly_mono_M M hs₂ (le_max_right d₁ d₂) rfl
          have hdist : (2 * c₁ + c₂ + 1) * M = 2 * (c₁ * M) + c₂ * M + M := by ring
          refine ⟨by simp only [evalW, List.length_take]; omega,
            by simp only [stepsW]; omega, fun q hqm => ?_⟩
          simp only [queriesW, List.mem_append] at hqm
          rcases hqm with hq | hq
          · have := poly_mono_M M (hq₁ q hq) (le_max_left d₁ d₂) rfl; omega
          · have := poly_mono_M M (hq₂ q hq) (le_max_right d₁ d₂) rfl; omega⟩)
      (fun c₀ d₀ _ ⟨c, d, h⟩ =>
        ⟨c + c₀ * (c + 1) ^ d₀ + 1, max d (d * d₀), fun A x => by
          obtain ⟨hl, hs, hq⟩ := h A x
          have hcomp := poly_comp_le (c₁ := c₀) (d₁ := d₀) hl
          set M := (x.length + 1) ^ max d (d * d₀)
          have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hs' := poly_mono_M M hs (le_max_left d (d * d₀)) rfl
          have hc' := poly_mono_M M hcomp (le_max_right d (d * d₀)) rfl
          have hdist : (c + c₀ * (c + 1) ^ d₀ + 1) * M =
              c * M + (c₀ * (c + 1) ^ d₀) * M + M := by ring
          refine ⟨by simp only [evalW, List.length_replicate]; omega,
            by simp only [stepsW]; omega, fun q hqm => ?_⟩
          have := poly_mono_M M (hq q hqm) (le_max_left d (d * d₀)) rfl; omega⟩)
      (fun _ _ _ ⟨cb, db, hb⟩ ⟨c₁, d₁, h₁⟩ ⟨c₂, d₂, h₂⟩ =>
        ⟨cb + c₁ + c₂ + 1, max db (max d₁ d₂), fun A x => by
          obtain ⟨hsb, hqb⟩ := hb A x
          obtain ⟨hl₁, hs₁, hq₁⟩ := h₁ A x
          obtain ⟨hl₂, hs₂, hq₂⟩ := h₂ A x
          set M := (x.length + 1) ^ max db (max d₁ d₂)
          have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hsb' := poly_mono_M M hsb (le_max_left db _) rfl
          have hl₁' := poly_mono_M M hl₁ (le_trans (le_max_left d₁ d₂) (le_max_right db _)) rfl
          have hs₁' := poly_mono_M M hs₁ (le_trans (le_max_left d₁ d₂) (le_max_right db _)) rfl
          have hl₂' := poly_mono_M M hl₂ (le_trans (le_max_right d₁ d₂) (le_max_right db _)) rfl
          have hs₂' := poly_mono_M M hs₂ (le_trans (le_max_right d₁ d₂) (le_max_right db _)) rfl
          have hdist : (cb + c₁ + c₂ + 1) * M = cb * M + c₁ * M + c₂ * M + M := by ring
          refine ⟨by simp only [evalW]; split_ifs <;> omega,
            by simp only [stepsW]; split_ifs <;> omega, fun q hqm => ?_⟩
          simp only [queriesW, List.mem_append] at hqm
          rcases hqm with hq | hq
          · have := poly_mono_M M (hqb q hq) (le_max_left db _) rfl; omega
          · split_ifs at hq
            · have := poly_mono_M M (hq₁ q hq)
                (le_trans (le_max_left d₁ d₂) (le_max_right db _)) rfl; omega
            · have := poly_mono_M M (hq₂ q hq)
                (le_trans (le_max_right d₁ d₂) (le_max_right db _)) rfl; omega⟩)
      (fun _ e₂ ⟨c₁, d₁, h₁⟩ ⟨c₂, d₂, h₂⟩ =>
        ⟨c₂ + c₁ * (c₂ + 1) ^ d₁ + 1, max d₂ (d₂ * d₁), fun A x => by
          obtain ⟨hl₂, hs₂, hq₂⟩ := h₂ A x
          obtain ⟨hl₁, hs₁, hq₁⟩ := h₁ A (evalW A e₂ x)
          have hcomp := poly_comp_le (c₁ := c₁) (d₁ := d₁) hl₂
          set M := (x.length + 1) ^ max d₂ (d₂ * d₁)
          have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hs₂' := poly_mono_M M hs₂ (le_max_left d₂ _) rfl
          have h1M' := poly_mono_M M hcomp (le_max_right d₂ _) rfl
          have hdist : (c₂ + c₁ * (c₂ + 1) ^ d₁ + 1) * M =
              c₂ * M + (c₁ * (c₂ + 1) ^ d₁) * M + M := by ring
          refine ⟨by simp only [evalW]; omega, by simp only [stepsW]; omega, fun q hqm => ?_⟩
          simp only [queriesW, List.mem_append] at hqm
          rcases hqm with hq | hq
          · have := poly_mono_M M (hq₂ q hq) (le_max_left d₂ _) rfl; omega
          · have := hq₁ q hq; omega⟩)
      (fun eB pK pV ⟨cB, dB, hB⟩ ⟨cK, dK, hK⟩ ⟨cV, dV, hV⟩ => by
        let dIn := max 1 dB
        let cIn := 3 + cB
        let dKV := max dK dV
        let cKV := (cK + cV) * (cIn + 1) ^ dKV + 1
        refine ⟨cB + cB * cKV + cKV + 1, dB + dIn * dKV, fun A x => ?_⟩
        obtain ⟨hlB, hsB, hqB⟩ := hB A x
        set L := (evalW A eB x).length
        have hIn : ∀ i < L, (pairWord x (List.replicate i true)).length ≤
            cIn * (x.length + 1) ^ dIn := by
          intro i hi
          rw [pairWord_length, List.length_replicate]
          have h1 : x.length + 1 ≤ (x.length + 1) ^ dIn :=
            Nat.le_self_pow (by omega : dIn ≠ 0) (x.length + 1)
          have h2 : L ≤ cB * (x.length + 1) ^ dIn :=
            Nat.le_trans hlB (poly_mono_deg (le_max_right 1 dB))
          have h3 : cIn * (x.length + 1) ^ dIn =
              3 * (x.length + 1) ^ dIn + cB * (x.length + 1) ^ dIn := by ring
          omega
        have hStep : ∀ i ∈ List.range L,
            stepsB A pK (pairWord x (List.replicate i true)) +
              stepsB A pV (pairWord x (List.replicate i true)) + 1 ≤
              cKV * (x.length + 1) ^ (dIn * dKV) := by
          intro i hi
          have hinp := hIn i (List.mem_range.mp hi)
          have h1 : stepsB A pK (pairWord x (List.replicate i true)) ≤
              cK * ((pairWord x (List.replicate i true)).length + 1) ^ dKV :=
            Nat.le_trans (hK A (pairWord x (List.replicate i true))).1
              (poly_mono_deg (le_max_left dK dV))
          have h2 : stepsB A pV (pairWord x (List.replicate i true)) ≤
              cV * ((pairWord x (List.replicate i true)).length + 1) ^ dKV :=
            Nat.le_trans (hV A (pairWord x (List.replicate i true))).1
              (poly_mono_deg (le_max_right dK dV))
          have hcomp := poly_comp_le (c₁ := cK + cV) (d₁ := dKV) hinp
          have h1p : 1 ≤ (x.length + 1) ^ (dIn * dKV) := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hd1 : (cK + cV) * ((pairWord x (List.replicate i true)).length + 1) ^ dKV =
              cK * ((pairWord x (List.replicate i true)).length + 1) ^ dKV +
              cV * ((pairWord x (List.replicate i true)).length + 1) ^ dKV := by ring
          have hd2 : cKV * (x.length + 1) ^ (dIn * dKV) =
              ((cK + cV) * (cIn + 1) ^ dKV) * (x.length + 1) ^ (dIn * dKV) +
              (x.length + 1) ^ (dIn * dKV) := by ring
          omega
        set M := (x.length + 1) ^ (dB + dIn * dKV)
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hsum := list_sum_map_le _ _ (List.range L) hStep
        rw [List.length_range] at hsum
        have hprod : L * (cKV * (x.length + 1) ^ (dIn * dKV)) ≤ (cB * cKV) * M := by
          calc L * (cKV * (x.length + 1) ^ (dIn * dKV))
              ≤ (cB * (x.length + 1) ^ dB) * (cKV * (x.length + 1) ^ (dIn * dKV)) :=
                Nat.mul_le_mul_right _ hlB
            _ = (cB * cKV) * ((x.length + 1) ^ dB * (x.length + 1) ^ (dIn * dKV)) := by ring
            _ = (cB * cKV) * M := by rw [← pow_add]
        have hsB' := poly_mono_M M hsB (Nat.le_add_right dB _) rfl
        have hlB' := poly_mono_M M hlB (Nat.le_add_right dB _) rfl
        have hdist : (cB + cB * cKV + cKV + 1) * M =
            cB * M + (cB * cKV) * M + cKV * M + M := by ring
        refine ⟨?_, ?_, fun q hqm => ?_⟩
        · have hfm := filterMap_length_le (fun i =>
            if evalB A pK (pairWord x (List.replicate i true)) then
              some (evalB A pV (pairWord x (List.replicate i true)))
            else none) (List.range L)
          rw [List.length_range] at hfm
          change ((List.range L).filterMap _).length ≤ _
          omega
        · change stepsW A eB x + 1 +
            ((List.range L).map fun i =>
              stepsB A pK (pairWord x (List.replicate i true)) +
              stepsB A pV (pairWord x (List.replicate i true)) + 1).sum ≤ _
          omega
        · simp only [queriesW, List.mem_append, List.mem_flatMap, List.mem_range] at hqm
          rcases hqm with hq | ⟨i, hi, hq⟩
          · have := poly_mono_M M (hqB q hq) (Nat.le_add_right dB _) rfl; omega
          · have hinp := hIn i hi
            have hcomp := poly_comp_le (c₁ := cK + cV) (d₁ := dKV) hinp
            have hM2 : (x.length + 1) ^ (dIn * dKV) ≤ M :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ dB)
            have hle2 : ((cK + cV) * (cIn + 1) ^ dKV) * (x.length + 1) ^ (dIn * dKV) ≤
                cKV * M :=
              Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.mul_le_mul_left _ hM2)
            rcases hq with hq | hq
            · have hq1 : q.length ≤ cK * ((pairWord x (List.replicate i true)).length + 1) ^ dKV :=
                Nat.le_trans ((hK A _).2 q hq) (poly_mono_deg (le_max_left dK dV))
              have hle : cK * ((pairWord x (List.replicate i true)).length + 1) ^ dKV ≤
                  (cK + cV) * ((pairWord x (List.replicate i true)).length + 1) ^ dKV :=
                Nat.mul_le_mul_right _ (Nat.le_add_right cK cV)
              omega
            · split_ifs at hq
              · have hq1 : q.length ≤ cV * ((pairWord x (List.replicate i true)).length + 1) ^ dKV :=
                  Nat.le_trans ((hV A _).2 q hq) (poly_mono_deg (le_max_right dK dV))
                have hle : cV * ((pairWord x (List.replicate i true)).length + 1) ^ dKV ≤
                    (cK + cV) * ((pairWord x (List.replicate i true)).length + 1) ^ dKV :=
                  Nat.mul_le_mul_right _ (Nat.le_add_left cV cK)
                omega
              · simp at hq)
      (fun eT eI ⟨c₁, d₁, h₁⟩ ⟨c₂, d₂, h₂⟩ =>
        ⟨2 * c₁ + c₂ + 1, max d₁ d₂, fun A x => by
          obtain ⟨hl₁, hs₁, hq₁⟩ := h₁ A x
          obtain ⟨_, hs₂, hq₂⟩ := h₂ A x
          set M := (x.length + 1) ^ max d₁ d₂
          have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hl₁' := poly_mono_M M hl₁ (le_max_left d₁ d₂) rfl
          have hs₁' := poly_mono_M M hs₁ (le_max_left d₁ d₂) rfl
          have hs₂' := poly_mono_M M hs₂ (le_max_right d₁ d₂) rfl
          have hdist : (2 * c₁ + c₂ + 1) * M = 2 * (c₁ * M) + c₂ * M + M := by ring
          have hent : ((listAt? (decodeWordList (evalW A eT x))
              (evalW A eI x).length).getD []).length ≤ (evalW A eT x).length := by
            cases hget : listAt? (decodeWordList (evalW A eT x)) (evalW A eI x).length with
            | none => exact Nat.zero_le _
            | some w =>
              exact Nat.le_of_lt (mem_decodeWordList_length_lt _ (List.mem_of_getElem? hget))
          refine ⟨by simp only [evalW]; omega, by simp only [stepsW]; omega, fun q hqm => ?_⟩
          simp only [queriesW, List.mem_append] at hqm
          rcases hqm with hq | hq
          · have := poly_mono_M M (hq₁ q hq) (le_max_left d₁ d₂) rfl; omega
          · have := poly_mono_M M (hq₂ q hq) (le_max_right d₁ d₂) rfl; omega⟩)
      (fun e ⟨c, d, h⟩ => ⟨2 * c + 1, d, fun A x => by
        obtain ⟨hl, hs, hq⟩ := h A x
        set M := (x.length + 1) ^ d
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hdist : (2 * c + 1) * M = 2 * (c * M) + M := by ring
        have hdl := decodeWordList_length_le (evalW A e x)
        refine ⟨by simp only [evalW, List.length_replicate]; omega,
          by simp only [stepsW]; omega, fun q hqm => by have := hq q hqm; omega⟩⟩)
      (fun _ => ⟨1, 0, fun _ _ => ⟨by simp [stepsB], fun _ h => by simp [queriesB] at h⟩⟩)
      (fun _ _ ⟨c₁, d₁, h₁⟩ ⟨c₂, d₂, h₂⟩ =>
        ⟨2 * c₁ + 2 * c₂ + 1, max d₁ d₂, fun A x => by
          obtain ⟨hl₁, hs₁, hq₁⟩ := h₁ A x
          obtain ⟨hl₂, hs₂, hq₂⟩ := h₂ A x
          set M := (x.length + 1) ^ max d₁ d₂
          have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hl₁' := poly_mono_M M hl₁ (le_max_left d₁ d₂) rfl
          have hs₁' := poly_mono_M M hs₁ (le_max_left d₁ d₂) rfl
          have hl₂' := poly_mono_M M hl₂ (le_max_right d₁ d₂) rfl
          have hs₂' := poly_mono_M M hs₂ (le_max_right d₁ d₂) rfl
          have hdist : (2 * c₁ + 2 * c₂ + 1) * M = 2 * (c₁ * M) + 2 * (c₂ * M) + M := by ring
          refine ⟨by simp only [stepsB]; omega, fun q hqm => ?_⟩
          simp only [queriesB, List.mem_append] at hqm
          rcases hqm with hq | hq
          · have := poly_mono_M M (hq₁ q hq) (le_max_left d₁ d₂) rfl; omega
          · have := poly_mono_M M (hq₂ q hq) (le_max_right d₁ d₂) rfl; omega⟩)
      (fun _ _ ⟨c₁, d₁, h₁⟩ ⟨c₂, d₂, h₂⟩ =>
        ⟨2 * c₁ + 2 * c₂ + 1, max d₁ d₂, fun A x => by
          obtain ⟨hl₁, hs₁, hq₁⟩ := h₁ A x
          obtain ⟨hl₂, hs₂, hq₂⟩ := h₂ A x
          set M := (x.length + 1) ^ max d₁ d₂
          have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hl₁' := poly_mono_M M hl₁ (le_max_left d₁ d₂) rfl
          have hs₁' := poly_mono_M M hs₁ (le_max_left d₁ d₂) rfl
          have hl₂' := poly_mono_M M hl₂ (le_max_right d₁ d₂) rfl
          have hs₂' := poly_mono_M M hs₂ (le_max_right d₁ d₂) rfl
          have hdist : (2 * c₁ + 2 * c₂ + 1) * M = 2 * (c₁ * M) + 2 * (c₂ * M) + M := by ring
          refine ⟨by simp only [stepsB]; omega, fun q hqm => ?_⟩
          simp only [queriesB, List.mem_append] at hqm
          rcases hqm with hq | hq
          · have := poly_mono_M M (hq₁ q hq) (le_max_left d₁ d₂) rfl; omega
          · have := poly_mono_M M (hq₂ q hq) (le_max_right d₁ d₂) rfl; omega⟩)
      (fun _ ⟨c, d, h⟩ => ⟨2 * c + 1, d, fun A x => by
        obtain ⟨hl, hs, hq⟩ := h A x
        set M := (x.length + 1) ^ d
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hdist : (2 * c + 1) * M = 2 * (c * M) + M := by ring
        exact ⟨by simp only [stepsB]; omega, fun q hqm => by have := hq q hqm; omega⟩⟩)
      (fun _ _ ⟨c₁, d₁, h₁⟩ ⟨c₂, d₂, h₂⟩ =>
        ⟨2 * c₁ + c₂ + 1, max d₁ d₂, fun A x => by
          obtain ⟨hl₁, hs₁, hq₁⟩ := h₁ A x
          obtain ⟨_, hs₂, hq₂⟩ := h₂ A x
          set M := (x.length + 1) ^ max d₁ d₂
          have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hl₁' := poly_mono_M M hl₁ (le_max_left d₁ d₂) rfl
          have hs₁' := poly_mono_M M hs₁ (le_max_left d₁ d₂) rfl
          have hs₂' := poly_mono_M M hs₂ (le_max_right d₁ d₂) rfl
          have hdist : (2 * c₁ + c₂ + 1) * M = 2 * (c₁ * M) + c₂ * M + M := by ring
          refine ⟨by simp only [stepsB]; omega, fun q hqm => ?_⟩
          simp only [queriesB, List.mem_append] at hqm
          rcases hqm with hq | hq
          · have := poly_mono_M M (hq₁ q hq) (le_max_left d₁ d₂) rfl; omega
          · have := poly_mono_M M (hq₂ q hq) (le_max_right d₁ d₂) rfl; omega⟩)
      (fun _ ⟨c, d, h⟩ => ⟨c + 1, d, fun A x => by
        obtain ⟨hs, hq⟩ := h A x
        have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hdist : (c + 1) * (x.length + 1) ^ d =
            c * (x.length + 1) ^ d + (x.length + 1) ^ d := by ring
        exact ⟨by simp only [stepsB]; omega, fun q hqm => by have := hq q hqm; omega⟩⟩)
      (fun _ _ ⟨c₁, d₁, h₁⟩ ⟨c₂, d₂, h₂⟩ =>
        ⟨c₁ + c₂ + 1, max d₁ d₂, fun A x => by
          obtain ⟨hs₁, hq₁⟩ := h₁ A x
          obtain ⟨hs₂, hq₂⟩ := h₂ A x
          set M := (x.length + 1) ^ max d₁ d₂
          have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hs₁' := poly_mono_M M hs₁ (le_max_left d₁ d₂) rfl
          have hs₂' := poly_mono_M M hs₂ (le_max_right d₁ d₂) rfl
          have hdist : (c₁ + c₂ + 1) * M = c₁ * M + c₂ * M + M := by ring
          refine ⟨by simp only [stepsB]; omega, fun q hqm => ?_⟩
          simp only [queriesB, List.mem_append] at hqm
          rcases hqm with hq | hq
          · have := poly_mono_M M (hq₁ q hq) (le_max_left d₁ d₂) rfl; omega
          · have := poly_mono_M M (hq₂ q hq) (le_max_right d₁ d₂) rfl; omega⟩)
      (fun _ _ ⟨c₁, d₁, h₁⟩ ⟨c₂, d₂, h₂⟩ =>
        ⟨c₁ + c₂ + 1, max d₁ d₂, fun A x => by
          obtain ⟨hs₁, hq₁⟩ := h₁ A x
          obtain ⟨hs₂, hq₂⟩ := h₂ A x
          set M := (x.length + 1) ^ max d₁ d₂
          have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hs₁' := poly_mono_M M hs₁ (le_max_left d₁ d₂) rfl
          have hs₂' := poly_mono_M M hs₂ (le_max_right d₁ d₂) rfl
          have hdist : (c₁ + c₂ + 1) * M = c₁ * M + c₂ * M + M := by ring
          refine ⟨by simp only [stepsB]; omega, fun q hqm => ?_⟩
          simp only [queriesB, List.mem_append] at hqm
          rcases hqm with hq | hq
          · have := poly_mono_M M (hq₁ q hq) (le_max_left d₁ d₂) rfl; omega
          · have := poly_mono_M M (hq₂ q hq) (le_max_right d₁ d₂) rfl; omega⟩)
      (fun _ ⟨c, d, h⟩ => ⟨2 * c + 1, d, fun A x => by
        obtain ⟨hl, hs, hq⟩ := h A x
        set M := (x.length + 1) ^ d
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hdist : (2 * c + 1) * M = 2 * (c * M) + M := by ring
        refine ⟨by simp only [stepsB]; omega, fun q hqm => ?_⟩
        simp only [queriesB, List.mem_append, List.mem_singleton] at hqm
        rcases hqm with hq' | rfl
        · have := hq q hq'; omega
        · omega⟩)
      (fun eT p ⟨cT, dT, hT⟩ ⟨cp, dp, hp⟩ => by
        let dIn := max 1 dT
        let cIn := 3 + cT
        let cP := cp * (cIn + 1) ^ dp + 1
        refine ⟨cT + cT * cP + cP + 1, dT + dIn * dp, fun A x => ?_⟩
        obtain ⟨hlT, hsT, hqT⟩ := hT A x
        set ws := decodeWordList (evalW A eT x)
        have hIn : ∀ w ∈ ws, (pairWord x w).length ≤ cIn * (x.length + 1) ^ dIn := by
          intro w hw
          rw [pairWord_length]
          have hwlt := mem_decodeWordList_length_lt (evalW A eT x) hw
          have h1 : x.length + 1 ≤ (x.length + 1) ^ dIn :=
            Nat.le_self_pow (by omega : dIn ≠ 0) (x.length + 1)
          have h2 : (evalW A eT x).length ≤ cT * (x.length + 1) ^ dIn :=
            Nat.le_trans hlT (poly_mono_deg (le_max_right 1 dT))
          have h3 : cIn * (x.length + 1) ^ dIn =
              3 * (x.length + 1) ^ dIn + cT * (x.length + 1) ^ dIn := by ring
          omega
        have hStep : ∀ w ∈ ws, stepsB A p (pairWord x w) + 1 ≤
            cP * (x.length + 1) ^ (dIn * dp) := by
          intro w hw
          have hcomp := poly_comp_le (c₁ := cp) (d₁ := dp) (hIn w hw)
          have h1p : 1 ≤ (x.length + 1) ^ (dIn * dp) := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hp1 := (hp A (pairWord x w)).1
          have hdist : cP * (x.length + 1) ^ (dIn * dp) =
              (cp * (cIn + 1) ^ dp) * (x.length + 1) ^ (dIn * dp) +
              (x.length + 1) ^ (dIn * dp) := by ring
          omega
        set M := (x.length + 1) ^ (dT + dIn * dp)
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hsum := list_sum_map_le _ _ ws hStep
        have hws_len : ws.length ≤ cT * (x.length + 1) ^ dT :=
          Nat.le_trans (decodeWordList_length_le _) hlT
        have hprod : ws.length * (cP * (x.length + 1) ^ (dIn * dp)) ≤ (cT * cP) * M := by
          calc ws.length * (cP * (x.length + 1) ^ (dIn * dp))
              ≤ (cT * (x.length + 1) ^ dT) * (cP * (x.length + 1) ^ (dIn * dp)) :=
                Nat.mul_le_mul_right _ hws_len
            _ = (cT * cP) * ((x.length + 1) ^ dT * (x.length + 1) ^ (dIn * dp)) := by ring
            _ = (cT * cP) * M := by rw [← pow_add]
        have hsT' := poly_mono_M M hsT (Nat.le_add_right dT _) rfl
        have hdist : (cT + cT * cP + cP + 1) * M =
            cT * M + (cT * cP) * M + cP * M + M := by ring
        refine ⟨by
          change stepsW A eT x + 1 + (ws.map fun w => stepsB A p (pairWord x w) + 1).sum ≤ _
          omega, fun q hqm => ?_⟩
        simp only [queriesB, List.mem_append, List.mem_flatMap] at hqm
        rcases hqm with hq | ⟨w, hw, hq⟩
        · have := poly_mono_M M (hqT q hq) (Nat.le_add_right dT _) rfl; omega
        · have hcomp := poly_comp_le (c₁ := cp) (d₁ := dp) (hIn w hw)
          have hq1 := (hp A (pairWord x w)).2 q hq
          have hM2 : (x.length + 1) ^ (dIn * dp) ≤ M :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ dT)
          have hle2 : (cp * (cIn + 1) ^ dp) * (x.length + 1) ^ (dIn * dp) ≤ cP * M :=
            Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.mul_le_mul_left _ hM2)
          omega)
      (fun eT p ⟨cT, dT, hT⟩ ⟨cp, dp, hp⟩ => by
        let dIn := max 1 dT
        let cIn := 3 + cT
        let cP := cp * (cIn + 1) ^ dp + 1
        refine ⟨cT + cT * cP + cP + 1, dT + dIn * dp, fun A x => ?_⟩
        obtain ⟨hlT, hsT, hqT⟩ := hT A x
        set ws := decodeWordList (evalW A eT x)
        have hIn : ∀ w ∈ ws, (pairWord x w).length ≤ cIn * (x.length + 1) ^ dIn := by
          intro w hw
          rw [pairWord_length]
          have hwlt := mem_decodeWordList_length_lt (evalW A eT x) hw
          have h1 : x.length + 1 ≤ (x.length + 1) ^ dIn :=
            Nat.le_self_pow (by omega : dIn ≠ 0) (x.length + 1)
          have h2 : (evalW A eT x).length ≤ cT * (x.length + 1) ^ dIn :=
            Nat.le_trans hlT (poly_mono_deg (le_max_right 1 dT))
          have h3 : cIn * (x.length + 1) ^ dIn =
              3 * (x.length + 1) ^ dIn + cT * (x.length + 1) ^ dIn := by ring
          omega
        have hStep : ∀ w ∈ ws, stepsB A p (pairWord x w) + 1 ≤
            cP * (x.length + 1) ^ (dIn * dp) := by
          intro w hw
          have hcomp := poly_comp_le (c₁ := cp) (d₁ := dp) (hIn w hw)
          have h1p : 1 ≤ (x.length + 1) ^ (dIn * dp) := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hp1 := (hp A (pairWord x w)).1
          have hdist : cP * (x.length + 1) ^ (dIn * dp) =
              (cp * (cIn + 1) ^ dp) * (x.length + 1) ^ (dIn * dp) +
              (x.length + 1) ^ (dIn * dp) := by ring
          omega
        set M := (x.length + 1) ^ (dT + dIn * dp)
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hsum := list_sum_map_le _ _ ws hStep
        have hws_len : ws.length ≤ cT * (x.length + 1) ^ dT :=
          Nat.le_trans (decodeWordList_length_le _) hlT
        have hprod : ws.length * (cP * (x.length + 1) ^ (dIn * dp)) ≤ (cT * cP) * M := by
          calc ws.length * (cP * (x.length + 1) ^ (dIn * dp))
              ≤ (cT * (x.length + 1) ^ dT) * (cP * (x.length + 1) ^ (dIn * dp)) :=
                Nat.mul_le_mul_right _ hws_len
            _ = (cT * cP) * ((x.length + 1) ^ dT * (x.length + 1) ^ (dIn * dp)) := by ring
            _ = (cT * cP) * M := by rw [← pow_add]
        have hsT' := poly_mono_M M hsT (Nat.le_add_right dT _) rfl
        have hdist : (cT + cT * cP + cP + 1) * M =
            cT * M + (cT * cP) * M + cP * M + M := by ring
        refine ⟨by
          change stepsW A eT x + 1 + (ws.map fun w => stepsB A p (pairWord x w) + 1).sum ≤ _
          omega, fun q hqm => ?_⟩
        simp only [queriesB, List.mem_append, List.mem_flatMap] at hqm
        rcases hqm with hq | ⟨w, hw, hq⟩
        · have := poly_mono_M M (hqT q hq) (Nat.le_add_right dT _) rfl; omega
        · have hcomp := poly_comp_le (c₁ := cp) (d₁ := dp) (hIn w hw)
          have hq1 := (hp A (pairWord x w)).2 q hq
          have hM2 : (x.length + 1) ^ (dIn * dp) ≤ M :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ dT)
          have hle2 : (cp * (cIn + 1) ^ dp) * (x.length + 1) ^ (dIn * dp) ≤ cP * M :=
            Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.mul_le_mul_left _ hM2)
          omega)
      (fun eT ⟨c, d, h⟩ => ⟨c + c * c + 1, 2 * d, fun A x => by
        obtain ⟨hl, hs, hq⟩ := h A x
        set M := (x.length + 1) ^ (2 * d)
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hsq : (evalW A eT x).length * (evalW A eT x).length ≤ (c * c) * M := by
          calc (evalW A eT x).length * (evalW A eT x).length
              ≤ (c * (x.length + 1) ^ d) * (c * (x.length + 1) ^ d) := Nat.mul_le_mul hl hl
            _ = (c * c) * ((x.length + 1) ^ d * (x.length + 1) ^ d) := by ring
            _ = (c * c) * M := by rw [← pow_add, ← Nat.two_mul]
        have hs' := poly_mono_M M hs (by omega : d ≤ 2 * d) rfl
        have hdist : (c + c * c + 1) * M = c * M + (c * c) * M + M := by ring
        exact ⟨by simp only [stepsB]; omega,
          fun q hqm => by
            have := poly_mono_M M (hq q hqm) (by omega : d ≤ 2 * d) rfl; omega⟩⟩)
      (fun _ e ⟨cp, dp, hp⟩ ⟨ce, de, he⟩ =>
        ⟨ce + cp * (ce + 1) ^ dp + 1, max de (de * dp), fun A x => by
          obtain ⟨hle, hse, hqe⟩ := he A x
          obtain ⟨hsp, hqp⟩ := hp A (evalW A e x)
          have hcomp := poly_comp_le (c₁ := cp) (d₁ := dp) hle
          set M := (x.length + 1) ^ max de (de * dp)
          have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hse' := poly_mono_M M hse (le_max_left de _) rfl
          have hcomp' := poly_mono_M M hcomp (le_max_right de _) rfl
          have hdist : (ce + cp * (ce + 1) ^ dp + 1) * M =
              ce * M + (cp * (ce + 1) ^ dp) * M + M := by ring
          refine ⟨by simp only [stepsB]; omega, fun q hqm => ?_⟩
          simp only [queriesB, List.mem_append] at hqm
          rcases hqm with hq | hq
          · have := poly_mono_M M (hqe q hq) (le_max_left de _) rfl; omega
          · have := hqp q hq; omega⟩)
      e
  refine ⟨hrec, fun p => ?_⟩
  obtain ⟨c, d, h⟩ := hrec (.ite p (.const []) (.const []))
  refine ⟨c, d, fun A x => ?_⟩
  obtain ⟨_, hs, hq⟩ := h A x
  simp only [stepsW, queriesW, List.mem_append] at hs hq
  exact ⟨by omega, fun q hqm => hq q (Or.inl hqm)⟩

/-- Every `OracleBoolOp` has an explicit polynomial query-length bound: if two oracles agree on
all words up to `c * (x.length + 1) ^ d`, then `p` returns the exact same answer on `x`. -/
theorem evalB_congr_of_agree_upto (p : OracleBoolOp) :
    ∃ c d : Nat, ∀ (A₁ A₂ : Word → Bool) (x : Word),
      (∀ q : Word, q.length ≤ c * (x.length + 1) ^ d → A₁ q = A₂ q) →
      evalB A₁ p x = evalB A₂ p x := by
  obtain ⟨c, d, h⟩ := poly_bounds_W_and_B.2 p
  exact ⟨c, d, fun A₁ A₂ x hagree =>
    evalB_congr_queries fun q hq => hagree q ((h A₁ x).2 q hq)⟩

/-! ### Environment-Passing Oracle Substitution (`substW`, `substB`) -/

/-- Helper rearrangement sending `pairWord (pairWord env u) v` to `pairWord env (pairWord u v)`. -/
def wReassocEnv : OracleWordOp :=
  .pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))

/-- Evaluation law for `wReassocEnv`. -/
@[simp] theorem evalW_wReassocEnv (A : Word → Bool) (env u v : Word) :
    evalW A wReassocEnv (pairWord (pairWord env u) v) = pairWord env (pairWord u v) := by
  simp [wReassocEnv, evalW, unpairWord_pairWord]

mutual
  /-- Transforms `e : OracleWordOp` (on input `u`) into a program operating on `pairWord env u`,
  replacing every oracle query `q` with `qImpl` evaluated on `pairWord env q`. -/
  def substW (qImpl : OracleBoolOp) : OracleWordOp → OracleWordOp
    | .id => .snd .id
    | .const w => .const w
    | .cons b e => .cons b (substW qImpl e)
    | .tail e => .tail (substW qImpl e)
    | .append e₁ e₂ => .append (substW qImpl e₁) (substW qImpl e₂)
    | .pair e₁ e₂ => .pair (substW qImpl e₁) (substW qImpl e₂)
    | .fst e => .fst (substW qImpl e)
    | .snd e => .snd (substW qImpl e)
    | .takeLen eB e => .takeLen (substW qImpl eB) (substW qImpl e)
    | .polyPad c d e => .polyPad c d (substW qImpl e)
    | .ite b e₁ e₂ => .ite (substB qImpl b) (substW qImpl e₁) (substW qImpl e₂)
    | .comp e₁ e₂ => .comp (substW qImpl e₁) (.pair (.fst .id) (substW qImpl e₂))
    | .filterBits eB pK pV =>
      .filterBits (substW qImpl eB)
        (.comp (substB qImpl pK) wReassocEnv)
        (.comp (substB qImpl pV) wReassocEnv)
    | .nthEntry eT eI => .nthEntry (substW qImpl eT) (substW qImpl eI)
    | .listLen e => .listLen (substW qImpl e)

  /-- Transforms `p : OracleBoolOp` (on input `u`) into a predicate operating on `pairWord env u`,
  replacing every oracle query `q` with `qImpl` evaluated on `pairWord env q`. -/
  def substB (qImpl : OracleBoolOp) : OracleBoolOp → OracleBoolOp
    | .const b => .const b
    | .eq e₁ e₂ => .eq (substW qImpl e₁) (substW qImpl e₂)
    | .leLen e₁ e₂ => .leLen (substW qImpl e₁) (substW qImpl e₂)
    | .isTally e => .isTally (substW qImpl e)
    | .bitAt e₁ e₂ => .bitAt (substW qImpl e₁) (substW qImpl e₂)
    | .not p => .not (substB qImpl p)
    | .and p₁ p₂ => .and (substB qImpl p₁) (substB qImpl p₂)
    | .or p₁ p₂ => .or (substB qImpl p₁) (substB qImpl p₂)
    | .query e => .comp qImpl (.pair (.fst .id) (substW qImpl e))
    | .existsEntry eT p => .existsEntry (substW qImpl eT) (.comp (substB qImpl p) wReassocEnv)
    | .allEntries eT p => .allEntries (substW qImpl eT) (.comp (substB qImpl p) wReassocEnv)
    | .allDistinct eT => .allDistinct (substW qImpl eT)
    | .comp p e => .comp (substB qImpl p) (.pair (.fst .id) (substW qImpl e))
end

/-- Semantic soundness of environment-passing oracle substitution: evaluating `substW qImpl e`
(resp. `substB qImpl p`) under oracle `B` on `pairWord env u` coincides identically with
evaluating `e` (resp. `p`) under the virtual oracle `fun q => evalB B qImpl (pairWord env q)`. -/
theorem eval_subst_mutual (B : Word → Bool) (qImpl : OracleBoolOp) (env : Word) :
    (∀ (e : OracleWordOp) (u : Word),
      evalW B (substW qImpl e) (pairWord env u) =
        evalW (fun q => evalB B qImpl (pairWord env q)) e u) ∧
    (∀ (p : OracleBoolOp) (u : Word),
      evalB B (substB qImpl p) (pairWord env u) =
        evalB (fun q => evalB B qImpl (pairWord env q)) p u) := by
  let A : Word → Bool := fun q => evalB B qImpl (pairWord env q)
  have hW : ∀ (e : OracleWordOp) (u : Word),
      evalW B (substW qImpl e) (pairWord env u) = evalW A e u := fun e =>
    OracleWordOp.rec
      (motive_1 := fun e => ∀ u, evalW B (substW qImpl e) (pairWord env u) = evalW A e u)
      (motive_2 := fun p => ∀ u, evalB B (substB qImpl p) (pairWord env u) = evalB A p u)
      (fun u => by simp [substW, evalW, unpairWord_pairWord])
      (fun _ _ => rfl)
      (fun b _ ih u => congrArg (List.cons b) (ih u))
      (fun _ ih u => congrArg List.tail (ih u))
      (fun _ _ ih₁ ih₂ u => congrArg₂ (· ++ ·) (ih₁ u) (ih₂ u))
      (fun _ _ ih₁ ih₂ u => congrArg₂ pairWord (ih₁ u) (ih₂ u))
      (fun _ ih u => by simp only [substW, evalW, ih u])
      (fun _ ih u => by simp only [substW, evalW, ih u])
      (fun _ _ ih₁ ih₂ u => by simp only [substW, evalW, ih₁ u, ih₂ u])
      (fun _ _ _ ih u => by simp only [substW, evalW, ih u])
      (fun _ _ _ ihb ih₁ ih₂ u => by simp only [substW, evalW, ihb u, ih₁ u, ih₂ u])
      (fun _ _ ih₁ ih₂ u => by
        simp only [substW, evalW, unpairWord_pairWord, Option.map_some, Option.getD_some,
          ih₂ u, ih₁])
      (fun _ _ _ ihB ihK ihV u => by
        simp only [substW, evalW, evalB, ihB u, evalW_wReassocEnv, ihK, ihV])
      (fun _ _ ihT ihI u => by simp only [substW, evalW, ihT u, ihI u])
      (fun _ ih u => by simp only [substW, evalW, ih u])
      (fun _ _ => rfl)
      (fun _ _ ih₁ ih₂ u => by simp only [substB, evalB, ih₁ u, ih₂ u])
      (fun _ _ ih₁ ih₂ u => by simp only [substB, evalB, ih₁ u, ih₂ u])
      (fun _ ih u => by simp only [substB, evalB, ih u])
      (fun _ _ ih₁ ih₂ u => by simp only [substB, evalB, ih₁ u, ih₂ u])
      (fun _ ih u => congrArg Bool.not (ih u))
      (fun _ _ ih₁ ih₂ u => congrArg₂ (· && ·) (ih₁ u) (ih₂ u))
      (fun _ _ ih₁ ih₂ u => congrArg₂ (· || ·) (ih₁ u) (ih₂ u))
      (fun _ ih u => by
        simp only [substB, evalB, evalW, unpairWord_pairWord, Option.map_some, Option.getD_some,
          ih u, A])
      (fun _ _ ihT ihp u => by
        simp only [substB, evalB, ihT u, evalW_wReassocEnv, ihp])
      (fun _ _ ihT ihp u => by
        simp only [substB, evalB, ihT u, evalW_wReassocEnv, ihp])
      (fun _ ihT u => by simp only [substB, evalB, ihT u])
      (fun _ _ ihp ihe u => by
        simp only [substB, evalB, evalW, unpairWord_pairWord, Option.map_some, Option.getD_some,
          ihe u, ihp])
      e
  refine ⟨hW, fun p u => ?_⟩
  have h := hW (.ite p (.const [true]) (.const [false])) u
  simp only [substW, evalW] at h
  cases h1 : evalB B (substB qImpl p) (pairWord env u) <;>
    cases h2 : evalB A p u <;> simp [h1, h2] at h ⊢

/-- Boolean predicate specialization of `eval_subst_mutual`. -/
theorem evalB_substB (B : Word → Bool) (qImpl : OracleBoolOp) (env : Word)
    (p : OracleBoolOp) (u : Word) :
    evalB B (substB qImpl p) (pairWord env u) =
      evalB (fun q => evalB B qImpl (pairWord env q)) p u :=
  (eval_subst_mutual B qImpl env).2 p u

/-- Erasing all oracle queries from `p` (replacing every query by `false`) produces a program
invariant under oracle changes that agrees with `evalB emptyOracle p`. -/
def eraseOracleB (p : OracleBoolOp) : OracleBoolOp :=
  .comp (substB (.const false) p) (.pair (.const []) .id)

/-- `eraseOracleB p` evaluates identically under every oracle `A`, matching `evalB emptyOracle p`. -/
theorem evalB_eraseOracleB (A : Word → Bool) (p : OracleBoolOp) (x : Word) :
    evalB A (eraseOracleB p) x = evalB emptyOracle p x := by
  simp only [eraseOracleB, evalB, evalW, evalB_substB]
  rfl

/-- Unary length program computing `List.replicate (evalW A e x).length true`. -/
def wUnaryLen (e : OracleWordOp) : OracleWordOp :=
  .tail (.polyPad 1 1 e)

/-- Exact evaluation of `wUnaryLen e`: returns `List.replicate (evalW A e x).length true`. -/
@[simp] theorem evalW_wUnaryLen (A : Word → Bool) (e : OracleWordOp) (x : Word) :
    evalW A (wUnaryLen e) x = List.replicate (evalW A e x).length true := by
  simp [wUnaryLen, evalW, List.replicate_succ]

/-- `OracleWordOp` recovering `a x.length` from `adviceToSparseOracle a` whenever
`(a x.length).length ≤ ca * (x.length + 1) ^ da`. -/
def wRecoverAdvice (ca da : Nat) : OracleWordOp :=
  .filterBits (.polyPad ca da .id)
    (.query (.cons false (.pair (wUnaryLen (.fst .id)) (.snd .id))))
    (.query (.cons true (.pair (wUnaryLen (.fst .id)) (.snd .id))))

/-- Exact recovery theorem for `wRecoverAdvice ca da` under `adviceToSparseOracle a`. -/
theorem evalW_wRecoverAdvice (a : Nat → Word) {ca da : Nat}
    (ha : ∀ n, (a n).length ≤ ca * (n + 1) ^ da) (x : Word) :
    evalW (adviceToSparseOracle a) (wRecoverAdvice ca da) x = a x.length := by
  unfold wRecoverAdvice
  simp only [evalW, evalB, evalW_wUnaryLen, unpairWord_pairWord, Option.map_some,
    Option.getD_some, List.length_replicate, adviceToSparseOracle_len_bit,
    adviceToSparseOracle_val_bit]
  exact filterMap_range_getElem (a x.length) (ca * (x.length + 1) ^ da) (ha x.length)

/-! ## Section 5: Concrete Relativized Polynomial Hierarchy (`OracleAltMachine`) -/

/-- A concrete bounded-alternation polynomial-time oracle machine specifying a language in
`Σ_k^P(A)` (when `startExist = true`) or `Π_k^P(A)` (when `startExist = false`). -/
structure OracleAltMachine where
  -- Number of alternating polynomial-length quantifier blocks `k`.
  levels : Nat
  -- Polarity of the outermost quantifier (`true` = existential `Σ_k`, `false` = universal `Π_k`).
  startExist : Bool
  -- Coefficient of the witness-length polynomial `wConst * (|x| + 1) ^ wDeg`.
  wConst : Nat
  -- Degree of the witness-length polynomial `wConst * (|x| + 1) ^ wDeg`.
  wDeg : Nat
  -- Concrete polynomial-time oracle verifier evaluated on the nested witness tuple.
  verifier : OracleBoolOp

/-- Bounded-alternation quantifier evaluation of `V` over `k` blocks of length `≤ m`,
pairing each block onto `acc`. -/
def evalAlt (A : Word → Bool) (V : OracleBoolOp) (m : Nat) : Nat → Bool → Word → Prop
  | 0, _, acc => evalB A V acc = true
  | k + 1, true, acc => ∃ w : Word, w.length ≤ m ∧ evalAlt A V m k false (pairWord acc w)
  | k + 1, false, acc => ∀ w : Word, w.length ≤ m → evalAlt A V m k true (pairWord acc w)

/-- Acceptance predicate of an `OracleAltMachine` relative to oracle `A`. -/
def OracleAltMachine.accepts (A : Word → Bool) (M : OracleAltMachine) (x : Word) : Prop :=
  evalAlt A M.verifier (M.wConst * (x.length + 1) ^ M.wDeg) M.levels M.startExist x

/-- Relativized level `Σ_k^P(A)` of the polynomial hierarchy. -/
def InSigmaP (k : Nat) (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ M : OracleAltMachine, M.levels = k ∧ M.startExist = true ∧
    ∀ x : Word, L x = true ↔ M.accepts A x

/-- Relativized level `Π_k^P(A)` of the polynomial hierarchy. -/
def InPiP (k : Nat) (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ M : OracleAltMachine, M.levels = k ∧ M.startExist = false ∧
    ∀ x : Word, L x = true ↔ M.accepts A x

/-- Relativized level `Δ_k^P(A)`: `Δ_0^P(A) = P^A`, and `Δ_{k+1}^P(A) = P^{Σ_k^P(A)}`. -/
def InDeltaP : Nat → (Word → Bool) → (Word → Bool) → Prop
  | 0, A, L => InSigmaP 0 A L
  | k + 1, A, L => ∃ O : Word → Bool, InSigmaP k A O ∧ InSigmaP 0 O L

/-- Relativized Polynomial Hierarchy `PH(A) = ⋃_k Σ_k^P(A)`. -/
def InPH (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ k : Nat, InSigmaP k A L

/-- Non-uniform polynomial-advice hierarchy `Σ_k^P/poly`: `L x = true` iff `pairWord x (a |x|)`
is accepted by a uniform `Σ_k^P` machine using polynomial-length advice `a : Nat → Word`. -/
def InSigmaPAdvice (k : Nat) (L : Word → Bool) : Prop :=
  ∃ (a : Nat → Word) (ca da : Nat) (M : OracleAltMachine),
    (∀ n : Nat, (a n).length ≤ ca * (n + 1) ^ da) ∧
    M.levels = k ∧ M.startExist = true ∧
    ∀ x : Word, L x = true ↔ M.accepts emptyOracle (pairWord x (a x.length))

/-- Non-uniform polynomial-advice co-hierarchy `Π_k^P/poly`. -/
def InPiPAdvice (k : Nat) (L : Word → Bool) : Prop :=
  ∃ (a : Nat → Word) (ca da : Nat) (M : OracleAltMachine),
    (∀ n : Nat, (a n).length ≤ ca * (n + 1) ^ da) ∧
    M.levels = k ∧ M.startExist = false ∧
    ∀ x : Word, L x = true ↔ M.accepts emptyOracle (pairWord x (a x.length))

/-- Convenience abbreviation for `P/poly := Σ_0^P/poly`. -/
abbrev InPPolyAdvice (L : Word → Bool) : Prop := InSigmaPAdvice 0 L

/-- Convenience abbreviation for `NP/poly := Σ_1^P/poly`. -/
abbrev InNPPolyAdvice (L : Word → Bool) : Prop := InSigmaPAdvice 1 L

/-! ### Structural Lemmas for `evalAlt`, `Σ_k^P(A)`, `Π_k^P(A)`, and `Δ_k^P(A)` -/

/-- Congruence of `evalAlt` under pointwise-equivalent base verifiers across two oracles. -/
theorem evalAlt_congr_oracle_verifier (A₁ A₂ : Word → Bool) {V₁ V₂ : OracleBoolOp} (m : Nat)
    (hV : ∀ z : Word, evalB A₁ V₁ z = evalB A₂ V₂ z) :
    ∀ (k : Nat) (ex : Bool) (acc : Word),
      evalAlt A₁ V₁ m k ex acc ↔ evalAlt A₂ V₂ m k ex acc
  | 0, _, acc => by simp [evalAlt, hV acc]
  | k + 1, true, acc =>
    exists_congr fun _ => and_congr_right fun _ =>
      evalAlt_congr_oracle_verifier A₁ A₂ m hV k false _
  | k + 1, false, acc =>
    forall_congr' fun _ => imp_congr_right fun _ =>
      evalAlt_congr_oracle_verifier A₁ A₂ m hV k true _

/-- Congruence of `evalAlt` under pointwise-equivalent base verifiers. -/
theorem evalAlt_congr_verifier (A : Word → Bool) {V₁ V₂ : OracleBoolOp} (m : Nat)
    (hV : ∀ z : Word, evalB A V₁ z = evalB A V₂ z) :
    ∀ (k : Nat) (ex : Bool) (acc : Word),
      evalAlt A V₁ m k ex acc ↔ evalAlt A V₂ m k ex acc :=
  evalAlt_congr_oracle_verifier A A m hV

/-- Negating `evalAlt` flips quantifier polarity and negates the base verifier `V`. -/
theorem not_evalAlt_iff (A : Word → Bool) (V : OracleBoolOp) (m : Nat) :
    ∀ (k : Nat) (ex : Bool) (acc : Word),
      ¬ evalAlt A V m k ex acc ↔ evalAlt A (.not V) m k (!ex) acc
  | 0, _, acc => by simp [evalAlt, evalB]
  | k + 1, true, acc => by
    simp only [evalAlt, Bool.not_true, not_exists, not_and]
    exact forall_congr' fun _ => imp_congr_right fun _ => not_evalAlt_iff A V m k false _
  | k + 1, false, acc => by
    simp only [evalAlt, Bool.not_false, not_forall, exists_prop]
    exact exists_congr fun _ => and_congr_right fun _ => not_evalAlt_iff A V m k true _

/-- Level 0 coincidence: `Σ_0^P(A) = Π_0^P(A)` (`P^A = coP^A`). -/
theorem inSigmaP_zero_iff_inPiP_zero (A L : Word → Bool) :
    InSigmaP 0 A L ↔ InPiP 0 A L := by
  constructor
  · rintro ⟨M, hlev, _, hacc⟩
    exact ⟨{ M with startExist := false }, hlev, rfl, fun x => by
      simpa [OracleAltMachine.accepts, hlev, evalAlt] using hacc x⟩
  · rintro ⟨M, hlev, _, hacc⟩
    exact ⟨{ M with startExist := true }, hlev, rfl, fun x => by
      simpa [OracleAltMachine.accepts, hlev, evalAlt] using hacc x⟩

/-- Exact complementation law: `L ∈ Π_k^P(A) ↔ !L ∈ Σ_k^P(A)`. -/
theorem inPiP_iff_complement_inSigmaP (k : Nat) (A L : Word → Bool) :
    InPiP k A L ↔ InSigmaP k A (fun x => !L x) := by
  constructor
  · rintro ⟨M, hlev, hpol, hacc⟩
    refine ⟨{ M with startExist := true, verifier := .not M.verifier }, hlev, rfl, fun x => ?_⟩
    have hnot := not_evalAlt_iff A M.verifier (M.wConst * (x.length + 1) ^ M.wDeg) k false x
    simp only [Bool.not_false] at hnot
    have hx := hacc x
    simp only [OracleAltMachine.accepts, hlev, hpol] at hx
    simp only [OracleAltMachine.accepts, hlev, Bool.not_eq_true', Bool.eq_false_iff]
    exact (not_congr hx).trans hnot
  · rintro ⟨M, hlev, hpol, hacc⟩
    refine ⟨{ M with startExist := false, verifier := .not M.verifier }, hlev, rfl, fun x => ?_⟩
    have hnot := not_evalAlt_iff A M.verifier (M.wConst * (x.length + 1) ^ M.wDeg) k true x
    simp only [Bool.not_true] at hnot
    have hx := hacc x
    simp only [OracleAltMachine.accepts, hlev, hpol, Bool.not_eq_true', Bool.eq_false_iff] at hx
    simp only [OracleAltMachine.accepts, hlev]
    constructor
    · intro hL
      exact hnot.mp (fun h => (hx.mpr h) hL)
    · intro hEval
      by_contra hne
      exact (hnot.mpr hEval) (hx.mp hne)

/-- Dual complementation law: `L ∈ Σ_k^P(A) ↔ !L ∈ Π_k^P(A)`. -/
theorem inSigmaP_iff_complement_inPiP (k : Nat) (A L : Word → Bool) :
    InSigmaP k A L ↔ InPiP k A (fun x => !L x) := by
  have h := inPiP_iff_complement_inSigmaP k A (fun x => !L x)
  have hll : (fun x => !(!L x)) = L := by funext x; simp
  rw [hll] at h
  exact h.symm

/-- Non-uniform advice complementation: `L ∈ Π_k^P/poly ↔ !L ∈ Σ_k^P/poly`. -/
theorem inPiPAdvice_iff_complement_inSigmaPAdvice (k : Nat) (L : Word → Bool) :
    InPiPAdvice k L ↔ InSigmaPAdvice k (fun x => !L x) := by
  constructor
  · rintro ⟨a, ca, da, M, ha, hlev, hpol, hacc⟩
    refine ⟨a, ca, da, { M with startExist := true, verifier := .not M.verifier },
      ha, hlev, rfl, fun x => ?_⟩
    have hnot := not_evalAlt_iff emptyOracle M.verifier
      (M.wConst * ((pairWord x (a x.length)).length + 1) ^ M.wDeg) k false (pairWord x (a x.length))
    simp only [Bool.not_false] at hnot
    have hx := hacc x
    simp only [OracleAltMachine.accepts, hlev, hpol] at hx
    simp only [OracleAltMachine.accepts, hlev, Bool.not_eq_true', Bool.eq_false_iff]
    exact (not_congr hx).trans hnot
  · rintro ⟨a, ca, da, M, ha, hlev, hpol, hacc⟩
    refine ⟨a, ca, da, { M with startExist := false, verifier := .not M.verifier },
      ha, hlev, rfl, fun x => ?_⟩
    have hnot := not_evalAlt_iff emptyOracle M.verifier
      (M.wConst * ((pairWord x (a x.length)).length + 1) ^ M.wDeg) k true (pairWord x (a x.length))
    simp only [Bool.not_true] at hnot
    have hx := hacc x
    simp only [OracleAltMachine.accepts, hlev, hpol, Bool.not_eq_true', Bool.eq_false_iff] at hx
    simp only [OracleAltMachine.accepts, hlev]
    constructor
    · intro hL
      exact hnot.mp (fun h => (hx.mpr h) hL)
    · intro hEval
      by_contra hne
      exact (hnot.mpr hEval) (hx.mp hne)

/-- `OracleWordOp` applying `f` to the base word nested beneath `k` witness layers. -/
def wMapBase (f : OracleWordOp) : Nat → OracleWordOp
  | 0 => f
  | k + 1 => .pair (.comp (wMapBase f k) (.fst .id)) (.snd .id)

private theorem wMapBase_succ_eq (A : Word → Bool) (f : OracleWordOp) :
    ∀ (k : Nat) (u : Word),
      evalW A (wMapBase f (k + 1)) u =
        evalW A (wMapBase (.pair (.comp f (.fst .id)) (.snd .id)) k) u
  | 0, _ => rfl
  | k + 1, u => by
    change pairWord (evalW A (wMapBase f (k + 1)) (((unpairWord u).map Prod.fst).getD []))
        (((unpairWord u).map Prod.snd).getD []) =
      pairWord (evalW A (wMapBase (.pair (.comp f (.fst .id)) (.snd .id)) k)
          (((unpairWord u).map Prod.fst).getD []))
        (((unpairWord u).map Prod.snd).getD [])
    rw [wMapBase_succ_eq A f k]

/-- Evaluating `evalAlt` with `V` composed with `wMapBase f k` on `acc` equals evaluating
`evalAlt` with `V` on `evalW A f acc`. -/
theorem evalAlt_comp_wMapBase (A : Word → Bool) :
    ∀ (k : Nat) (f : OracleWordOp) (V : OracleBoolOp) (m : Nat) (ex : Bool) (acc : Word),
      evalAlt A (.comp V (wMapBase f k)) m k ex acc ↔
        evalAlt A V m k ex (evalW A f acc)
  | 0, f, V, m, ex, acc => by simp [evalAlt, evalB, wMapBase]
  | k + 1, f, V, m, true, acc => by
    simp only [evalAlt]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    let f' : OracleWordOp := .pair (.comp f (.fst .id)) (.snd .id)
    rw [evalAlt_congr_verifier A (V₂ := .comp V (wMapBase f' k)) m
      (fun z => by simp [evalB, wMapBase_succ_eq A f k z, f']) k false]
    rw [evalAlt_comp_wMapBase A k f' V m false (pairWord acc w)]
    simp [f', evalW, unpairWord_pairWord]
  | k + 1, f, V, m, false, acc => by
    simp only [evalAlt]
    refine forall_congr' fun w => imp_congr_right fun _ => ?_
    let f' : OracleWordOp := .pair (.comp f (.fst .id)) (.snd .id)
    rw [evalAlt_congr_verifier A (V₂ := .comp V (wMapBase f' k)) m
      (fun z => by simp [evalB, wMapBase_succ_eq A f k z, f']) k true]
    rw [evalAlt_comp_wMapBase A k f' V m true (pairWord acc w)]
    simp [f', evalW, unpairWord_pairWord]

/-- `OracleWordOp` recursively clipping all `k` witness layers (outside-in) to length
`|(eBound base)|`, adjusting `eBound` by `.fst .id` at each inner layer. -/
def wClipAll : OracleWordOp → Nat → OracleWordOp
  | _, 0 => .id
  | eBound, k + 1 =>
    .comp (wClipAll (.comp eBound (.fst .id)) k)
      (wMapBase (.pair (.fst .id) (.takeLen (.comp eBound (.fst .id)) (.snd .id))) k)

/-- Witness-padding theorem via `wClipAll`: if `(evalW A eBound acc).length = m ≤ m'`, then
`evalAlt` at bound `m'` with `V ∘ wClipAll eBound k` equals `evalAlt` at bound `m` with `V`. -/
theorem evalAlt_wClipAll (A : Word → Bool) :
    ∀ (k : Nat) (eBound : OracleWordOp) (V : OracleBoolOp) (m m' : Nat) (ex : Bool) (acc : Word),
      m ≤ m' →
      (evalW A eBound acc).length = m →
      (evalAlt A (.comp V (wClipAll eBound k)) m' k ex acc ↔
        evalAlt A V m k ex acc)
  | 0, _, V, _, _, _, acc, _, _ => by simp [evalAlt, evalB, wClipAll, evalW]
  | k + 1, eBound, V, m, m', true, acc, hle, hm => by
    let clipTop : OracleWordOp :=
      .pair (.fst .id) (.takeLen (.comp eBound (.fst .id)) (.snd .id))
    let eBound' : OracleWordOp := .comp eBound (.fst .id)
    have hcomp : ∀ z, evalB A (.comp V (wClipAll eBound (k + 1))) z =
        evalB A (.comp (.comp V (wClipAll eBound' k)) (wMapBase clipTop k)) z := fun _ => rfl
    simp only [evalAlt]
    constructor
    · rintro ⟨w, hw, hrest⟩
      rw [evalAlt_congr_verifier A m' hcomp k false (pairWord acc w),
        evalAlt_comp_wMapBase A k clipTop (.comp V (wClipAll eBound' k)) m' false (pairWord acc w)]
        at hrest
      have htop : evalW A clipTop (pairWord acc w) = pairWord acc (w.take m) := by
        simp [clipTop, evalW, unpairWord_pairWord, hm]
      rw [htop] at hrest
      refine ⟨w.take m, by rw [List.length_take]; exact Nat.min_le_left _ _, ?_⟩
      have hm' : (evalW A eBound' (pairWord acc (w.take m))).length = m := by
        simpa [eBound', evalW, unpairWord_pairWord] using hm
      exact (evalAlt_wClipAll A k eBound' V m m' false (pairWord acc (w.take m)) hle hm').mp hrest
    · rintro ⟨w, hw, hrest⟩
      refine ⟨w, Nat.le_trans hw hle, ?_⟩
      rw [evalAlt_congr_verifier A m' hcomp k false (pairWord acc w),
        evalAlt_comp_wMapBase A k clipTop (.comp V (wClipAll eBound' k)) m' false (pairWord acc w)]
      have htop : evalW A clipTop (pairWord acc w) = pairWord acc w := by
        simp [clipTop, evalW, unpairWord_pairWord, hm, List.take_of_length_le hw]
      rw [htop]
      have hm' : (evalW A eBound' (pairWord acc w)).length = m := by
        simpa [eBound', evalW, unpairWord_pairWord] using hm
      exact (evalAlt_wClipAll A k eBound' V m m' false (pairWord acc w) hle hm').mpr hrest
  | k + 1, eBound, V, m, m', false, acc, hle, hm => by
    let clipTop : OracleWordOp :=
      .pair (.fst .id) (.takeLen (.comp eBound (.fst .id)) (.snd .id))
    let eBound' : OracleWordOp := .comp eBound (.fst .id)
    have hcomp : ∀ z, evalB A (.comp V (wClipAll eBound (k + 1))) z =
        evalB A (.comp (.comp V (wClipAll eBound' k)) (wMapBase clipTop k)) z := fun _ => rfl
    simp only [evalAlt]
    constructor
    · intro hall w hw
      have hrest := hall w (Nat.le_trans hw hle)
      rw [evalAlt_congr_verifier A m' hcomp k true (pairWord acc w),
        evalAlt_comp_wMapBase A k clipTop (.comp V (wClipAll eBound' k)) m' true (pairWord acc w)]
        at hrest
      have htop : evalW A clipTop (pairWord acc w) = pairWord acc w := by
        simp [clipTop, evalW, unpairWord_pairWord, hm, List.take_of_length_le hw]
      rw [htop] at hrest
      have hm' : (evalW A eBound' (pairWord acc w)).length = m := by
        simpa [eBound', evalW, unpairWord_pairWord] using hm
      exact (evalAlt_wClipAll A k eBound' V m m' true (pairWord acc w) hle hm').mp hrest
    · intro hall w hw
      rw [evalAlt_congr_verifier A m' hcomp k true (pairWord acc w),
        evalAlt_comp_wMapBase A k clipTop (.comp V (wClipAll eBound' k)) m' true (pairWord acc w)]
      have htop : evalW A clipTop (pairWord acc w) = pairWord acc (w.take m) := by
        simp [clipTop, evalW, unpairWord_pairWord, hm]
      rw [htop]
      have hm' : (evalW A eBound' (pairWord acc (w.take m))).length = m := by
        simpa [eBound', evalW, unpairWord_pairWord] using hm
      exact (evalAlt_wClipAll A k eBound' V m m' true (pairWord acc (w.take m)) hle hm').mpr
        (hall (w.take m) (by rw [List.length_take]; exact Nat.min_le_left _ _))

/-- Adding an unused innermost quantifier preserves `evalAlt`. -/
theorem evalAlt_add_dummy_inner (A : Word → Bool) (V : OracleBoolOp) (m : Nat) :
    ∀ (k : Nat) (ex : Bool) (acc : Word),
      evalAlt A (.comp V (.fst .id)) m (k + 1) ex acc ↔ evalAlt A V m k ex acc
  | 0, true, acc => by
    simp only [evalAlt, evalB, evalW, unpairWord_pairWord, Option.map_some, Option.getD_some]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨[], Nat.zero_le m, h⟩⟩
  | 0, false, acc => by
    simp only [evalAlt, evalB, evalW, unpairWord_pairWord, Option.map_some, Option.getD_some]
    exact ⟨fun h => h [] (Nat.zero_le m), fun h _ _ => h⟩
  | k + 1, true, acc =>
    exists_congr fun _ => and_congr_right fun _ => evalAlt_add_dummy_inner A V m k false _
  | k + 1, false, acc =>
    forall_congr' fun _ => imp_congr_right fun _ => evalAlt_add_dummy_inner A V m k true _

/-- Adding an unused outermost quantifier flips polarity and increments level by 1. -/
theorem evalAlt_add_dummy_outer (A : Word → Bool) (V : OracleBoolOp) (m k : Nat)
    (ex : Bool) (acc : Word) :
    evalAlt A (.comp V (wMapBase (.fst .id) k)) m (k + 1) ex acc ↔
      evalAlt A V m k (!ex) acc := by
  cases ex with
  | true =>
    simp only [evalAlt, Bool.not_true]
    constructor
    · rintro ⟨w, _, h⟩
      rw [evalAlt_comp_wMapBase A k (.fst .id) V m false (pairWord acc w)] at h
      simpa [evalW, unpairWord_pairWord] using h
    · intro h
      refine ⟨[], Nat.zero_le m, ?_⟩
      rw [evalAlt_comp_wMapBase A k (.fst .id) V m false (pairWord acc [])]
      simpa [evalW, unpairWord_pairWord] using h
  | false =>
    simp only [evalAlt, Bool.not_false]
    constructor
    · intro h
      have h0 := h [] (Nat.zero_le m)
      rw [evalAlt_comp_wMapBase A k (.fst .id) V m true (pairWord acc [])] at h0
      simpa [evalW, unpairWord_pairWord] using h0
    · intro h w _
      rw [evalAlt_comp_wMapBase A k (.fst .id) V m true (pairWord acc w)]
      simpa [evalW, unpairWord_pairWord] using h

/-- One-step level monotonicity: `Σ_k^P(A) ⊆ Σ_{k+1}^P(A)`. -/
theorem inSigmaP_mono_step {k : Nat} {A L : Word → Bool} (h : InSigmaP k A L) :
    InSigmaP (k + 1) A L := by
  obtain ⟨M, hlev, hpol, hacc⟩ := h
  refine ⟨{ M with levels := k + 1, verifier := .comp M.verifier (.fst .id) }, rfl, hpol, fun x => ?_⟩
  have hx := hacc x
  simp only [OracleAltMachine.accepts, hlev, hpol] at hx ⊢
  exact hx.trans (evalAlt_add_dummy_inner A M.verifier _ k true x).symm

/-- General level monotonicity: `k ≤ k' → Σ_k^P(A) ⊆ Σ_{k'}^P(A)`. -/
theorem inSigmaP_mono {k k' : Nat} {A L : Word → Bool} (hle : k ≤ k') (h : InSigmaP k A L) :
    InSigmaP k' A L := by
  induction hle with
  | refl => exact h
  | step _ ih => exact inSigmaP_mono_step ih

/-- Level monotonicity for `Π_k^P(A)`: `k ≤ k' → Π_k^P(A) ⊆ Π_{k'}^P(A)`. -/
theorem inPiP_mono {k k' : Nat} {A L : Word → Bool} (hle : k ≤ k') (h : InPiP k A L) :
    InPiP k' A L :=
  (inPiP_iff_complement_inSigmaP k' A L).mpr
    (inSigmaP_mono hle ((inPiP_iff_complement_inSigmaP k A L).mp h))

/-- Cross-polarity inclusion: `Π_k^P(A) ⊆ Σ_{k+1}^P(A)`. -/
theorem inPiP_subset_inSigmaP_succ {k : Nat} {A L : Word → Bool} (h : InPiP k A L) :
    InSigmaP (k + 1) A L := by
  obtain ⟨M, hlev, hpol, hacc⟩ := h
  refine ⟨⟨k + 1, true, M.wConst, M.wDeg, .comp M.verifier (wMapBase (.fst .id) k)⟩,
    rfl, rfl, fun x => ?_⟩
  have hx := hacc x
  simp only [OracleAltMachine.accepts, hlev, hpol] at hx ⊢
  exact hx.trans (evalAlt_add_dummy_outer A M.verifier _ k true x).symm

/-- Cross-polarity inclusion: `Σ_k^P(A) ⊆ Π_{k+1}^P(A)`. -/
theorem inSigmaP_subset_inPiP_succ {k : Nat} {A L : Word → Bool} (h : InSigmaP k A L) :
    InPiP (k + 1) A L :=
  (inPiP_iff_complement_inSigmaP (k + 1) A L).mpr
    (inPiP_subset_inSigmaP_succ ((inSigmaP_iff_complement_inPiP k A L).mp h))

/-- `Σ_k^P(A) ⊆ Δ_{k+1}^P(A)`. -/
theorem inSigmaP_subset_inDeltaP_succ {k : Nat} {A L : Word → Bool} (h : InSigmaP k A L) :
    InDeltaP (k + 1) A L :=
  ⟨L, h, ⟨⟨0, true, 0, 0, .query .id⟩, rfl, rfl, fun x => by
    simp [OracleAltMachine.accepts, evalAlt, evalB, evalW]⟩⟩

/-- `Π_k^P(A) ⊆ Δ_{k+1}^P(A)`. -/
theorem inPiP_subset_inDeltaP_succ {k : Nat} {A L : Word → Bool} (h : InPiP k A L) :
    InDeltaP (k + 1) A L :=
  ⟨fun x => !L x, (inPiP_iff_complement_inSigmaP k A L).mp h,
    ⟨⟨0, true, 0, 0, .not (.query .id)⟩, rfl, rfl, fun x => by
      simp [OracleAltMachine.accepts, evalAlt, evalB, evalW]⟩⟩

/-- Precomposition closure of `Σ_k^P(A)` under any polynomial-time oracle word map `f`. -/
theorem inSigmaP_comp {k : Nat} {A L : Word → Bool} (f : OracleWordOp)
    (hL : InSigmaP k A L) : InSigmaP k A (fun x => L (evalW A f x)) := by
  obtain ⟨M, hlev, hpol, hacc⟩ := hL
  obtain ⟨cf, df, hf⟩ := poly_bounds_W_and_B.1 f
  let C := M.wConst * (cf + 1) ^ M.wDeg
  let D := df * M.wDeg
  let V' : OracleBoolOp :=
    .comp (.comp M.verifier (wClipAll (.polyPad M.wConst M.wDeg .id) k)) (wMapBase f k)
  refine ⟨⟨k, true, C, D, V'⟩, rfl, rfl, fun x => ?_⟩
  have hx := hacc (evalW A f x)
  simp only [OracleAltMachine.accepts, hlev, hpol] at hx ⊢
  rw [hx]
  have hle : M.wConst * ((evalW A f x).length + 1) ^ M.wDeg ≤ C * (x.length + 1) ^ D :=
    poly_comp_le (hf A x).1
  rw [evalAlt_comp_wMapBase A k f _ (C * (x.length + 1) ^ D) true x]
  exact (evalAlt_wClipAll A k (.polyPad M.wConst M.wDeg .id) M.verifier
    (M.wConst * ((evalW A f x).length + 1) ^ M.wDeg) (C * (x.length + 1) ^ D) true
    (evalW A f x) hle (by simp [evalW])).symm

/-- Precomposition closure of `Π_k^P(A)` under any polynomial-time oracle word map `f`. -/
theorem inPiP_comp {k : Nat} {A L : Word → Bool} (f : OracleWordOp)
    (hL : InPiP k A L) : InPiP k A (fun x => L (evalW A f x)) :=
  (inPiP_iff_complement_inSigmaP k A _).mpr
    (inSigmaP_comp f ((inPiP_iff_complement_inSigmaP k A L).mp hL))

/-- Exact prefix-splitting characterization of `Σ_{k+1}^P(A)`:
`L ∈ Σ_{k+1}^P(A)` iff `L` is obtained by bounded existential quantification over a `Π_k^P(A)`
predicate on `pairWord x w`. -/
theorem inSigmaP_succ_iff (k : Nat) (A L : Word → Bool) :
    InSigmaP (k + 1) A L ↔
      ∃ (L' : Word → Bool) (c d : Nat), InPiP k A L' ∧
        ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ c * (x.length + 1) ^ d ∧
          L' (pairWord x w) = true := by
  classical
  constructor
  · rintro ⟨M, hlev, hpol, hacc⟩
    let L' : Word → Bool := fun z =>
      decide (evalAlt A M.verifier
        (M.wConst * ((evalW A (.fst .id) z).length + 1) ^ M.wDeg) k false z)
    refine ⟨L', M.wConst, M.wDeg, ?_, fun x => ?_⟩
    · refine ⟨⟨k, false, M.wConst, M.wDeg,
        .comp M.verifier (wClipAll (.polyPad M.wConst M.wDeg (.fst .id)) k)⟩, rfl, rfl, fun z => ?_⟩
      simp only [L', decide_eq_true_eq, OracleAltMachine.accepts]
      have hfst : (evalW A (.fst .id) z).length ≤ z.length := unpair_fst_length_le z
      have hle : M.wConst * ((evalW A (.fst .id) z).length + 1) ^ M.wDeg ≤
          M.wConst * (z.length + 1) ^ M.wDeg :=
        Nat.mul_le_mul_left M.wConst (Nat.pow_le_pow_left (Nat.succ_le_succ hfst) M.wDeg)
      exact (evalAlt_wClipAll A k (.polyPad M.wConst M.wDeg (.fst .id)) M.verifier
        _ _ false z hle (by simp [evalW])).symm
    · have hx := hacc x
      simp only [OracleAltMachine.accepts, hlev, hpol, evalAlt] at hx
      rw [hx]
      refine exists_congr fun w => and_congr_right fun _ => ?_
      simp [L', evalW, unpairWord_pairWord]
  · rintro ⟨L', c, d, ⟨M', hlev', hpol', hacc'⟩, hL⟩
    let dPair := max 1 d
    let cPair := 3 + c
    let cInner := M'.wConst * (cPair + 1) ^ M'.wDeg
    let dInner := dPair * M'.wDeg
    let C := c + cInner
    let D := max d dInner
    let eOuterClip : OracleWordOp :=
      .pair (.fst .id) (.takeLen (.polyPad c d (.fst .id)) (.snd .id))
    let V : OracleBoolOp :=
      .comp (.comp M'.verifier (wClipAll (.polyPad M'.wConst M'.wDeg .id) k))
        (wMapBase eOuterClip k)
    refine ⟨⟨k + 1, true, C, D, V⟩, rfl, rfl, fun x => ?_⟩
    rw [hL x]
    simp only [OracleAltMachine.accepts, evalAlt]
    have hOuterLe : c * (x.length + 1) ^ d ≤ C * (x.length + 1) ^ D := by
      calc c * (x.length + 1) ^ d
          ≤ c * (x.length + 1) ^ D := poly_mono_deg (le_max_left d dInner)
        _ ≤ C * (x.length + 1) ^ D := Nat.mul_le_mul_right _ (Nat.le_add_right c cInner)
    have hInnerLe : ∀ w : Word, w.length ≤ c * (x.length + 1) ^ d →
        M'.wConst * ((pairWord x w).length + 1) ^ M'.wDeg ≤ C * (x.length + 1) ^ D := by
      intro w hw
      have hpw : (pairWord x w).length ≤ cPair * (x.length + 1) ^ dPair := by
        rw [pairWord_length]
        have h1 : x.length + 1 ≤ (x.length + 1) ^ dPair :=
          Nat.le_self_pow (by omega : dPair ≠ 0) (x.length + 1)
        have h2 : w.length ≤ c * (x.length + 1) ^ dPair :=
          Nat.le_trans hw (poly_mono_deg (le_max_right 1 d))
        have hdist : cPair * (x.length + 1) ^ dPair =
            3 * (x.length + 1) ^ dPair + c * (x.length + 1) ^ dPair := by ring
        omega
      calc M'.wConst * ((pairWord x w).length + 1) ^ M'.wDeg
          ≤ cInner * (x.length + 1) ^ dInner := poly_comp_le hpw
        _ ≤ cInner * (x.length + 1) ^ D := poly_mono_deg (le_max_right d dInner)
        _ ≤ C * (x.length + 1) ^ D := Nat.mul_le_mul_right _ (Nat.le_add_left cInner c)
    constructor
    · rintro ⟨w, hw, hL'⟩
      have hM' := (hacc' (pairWord x w)).mp hL'
      simp only [OracleAltMachine.accepts, hlev', hpol'] at hM'
      refine ⟨w, Nat.le_trans hw hOuterLe, ?_⟩
      rw [evalAlt_comp_wMapBase A k eOuterClip _ _ false (pairWord x w)]
      have htop : evalW A eOuterClip (pairWord x w) = pairWord x w := by
        simp [eOuterClip, evalW, unpairWord_pairWord, List.take_of_length_le hw]
      rw [htop]
      exact (evalAlt_wClipAll A k (.polyPad M'.wConst M'.wDeg .id) M'.verifier
        _ _ false (pairWord x w) (hInnerLe w hw) (by simp [evalW])).mpr hM'
    · rintro ⟨w, _, hrest⟩
      rw [evalAlt_comp_wMapBase A k eOuterClip _ _ false (pairWord x w)] at hrest
      set w' := w.take (c * (x.length + 1) ^ d)
      have htop : evalW A eOuterClip (pairWord x w) = pairWord x w' := by
        simp [eOuterClip, evalW, unpairWord_pairWord, w']
      rw [htop] at hrest
      have hw' : w'.length ≤ c * (x.length + 1) ^ d := by
        rw [List.length_take]; exact Nat.min_le_left _ _
      have hM' := (evalAlt_wClipAll A k (.polyPad M'.wConst M'.wDeg .id) M'.verifier
        _ _ false (pairWord x w') (hInnerLe w' hw') (by simp [evalW])).mp hrest
      refine ⟨w', hw', (hacc' (pairWord x w')).mpr ?_⟩
      simpa [OracleAltMachine.accepts, hlev', hpol'] using hM'

/-- Exact prefix-splitting characterization of `Π_{k+1}^P(A)`. -/
theorem inPiP_succ_iff (k : Nat) (A L : Word → Bool) :
    InPiP (k + 1) A L ↔
      ∃ (L' : Word → Bool) (c d : Nat), InSigmaP k A L' ∧
        ∀ x : Word, L x = true ↔ ∀ w : Word, w.length ≤ c * (x.length + 1) ^ d →
          L' (pairWord x w) = true := by
  rw [inPiP_iff_complement_inSigmaP, inSigmaP_succ_iff]
  constructor
  · rintro ⟨L', c, d, hL', hiff⟩
    refine ⟨fun z => !L' z, c, d, (inPiP_iff_complement_inSigmaP k A L').mp hL', fun x => ?_⟩
    have hx := hiff x
    simp only [Bool.not_eq_true', Bool.eq_false_iff] at hx ⊢
    constructor
    · intro hLx w hw hLw
      exact (hx.mpr ⟨w, hw, hLw⟩) hLx
    · intro hall
      by_contra hne
      obtain ⟨w, hw, hLw⟩ := hx.mp hne
      exact (hall w hw) hLw
  · rintro ⟨L', c, d, hL', hiff⟩
    refine ⟨fun z => !L' z, c, d, (inSigmaP_iff_complement_inPiP k A L').mp hL', fun x => ?_⟩
    have hx := hiff x
    simp only [Bool.not_eq_true', Bool.eq_false_iff]
    constructor
    · intro hne
      by_contra hno
      push Not at hno
      exact hne (hx.mpr fun w hw => hno w hw)
    · rintro ⟨w, hw, hf⟩ hLx
      exact hf (hx.mp hLx w hw)

/-- Boolean conjunction and disjunction closure of both `Σ_k^P(A)` and `Π_k^P(A)` for all `k`. -/
theorem inSigmaP_and_or_closed (A : Word → Bool) :
    ∀ (k : Nat),
      (∀ L₁ L₂, InSigmaP k A L₁ → InSigmaP k A L₂ →
        InSigmaP k A (fun x => L₁ x && L₂ x) ∧ InSigmaP k A (fun x => L₁ x || L₂ x)) ∧
      (∀ L₁ L₂, InPiP k A L₁ → InPiP k A L₂ →
        InPiP k A (fun x => L₁ x && L₂ x) ∧ InPiP k A (fun x => L₁ x || L₂ x)) := by
  intro k
  induction k with
  | zero =>
    have h0 : ∀ L₁ L₂, InSigmaP 0 A L₁ → InSigmaP 0 A L₂ →
        InSigmaP 0 A (fun x => L₁ x && L₂ x) ∧ InSigmaP 0 A (fun x => L₁ x || L₂ x) := by
      rintro L₁ L₂ ⟨M₁, hlev₁, _, hacc₁⟩ ⟨M₂, hlev₂, _, hacc₂⟩
      constructor
      · refine ⟨⟨0, true, 0, 0, .and M₁.verifier M₂.verifier⟩, rfl, rfl, fun x => ?_⟩
        have h1 := hacc₁ x; have h2 := hacc₂ x
        simp only [OracleAltMachine.accepts, hlev₁, hlev₂, evalAlt] at h1 h2 ⊢
        simp [evalB, h1, h2]
      · refine ⟨⟨0, true, 0, 0, .or M₁.verifier M₂.verifier⟩, rfl, rfl, fun x => ?_⟩
        have h1 := hacc₁ x; have h2 := hacc₂ x
        simp only [OracleAltMachine.accepts, hlev₁, hlev₂, evalAlt] at h1 h2 ⊢
        simp [evalB, h1, h2]
    refine ⟨h0, fun L₁ L₂ h₁ h₂ => ?_⟩
    have h := h0 L₁ L₂ ((inSigmaP_zero_iff_inPiP_zero A L₁).mpr h₁)
      ((inSigmaP_zero_iff_inPiP_zero A L₂).mpr h₂)
    exact ⟨(inSigmaP_zero_iff_inPiP_zero A _).mp h.1, (inSigmaP_zero_iff_inPiP_zero A _).mp h.2⟩
  | succ k ih =>
    have hSigma : ∀ L₁ L₂, InSigmaP (k + 1) A L₁ → InSigmaP (k + 1) A L₂ →
        InSigmaP (k + 1) A (fun x => L₁ x && L₂ x) ∧ InSigmaP (k + 1) A (fun x => L₁ x || L₂ x) := by
      intro L₁ L₂ h₁ h₂
      obtain ⟨L₁', c₁, d₁, hP₁, hiff₁⟩ := (inSigmaP_succ_iff k A L₁).mp h₁
      obtain ⟨L₂', c₂, d₂, hP₂, hiff₂⟩ := (inSigmaP_succ_iff k A L₂).mp h₂
      let f₁ : OracleWordOp := .pair (.fst .id) (.fst (.snd .id))
      let f₂ : OracleWordOp := .pair (.fst .id) (.snd (.snd .id))
      let g₁ : Word → Bool := fun z =>
        evalB A (.leLen (.fst (.snd .id)) (.polyPad c₁ d₁ (.fst .id))) z
      let g₂ : Word → Bool := fun z =>
        evalB A (.leLen (.snd (.snd .id)) (.polyPad c₂ d₂ (.fst .id))) z
      have hg₁ : InPiP k A g₁ :=
        inPiP_mono (Nat.zero_le k) ((inSigmaP_zero_iff_inPiP_zero A g₁).mp
          ⟨⟨0, true, 0, 0, .leLen (.fst (.snd .id)) (.polyPad c₁ d₁ (.fst .id))⟩, rfl, rfl,
            fun _ => by simp [g₁, OracleAltMachine.accepts, evalAlt]⟩)
      have hg₂ : InPiP k A g₂ :=
        inPiP_mono (Nat.zero_le k) ((inSigmaP_zero_iff_inPiP_zero A g₂).mp
          ⟨⟨0, true, 0, 0, .leLen (.snd (.snd .id)) (.polyPad c₂ d₂ (.fst .id))⟩, rfl, rfl,
            fun _ => by simp [g₂, OracleAltMachine.accepts, evalAlt]⟩)
      have hQ₁ : InPiP k A (fun z => g₁ z && L₁' (evalW A f₁ z)) :=
        (ih.2 _ _ hg₁ (inPiP_comp f₁ hP₁)).1
      have hQ₂ : InPiP k A (fun z => g₂ z && L₂' (evalW A f₂ z)) :=
        (ih.2 _ _ hg₂ (inPiP_comp f₂ hP₂)).1
      let C := 2 * c₁ + c₂ + 1
      let D := max d₁ d₂
      have hpair_le : ∀ (x w₁ w₂ : Word),
          w₁.length ≤ c₁ * (x.length + 1) ^ d₁ →
          w₂.length ≤ c₂ * (x.length + 1) ^ d₂ →
          (pairWord w₁ w₂).length ≤ C * (x.length + 1) ^ D := by
        intro x w₁ w₂ hw₁ hw₂
        rw [pairWord_length]
        set M := (x.length + 1) ^ D
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have h1 := poly_mono_M M hw₁ (le_max_left d₁ d₂) rfl
        have h2 := poly_mono_M M hw₂ (le_max_right d₁ d₂) rfl
        have hdist : C * M = 2 * (c₁ * M) + c₂ * M + M := by ring
        omega
      constructor
      · rw [inSigmaP_succ_iff]
        refine ⟨_, C, D, (ih.2 _ _ hQ₁ hQ₂).1, fun x => ?_⟩
        rw [Bool.and_eq_true, hiff₁ x, hiff₂ x]
        constructor
        · rintro ⟨⟨w₁, hw₁, h1⟩, ⟨w₂, hw₂, h2⟩⟩
          refine ⟨pairWord w₁ w₂, hpair_le x w₁ w₂ hw₁ hw₂, ?_⟩
          simp [g₁, g₂, f₁, f₂, evalB, evalW, unpairWord_pairWord, hw₁, hw₂, h1, h2]
        · rintro ⟨w, _, hboth⟩
          simp only [g₁, g₂, f₁, f₂, evalB, evalW, unpairWord_pairWord, Option.map_some,
            Option.getD_some, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq] at hboth
          exact ⟨⟨_, hboth.1.1, hboth.1.2⟩, ⟨_, hboth.2.1, hboth.2.2⟩⟩
      · rw [inSigmaP_succ_iff]
        refine ⟨_, C, D, (ih.2 _ _ hQ₁ hQ₂).2, fun x => ?_⟩
        rw [Bool.or_eq_true, hiff₁ x, hiff₂ x]
        constructor
        · rintro (⟨w₁, hw₁, h1⟩ | ⟨w₂, hw₂, h2⟩)
          · refine ⟨pairWord w₁ [], hpair_le x w₁ [] hw₁ (Nat.zero_le _), ?_⟩
            simp [g₁, g₂, f₁, f₂, evalB, evalW, unpairWord_pairWord, hw₁, h1]
          · refine ⟨pairWord [] w₂, hpair_le x [] w₂ (Nat.zero_le _) hw₂, ?_⟩
            simp [g₁, g₂, f₁, f₂, evalB, evalW, unpairWord_pairWord, hw₂, h2]
        · rintro ⟨w, _, heither⟩
          simp only [g₁, g₂, f₁, f₂, evalB, evalW, unpairWord_pairWord, Option.map_some,
            Option.getD_some, List.length_replicate, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at heither
          rcases heither with ⟨hw₁, h1⟩ | ⟨hw₂, h2⟩
          · exact Or.inl ⟨_, hw₁, h1⟩
          · exact Or.inr ⟨_, hw₂, h2⟩
    refine ⟨hSigma, fun L₁ L₂ h₁ h₂ => ?_⟩
    have hc₁ := (inPiP_iff_complement_inSigmaP (k + 1) A L₁).mp h₁
    have hc₂ := (inPiP_iff_complement_inSigmaP (k + 1) A L₂).mp h₂
    have hS := hSigma _ _ hc₁ hc₂
    constructor
    · rw [inPiP_iff_complement_inSigmaP]
      have hdm : (fun x => !(L₁ x && L₂ x)) = (fun x => !L₁ x || !L₂ x) := by
        funext x; simp [Bool.not_and]
      rw [hdm]; exact hS.2
    · rw [inPiP_iff_complement_inSigmaP]
      have hdm : (fun x => !(L₁ x || L₂ x)) = (fun x => !L₁ x && !L₂ x) := by
        funext x; simp [Bool.not_or]
      rw [hdm]; exact hS.1

/-- `Σ_k^P(A)` is closed under pointwise conjunction. -/
theorem inSigmaP_and {k : Nat} {A L₁ L₂ : Word → Bool}
    (h₁ : InSigmaP k A L₁) (h₂ : InSigmaP k A L₂) :
    InSigmaP k A (fun x => L₁ x && L₂ x) :=
  ((inSigmaP_and_or_closed A k).1 L₁ L₂ h₁ h₂).1

/-- `Σ_k^P(A)` is closed under pointwise disjunction. -/
theorem inSigmaP_or {k : Nat} {A L₁ L₂ : Word → Bool}
    (h₁ : InSigmaP k A L₁) (h₂ : InSigmaP k A L₂) :
    InSigmaP k A (fun x => L₁ x || L₂ x) :=
  ((inSigmaP_and_or_closed A k).1 L₁ L₂ h₁ h₂).2

/-- `Π_k^P(A)` is closed under pointwise conjunction. -/
theorem inPiP_and {k : Nat} {A L₁ L₂ : Word → Bool}
    (h₁ : InPiP k A L₁) (h₂ : InPiP k A L₂) :
    InPiP k A (fun x => L₁ x && L₂ x) :=
  ((inSigmaP_and_or_closed A k).2 L₁ L₂ h₁ h₂).1

/-- `Π_k^P(A)` is closed under pointwise disjunction. -/
theorem inPiP_or {k : Nat} {A L₁ L₂ : Word → Bool}
    (h₁ : InPiP k A L₁) (h₂ : InPiP k A L₂) :
    InPiP k A (fun x => L₁ x || L₂ x) :=
  ((inSigmaP_and_or_closed A k).2 L₁ L₂ h₁ h₂).2

/-- `OracleWordOp` hoisting an environment `env` from `pairWord x env` out past `k` witness
layers: maps `nestPairs (pairWord x env) ws` to `pairWord env (nestPairs x ws)`. -/
def wHoistEnv : Nat → OracleWordOp
  | 0 => .pair (.snd .id) (.fst .id)
  | k + 1 =>
    .pair (.fst (.comp (wHoistEnv k) (.fst .id)))
      (.pair (.snd (.comp (wHoistEnv k) (.fst .id))) (.snd .id))

private theorem evalAlt_hoist_subst (B : Word → Bool) (qImpl : OracleBoolOp) (env : Word)
    (V : OracleBoolOp) (m : Nat) :
    ∀ (k : Nat) (ex : Bool) (acc : Word),
      evalAlt B (.comp (substB qImpl V) (wHoistEnv k)) m k ex (pairWord acc env) ↔
        evalAlt (fun q => evalB B qImpl (pairWord env q)) V m k ex acc := by
  let A : Word → Bool := fun q => evalB B qImpl (pairWord env q)
  intro k
  induction k with
  | zero =>
    intro ex acc
    simp [evalAlt, evalB, wHoistEnv, evalW, unpairWord_pairWord, evalB_substB]
  | succ k ih =>
    intro ex acc
    let stepOp : OracleWordOp := .pair (.pair (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id))
    have hHoist : ∀ (j : Nat) (u : Word),
        evalW B (wHoistEnv (j + 1)) u =
          evalW B (wHoistEnv j) (evalW B (wMapBase stepOp j) u) := by
      intro j
      induction j with
      | zero =>
        intro u
        simp [wHoistEnv, wMapBase, stepOp, evalW, unpairWord_pairWord]
      | succ j ihj =>
        intro u
        let u1 := evalW B (.fst .id) u
        let u2 := evalW B (.snd .id) u
        have hrhs : evalW B (wHoistEnv (j + 1)) (evalW B (wMapBase stepOp (j + 1)) u) =
            pairWord (evalW B (.fst .id) (evalW B (wHoistEnv j) (evalW B (wMapBase stepOp j) u1)))
              (pairWord (evalW B (.snd .id)
                (evalW B (wHoistEnv j) (evalW B (wMapBase stepOp j) u1))) u2) := by
          change evalW B (wHoistEnv (j + 1)) (pairWord (evalW B (wMapBase stepOp j) u1) u2) = _
          simp only [wHoistEnv, evalW, unpairWord_pairWord, Option.map_some, Option.getD_some]
        rw [hrhs]
        change pairWord (evalW B (.fst .id) (evalW B (wHoistEnv (j + 1)) u1))
            (pairWord (evalW B (.snd .id) (evalW B (wHoistEnv (j + 1)) u1)) u2) = _
        rw [ihj u1]
    have hEq : ∀ z,
        evalB B (.comp (substB qImpl V) (wHoistEnv (k + 1))) z =
          evalB B (.comp (.comp (substB qImpl V) (wHoistEnv k)) (wMapBase stepOp k)) z := by
      intro z; simp [evalB, hHoist k z]
    cases ex with
    | true =>
      simp only [evalAlt]
      refine exists_congr fun w => and_congr_right fun _ => ?_
      rw [evalAlt_congr_verifier B m hEq k false (pairWord (pairWord acc env) w),
        evalAlt_comp_wMapBase B k stepOp _ m false (pairWord (pairWord acc env) w)]
      have hst : evalW B stepOp (pairWord (pairWord acc env) w) = pairWord (pairWord acc w) env := by
        simp [stepOp, evalW, unpairWord_pairWord]
      rw [hst]
      exact ih false (pairWord acc w)
    | false =>
      simp only [evalAlt]
      refine forall_congr' fun w => imp_congr_right fun _ => ?_
      rw [evalAlt_congr_verifier B m hEq k true (pairWord (pairWord acc env) w),
        evalAlt_comp_wMapBase B k stepOp _ m true (pairWord (pairWord acc env) w)]
      have hst : evalW B stepOp (pairWord (pairWord acc env) w) = pairWord (pairWord acc w) env := by
        simp [stepOp, evalW, unpairWord_pairWord]
      rw [hst]
      exact ih true (pairWord acc w)

/-- Bounded-length invariance of `evalAlt` when two oracles agree up to the query bound on all
nested `k`-witness tuples of length `≤ m`. -/
theorem evalAlt_congr_oracle_upto (V : OracleBoolOp) :
    ∀ (k : Nat), ∃ C D : Nat,
      ∀ (A₁ A₂ : Word → Bool) (m : Nat) (ex : Bool) (acc : Word),
        (∀ q : Word, q.length ≤ C * (acc.length + m + 1) ^ D → A₁ q = A₂ q) →
        (evalAlt A₁ V m k ex acc ↔ evalAlt A₂ V m k ex acc) := by
  intro k
  induction k with
  | zero =>
    obtain ⟨c, d, hagree⟩ := evalB_congr_of_agree_upto V
    refine ⟨c, d, fun A₁ A₂ m _ acc h => ?_⟩
    simp only [evalAlt]
    rw [hagree A₁ A₂ acc fun q hq => h q (Nat.le_trans hq
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega : acc.length + 1 ≤ acc.length + m + 1) d)))]
  | succ k ih =>
    obtain ⟨C, D, hih⟩ := ih
    refine ⟨C * 3 ^ D, D, fun A₁ A₂ m ex acc h => ?_⟩
    have hstep : ∀ w : Word, w.length ≤ m →
        ∀ q : Word, q.length ≤ C * ((pairWord acc w).length + m + 1) ^ D → A₁ q = A₂ q := by
      intro w hw q hq
      have hlen : (pairWord acc w).length + m + 1 ≤ 3 * (acc.length + m + 1) := by
        rw [pairWord_length]; omega
      have hpow : ((pairWord acc w).length + m + 1) ^ D ≤ 3 ^ D * (acc.length + m + 1) ^ D := by
        calc ((pairWord acc w).length + m + 1) ^ D
            ≤ (3 * (acc.length + m + 1)) ^ D := Nat.pow_le_pow_left hlen D
          _ = 3 ^ D * (acc.length + m + 1) ^ D := Nat.mul_pow 3 _ D
      exact h q (Nat.le_trans hq (by
        calc C * ((pairWord acc w).length + m + 1) ^ D
            ≤ C * (3 ^ D * (acc.length + m + 1) ^ D) := Nat.mul_le_mul_left C hpow
          _ = C * 3 ^ D * (acc.length + m + 1) ^ D := by ring))
    cases ex with
    | true =>
      exact exists_congr fun w => and_congr_right fun hw =>
        hih A₁ A₂ m false (pairWord acc w) (hstep w hw)
    | false =>
      exact forall_congr' fun w => imp_congr_right fun hw =>
        hih A₁ A₂ m true (pairWord acc w) (hstep w hw)

/-- **Sparse Oracle → Polynomial Advice (`Σ_k^P(S) ⊆ Σ_k^P/poly`):**
For every sparse oracle `S` and every level `k`, every language in `Σ_k^P(S)` belongs to
`Σ_k^P/poly`, witnessed explicitly by the sparse table advice `encodeSparseTable S (qBound n)`. -/
theorem inSigmaP_sparse_subset_advice {k : Nat} {S L : Word → Bool}
    (hS : IsSparse S) (hL : InSigmaP k S L) : InSigmaPAdvice k L := by
  obtain ⟨M, hlev, hpol, hacc⟩ := hL
  obtain ⟨Cq, Dq, hq⟩ := evalAlt_congr_oracle_upto M.verifier k
  let dTot := max 1 M.wDeg
  let cTot := 2 + M.wConst
  let qC := Cq * (cTot + 1) ^ Dq
  let qD := dTot * Dq
  let qBound (n : Nat) : Nat := qC * (n + 1) ^ qD
  have hqBound : ∀ x : Word,
      Cq * (x.length + M.wConst * (x.length + 1) ^ M.wDeg + 1) ^ Dq ≤ qBound x.length := by
    intro x
    have hsum : x.length + M.wConst * (x.length + 1) ^ M.wDeg ≤ cTot * (x.length + 1) ^ dTot := by
      have h1 : x.length + 1 ≤ (x.length + 1) ^ dTot :=
        Nat.le_self_pow (by omega : dTot ≠ 0) (x.length + 1)
      have h2 : M.wConst * (x.length + 1) ^ M.wDeg ≤ M.wConst * (x.length + 1) ^ dTot :=
        poly_mono_deg (le_max_right 1 M.wDeg)
      have hdist : cTot * (x.length + 1) ^ dTot =
          2 * (x.length + 1) ^ dTot + M.wConst * (x.length + 1) ^ dTot := by ring
      omega
    exact poly_comp_le hsum
  obtain ⟨cE, dE, hEncLen⟩ := encode_len_poly hS
  let a : Nat → Word := fun n => encodeSparseTable S (qBound n)
  let ca := cE * (qC + 1) ^ dE
  let da := qD * dE
  have ha : ∀ n : Nat, (a n).length ≤ ca * (n + 1) ^ da := fun n =>
    Nat.le_trans (hEncLen (qBound n)) (poly_comp_le (Nat.le_refl (qBound n)))
  let qTableImpl : OracleBoolOp :=
    .existsEntry (.fst .id) (.eq (.snd .id) (.snd (.fst .id)))
  let V' : OracleBoolOp :=
    .comp (.comp (substB qTableImpl M.verifier) (wHoistEnv k))
      (wClipAll (.polyPad M.wConst M.wDeg (.fst .id)) k)
  refine ⟨a, ca, da, ⟨k, true, M.wConst, M.wDeg, V'⟩, ha, rfl, rfl, fun x => ?_⟩
  have hx := hacc x
  simp only [OracleAltMachine.accepts, hlev, hpol] at hx ⊢
  rw [hx]
  have hle : M.wConst * (x.length + 1) ^ M.wDeg ≤
      M.wConst * ((pairWord x (a x.length)).length + 1) ^ M.wDeg := by
    refine Nat.mul_le_mul_left M.wConst (Nat.pow_le_pow_left ?_ M.wDeg)
    rw [pairWord_length]; omega
  rw [evalAlt_wClipAll emptyOracle k (.polyPad M.wConst M.wDeg (.fst .id))
    (.comp (substB qTableImpl M.verifier) (wHoistEnv k))
    (M.wConst * (x.length + 1) ^ M.wDeg)
    (M.wConst * ((pairWord x (a x.length)).length + 1) ^ M.wDeg)
    true (pairWord x (a x.length)) hle (by simp [evalW, unpairWord_pairWord])]
  rw [evalAlt_hoist_subst emptyOracle qTableImpl (a x.length) M.verifier
    (M.wConst * (x.length + 1) ^ M.wDeg) k true x]
  refine hq S _ (M.wConst * (x.length + 1) ^ M.wDeg) true x fun q hqlen => ?_
  have hqle : q.length ≤ qBound x.length := Nat.le_trans hqlen (hqBound x)
  have hlookup : evalB emptyOracle qTableImpl (pairWord (a x.length) q) = S q := by
    have hmem : (decodeSparseTable (a x.length)).any (fun w => w == q) = true ↔ S q = true := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨w, hw, heq⟩
        rw [beq_iff_eq] at heq; subst heq
        exact (decodeSparse_iff S hqle).mp hw
      · intro hSq
        exact ⟨q, (decodeSparse_iff S hqle).mpr hSq, beq_self_eq_true q⟩
    have hqeval : evalB emptyOracle qTableImpl (pairWord (a x.length) q) =
        (decodeWordList (a x.length)).any (fun w => w == q) := by
      simp [qTableImpl, evalB, evalW, unpairWord_pairWord]
    rw [hqeval]
    cases h1 : (decodeWordList (a x.length)).any (fun w => w == q) <;> cases h2 : S q
    · rfl
    · exact absurd (hmem.mpr h2) (by simp [decodeSparseTable, h1])
    · exact absurd (hmem.mp h1) (by simp [h2])
    · rfl
  exact hlookup.symm

/-- **Fixed Polynomial Advice → Sparse Oracle:**
For any polynomial-bounded advice sequence `a`, every language decided in `Σ_k^P` using advice `a`
belongs to `Σ_k^P(adviceToSparseOracle a)`. -/
theorem inSigmaP_fixedAdvice_subset_sparse {k ca da : Nat} {a : Nat → Word}
    (ha : ∀ n : Nat, (a n).length ≤ ca * (n + 1) ^ da)
    {L : Word → Bool}
    (hL : ∃ M : OracleAltMachine, M.levels = k ∧ M.startExist = true ∧
      ∀ x : Word, L x = true ↔ M.accepts emptyOracle (pairWord x (a x.length))) :
    InSigmaP k (adviceToSparseOracle a) L := by
  classical
  obtain ⟨M, hlev, hpol, hacc⟩ := hL
  let S := adviceToSparseOracle a
  let L_pair : Word → Bool := fun z => decide (M.accepts emptyOracle z)
  have hLpair : InSigmaP k S L_pair := by
    refine ⟨{ M with verifier := eraseOracleB M.verifier }, hlev, hpol, fun z => ?_⟩
    simp only [L_pair, decide_eq_true_eq, OracleAltMachine.accepts, hlev, hpol]
    exact evalAlt_congr_oracle_verifier emptyOracle S _
      (fun u => (evalB_eraseOracleB S M.verifier u).symm) k true z
  have hcomp := inSigmaP_comp (.pair .id (wRecoverAdvice ca da)) hLpair
  obtain ⟨M', hlev', hpol', hacc'⟩ := hcomp
  refine ⟨M', hlev', hpol', fun x => ?_⟩
  have hrec : evalW S (.pair .id (wRecoverAdvice ca da)) x = pairWord x (a x.length) := by
    simp only [evalW, S, evalW_wRecoverAdvice a ha x]
  have hx := hacc' x
  dsimp only at hx
  rw [hrec] at hx
  simp only [L_pair, decide_eq_true_eq] at hx
  exact (hacc x).trans hx

/-- **Polynomial Advice → Sparse Oracle (`Σ_k^P/poly` captured by sparse oracles):**
Every language `L ∈ Σ_k^P/poly` belongs to `Σ_k^P(S)` for an explicit sparse oracle `S`. -/
theorem inSigmaPAdvice_exists_sparse_oracle {k : Nat} {L : Word → Bool}
    (hL : InSigmaPAdvice k L) : ∃ S : Word → Bool, IsSparse S ∧ InSigmaP k S L := by
  obtain ⟨a, ca, da, M, ha, hlev, hpol, hacc⟩ := hL
  exact ⟨adviceToSparseOracle a, isSparse_adviceToSparseOracle a,
    inSigmaP_fixedAdvice_subset_sparse ha ⟨M, hlev, hpol, hacc⟩⟩

/-- Every sparse set belongs to `P/poly` (`InPPolyAdvice`). -/
theorem isSparse_in_PPoly {S : Word → Bool} (hS : IsSparse S) : InPPolyAdvice S :=
  inSigmaP_sparse_subset_advice hS ⟨⟨0, true, 0, 0, .query .id⟩, rfl, rfl, fun x => by
    simp [OracleAltMachine.accepts, evalAlt, evalB, evalW]⟩

/-! ## Section 6: Low, Generalized Low, Extended Low, and High Hierarchies -/

/-- The **Low Hierarchy `L_k`** inside `NP` (Schöning 1983, BBS 1986):
`A ∈ L_k` iff `A ∈ NP` and `Σ_k^P(A) ⊆ Σ_k^P`. -/
def InLow (k : Nat) (A : Word → Bool) : Prop :=
  InSigmaP 1 emptyOracle A ∧ ∀ L : Word → Bool, InSigmaP k A L → InSigmaP k emptyOracle L

/-- The **Generalized Low Hierarchy `GL_k`** (unrestricted `A`): `Σ_k^P(A) ⊆ Σ_k^P`. -/
def InGenLow (k : Nat) (A : Word → Bool) : Prop :=
  ∀ L : Word → Bool, InSigmaP k A L → InSigmaP k emptyOracle L

/-- An oracle `K` is **`NP`-hard under `P`-Turing reductions** iff `NP ⊆ P^K`. -/
def IsNPHard (K : Word → Bool) : Prop :=
  ∀ B : Word → Bool, InSigmaP 1 emptyOracle B → InSigmaP 0 K B

/-- The **Extended Low Hierarchy `EL_k`** (Balcázar–Book–Schöning 1986, Section 3):
`A ∈ EL_k` iff every language in `Σ_k^P(A)` belongs to `Σ_{k-1}^P(A ⊕ B)` for some `B ∈ NP`
(equivalently `Σ_k^P(A) ⊆ Σ_{k-1}^P(A ⊕ SAT)` for any `NP`-hard oracle `SAT`). -/
def InExtLow (k : Nat) (A : Word → Bool) : Prop :=
  ∀ L : Word → Bool, InSigmaP k A L →
    ∃ B : Word → Bool, InSigmaP 1 emptyOracle B ∧ InSigmaP (k - 1) (oracleJoin A B) L

/-- The **High Hierarchy `H_k`** inside `NP` (Schöning 1983, BBS 1986):
`A ∈ H_k` iff `A ∈ NP` and `Σ_{k+1}^P ⊆ Σ_k^P(A)`. -/
def InHigh (k : Nat) (A : Word → Bool) : Prop :=
  InSigmaP 1 emptyOracle A ∧ ∀ L : Word → Bool, InSigmaP (k + 1) emptyOracle L → InSigmaP k A L

/-- Every unrelativized `Σ_k^P` language belongs to `Σ_k^P(A)` for every oracle `A`. -/
theorem inSigmaP_empty_subset_any {k : Nat} (A : Word → Bool) {L : Word → Bool}
    (hL : InSigmaP k emptyOracle L) : InSigmaP k A L := by
  obtain ⟨M, hlev, hpol, hacc⟩ := hL
  refine ⟨{ M with verifier := eraseOracleB M.verifier }, hlev, hpol, fun x => ?_⟩
  have hx := hacc x
  simp only [OracleAltMachine.accepts, hlev, hpol] at hx ⊢
  rw [hx]
  exact evalAlt_congr_oracle_verifier emptyOracle A _
    (fun z => (evalB_eraseOracleB A M.verifier z).symm) k true x

/-- Oracle-join left inclusion: `Σ_k^P(A) ⊆ Σ_k^P(A ⊕ B)`. -/
theorem inSigmaP_oracleJoin_left {k : Nat} {A B L : Word → Bool}
    (hL : InSigmaP k A L) : InSigmaP k (oracleJoin A B) L := by
  obtain ⟨M, hlev, hpol, hacc⟩ := hL
  let qLeft : OracleBoolOp := .query (.cons false (.snd .id))
  let V' : OracleBoolOp := .comp (substB qLeft M.verifier) (.pair (.const []) .id)
  refine ⟨{ M with verifier := V' }, hlev, hpol, fun x => ?_⟩
  have hx := hacc x
  simp only [OracleAltMachine.accepts, hlev, hpol] at hx ⊢
  rw [hx]
  refine (evalAlt_congr_oracle_verifier (oracleJoin A B) A _ (fun z => ?_) k true x).symm
  simp only [V', evalB, evalW, evalB_substB]
  refine evalB_congr_queries fun q _ => ?_
  simp [qLeft, evalB, evalW, unpairWord_pairWord, oracleJoin]

/-- Oracle-join right inclusion: `Σ_k^P(B) ⊆ Σ_k^P(A ⊕ B)`. -/
theorem inSigmaP_oracleJoin_right {k : Nat} {A B L : Word → Bool}
    (hL : InSigmaP k B L) : InSigmaP k (oracleJoin A B) L := by
  obtain ⟨M, hlev, hpol, hacc⟩ := hL
  let qRight : OracleBoolOp := .query (.cons true (.snd .id))
  let V' : OracleBoolOp := .comp (substB qRight M.verifier) (.pair (.const []) .id)
  refine ⟨{ M with verifier := V' }, hlev, hpol, fun x => ?_⟩
  have hx := hacc x
  simp only [OracleAltMachine.accepts, hlev, hpol] at hx ⊢
  rw [hx]
  refine (evalAlt_congr_oracle_verifier (oracleJoin A B) B _ (fun z => ?_) k true x).symm
  simp only [V', evalB, evalW, evalB_substB]
  refine evalB_congr_queries fun q _ => ?_
  simp [qRight, evalB, evalW, unpairWord_pairWord, oracleJoin]

/-- Oracle-join right reduction transfer: if `B ∈ P^K`, then `Σ_k^P(A ⊕ B) ⊆ Σ_k^P(A ⊕ K)`. -/
theorem inSigmaP_oracleJoin_transfer_right {k : Nat} {A B K L : Word → Bool}
    (hBK : InSigmaP 0 K B) (hL : InSigmaP k (oracleJoin A B) L) :
    InSigmaP k (oracleJoin A K) L := by
  obtain ⟨MB, hlevB, _, haccB⟩ := hBK
  obtain ⟨M, hlev, hpol, hacc⟩ := hL
  let qRightK : OracleBoolOp := .query (.cons true (.snd .id))
  let vB_in_AK : OracleBoolOp := .comp (substB qRightK MB.verifier) (.pair (.const []) .id)
  let qJoinSim : OracleBoolOp :=
    .or (.and (.eq (.takeLen (.const [true]) (.snd .id)) (.const [false]))
          (.query (.cons false (.tail (.snd .id)))))
        (.and (.eq (.takeLen (.const [true]) (.snd .id)) (.const [true]))
          (.comp vB_in_AK (.tail (.snd .id))))
  let V' : OracleBoolOp := .comp (substB qJoinSim M.verifier) (.pair (.const []) .id)
  refine ⟨{ M with verifier := V' }, hlev, hpol, fun x => ?_⟩
  have hx := hacc x
  simp only [OracleAltMachine.accepts, hlev, hpol] at hx ⊢
  rw [hx]
  refine (evalAlt_congr_oracle_verifier (oracleJoin A K) (oracleJoin A B) _
    (fun z => ?_) k true x).symm
  simp only [V', evalB, evalW, evalB_substB]
  refine evalB_congr_queries fun q _ => ?_
  cases q with
  | nil =>
    simp [qJoinSim, evalB, evalW, unpairWord_pairWord, oracleJoin]
  | cons b tl =>
    cases b with
    | false =>
      simp [qJoinSim, evalB, evalW, unpairWord_pairWord, oracleJoin]
    | true =>
      have hvB : evalB (oracleJoin A K) vB_in_AK tl = B tl := by
        have htl := haccB tl
        simp only [OracleAltMachine.accepts, hlevB, evalAlt] at htl
        have heq : evalB (oracleJoin A K) vB_in_AK tl = evalB K MB.verifier tl := by
          simp only [vB_in_AK, evalB, evalW, evalB_substB]
          refine evalB_congr_queries fun q' _ => ?_
          simp [qRightK, evalB, evalW, unpairWord_pairWord, oracleJoin]
        rw [heq]
        cases h1 : evalB K MB.verifier tl <;> cases h2 : B tl
        · rfl
        · exact absurd (htl.mp h2) (by simp [h1])
        · exact absurd (htl.mpr h1) (by simp [h2])
        · rfl
      simp [qJoinSim, evalB, evalW, unpairWord_pairWord, oracleJoin, hvB]

/-- Every `EL_k` set collapses `Σ_k^P(A)` into `Σ_{k-1}^P(A ⊕ K)` for every `NP`-hard oracle `K`. -/
theorem inExtLow_imp_join_npHard {k : Nat} {A K : Word → Bool}
    (hEL : InExtLow k A) (hK : IsNPHard K) :
    ∀ L : Word → Bool, InSigmaP k A L → InSigmaP (k - 1) (oracleJoin A K) L := by
  intro L hL
  obtain ⟨B, hB, hLB⟩ := hEL L hL
  exact inSigmaP_oracleJoin_transfer_right (hK B hB) hLB

/-- One-step monotonicity of `GL_k`: `GL_k ⊆ GL_{k+1}`. -/
theorem inGenLow_mono_step {k : Nat} {A : Word → Bool} (h : InGenLow k A) :
    InGenLow (k + 1) A := by
  intro L hL
  obtain ⟨L', c, d, hP', hiff⟩ := (inSigmaP_succ_iff k A L).mp hL
  have hSc : InSigmaP k emptyOracle (fun z => !L' z) :=
    h _ ((inPiP_iff_complement_inSigmaP k A L').mp hP')
  have hPe : InPiP k emptyOracle L' := (inPiP_iff_complement_inSigmaP k emptyOracle L').mpr hSc
  exact (inSigmaP_succ_iff k emptyOracle L).mpr ⟨L', c, d, hPe, hiff⟩

/-- General level monotonicity of `GL_k`: `k ≤ k' → GL_k ⊆ GL_{k'}`. -/
theorem inGenLow_mono {k k' : Nat} {A : Word → Bool} (hle : k ≤ k') (h : InGenLow k A) :
    InGenLow k' A := by
  induction hle with
  | refl => exact h
  | step _ ih => exact inGenLow_mono_step ih

/-- Level monotonicity of `L_k`: `k ≤ k' → L_k ⊆ L_{k'}`. -/
theorem inLow_mono {k k' : Nat} {A : Word → Bool} (hle : k ≤ k') (h : InLow k A) :
    InLow k' A :=
  ⟨h.1, inGenLow_mono hle h.2⟩

/-- One-step monotonicity of `H_k`: `H_k ⊆ H_{k+1}`. -/
theorem inHigh_mono_step {k : Nat} {A : Word → Bool} (h : InHigh k A) :
    InHigh (k + 1) A := by
  refine ⟨h.1, fun L hL => ?_⟩
  obtain ⟨L', c, d, hP', hiff⟩ := (inSigmaP_succ_iff (k + 1) emptyOracle L).mp hL
  have hSc : InSigmaP k A (fun z => !L' z) :=
    h.2 _ ((inPiP_iff_complement_inSigmaP (k + 1) emptyOracle L').mp hP')
  have hPA : InPiP k A L' := (inPiP_iff_complement_inSigmaP k A L').mpr hSc
  exact (inSigmaP_succ_iff k A L).mpr ⟨L', c, d, hPA, hiff⟩

/-- General level monotonicity of `H_k`: `k ≤ k' → H_k ⊆ H_{k'}`. -/
theorem inHigh_mono {k k' : Nat} {A : Word → Bool} (hle : k ≤ k') (h : InHigh k A) :
    InHigh k' A := by
  induction hle with
  | refl => exact h
  | step _ ih => exact inHigh_mono_step ih

/-- One-step monotonicity of `EL_k` for `k ≥ 1`: `EL_k ⊆ EL_{k+1}`. -/
theorem inExtLow_mono_step {k : Nat} {A : Word → Bool} (hk : 1 ≤ k) (h : InExtLow k A) :
    InExtLow (k + 1) A := by
  intro L hL
  obtain ⟨L', c, d, hP', hiff⟩ := (inSigmaP_succ_iff k A L).mp hL
  obtain ⟨B, hB, hLB⟩ := h (fun z => !L' z) ((inPiP_iff_complement_inSigmaP k A L').mp hP')
  have hPe : InPiP (k - 1) (oracleJoin A B) L' :=
    (inPiP_iff_complement_inSigmaP (k - 1) (oracleJoin A B) L').mpr hLB
  have hS := (inSigmaP_succ_iff (k - 1) (oracleJoin A B) L).mpr ⟨L', c, d, hPe, hiff⟩
  have hkeq : k - 1 + 1 = k := by omega
  rw [hkeq] at hS
  exact ⟨B, hB, hS⟩

/-- General level monotonicity of `EL_k` for `1 ≤ k ≤ k'`: `EL_k ⊆ EL_{k'}`. -/
theorem inExtLow_mono {k k' : Nat} {A : Word → Bool} (hk : 1 ≤ k) (hle : k ≤ k')
    (h : InExtLow k A) : InExtLow k' A := by
  induction hle with
  | refl => exact h
  | step hle' ih => exact inExtLow_mono_step (Nat.le_trans hk hle') ih

end PNP.BBS86

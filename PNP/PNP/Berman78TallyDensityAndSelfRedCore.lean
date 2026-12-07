/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Clocked Machines, Tally and Sparse Density, and Disjunctive Self-Reducibility

This module lays the concrete computational and structural foundations for Piotr Berman's
*"Relationship between density and deterministic complexity of NP-complete languages"*
(*Automata, Languages and Programming*, 5th ICALP '78, LNCS Vol. 62, pp. 63–71, 1978,
`doi:10.1007/3-540-08860-1_6`).

## Main Components

1. **Binary Words, Tally and Sparse Density, and Exact Cumulative Census (`Section 1`):**
   - `Word := List Bool`, `Lang := Word → Bool`, `complLang`, `tallyWord`, `isTallyWord`,
     `IsTally`.
   - Exact enumerators `allWords n` (for `{0, 1}^n`, length `2^n`) and `allWordsLe m` (for
     `{0, 1}^{≤ m}`, length `2^(m+1) - 1`), cumulative census `censusLe S m`, `IsSparse`, and
     exponential density `HasExpDensity`.
   - Core density lemmas: every tally set is sparse (`isTally_implies_isSparse`), every set with
     exponential density is non-sparse (`hasExpDensity_implies_not_isSparse`), no set and its
     complement are both sparse (`isSparse_implies_not_isSparse_compl`), and injectivity on a
     fixed-length slice `{0, 1}^n` implies `2^n ≤ censusLe S M` (`censusLe_ge_of_inj_on_slice`).
   - Self-delimiting pairing (`pairWord`/`unpairWord`), word-list encoding
     (`encodeWordList`/`decodeWordList`), LSB-first bit-nat codec (`bitsToNat`/`natToBits`),
     fixed-width bitstrings (`fixedBits`), and lexicographic fixed-length successor (`nextLex`).
2. **Concrete Bit-Charged Clocked Word Machine `WProg` (`Section 2`):**
   - Finite syntactic program language `WProg` with explicit unary/binary bit-word primitives
     (`WUnOp`, `WBinOp`), bounded iteration (`loopBits`), and step-charged universal simulation
     (`simProg`), plus explicit Gödel numbering (`encodeProg`/`decodeProg`, proved left inverse
     `decodeProg_encodeProg`).
   - Well-founded step-bounded evaluator `evalW`/`evalLoop` with fuel monotonicity
     (`evalW_fuel_mono`), step-budget soundness (`evalW_used_le`), linear output-length bound
     (`evalW_length_le`), and closure/sanitization (`WProg.sanitize`) enabling shift-free
     composition.
   - Concrete complexity classes `PolyTimeFn`, `InP`, `InNP`, `InE = DTIME(2^{O(n)})`,
     polynomial-time many-one reducibility `RedM` (`≤_m^p`), one-truth-table reducibility
     `Red1TT` (`≤_{1-tt}^p`), hardness `IsMHard`, and completeness `IsMComplete`, together with
     a verified `PolyTimeFn` combinator library (composition, conditionals, pairing, word-list
     folds, maps, filters, and `all`/`any`).
3. **Concrete `CNF-SAT` and Disjunctive / Conjunctive Self-Reducibility (`Section 3`):**
   - Concrete propositional `CNF` formulas (`Lit`, `Clause`, `CNF`), exact evaluation
     (`evalWord`, `satCNF`), variable-0 substitution (`substClause`, `substCNF`), canonical
     self-delimiting binary encoding (`encodeCNF`/`decodeCNF`), and `cnfSatLang`.
   - Concrete `InNP cnfSatLang` proof via a compiled polynomial-time `WProg` verifier.
   - General `DisjSelfReducible` and `ConjSelfReducible` structures with polynomial-time
     `WProg` components and exact De Morgan duality (`DisjSelfReducible.compl_conj`), ready for
     the `cnfSatLang` instantiation and Berman's tree-pruning algorithm in
     `Berman78TreePruningAndTallyCollapseCore`.
-/

set_option autoImplicit false

namespace PNP.Berman78TallyDensityAndSelfRedCore

/-! ## Section 1: Binary Words, Density, Census, and Codecs -/

/-- Binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary words. -/
abbrev Lang := Word → Bool

/-- Complement of a binary language. -/
def complLang (A : Lang) : Lang := fun x => !A x

/-- Double complement of a language is the original language. -/
@[simp] theorem complLang_complLang (A : Lang) : complLang (complLang A) = A := by
  funext x; simp [complLang]

/-- The `k`-th tally word `1^k` (`k` copies of `true`). -/
def tallyWord (k : Nat) : Word := List.replicate k true

/-- Length of `tallyWord k` is `k`. -/
@[simp] theorem tallyWord_length (k : Nat) : (tallyWord k).length = k := by
  simp [tallyWord]

/-- Executable predicate recognizing tally words in `1^*`. -/
def isTallyWord (w : Word) : Bool := w.all id

/-- `tallyWord k` always passes `isTallyWord`. -/
@[simp] theorem isTallyWord_tallyWord (k : Nat) : isTallyWord (tallyWord k) = true := by
  simp [isTallyWord, tallyWord]

/-- A word passes `isTallyWord` iff it equals `tallyWord w.length`. -/
theorem isTallyWord_eq_true_iff (w : Word) :
    isTallyWord w = true ↔ w = tallyWord w.length := by
  induction w with
  | nil => simp [isTallyWord, tallyWord]
  | cons b bs ih =>
      cases b with
      | false => simp [isTallyWord, tallyWord, List.replicate_succ]
      | true =>
          simp only [isTallyWord, List.all_cons, id_eq, Bool.true_and, List.length_cons,
            tallyWord, List.replicate_succ, List.cons.injEq, true_and]
          exact ih

/-- A language `T` is a tally language (`T ⊆ 1^*`) if every accepted word is a tally word. -/
def IsTally (T : Lang) : Prop := ∀ w : Word, T w = true → isTallyWord w = true

/-- Exact list enumeration of all `2^n` binary words of length `n`. -/
def allWords : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

/-- `allWords n` contains exactly `2^n` words. -/
@[simp] theorem allWords_length (n : Nat) : (allWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [allWords, List.length_append, List.length_map, ih, pow_succ]
      omega

/-- A word belongs to `allWords n` iff its length equals `n`. -/
theorem mem_allWords_iff (n : Nat) (w : Word) : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
      simp only [allWords, List.mem_singleton, List.length_eq_zero_iff]
  | succ n ih =>
      simp only [allWords, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · simp [(ih u).mp hu]
        · simp [(ih u).mp hu]
      · intro hlen
        cases w with
        | nil => simp at hlen
        | cons b u =>
            have hu : u.length = n := by simpa using hlen
            cases b
            · exact Or.inl ⟨u, (ih u).mpr hu, rfl⟩
            · exact Or.inr ⟨u, (ih u).mpr hu, rfl⟩

/-- `allWords n` has no duplicate entries. -/
theorem allWords_nodup (n : Nat) : (allWords n).Nodup := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
      rw [allWords, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
        ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
      intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨u, _, rfl⟩
      rcases hy with ⟨v, _, rfl⟩
      simp at hxy

/-- Exact list enumeration of all binary words of length at most `m`. -/
def allWordsLe : Nat → List Word
  | 0 => allWords 0
  | m + 1 => allWordsLe m ++ allWords (m + 1)

/-- A word belongs to `allWordsLe m` iff its length is at most `m`. -/
theorem mem_allWordsLe_iff (m : Nat) (w : Word) : w ∈ allWordsLe m ↔ w.length ≤ m := by
  induction m with
  | zero =>
      simp [allWordsLe, mem_allWords_iff]
  | succ m ih =>
      simp only [allWordsLe, List.mem_append, ih, mem_allWords_iff]
      omega

/-- `allWordsLe m` has no duplicate entries. -/
theorem allWordsLe_nodup (m : Nat) : (allWordsLe m).Nodup := by
  induction m with
  | zero => exact allWords_nodup 0
  | succ m ih =>
      rw [allWordsLe, List.nodup_append]
      refine ⟨ih, allWords_nodup (m + 1), ?_⟩
      intro x hx y hy hxy
      subst hxy
      have h1 : x.length ≤ m := (mem_allWordsLe_iff m x).mp hx
      have h2 : x.length = m + 1 := (mem_allWords_iff (m + 1) x).mp hy
      omega

/-- Exact count of words in `allWordsLe m`: `2^(m + 1) - 1`. -/
theorem allWordsLe_length (m : Nat) : (allWordsLe m).length = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [allWordsLe, List.length_append, ih, allWords_length]
      have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      rw [pow_succ]
      omega

/-- Exact slice census `|{w ∈ {0, 1}^n | S w = true}|`. -/
def censusEq (S : Lang) (n : Nat) : Nat := ((allWords n).filter S).length

/-- Exact cumulative census `|{w ∈ {0, 1}^{≤ m} | S w = true}|`. -/
def censusLe (S : Lang) (m : Nat) : Nat := ((allWordsLe m).filter S).length

/-- Cumulative census is monotone in the length bound `m`. -/
theorem censusLe_mono (S : Lang) {m₁ m₂ : Nat} (h : m₁ ≤ m₂) :
    censusLe S m₁ ≤ censusLe S m₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
      unfold censusLe
      rw [allWordsLe, List.filter_append, List.length_append]
      exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Exact slice census at length `n ≤ m` is bounded by cumulative census at `m`. -/
theorem censusEq_le_censusLe (S : Lang) {n m : Nat} (h : n ≤ m) :
    censusEq S n ≤ censusLe S m := by
  cases n with
  | zero =>
      exact censusLe_mono S h
  | succ k =>
      have h1 : censusEq S (k + 1) ≤ censusLe S (k + 1) := by
        unfold censusEq censusLe
        rw [allWordsLe, List.filter_append, List.length_append]
        exact Nat.le_add_left _ _
      exact Nat.le_trans h1 (censusLe_mono S h)

/-- Helper: length of a `Nodup` list is bounded by length of another list containing all its
elements. -/
theorem nodup_length_le_of_subset {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  have h1 : l₁.toFinset.card = l₁.length := List.toFinset_card_of_nodup hnd
  have h2 : l₂.toFinset.card ≤ l₂.length := List.toFinset_card_le l₂
  have hsubF : l₁.toFinset ⊆ l₂.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have hcard : l₁.toFinset.card ≤ l₂.toFinset.card := Finset.card_le_card hsubF
  omega

/-- Every tally language has cumulative census at most `m + 1`. -/
theorem censusLe_tally_le {T : Lang} (hT : IsTally T) (m : Nat) :
    censusLe T m ≤ m + 1 := by
  let ws := (allWordsLe m).filter T
  have hnd : ws.Nodup := (allWordsLe_nodup m).filter T
  have hmap_nd : (ws.map List.length).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    intro x hx y hy hlen
    have hxT : T x = true := (List.mem_filter.mp hx).2
    have hyT : T y = true := (List.mem_filter.mp hy).2
    rw [(isTallyWord_eq_true_iff x).mp (hT x hxT),
        (isTallyWord_eq_true_iff y).mp (hT y hyT), hlen]
  have hsub : ∀ k ∈ ws.map List.length, k ∈ List.range (m + 1) := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨w, hw, rfl⟩
    have hmem : w ∈ allWordsLe m := (List.mem_filter.mp hw).1
    have hle : w.length ≤ m := (mem_allWordsLe_iff m w).mp hmem
    rw [List.mem_range]
    omega
  have hle := nodup_length_le_of_subset hmap_nd hsub
  simp only [List.length_map, List.length_range] at hle
  exact hle

/-- Cumulative censuses of a language and its complement sum to `2^(m + 1) - 1`. -/
theorem censusLe_compl_add (S : Lang) (m : Nat) :
    censusLe S m + censusLe (complLang S) m = 2 ^ (m + 1) - 1 := by
  unfold censusLe complLang
  have hpart : ∀ (l : List Word),
      (l.filter S).length + (l.filter (fun x => !S x)).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
        cases hSa : S a <;> simp [hSa] <;> omega
  rw [hpart (allWordsLe m), allWordsLe_length]

/-- If `f` is injective on `{0, 1}^n`, maps every `w ∈ {0, 1}^n` to a word of length `≤ M`,
and sends every `w ∈ {0, 1}^n` into `S`, then `2^n ≤ censusLe S M`. -/
theorem censusLe_ge_of_inj_on_slice (S : Lang) (f : Word → Word) (n M : Nat)
    (hinj : ∀ u v : Word, u.length = n → v.length = n → f u = f v → u = v)
    (hlen : ∀ w : Word, w.length = n → (f w).length ≤ M)
    (hmem : ∀ w : Word, w.length = n → S (f w) = true) :
    2 ^ n ≤ censusLe S M := by
  have hnd : ((allWords n).map f).Nodup := by
    rw [List.nodup_map_iff_inj_on (allWords_nodup n)]
    intro u hu v hv heq
    exact hinj u v ((mem_allWords_iff n u).mp hu) ((mem_allWords_iff n v).mp hv) heq
  have hsub : ∀ y ∈ (allWords n).map f, y ∈ (allWordsLe M).filter S := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨w, hw, rfl⟩
    have hwn : w.length = n := (mem_allWords_iff n w).mp hw
    exact List.mem_filter.mpr ⟨(mem_allWordsLe_iff M (f w)).mpr (hlen w hwn), hmem w hwn⟩
  have hle := nodup_length_le_of_subset hnd hsub
  simp only [List.length_map, allWords_length] at hle
  exact hle

/-- A language `S` is sparse if its cumulative census is bounded by a polynomial. -/
def IsSparse (S : Lang) : Prop :=
  ∃ c d : Nat, ∀ m : Nat, censusLe S m ≤ c * (m + 1) ^ d

/-- A language `S` has exponential (subexponential-in-output-length) density in Berman's sense
if for some polynomial `c * (n + 1)^d`, arbitrarily large `n` satisfy `2^n ≤ censusLe S (c * (n + 1)^d)`. -/
def HasExpDensity (S : Lang) : Prop :=
  ∃ c d : Nat, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ 2 ^ n ≤ censusLe S (c * (n + 1) ^ d)

/-- Every tally language is sparse (with linear bound `m + 1`). -/
theorem isTally_implies_isSparse {T : Lang} (hT : IsTally T) : IsSparse T :=
  ⟨1, 1, fun m => by simpa using censusLe_tally_le hT m⟩

/-- Elementary bound: `k < 2^k` for every `k : Nat`. -/
private theorem lt_two_pow (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [pow_succ]
      omega

/-- Elementary polynomial-vs-exponential domination: for any `c, d : Nat`, there exists `N₀`
such that `c * (n + 1)^d < 2^n` for all `n ≥ N₀`. -/
theorem poly_lt_two_pow_eventually (c d : Nat) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → c * (n + 1) ^ d < 2 ^ n := by
  have hlin : ∀ m : Nat, ∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n → n + 1 < 2 ^ (n / (m + 1)) := by
    intro m
    have hbase : ∀ r : Nat, (r + 1) * (2 * r + 8) < 2 ^ (2 * r + 6) := by
      intro r
      induction r with
      | zero => decide
      | succ r ih =>
          have hpow : 2 ^ (2 * (r + 1) + 6) = 4 * 2 ^ (2 * r + 6) := by
            rw [show 2 * (r + 1) + 6 = (2 * r + 6) + 2 by omega, pow_add]
            ring
          rw [hpow]
          nlinarith
    have hstep : ∀ k : Nat, 2 * m + 6 ≤ k → (m + 1) * (k + 2) < 2 ^ k := by
      intro k hk
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction t with
      | zero => simpa [Nat.add_zero] using hbase m
      | succ t ih =>
          rw [show 2 * m + 6 + (t + 1) = (2 * m + 6 + t) + 1 by omega, pow_succ]
          have h1 : m + 1 < (m + 1) * (2 * m + 6 + t + 2) := by nlinarith
          have h2 := ih (by omega)
          nlinarith
    refine ⟨(m + 1) * (2 * m + 6), fun n hn => ?_⟩
    have hq : 2 * m + 6 ≤ n / (m + 1) := by
      exact (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr (by rw [Nat.mul_comm]; exact hn)
    have hdiv : n < (m + 1) * (n / (m + 1) + 1) := by
      have hmod := Nat.div_add_mod n (m + 1)
      have hlt := Nat.mod_lt n (Nat.succ_pos m)
      nlinarith
    have hlt2 := hstep (n / (m + 1)) hq
    nlinarith
  obtain ⟨N₁, hN₁⟩ := hlin d
  refine ⟨max N₁ (c * (d + 1)), fun n hn => ?_⟩
  have h1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have h2 : c * (d + 1) ≤ n := le_trans (le_max_right _ _) hn
  have hq := hN₁ n h1
  have hc : c ≤ n / (d + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr h2
  have hc2 : c < 2 ^ (n / (d + 1)) := lt_of_le_of_lt hc (lt_two_pow _)
  have hpow_d : (n + 1) ^ d ≤ (2 ^ (n / (d + 1))) ^ d :=
    Nat.pow_le_pow_left (Nat.le_of_lt hq) d
  have hmul : c * (n + 1) ^ d < 2 ^ (n / (d + 1)) * (2 ^ (n / (d + 1))) ^ d := by
    have hpos : 0 < (2 ^ (n / (d + 1))) ^ d := Nat.pos_of_ne_zero (by positivity)
    calc c * (n + 1) ^ d
        ≤ c * (2 ^ (n / (d + 1))) ^ d := Nat.mul_le_mul_left c hpow_d
      _ < 2 ^ (n / (d + 1)) * (2 ^ (n / (d + 1))) ^ d :=
          Nat.mul_lt_mul_of_pos_right hc2 hpos
  have hexp : 2 ^ (n / (d + 1)) * (2 ^ (n / (d + 1))) ^ d ≤ 2 ^ n := by
    rw [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
    have hdm : (d + 1) * (n / (d + 1)) ≤ n := Nat.mul_div_le n (d + 1)
    nlinarith
  exact lt_of_lt_of_le hmul hexp

/-- Every language with exponential density is non-sparse. -/
theorem hasExpDensity_implies_not_isSparse {S : Lang} (hE : HasExpDensity S) :
    ¬ IsSparse S := by
  intro hSp
  rcases hE with ⟨ce, de, hExp⟩
  rcases hSp with ⟨cs, ds, hSparse⟩
  -- For any `n`, `censusLe S (ce * (n + 1)^de) ≤ cs * (ce * (n + 1)^de + 1)^ds
  -- ≤ cs * ((ce + 1) * (n + 1)^de)^ds = cs * (ce + 1)^ds * (n + 1)^(de * ds)`.
  obtain ⟨N₀, hN₀⟩ := poly_lt_two_pow_eventually (cs * (ce + 1) ^ ds) (de * ds)
  obtain ⟨n, hn, h2n⟩ := hExp N₀
  have hsp := hSparse (ce * (n + 1) ^ de)
  have hbase : ce * (n + 1) ^ de + 1 ≤ (ce + 1) * (n + 1) ^ de := by
    have hpos : 1 ≤ (n + 1) ^ de := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  have hpow : (ce * (n + 1) ^ de + 1) ^ ds ≤ ((ce + 1) * (n + 1) ^ de) ^ ds :=
    Nat.pow_le_pow_left hbase ds
  have hrew : ((ce + 1) * (n + 1) ^ de) ^ ds = (ce + 1) ^ ds * (n + 1) ^ (de * ds) := by
    rw [Nat.mul_pow, ← pow_mul]
  have hub : cs * (ce * (n + 1) ^ de + 1) ^ ds ≤
      (cs * (ce + 1) ^ ds) * (n + 1) ^ (de * ds) := by
    calc cs * (ce * (n + 1) ^ de + 1) ^ ds
        ≤ cs * ((ce + 1) * (n + 1) ^ de) ^ ds := Nat.mul_le_mul_left cs hpow
      _ = (cs * (ce + 1) ^ ds) * (n + 1) ^ (de * ds) := by rw [hrew]; ring
  have hlt := hN₀ n hn
  omega

/-- No language and its complement can both be sparse. -/
theorem isSparse_implies_not_isSparse_compl {S : Lang} (hS : IsSparse S) :
    ¬ IsSparse (complLang S) := by
  intro hC
  rcases hS with ⟨c₁, d₁, h₁⟩
  rcases hC with ⟨c₂, d₂, h₂⟩
  let c := c₁ + c₂ + 1
  let d := max d₁ d₂
  obtain ⟨N₀, hN₀⟩ := poly_lt_two_pow_eventually c d
  have hsum := censusLe_compl_add S N₀
  have hle1 : censusLe S N₀ ≤ c₁ * (N₀ + 1) ^ d := by
    refine le_trans (h₁ N₀) (Nat.mul_le_mul_left c₁ ?_)
    exact Nat.pow_le_pow_right (Nat.succ_pos N₀) (le_max_left d₁ d₂)
  have hle2 : censusLe (complLang S) N₀ ≤ c₂ * (N₀ + 1) ^ d := by
    refine le_trans (h₂ N₀) (Nat.mul_le_mul_left c₂ ?_)
    exact Nat.pow_le_pow_right (Nat.succ_pos N₀) (le_max_right d₁ d₂)
  have hlt := hN₀ N₀ (Nat.le_refl N₀)
  have hpos : 1 ≤ (N₀ + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos N₀)
  have hpow2 : 2 ^ (N₀ + 1) = 2 * 2 ^ N₀ := by rw [pow_succ]; ring
  have hcomb : censusLe S N₀ + censusLe (complLang S) N₀ + 1 ≤ c * (N₀ + 1) ^ d := by
    dsimp only [c]
    nlinarith
  omega

/-- Self-delimiting unary prefix: `n` `true` bits terminated by a single `false` bit. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parse a leading `unary n` prefix, returning `(n, rest)` or `none` if malformed. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (parseUnary xs).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [unary, parseUnary]
  | succ n ih =>
      simp only [unary, List.replicate_succ, List.cons_append, parseUnary]
      rw [show List.replicate n true ++ [false] ++ rest = unary n ++ rest from rfl, ih]
      rfl

/-- Any word parsed by `parseUnary` has canonical form `unary n ++ rest`. -/
theorem parseUnary_sound {xs : Word} {n : Nat} {rest : Word}
    (h : parseUnary xs = some (n, rest)) : xs = unary n ++ rest := by
  induction xs generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b xs ih =>
      cases b with
      | false =>
          simp [parseUnary] at h; rcases h with ⟨rfl, rfl⟩; simp [unary]
      | true =>
          simp only [parseUnary, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨m, r⟩, hm, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          simpa [unary, List.replicate_succ] using congrArg (List.cons true) (ih hm)

/-- Self-delimiting pairing of two binary words: `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word := unary x.length ++ x ++ y

/-- Exact bit length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by
  simp [pairWord]; omega

/-- `pairWord x y` is never `[]`. -/
@[simp] theorem pairWord_ne_nil (x y : Word) : pairWord x y ≠ [] := by
  intro h; have hl := congrArg List.length h; simp at hl

/-- Inverse decoder for `pairWord`. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  match parseUnary xs with
  | none => none
  | some (n, rest) =>
      if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) := by
  unfold unpairWord pairWord
  rw [List.append_assoc, parseUnary_append]
  simp

/-- Soundness of `unpairWord`: `unpairWord xs = some (x, y)` implies `xs = pairWord x y`. -/
theorem unpairWord_sound {xs x y : Word} (h : unpairWord xs = some (x, y)) :
    xs = pairWord x y := by
  unfold unpairWord at h
  cases hp : parseUnary xs with
  | none => simp [hp] at h
  | some p =>
      rcases p with ⟨n, rest⟩
      simp only [hp] at h
      split at h
      · next hle =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have htake : (rest.take n).length = n := by simp [Nat.min_eq_left hle]
          calc xs = unary n ++ rest := parseUnary_sound hp
            _ = unary (rest.take n).length ++ (rest.take n ++ rest.drop n) := by
                rw [htake, List.take_append_drop]
            _ = pairWord (rest.take n) (rest.drop n) := by
                simp [pairWord, List.append_assoc]
      · simp at h

/-- Total first projection of a paired word (defaults to `[]` if malformed). -/
def fstWord (xs : Word) : Word := (unpairWord xs).map Prod.fst |>.getD []

/-- Total second projection of a paired word (defaults to `[]` if malformed). -/
def sndWord (xs : Word) : Word := (unpairWord xs).map Prod.snd |>.getD []

/-- `fstWord (pairWord x y) = x`. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by
  simp [fstWord]

/-- `sndWord (pairWord x y) = y`. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by
  simp [sndWord]

/-- `fstWord` never increases word length. -/
theorem fstWord_length_le (xs : Word) : (fstWord xs).length ≤ xs.length := by
  unfold fstWord
  cases hu : unpairWord xs with
  | none => simp
  | some p => simp only [Option.map_some, Option.getD_some]; rw [unpairWord_sound hu, pairWord_length]; omega

/-- `sndWord` never increases word length. -/
theorem sndWord_length_le (xs : Word) : (sndWord xs).length ≤ xs.length := by
  unfold sndWord
  cases hu : unpairWord xs with
  | none => simp
  | some p => simp only [Option.map_some, Option.getD_some]; rw [unpairWord_sound hu, pairWord_length]; omega

/-- `sndWord` strictly decreases length on any validly paired word. -/
theorem sndWord_length_lt_of_unpair {xs x y : Word} (h : unpairWord xs = some (x, y)) :
    y.length < xs.length := by
  rw [unpairWord_sound h, pairWord_length]; omega

/-- Exact validity characterization: `xs` is a valid pair iff `pairWord (fstWord xs) (sndWord xs) = xs`. -/
theorem is_valid_pair_iff (xs : Word) :
    (∃ x y, unpairWord xs = some (x, y)) ↔ pairWord (fstWord xs) (sndWord xs) = xs := by
  constructor
  · rintro ⟨x, y, h⟩
    have hs := unpairWord_sound h
    rw [hs, fstWord_pairWord, sndWord_pairWord]
  · intro h
    refine ⟨fstWord xs, sndWord xs, ?_⟩
    conv_lhs => rw [← h]
    exact unpairWord_pairWord (fstWord xs) (sndWord xs)

/-- Encode a finite list of binary words as nested `pairWord` cells terminated by `[]`. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- `encodeWordList []` is empty. -/
@[simp] theorem encodeWordList_nil : encodeWordList [] = [] := rfl

/-- `encodeWordList (w :: ws)` is `pairWord w (encodeWordList ws)`. -/
@[simp] theorem encodeWordList_cons (w : Word) (ws : List Word) :
    encodeWordList (w :: ws) = pairWord w (encodeWordList ws) := rfl

/-- Nonempty word lists have nonempty encodings. -/
theorem encodeWordList_ne_nil {w : Word} {ws : List Word} :
    encodeWordList (w :: ws) ≠ [] := by
  simp [encodeWordList]

/-- Length of `ws` is bounded by the bit length of `encodeWordList ws`. -/
theorem list_length_le_encodeWordList (ws : List Word) :
    ws.length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [encodeWordList]; omega

/-- Fuel-bounded decoder inverting `encodeWordList`. -/
def decodeWordListAux : Nat → Word → Option (List Word)
  | 0, [] => some []
  | 0, _ :: _ => none
  | _, [] => some []
  | fuel + 1, xs@(_ :: _) =>
      match unpairWord xs with
      | none => none
      | some (w, rest) => (decodeWordListAux fuel rest).map (w :: ·)

/-- Canonical strict decoder for `encodeWordList` (rejects malformed inputs with `none`). -/
def decodeWordList (xs : Word) : Option (List Word) :=
  decodeWordListAux xs.length xs

private theorem decodeWordListAux_encodeWordList :
    ∀ (ws : List Word) (fuel : Nat), ws.length ≤ fuel →
      decodeWordListAux fuel (encodeWordList ws) = some ws
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | w :: ws, fuel + 1, hle => by
      have hne : encodeWordList (w :: ws) ≠ [] := encodeWordList_ne_nil
      cases he : encodeWordList (w :: ws) with
      | nil => exact absurd he hne
      | cons b bs =>
          simp only [decodeWordListAux]
          rw [← he, encodeWordList_cons, unpairWord_pairWord]
          dsimp only
          rw [decodeWordListAux_encodeWordList ws fuel (by simp at hle; omega)]
          rfl

/-- Round-trip law: `decodeWordList (encodeWordList ws) = some ws`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = some ws :=
  decodeWordListAux_encodeWordList ws _ (list_length_le_encodeWordList ws)

private theorem decodeWordListAux_sound :
    ∀ (fuel : Nat) (xs : Word) (ws : List Word),
      decodeWordListAux fuel xs = some ws → xs = encodeWordList ws
  | 0, [], ws, h => by simp [decodeWordListAux] at h; subst h; rfl
  | 0, _ :: _, _, h => by simp [decodeWordListAux] at h
  | _ + 1, [], ws, h => by simp [decodeWordListAux] at h; subst h; rfl
  | fuel + 1, b :: bs, ws, h => by
      simp only [decodeWordListAux] at h
      cases hu : unpairWord (b :: bs) with
      | none => simp [hu] at h
      | some p =>
          rcases p with ⟨w, rest⟩
          simp only [hu, Option.map_eq_some_iff] at h
          rcases h with ⟨ws', hws', rfl⟩
          rw [unpairWord_sound hu, decodeWordListAux_sound fuel rest ws' hws']
          rfl

/-- Soundness of `decodeWordList`: `decodeWordList xs = some ws` implies `xs = encodeWordList ws`. -/
theorem decodeWordList_sound {xs : Word} {ws : List Word}
    (h : decodeWordList xs = some ws) : xs = encodeWordList ws :=
  decodeWordListAux_sound xs.length xs ws h

/-- LSB-first binary decoding of a word into a natural number. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- LSB-first binary encoding of a natural number into a minimal word. -/
def natToBits : Nat → Word
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)
termination_by n => n

/-- Round-trip law: `bitsToNat (natToBits n) = n`. -/
@[simp] theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits, bitsToNat]
      | succ k =>
          rw [natToBits, bitsToNat, ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by decide))]
          have hmod := Nat.mod_two_eq_zero_or_one (k + 1)
          rcases hmod with h | h <;> simp [h] <;> omega

/-- Length of `natToBits n` is at most `n`. -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits]
      | succ k =>
          rw [natToBits, List.length_cons]
          have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
          have hle := ih ((k + 1) / 2) hlt
          omega

/-- Fixed-width `n`-bit LSB-first representation of a natural number `k`. -/
def fixedBits : Nat → Nat → Word
  | 0, _ => []
  | n + 1, k => (k % 2 == 1) :: fixedBits n (k / 2)

/-- `fixedBits n k` has length exactly `n`. -/
@[simp] theorem fixedBits_length (n k : Nat) : (fixedBits n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [fixedBits, ih]

/-- `bitsToNat (fixedBits n k) = k % 2^n`. -/
theorem bitsToNat_fixedBits (n k : Nat) : bitsToNat (fixedBits n k) = k % 2 ^ n := by
  induction n generalizing k with
  | zero => simp [fixedBits, bitsToNat, Nat.mod_one]
  | succ n ih =>
      simp only [fixedBits, bitsToNat, ih]
      rw [pow_succ', Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

/-- `fixedBits n (bitsToNat w) = w` for any word `w` of length `n`. -/
theorem fixedBits_bitsToNat {n : Nat} {w : Word} (hw : w.length = n) :
    fixedBits n (bitsToNat w) = w := by
  induction n generalizing w with
  | zero =>
      cases w with
      | nil => rfl
      | cons _ _ => simp at hw
  | succ n ih =>
      cases w with
      | nil => simp at hw
      | cons b bs =>
          have hbs : bs.length = n := by simpa using hw
          simp only [bitsToNat, fixedBits]
          cases b with
          | false =>
              simp [ih hbs]
          | true =>
              have hm : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
              have hd : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
              simp [hm, hd, ih hbs]

/-- `bitsToNat w < 2 ^ w.length` for every word `w`. -/
theorem bitsToNat_lt_two_pow (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
      simp only [bitsToNat, List.length_cons, pow_succ]
      cases b <;> simp <;> omega

/-- `fixedBits n 0 = List.replicate n false`. -/
theorem fixedBits_zero (n : Nat) : fixedBits n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fixedBits, List.replicate_succ, ih]

/-- LSB-first binary increment returning `none` on overflow (`1^n`). -/
def incBits : Word → Option Word
  | [] => none
  | false :: bs => some (true :: bs)
  | true :: bs => (incBits bs).map (false :: ·)

/-- Total fixed-length lexicographic successor (returns `[]` on overflow `1^n`). -/
def nextLex (w : Word) : Word := (incBits w).getD []

/-- `incBits` preserves word length whenever it succeeds. -/
theorem incBits_length {w w' : Word} (h : incBits w = some w') : w'.length = w.length := by
  induction w generalizing w' with
  | nil => simp [incBits] at h
  | cons b bs ih =>
      cases b with
      | false => simp [incBits] at h; subst h; rfl
      | true =>
          simp only [incBits, Option.map_eq_some_iff] at h
          rcases h with ⟨u, hu, rfl⟩
          simp [ih hu]

/-- `nextLex` never increases word length. -/
theorem nextLex_length_le (w : Word) : (nextLex w).length ≤ w.length := by
  unfold nextLex
  cases h : incBits w with
  | none => simp
  | some w' => simp [incBits_length h]

/-- Incrementing `fixedBits n k` for `k + 1 < 2^n` produces `some (fixedBits n (k + 1))`. -/
theorem incBits_fixedBits {n k : Nat} (hk : k + 1 < 2 ^ n) :
    incBits (fixedBits n k) = some (fixedBits n (k + 1)) := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
      simp only [fixedBits]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have h1 : (k + 1) % 2 = 1 := by omega
        have hd : (k + 1) / 2 = k / 2 := by omega
        simp [h, h1, hd, incBits]
      · have h1 : (k + 1) % 2 = 0 := by omega
        have hd : (k + 1) / 2 = k / 2 + 1 := by omega
        have hlt : k / 2 + 1 < 2 ^ n := by rw [pow_succ] at hk; omega
        simp [h, h1, hd, incBits, ih hlt]

/-- `nextLex (fixedBits n k) = fixedBits n (k + 1)` whenever `k + 1 < 2^n`. -/
theorem nextLex_fixedBits {n k : Nat} (hk : k + 1 < 2 ^ n) :
    nextLex (fixedBits n k) = fixedBits n (k + 1) := by
  simp [nextLex, incBits_fixedBits hk]

/-- Iterating `nextLex` `k` times from `0^n` yields `fixedBits n k` for every `k < 2^n`. -/
theorem iterate_nextLex_zero (n : Nat) :
    ∀ k : Nat, k < 2 ^ n → Nat.iterate nextLex k (List.replicate n false) = fixedBits n k
  | 0, _ => by simp [fixedBits_zero]
  | k + 1, hk => by
      rw [Function.iterate_succ_apply', iterate_nextLex_zero n k (by omega)]
      exact nextLex_fixedBits hk

/-- Stage-code word extracted from input length: `natToBits (Nat.unpair w.length).1`. -/
def stageCodeWord (w : Word) : Word := natToBits (Nat.unpair w.length).1

/-- `stageCodeWord w` has length at most `w.length`. -/
theorem stageCodeWord_length_le (w : Word) : (stageCodeWord w).length ≤ w.length := by
  exact le_trans (natToBits_length_le _) (Nat.unpair_left_le w.length)

/-! ## Section 2: Concrete Step-Counted Word Machine (`WProg`) and Complexity Classes -/

/-- Truthiness convention for binary words: `true` iff head bit is `true`. -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- Encode a Boolean as a 1-bit word `[b]`. -/
def boolToWord (b : Bool) : Word := [b]

/-- `wordToBool (boolToWord b) = b`. -/
@[simp] theorem wordToBool_boolToWord (b : Bool) : wordToBool (boolToWord b) = b := by
  cases b <;> rfl

/-- Unary primitive bit-word operations of `WProg`. -/
inductive WUnOp : Type where
  | consBit (b : Bool)
  | headBit
  | tailW
  | isNil
  | fstW
  | sndW
  | isTally
  | nextLex
  | stageCode
  deriving DecidableEq, Repr

/-- Semantics of unary primitives on binary words. -/
def evalWUnOp : WUnOp → Word → Word
  | .consBit b, v => b :: v
  | .headBit, [] => []
  | .headBit, b :: _ => [b]
  | .tailW, v => v.tail
  | .isNil, v => [v.isEmpty]
  | .fstW, v => fstWord v
  | .sndW, v => sndWord v
  | .isTally, v => [isTallyWord v]
  | .nextLex, v => nextLex v
  | .stageCode, v => stageCodeWord v

/-- Every unary primitive increases word length by at most `1`. -/
theorem evalWUnOp_length_le (op : WUnOp) (v : Word) :
    (evalWUnOp op v).length ≤ v.length + 1 := by
  cases op with
  | consBit _ => simp [evalWUnOp]
  | headBit => cases v <;> simp [evalWUnOp]
  | tailW => cases v with
      | nil => simp [evalWUnOp]
      | cons _ _ => simp [evalWUnOp]; omega
  | isNil => simp [evalWUnOp]
  | fstW => have := fstWord_length_le v; simp [evalWUnOp]; omega
  | sndW => have := sndWord_length_le v; simp [evalWUnOp]; omega
  | isTally => simp [evalWUnOp]
  | nextLex => have := nextLex_length_le v; simp [evalWUnOp]; omega
  | stageCode => have := stageCodeWord_length_le v; simp [evalWUnOp]; omega

/-- Binary primitive bit-word operations of `WProg`. -/
inductive WBinOp : Type where
  | eqWord
  | appendW
  | pairW
  deriving DecidableEq, Repr

/-- Semantics of binary primitives on binary words. -/
def evalWBinOp : WBinOp → Word → Word → Word
  | .eqWord, v₁, v₂ => [v₁ == v₂]
  | .appendW, v₁, v₂ => v₁ ++ v₂
  | .pairW, v₁, v₂ => pairWord v₁ v₂

/-- Explicit bit-write step charge of binary primitives beyond the `1`-step dispatch charge. -/
def wBinOpCost : WBinOp → Word → Word → Nat
  | .eqWord, _, _ => 0
  | .appendW, v₁, v₂ => v₁.length + v₂.length
  | .pairW, v₁, v₂ => 2 * v₁.length + v₂.length

/-- Output length of any binary primitive is at most `wBinOpCost op v₁ v₂ + 1`. -/
theorem evalWBinOp_length_le (op : WBinOp) (v₁ v₂ : Word) :
    (evalWBinOp op v₁ v₂).length ≤ wBinOpCost op v₁ v₂ + 1 := by
  cases op <;> simp [evalWBinOp, wBinOpCost]

/-- Concrete, finite syntactic word-machine program over binary strings.
Every instruction carries an explicit bit-level step cost in `evalW`, and `simProg` performs
step-charged universal simulation of Gödel-numbered programs. -/
inductive WProg : Type where
  | var (idx : Nat)
  | const (w : Word)
  | unary (op : WUnOp) (e : WProg)
  | binary (op : WBinOp) (e₁ e₂ : WProg)
  | ite (c t f : WProg)
  | letE (v body : WProg)
  | loopBits (xs init step : WProg)
  | simProg (codeE argE budE : WProg)
  deriving DecidableEq, Repr

/-- Encode a unary operator tag as a natural number. -/
def encodeWUnOp : WUnOp → Nat
  | .consBit false => 0
  | .consBit true => 1
  | .headBit => 2
  | .tailW => 3
  | .isNil => 4
  | .fstW => 5
  | .sndW => 6
  | .isTally => 7
  | .nextLex => 8
  | .stageCode => 9

/-- Decode a unary operator tag. -/
def decodeWUnOp : Nat → Option WUnOp
  | 0 => some (.consBit false)
  | 1 => some (.consBit true)
  | 2 => some .headBit
  | 3 => some .tailW
  | 4 => some .isNil
  | 5 => some .fstW
  | 6 => some .sndW
  | 7 => some .isTally
  | 8 => some .nextLex
  | 9 => some .stageCode
  | _ => none

/-- Round-trip law for unary operator coding. -/
@[simp] theorem decodeWUnOp_encodeWUnOp (op : WUnOp) :
    decodeWUnOp (encodeWUnOp op) = some op := by
  cases op with
  | consBit b => cases b <;> rfl
  | _ => rfl

/-- Encode a binary operator tag as a natural number. -/
def encodeWBinOp : WBinOp → Nat
  | .eqWord => 0
  | .appendW => 1
  | .pairW => 2

/-- Decode a binary operator tag. -/
def decodeWBinOp : Nat → Option WBinOp
  | 0 => some .eqWord
  | 1 => some .appendW
  | 2 => some .pairW
  | _ => none

/-- Round-trip law for binary operator coding. -/
@[simp] theorem decodeWBinOp_encodeWBinOp (op : WBinOp) :
    decodeWBinOp (encodeWBinOp op) = some op := by
  cases op <;> rfl

/-- Bijective natural-number encoding of binary words via `Nat.pair`. -/
def encodeWordNat : Word → Nat
  | [] => 0
  | b :: bs => Nat.pair (if b then 1 else 0) (encodeWordNat bs) + 1

/-- Exact decoder inverting `encodeWordNat`. -/
def decodeWordNat : Nat → Word
  | 0 => []
  | n + 1 =>
      let p := Nat.unpair n
      (p.1 != 0) :: decodeWordNat p.2
termination_by n => n
decreasing_by
  have := Nat.unpair_right_le n; omega

/-- Round-trip law: `decodeWordNat (encodeWordNat w) = w`. -/
@[simp] theorem decodeWordNat_encodeWordNat (w : Word) :
    decodeWordNat (encodeWordNat w) = w := by
  induction w with
  | nil => simp [encodeWordNat, decodeWordNat]
  | cons b bs ih =>
      rw [encodeWordNat, decodeWordNat]; simp only [Nat.unpair_pair]
      cases b <;> simp [ih]

/-- Explicit Gödel numbering of `WProg` programs into `Nat`. -/
def encodeProg : WProg → Nat
  | .var i => Nat.pair 0 i + 1
  | .const w => Nat.pair 1 (encodeWordNat w) + 1
  | .unary op e => Nat.pair 2 (Nat.pair (encodeWUnOp op) (encodeProg e)) + 1
  | .binary op e₁ e₂ =>
      Nat.pair 3 (Nat.pair (encodeWBinOp op) (Nat.pair (encodeProg e₁) (encodeProg e₂))) + 1
  | .ite c t f => Nat.pair 4 (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f))) + 1
  | .letE v b => Nat.pair 5 (Nat.pair (encodeProg v) (encodeProg b)) + 1
  | .loopBits xs init step =>
      Nat.pair 6 (Nat.pair (encodeProg xs) (Nat.pair (encodeProg init) (encodeProg step))) + 1
  | .simProg c a b =>
      Nat.pair 7 (Nat.pair (encodeProg c) (Nat.pair (encodeProg a) (encodeProg b))) + 1

/-- Total Gödel decoder inverting `encodeProg`. -/
def decodeProg : Nat → Option WProg
  | 0 => none
  | n + 1 =>
      let p := Nat.unpair n
      match p.1 with
      | 0 => some (.var p.2)
      | 1 => some (.const (decodeWordNat p.2))
      | 2 =>
          let q := Nat.unpair p.2
          match decodeWUnOp q.1, decodeProg q.2 with
          | some op, some e => some (.unary op e)
          | _, _ => none
      | 3 =>
          let q := Nat.unpair p.2
          let r := Nat.unpair q.2
          match decodeWBinOp q.1, decodeProg r.1, decodeProg r.2 with
          | some op, some e₁, some e₂ => some (.binary op e₁ e₂)
          | _, _, _ => none
      | 4 =>
          let q := Nat.unpair p.2
          let r := Nat.unpair q.2
          match decodeProg q.1, decodeProg r.1, decodeProg r.2 with
          | some c, some t, some f => some (.ite c t f)
          | _, _, _ => none
      | 5 =>
          let q := Nat.unpair p.2
          match decodeProg q.1, decodeProg q.2 with
          | some v, some b => some (.letE v b)
          | _, _ => none
      | 6 =>
          let q := Nat.unpair p.2
          let r := Nat.unpair q.2
          match decodeProg q.1, decodeProg r.1, decodeProg r.2 with
          | some xs, some init, some step => some (.loopBits xs init step)
          | _, _, _ => none
      | 7 =>
          let q := Nat.unpair p.2
          let r := Nat.unpair q.2
          match decodeProg q.1, decodeProg r.1, decodeProg r.2 with
          | some c, some a, some b => some (.simProg c a b)
          | _, _, _ => none
      | _ => none
termination_by n => n
decreasing_by
  all_goals
    have h1 := Nat.unpair_right_le n
    try have h2 := Nat.unpair_left_le (Nat.unpair n).2
    try have h3 := Nat.unpair_right_le (Nat.unpair n).2
    try have h4 := Nat.unpair_left_le (Nat.unpair (Nat.unpair n).2).2
    try have h5 := Nat.unpair_right_le (Nat.unpair (Nat.unpair n).2).2
    omega

/-- Round-trip Gödel coding law: `decodeProg (encodeProg p) = some p`. -/
@[simp] theorem decodeProg_encodeProg (p : WProg) : decodeProg (encodeProg p) = some p := by
  induction p with
  | var i => simp [encodeProg, decodeProg]
  | const w => simp [encodeProg, decodeProg]
  | unary op e ih =>
      rw [encodeProg, decodeProg]
      simp [ih]
  | binary op e₁ e₂ ih₁ ih₂ =>
      rw [encodeProg, decodeProg]
      simp [ih₁, ih₂]
  | ite c t f ihc iht ihf =>
      rw [encodeProg, decodeProg]
      simp [ihc, iht, ihf]
  | letE v b ihv ihb =>
      rw [encodeProg, decodeProg]
      simp [ihv, ihb]
  | loopBits xs init step ihx ihi ihs =>
      rw [encodeProg, decodeProg]
      simp [ihx, ihi, ihs]
  | simProg c a b ihc iha ihb =>
      rw [encodeProg, decodeProg]
      simp [ihc, iha, ihb]

/-- Maximum word length stored in an evaluation environment. -/
def envMaxLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (envMaxLen ws)

/-- Lookup in an environment never exceeds `envMaxLen env`. -/
theorem getD_length_le_envMaxLen (env : List Word) (i : Nat) :
    (env.getD i []).length ≤ envMaxLen env := by
  induction env generalizing i with
  | nil => simp [envMaxLen]
  | cons w ws ih =>
      cases i with
      | zero => simp [envMaxLen]
      | succ i =>
          simp only [List.getD_cons_succ, envMaxLen]
          exact le_trans (ih i) (le_max_right _ _)

mutual
/-- Concrete step-bounded evaluator for `WProg`. Returns `some (value, stepsUsed)` with
`1 ≤ stepsUsed ≤ fuel`, or `none` if the step budget `fuel` is exhausted. -/
def evalW : Nat → WProg → List Word → Option (Word × Nat)
  | 0, _, _ => none
  | _ + 1, .var i, env => some (env.getD i [], 1)
  | fuel + 1, .const w, _ =>
      if w.length ≤ fuel then some (w, w.length + 1) else none
  | fuel + 1, .unary op e, env =>
      match evalW fuel e env with
      | none => none
      | some (v, u) => some (evalWUnOp op v, u + 1)
  | fuel + 1, .binary op e₁ e₂, env =>
      match evalW fuel e₁ env with
      | none => none
      | some (v₁, u₁) =>
          match evalW (fuel - u₁) e₂ env with
          | none => none
          | some (v₂, u₂) =>
              let cost := wBinOpCost op v₁ v₂
              if u₁ + u₂ + cost ≤ fuel then
                some (evalWBinOp op v₁ v₂, u₁ + u₂ + cost + 1)
              else none
  | fuel + 1, .ite c t f, env =>
      match evalW fuel c env with
      | none => none
      | some (vc, u₁) =>
          if wordToBool vc then
            match evalW (fuel - u₁) t env with
            | none => none
            | some (vt, u₂) => some (vt, u₁ + u₂ + 1)
          else
            match evalW (fuel - u₁) f env with
            | none => none
            | some (vf, u₂) => some (vf, u₁ + u₂ + 1)
  | fuel + 1, .letE v body, env =>
      match evalW fuel v env with
      | none => none
      | some (vv, u₁) =>
          match evalW (fuel - u₁) body (vv :: env) with
          | none => none
          | some (vb, u₂) => some (vb, u₁ + u₂ + 1)
  | fuel + 1, .loopBits xs init step, env =>
      match evalW fuel xs env with
      | none => none
      | some (bs, u₁) =>
          match evalW (fuel - u₁) init env with
          | none => none
          | some (acc, u₂) =>
              match evalLoop (fuel - u₁ - u₂) bs step env acc with
              | none => none
              | some (res, u₃) => some (res, u₁ + u₂ + u₃ + 1)
  | fuel + 1, .simProg codeE argE budE, env =>
      match evalW fuel codeE env with
      | none => none
      | some (c, u₁) =>
          match evalW (fuel - u₁) argE env with
          | none => none
          | some (x, u₂) =>
              match evalW (fuel - u₁ - u₂) budE env with
              | none => none
              | some (b, u₃) =>
                  let simCost := b.length + c.length + x.length + 1
                  if h : u₁ + u₂ + u₃ + simCost ≤ fuel then
                    let res :=
                      match decodeProg (bitsToNat c) with
                      | none => []
                      | some q =>
                          match evalW b.length q [x] with
                          | none => []
                          | some (v, _) => true :: v
                    some (res, u₁ + u₂ + u₃ + simCost + 1)
                  else none
termination_by fuel _ _ => fuel
decreasing_by all_goals omega

/-- Step-bounded loop helper for `WProg.loopBits`, folding `step` over each bit of `bs`. -/
def evalLoop : Nat → Word → WProg → List Word → Word → Option (Word × Nat)
  | _, [], _, _, acc => some (acc, 0)
  | 0, _ :: _, _, _, _ => none
  | fuel + 1, b :: bs, step, env, acc =>
      match evalW fuel step ([b] :: acc :: env) with
      | none => none
      | some (acc', u₁) =>
          match evalLoop (fuel - u₁) bs step env acc' with
          | none => none
          | some (res, u₂) => some (res, u₁ + u₂ + 1)
termination_by fuel _ _ _ _ => fuel
decreasing_by all_goals omega
end

/-- Exact step-budget invariant: any halting `evalW` or `evalLoop` call consumes at most its fuel. -/
theorem evalW_evalLoop_used_le (fuel : Nat) :
    (∀ p env v u, evalW fuel p env = some (v, u) → u ≤ fuel) ∧
    (∀ bs step env acc v u, evalLoop fuel bs step env acc = some (v, u) → u ≤ fuel) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro p env v u h
        cases fuel with
        | zero => simp [evalW] at h
        | succ fuel =>
            cases p with
            | var i =>
                simp [evalW] at h; rcases h with ⟨_, rfl⟩; omega
            | const w =>
                simp only [evalW] at h
                split at h <;> simp at h
                rcases h with ⟨_, rfl⟩; omega
            | unary op e =>
                simp only [evalW] at h
                cases h1 : evalW fuel e env with
                | none => simp [h1] at h
                | some r =>
                    rcases r with ⟨v₁, u₁⟩; simp [h1] at h
                    rcases h with ⟨_, rfl⟩
                    have := (ih fuel (by omega)).1 e env v₁ u₁ h1; omega
            | binary op e₁ e₂ =>
                simp only [evalW] at h
                cases h1 : evalW fuel e₁ env with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨v₁, u₁⟩; simp only [h1] at h
                    cases h2 : evalW (fuel - u₁) e₂ env with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨v₂, u₂⟩; simp only [h2] at h
                        split at h <;> simp at h
                        rcases h with ⟨_, rfl⟩; omega
            | ite c t f =>
                simp only [evalW] at h
                cases h1 : evalW fuel c env with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨vc, u₁⟩; simp only [h1] at h
                    have hu₁ := (ih fuel (by omega)).1 c env vc u₁ h1
                    split at h
                    · cases h2 : evalW (fuel - u₁) t env with
                      | none => simp [h2] at h
                      | some r2 =>
                          rcases r2 with ⟨vt, u₂⟩; simp [h2] at h
                          rcases h with ⟨_, rfl⟩
                          have hu₂ := (ih (fuel - u₁) (by omega)).1 t env vt u₂ h2; omega
                    · cases h2 : evalW (fuel - u₁) f env with
                      | none => simp [h2] at h
                      | some r2 =>
                          rcases r2 with ⟨vf, u₂⟩; simp [h2] at h
                          rcases h with ⟨_, rfl⟩
                          have hu₂ := (ih (fuel - u₁) (by omega)).1 f env vf u₂ h2; omega
            | letE ve body =>
                simp only [evalW] at h
                cases h1 : evalW fuel ve env with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨vv, u₁⟩; simp only [h1] at h
                    have hu₁ := (ih fuel (by omega)).1 ve env vv u₁ h1
                    cases h2 : evalW (fuel - u₁) body (vv :: env) with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨vb, u₂⟩; simp [h2] at h
                        rcases h with ⟨_, rfl⟩
                        have hu₂ := (ih (fuel - u₁) (by omega)).1 body (vv :: env) vb u₂ h2; omega
            | loopBits xs init step =>
                simp only [evalW] at h
                cases h1 : evalW fuel xs env with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨bs, u₁⟩; simp only [h1] at h
                    have hu₁ := (ih fuel (by omega)).1 xs env bs u₁ h1
                    cases h2 : evalW (fuel - u₁) init env with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨acc, u₂⟩; simp only [h2] at h
                        have hu₂ := (ih (fuel - u₁) (by omega)).1 init env acc u₂ h2
                        cases h3 : evalLoop (fuel - u₁ - u₂) bs step env acc with
                        | none => simp [h3] at h
                        | some r3 =>
                            rcases r3 with ⟨res, u₃⟩; simp [h3] at h
                            rcases h with ⟨_, rfl⟩
                            have hu₃ := (ih (fuel - u₁ - u₂) (by omega)).2 bs step env acc res u₃ h3
                            omega
            | simProg cE aE bE =>
                simp only [evalW] at h
                cases h1 : evalW fuel cE env with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨c, u₁⟩; simp only [h1] at h
                    cases h2 : evalW (fuel - u₁) aE env with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨x, u₂⟩; simp only [h2] at h
                        cases h3 : evalW (fuel - u₁ - u₂) bE env with
                        | none => simp [h3] at h
                        | some r3 =>
                            rcases r3 with ⟨b, u₃⟩; simp only [h3] at h
                            split at h <;> simp at h
                            rcases h with ⟨_, rfl⟩; omega
      · intro bs step env acc v u h
        cases bs with
        | nil => simp [evalLoop] at h; rcases h with ⟨_, rfl⟩; omega
        | cons b bs =>
            cases fuel with
            | zero => simp [evalLoop] at h
            | succ fuel =>
                simp only [evalLoop] at h
                cases h1 : evalW fuel step ([b] :: acc :: env) with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨acc', u₁⟩; simp only [h1] at h
                    have hu₁ := (ih fuel (by omega)).1 step ([b] :: acc :: env) acc' u₁ h1
                    cases h2 : evalLoop (fuel - u₁) bs step env acc' with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨res, u₂⟩; simp [h2] at h
                        rcases h with ⟨_, rfl⟩
                        have hu₂ := (ih (fuel - u₁) (by omega)).2 bs step env acc' res u₂ h2
                        omega

/-- Any halting `evalW` call consumes at most its fuel budget. -/
theorem evalW_used_le {fuel : Nat} {p : WProg} {env : List Word} {v : Word} {u : Nat}
    (h : evalW fuel p env = some (v, u)) : u ≤ fuel :=
  (evalW_evalLoop_used_le fuel).1 p env v u h

/-- Any halting `evalLoop` call consumes at most its fuel budget. -/
theorem evalLoop_used_le {fuel : Nat} {bs : Word} {step : WProg} {env : List Word}
    {acc v : Word} {u : Nat} (h : evalLoop fuel bs step env acc = some (v, u)) : u ≤ fuel :=
  (evalW_evalLoop_used_le fuel).2 bs step env acc v u h

/-- Fuel monotonicity for `evalW` and `evalLoop`: increasing fuel preserves both the output value
and the exact step count. -/
theorem evalW_evalLoop_fuel_mono (fuel : Nat) :
    (∀ fuel' p env v u, fuel ≤ fuel' → evalW fuel p env = some (v, u) →
      evalW fuel' p env = some (v, u)) ∧
    (∀ fuel' bs step env acc v u, fuel ≤ fuel' →
      evalLoop fuel bs step env acc = some (v, u) →
      evalLoop fuel' bs step env acc = some (v, u)) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro fuel' p env v u hle h
        cases fuel with
        | zero => simp [evalW] at h
        | succ fuel =>
            cases fuel' with
            | zero => omega
            | succ fuel' =>
                have hff : fuel ≤ fuel' := by omega
                cases p with
                | var i => simpa [evalW] using h
                | const w =>
                    simp only [evalW] at h ⊢
                    split at h <;> simp at h
                    rcases h with ⟨rfl, rfl⟩
                    simp [show w.length ≤ fuel' by omega]
                | unary op e =>
                    simp only [evalW] at h ⊢
                    cases h1 : evalW fuel e env with
                    | none => simp [h1] at h
                    | some r =>
                        rcases r with ⟨v₁, u₁⟩
                        simp only [(ih fuel (by omega)).1 fuel' e env v₁ u₁ hff h1]
                        simpa [h1] using h
                | binary op e₁ e₂ =>
                    simp only [evalW] at h ⊢
                    cases h1 : evalW fuel e₁ env with
                    | none => simp [h1] at h
                    | some r1 =>
                        rcases r1 with ⟨v₁, u₁⟩; simp only [h1] at h
                        simp only [(ih fuel (by omega)).1 fuel' e₁ env v₁ u₁ hff h1]
                        cases h2 : evalW (fuel - u₁) e₂ env with
                        | none => simp [h2] at h
                        | some r2 =>
                            rcases r2 with ⟨v₂, u₂⟩; simp only [h2] at h
                            simp only [(ih (fuel - u₁) (by omega)).1 (fuel' - u₁) e₂ env v₂ u₂
                              (by omega) h2]
                            split at h <;> simp at h
                            rcases h with ⟨rfl, rfl⟩
                            simp [show u₁ + u₂ + wBinOpCost op v₁ v₂ ≤ fuel' by omega]
                | ite c t f =>
                    simp only [evalW] at h ⊢
                    cases h1 : evalW fuel c env with
                    | none => simp [h1] at h
                    | some r1 =>
                        rcases r1 with ⟨vc, u₁⟩; simp only [h1] at h
                        simp only [(ih fuel (by omega)).1 fuel' c env vc u₁ hff h1]
                        split at h
                        · next hc =>
                            simp only [hc, ↓reduceIte]
                            cases h2 : evalW (fuel - u₁) t env with
                            | none => simp [h2] at h
                            | some r2 =>
                                rcases r2 with ⟨vt, u₂⟩
                                simp only [(ih (fuel - u₁) (by omega)).1 (fuel' - u₁) t env vt u₂
                                  (by omega) h2]
                                simpa [h2] using h
                        · next hc =>
                            simp only [hc]
                            cases h2 : evalW (fuel - u₁) f env with
                            | none => simp [h2] at h
                            | some r2 =>
                                rcases r2 with ⟨vf, u₂⟩
                                simp only [(ih (fuel - u₁) (by omega)).1 (fuel' - u₁) f env vf u₂
                                  (by omega) h2]
                                simpa [h2] using h
                | letE ve body =>
                    simp only [evalW] at h ⊢
                    cases h1 : evalW fuel ve env with
                    | none => simp [h1] at h
                    | some r1 =>
                        rcases r1 with ⟨vv, u₁⟩; simp only [h1] at h
                        simp only [(ih fuel (by omega)).1 fuel' ve env vv u₁ hff h1]
                        cases h2 : evalW (fuel - u₁) body (vv :: env) with
                        | none => simp [h2] at h
                        | some r2 =>
                            rcases r2 with ⟨vb, u₂⟩
                            simp only [(ih (fuel - u₁) (by omega)).1 (fuel' - u₁) body (vv :: env) vb u₂
                              (by omega) h2]
                            simpa [h2] using h
                | loopBits xs init step =>
                    simp only [evalW] at h ⊢
                    cases h1 : evalW fuel xs env with
                    | none => simp [h1] at h
                    | some r1 =>
                        rcases r1 with ⟨bs, u₁⟩; simp only [h1] at h
                        simp only [(ih fuel (by omega)).1 fuel' xs env bs u₁ hff h1]
                        cases h2 : evalW (fuel - u₁) init env with
                        | none => simp [h2] at h
                        | some r2 =>
                            rcases r2 with ⟨acc, u₂⟩; simp only [h2] at h
                            simp only [(ih (fuel - u₁) (by omega)).1 (fuel' - u₁) init env acc u₂
                              (by omega) h2]
                            cases h3 : evalLoop (fuel - u₁ - u₂) bs step env acc with
                            | none => simp [h3] at h
                            | some r3 =>
                                rcases r3 with ⟨res, u₃⟩
                                simp only [(ih (fuel - u₁ - u₂) (by omega)).2 (fuel' - u₁ - u₂) bs step
                                  env acc res u₃ (by omega) h3]
                                simpa [h3] using h
                | simProg cE aE bE =>
                    simp only [evalW] at h ⊢
                    cases h1 : evalW fuel cE env with
                    | none => simp [h1] at h
                    | some r1 =>
                        rcases r1 with ⟨c, u₁⟩; simp only [h1] at h
                        simp only [(ih fuel (by omega)).1 fuel' cE env c u₁ hff h1]
                        cases h2 : evalW (fuel - u₁) aE env with
                        | none => simp [h2] at h
                        | some r2 =>
                            rcases r2 with ⟨x, u₂⟩; simp only [h2] at h
                            simp only [(ih (fuel - u₁) (by omega)).1 (fuel' - u₁) aE env x u₂
                              (by omega) h2]
                            cases h3 : evalW (fuel - u₁ - u₂) bE env with
                            | none => simp [h3] at h
                            | some r3 =>
                                rcases r3 with ⟨b, u₃⟩; simp only [h3] at h
                                simp only [(ih (fuel - u₁ - u₂) (by omega)).1 (fuel' - u₁ - u₂) bE env
                                  b u₃ (by omega) h3]
                                split at h <;> simp at h
                                rcases h with ⟨rfl, rfl⟩
                                simp [show u₁ + u₂ + u₃ + (b.length + c.length + x.length + 1) ≤ fuel' by omega]
      · intro fuel' bs step env acc v u hle h
        cases bs with
        | nil => simpa [evalLoop] using h
        | cons b bs =>
            cases fuel with
            | zero => simp [evalLoop] at h
            | succ fuel =>
                cases fuel' with
                | zero => omega
                | succ fuel' =>
                    have hff : fuel ≤ fuel' := by omega
                    simp only [evalLoop] at h ⊢
                    cases h1 : evalW fuel step ([b] :: acc :: env) with
                    | none => simp [h1] at h
                    | some r1 =>
                        rcases r1 with ⟨acc', u₁⟩; simp only [h1] at h
                        simp only [(ih fuel (by omega)).1 fuel' step ([b] :: acc :: env) acc' u₁ hff h1]
                        cases h2 : evalLoop (fuel - u₁) bs step env acc' with
                        | none => simp [h2] at h
                        | some r2 =>
                            rcases r2 with ⟨res, u₂⟩
                            simp only [(ih (fuel - u₁) (by omega)).2 (fuel' - u₁) bs step env acc' res u₂
                              (by omega) h2]
                            simpa [h2] using h

/-- Fuel monotonicity for `evalW`. -/
theorem evalW_fuel_mono {fuel fuel' : Nat} {p : WProg} {env : List Word} {v : Word} {u : Nat}
    (hle : fuel ≤ fuel') (h : evalW fuel p env = some (v, u)) :
    evalW fuel' p env = some (v, u) :=
  (evalW_evalLoop_fuel_mono fuel).1 fuel' p env v u hle h

/-- Exact output-length bound: `v.length ≤ envMaxLen env + u` for every halting `evalW` call,
and `v.length ≤ max acc.length (envMaxLen env) + u` for `evalLoop`. -/
theorem evalW_evalLoop_length_le (fuel : Nat) :
    (∀ p env v u, evalW fuel p env = some (v, u) → v.length ≤ envMaxLen env + u) ∧
    (∀ bs step env acc v u, evalLoop fuel bs step env acc = some (v, u) →
      v.length ≤ max acc.length (max 1 (envMaxLen env)) + u) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro p env v u h
        cases fuel with
        | zero => simp [evalW] at h
        | succ fuel =>
            cases p with
            | var i =>
                simp only [evalW, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have := getD_length_le_envMaxLen env i; omega
            | const w =>
                simp only [evalW] at h; split at h <;> simp at h
                rcases h with ⟨rfl, rfl⟩; omega
            | unary op e =>
                simp only [evalW] at h
                cases h1 : evalW fuel e env with
                | none => simp [h1] at h
                | some r =>
                    rcases r with ⟨v₁, u₁⟩; simp [h1] at h
                    rcases h with ⟨rfl, rfl⟩
                    have hlen := (ih fuel (by omega)).1 e env v₁ u₁ h1
                    have hop := evalWUnOp_length_le op v₁; omega
            | binary op e₁ e₂ =>
                simp only [evalW] at h
                cases h1 : evalW fuel e₁ env with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨v₁, u₁⟩; simp only [h1] at h
                    cases h2 : evalW (fuel - u₁) e₂ env with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨v₂, u₂⟩; simp only [h2] at h
                        split at h <;> simp at h
                        rcases h with ⟨rfl, rfl⟩
                        have hop := evalWBinOp_length_le op v₁ v₂; omega
            | ite c t f =>
                simp only [evalW] at h
                cases h1 : evalW fuel c env with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨vc, u₁⟩; simp only [h1] at h
                    split at h
                    · cases h2 : evalW (fuel - u₁) t env with
                      | none => simp [h2] at h
                      | some r2 =>
                          rcases r2 with ⟨vt, u₂⟩; simp [h2] at h
                          rcases h with ⟨rfl, rfl⟩
                          have hl := (ih (fuel - u₁) (by omega)).1 t env vt u₂ h2; omega
                    · cases h2 : evalW (fuel - u₁) f env with
                      | none => simp [h2] at h
                      | some r2 =>
                          rcases r2 with ⟨vf, u₂⟩; simp [h2] at h
                          rcases h with ⟨rfl, rfl⟩
                          have hl := (ih (fuel - u₁) (by omega)).1 f env vf u₂ h2; omega
            | letE ve body =>
                simp only [evalW] at h
                cases h1 : evalW fuel ve env with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨vv, u₁⟩; simp only [h1] at h
                    have hl₁ := (ih fuel (by omega)).1 ve env vv u₁ h1
                    cases h2 : evalW (fuel - u₁) body (vv :: env) with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨vb, u₂⟩; simp [h2] at h
                        rcases h with ⟨rfl, rfl⟩
                        have hl₂ := (ih (fuel - u₁) (by omega)).1 body (vv :: env) vb u₂ h2
                        simp only [envMaxLen] at hl₂; omega
            | loopBits xs init step =>
                simp only [evalW] at h
                cases h1 : evalW fuel xs env with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨bs, u₁⟩; simp only [h1] at h
                    cases h2 : evalW (fuel - u₁) init env with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨acc, u₂⟩; simp only [h2] at h
                        have hl₂ := (ih (fuel - u₁) (by omega)).1 init env acc u₂ h2
                        cases h3 : evalLoop (fuel - u₁ - u₂) bs step env acc with
                        | none => simp [h3] at h
                        | some r3 =>
                            rcases r3 with ⟨res, u₃⟩; simp [h3] at h
                            rcases h with ⟨rfl, rfl⟩
                            have hl₃ := (ih (fuel - u₁ - u₂) (by omega)).2 bs step env acc res u₃ h3
                            omega
            | simProg cE aE bE =>
                simp only [evalW] at h
                cases h1 : evalW fuel cE env with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨c, u₁⟩; simp only [h1] at h
                    cases h2 : evalW (fuel - u₁) aE env with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨x, u₂⟩; simp only [h2] at h
                        cases h3 : evalW (fuel - u₁ - u₂) bE env with
                        | none => simp [h3] at h
                        | some r3 =>
                            rcases r3 with ⟨b, u₃⟩; simp only [h3] at h
                            split at h <;> simp at h
                            next hcost =>
                              rcases h with ⟨rfl, rfl⟩
                              cases hd : decodeProg (bitsToNat c) with
                              | none => simp
                              | some q =>
                                  cases hs : evalW b.length q [x] with
                                  | none => simp [hs]
                                  | some rq =>
                                      rcases rq with ⟨vq, uq⟩
                                      have huq := evalW_used_le hs
                                      have hlq := (ih b.length (by omega)).1 q [x] vq uq hs
                                      simp only [envMaxLen] at hlq
                                      simp only [hs, List.length_cons]
                                      omega
      · intro bs step env acc v u h
        cases bs with
        | nil => simp [evalLoop] at h; rcases h with ⟨rfl, rfl⟩; omega
        | cons b bs =>
            cases fuel with
            | zero => simp [evalLoop] at h
            | succ fuel =>
                simp only [evalLoop] at h
                cases h1 : evalW fuel step ([b] :: acc :: env) with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨acc', u₁⟩; simp only [h1] at h
                    have hl₁ := (ih fuel (by omega)).1 step ([b] :: acc :: env) acc' u₁ h1
                    simp only [envMaxLen, List.length_singleton] at hl₁
                    cases h2 : evalLoop (fuel - u₁) bs step env acc' with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨res, u₂⟩; simp [h2] at h
                        rcases h with ⟨rfl, rfl⟩
                        have hl₂ := (ih (fuel - u₁) (by omega)).2 bs step env acc' res u₂ h2
                        omega

/-- Linear output-length growth bound for `evalW`: `v.length ≤ envMaxLen env + u`. -/
theorem evalW_length_le {fuel : Nat} {p : WProg} {env : List Word} {v : Word} {u : Nat}
    (h : evalW fuel p env = some (v, u)) : v.length ≤ envMaxLen env + u :=
  (evalW_evalLoop_length_le fuel).1 p env v u h

/-- Syntactic closure check: every free variable index is strictly less than `k`. -/
def WProg.closedAt (k : Nat) : WProg → Bool
  | .var i => decide (i < k)
  | .const _ => true
  | .unary _ e => e.closedAt k
  | .binary _ e₁ e₂ => e₁.closedAt k && e₂.closedAt k
  | .ite c t f => c.closedAt k && t.closedAt k && f.closedAt k
  | .letE v b => v.closedAt k && b.closedAt (k + 1)
  | .loopBits xs init step => xs.closedAt k && init.closedAt k && step.closedAt (k + 2)
  | .simProg c a b => c.closedAt k && a.closedAt k && b.closedAt k

/-- Sanitize a program to depth `k` by replacing out-of-range free variables (`i ≥ k`) with
`const []` (which has identical `1`-step cost and identical `[]` result on depth-`k` environments). -/
def WProg.sanitize (k : Nat) : WProg → WProg
  | .var i => if i < k then .var i else .const []
  | .const w => .const w
  | .unary op e => .unary op (e.sanitize k)
  | .binary op e₁ e₂ => .binary op (e₁.sanitize k) (e₂.sanitize k)
  | .ite c t f => .ite (c.sanitize k) (t.sanitize k) (f.sanitize k)
  | .letE v b => .letE (v.sanitize k) (b.sanitize (k + 1))
  | .loopBits xs init step =>
      .loopBits (xs.sanitize k) (init.sanitize k) (step.sanitize (k + 2))
  | .simProg c a b => .simProg (c.sanitize k) (a.sanitize k) (b.sanitize k)

/-- `WProg.sanitize k p` is always `closedAt k`. -/
theorem WProg.closedAt_sanitize (k : Nat) (p : WProg) : (p.sanitize k).closedAt k = true := by
  induction p generalizing k with
  | var i =>
      unfold sanitize
      by_cases h : i < k <;> simp [closedAt, h]
  | const _ => rfl
  | unary _ e ih => simpa [sanitize, closedAt] using ih k
  | binary _ e₁ e₂ ih₁ ih₂ => simp [sanitize, closedAt, ih₁ k, ih₂ k]
  | ite c t f ihc iht ihf => simp [sanitize, closedAt, ihc k, iht k, ihf k]
  | letE v b ihv ihb => simp [sanitize, closedAt, ihv k, ihb (k + 1)]
  | loopBits xs init step ihx ihi ihs =>
      simp [sanitize, closedAt, ihx k, ihi k, ihs (k + 2)]
  | simProg c a b ihc iha ihb => simp [sanitize, closedAt, ihc k, iha k, ihb k]

/-- Programs that are `closedAt env₁.length` ignore any extra environment tail `env₂`. -/
theorem evalW_evalLoop_closedAt (fuel : Nat) :
    (∀ p env₁ env₂, p.closedAt env₁.length = true →
      evalW fuel p (env₁ ++ env₂) = evalW fuel p env₁) ∧
    (∀ bs step env₁ env₂ acc, step.closedAt (env₁.length + 2) = true →
      evalLoop fuel bs step (env₁ ++ env₂) acc = evalLoop fuel bs step env₁ acc) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro p env₁ env₂ hcl
        cases fuel with
        | zero => simp [evalW]
        | succ fuel =>
            cases p with
            | var i =>
                simp only [WProg.closedAt, decide_eq_true_eq] at hcl
                simp [evalW, List.getD_eq_getElem?_getD, List.getElem?_append_left hcl]
            | const _ => simp [evalW]
            | unary op e =>
                simp only [WProg.closedAt] at hcl
                simp only [evalW, (ih fuel (by omega)).1 e env₁ env₂ hcl]
            | binary op e₁ e₂ =>
                simp only [WProg.closedAt, Bool.and_eq_true] at hcl
                simp only [evalW, (ih fuel (by omega)).1 e₁ env₁ env₂ hcl.1]
                cases evalW fuel e₁ env₁ with
                | none => rfl
                | some r =>
                    rcases r with ⟨v₁, u₁⟩
                    simp [(ih (fuel - u₁) (by omega)).1 e₂ env₁ env₂ hcl.2]
            | ite c t f =>
                simp only [WProg.closedAt, Bool.and_eq_true] at hcl
                simp only [evalW, (ih fuel (by omega)).1 c env₁ env₂ hcl.1.1]
                cases evalW fuel c env₁ with
                | none => rfl
                | some r =>
                    rcases r with ⟨vc, u₁⟩
                    dsimp only
                    split
                    · simp [(ih (fuel - u₁) (by omega)).1 t env₁ env₂ hcl.1.2]
                    · simp [(ih (fuel - u₁) (by omega)).1 f env₁ env₂ hcl.2]
            | letE v b =>
                simp only [WProg.closedAt, Bool.and_eq_true] at hcl
                simp only [evalW, (ih fuel (by omega)).1 v env₁ env₂ hcl.1]
                cases evalW fuel v env₁ with
                | none => rfl
                | some r =>
                    rcases r with ⟨vv, u₁⟩
                    have hb : b.closedAt (vv :: env₁).length = true := by simpa using hcl.2
                    have heq : evalW (fuel - u₁) b (vv :: (env₁ ++ env₂)) =
                        evalW (fuel - u₁) b (vv :: env₁) := by
                      simpa [List.cons_append] using
                        (ih (fuel - u₁) (by omega)).1 b (vv :: env₁) env₂ hb
                    simp [heq]
            | loopBits xs init step =>
                simp only [WProg.closedAt, Bool.and_eq_true] at hcl
                simp only [evalW, (ih fuel (by omega)).1 xs env₁ env₂ hcl.1.1]
                cases evalW fuel xs env₁ with
                | none => rfl
                | some r1 =>
                    rcases r1 with ⟨bs, u₁⟩
                    dsimp only
                    rw [(ih (fuel - u₁) (by omega)).1 init env₁ env₂ hcl.1.2]
                    cases evalW (fuel - u₁) init env₁ with
                    | none => rfl
                    | some r2 =>
                        rcases r2 with ⟨acc, u₂⟩
                        dsimp only
                        rw [(ih (fuel - u₁ - u₂) (by omega)).2 bs step env₁ env₂ acc hcl.2]
            | simProg c a b =>
                simp only [WProg.closedAt, Bool.and_eq_true] at hcl
                simp only [evalW, (ih fuel (by omega)).1 c env₁ env₂ hcl.1.1]
                cases evalW fuel c env₁ with
                | none => rfl
                | some r1 =>
                    rcases r1 with ⟨vc, u₁⟩
                    dsimp only
                    rw [(ih (fuel - u₁) (by omega)).1 a env₁ env₂ hcl.1.2]
                    cases evalW (fuel - u₁) a env₁ with
                    | none => rfl
                    | some r2 =>
                        rcases r2 with ⟨va, u₂⟩
                        dsimp only
                        rw [(ih (fuel - u₁ - u₂) (by omega)).1 b env₁ env₂ hcl.2]
      · intro bs step env₁ env₂ acc hcl
        cases bs with
        | nil => simp [evalLoop]
        | cons b bs =>
            cases fuel with
            | zero => simp [evalLoop]
            | succ fuel =>
                have hs : step.closedAt ([b] :: acc :: env₁).length = true := by
                  simpa using hcl
                simp only [evalLoop]
                have hstep : evalW fuel step ([b] :: acc :: (env₁ ++ env₂)) =
                    evalW fuel step ([b] :: acc :: env₁) := by
                  simpa [List.cons_append] using
                    (ih fuel (by omega)).1 step ([b] :: acc :: env₁) env₂ hs
                rw [hstep]
                cases evalW fuel step ([b] :: acc :: env₁) with
                | none => rfl
                | some r =>
                    rcases r with ⟨acc', u₁⟩
                    dsimp only
                    rw [(ih (fuel - u₁) (by omega)).2 bs step env₁ env₂ acc' hcl]

/-- `evalW` on a `closedAt env₁.length` program ignores any extra environment tail. -/
theorem evalW_closedAt {fuel : Nat} {p : WProg} {env₁ env₂ : List Word}
    (hcl : p.closedAt env₁.length = true) :
    evalW fuel p (env₁ ++ env₂) = evalW fuel p env₁ :=
  (evalW_evalLoop_closedAt fuel).1 p env₁ env₂ hcl

/-- `WProg.sanitize env.length p` evaluates identically to `p` on `env` with identical step cost. -/
theorem evalW_evalLoop_sanitize (fuel : Nat) :
    (∀ p env, evalW fuel (p.sanitize env.length) env = evalW fuel p env) ∧
    (∀ bs step env acc,
      evalLoop fuel bs (step.sanitize (env.length + 2)) env acc = evalLoop fuel bs step env acc) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro p env
        cases fuel with
        | zero => simp [evalW]
        | succ fuel =>
            cases p with
            | var i =>
                unfold WProg.sanitize
                by_cases h : i < env.length
                · simp [h, evalW]
                · simp only [h, ↓reduceIte, evalW, List.length_nil, Nat.zero_le, Nat.zero_add]
                  have hge : env.length ≤ i := Nat.le_of_not_lt h
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
            | const _ => simp [WProg.sanitize, evalW]
            | unary op e =>
                simp only [WProg.sanitize, evalW, (ih fuel (by omega)).1 e env]
            | binary op e₁ e₂ =>
                simp only [WProg.sanitize, evalW, (ih fuel (by omega)).1 e₁ env]
                cases evalW fuel e₁ env with
                | none => rfl
                | some r =>
                    rcases r with ⟨v₁, u₁⟩
                    simp [(ih (fuel - u₁) (by omega)).1 e₂ env]
            | ite c t f =>
                simp only [WProg.sanitize, evalW, (ih fuel (by omega)).1 c env]
                cases evalW fuel c env with
                | none => rfl
                | some r =>
                    rcases r with ⟨vc, u₁⟩
                    dsimp only
                    split
                    · simp [(ih (fuel - u₁) (by omega)).1 t env]
                    · simp [(ih (fuel - u₁) (by omega)).1 f env]
            | letE v b =>
                simp only [WProg.sanitize, evalW, (ih fuel (by omega)).1 v env]
                cases evalW fuel v env with
                | none => rfl
                | some r =>
                    rcases r with ⟨vv, u₁⟩
                    dsimp only
                    have hb := (ih (fuel - u₁) (by omega)).1 b (vv :: env)
                    simp only [List.length_cons] at hb
                    rw [hb]
            | loopBits xs init step =>
                simp only [WProg.sanitize, evalW, (ih fuel (by omega)).1 xs env]
                cases evalW fuel xs env with
                | none => rfl
                | some r1 =>
                    rcases r1 with ⟨bs, u₁⟩
                    dsimp only
                    rw [(ih (fuel - u₁) (by omega)).1 init env]
                    cases evalW (fuel - u₁) init env with
                    | none => rfl
                    | some r2 =>
                        rcases r2 with ⟨acc, u₂⟩
                        dsimp only
                        rw [(ih (fuel - u₁ - u₂) (by omega)).2 bs step env acc]
            | simProg c a b =>
                simp only [WProg.sanitize, evalW, (ih fuel (by omega)).1 c env]
                cases evalW fuel c env with
                | none => rfl
                | some r1 =>
                    rcases r1 with ⟨vc, u₁⟩
                    dsimp only
                    rw [(ih (fuel - u₁) (by omega)).1 a env]
                    cases evalW (fuel - u₁) a env with
                    | none => rfl
                    | some r2 =>
                        rcases r2 with ⟨va, u₂⟩
                        dsimp only
                        rw [(ih (fuel - u₁ - u₂) (by omega)).1 b env]
      · intro bs step env acc
        cases bs with
        | nil => simp [evalLoop]
        | cons b bs =>
            cases fuel with
            | zero => simp [evalLoop]
            | succ fuel =>
                simp only [evalLoop]
                have hstep := (ih fuel (by omega)).1 step ([b] :: acc :: env)
                simp only [List.length_cons] at hstep
                rw [hstep]
                cases evalW fuel step ([b] :: acc :: env) with
                | none => rfl
                | some r =>
                    rcases r with ⟨acc', u₁⟩
                    dsimp only
                    rw [(ih (fuel - u₁) (by omega)).2 bs step env acc']

/-- `WProg.sanitize 1 p` evaluates identically to `p` on any 1-element environment `[x]`. -/
theorem evalW_sanitize_one (fuel : Nat) (p : WProg) (x : Word) :
    evalW fuel (p.sanitize 1) [x] = evalW fuel p [x] :=
  (evalW_evalLoop_sanitize fuel).1 p [x]

/-- `p` computes `f` within time bound `T : Nat → Nat` on all inputs `x`. -/
def ComputesIn (p : WProg) (f : Word → Word) (T : Nat → Nat) : Prop :=
  ∀ x : Word, ∃ u : Nat, evalW (T x.length) p [x] = some (f x, u)

/-- A function `f : Word → Word` is polynomial-time computable (`PolyTimeFn`) if some `WProg`
computes `f` within time `c * (|x| + 1)^d`. -/
def PolyTimeFn (f : Word → Word) : Prop :=
  ∃ (p : WProg) (c d : Nat), ComputesIn p f (fun n => c * (n + 1) ^ d)

/-- Any `PolyTimeFn` admits a `closedAt 1` program with positive constant `c ≥ 1` and exact
output-length bound `(f x).length ≤ c' * (x.length + 1) ^ d`. -/
theorem PolyTimeFn.exists_closed {f : Word → Word} (hf : PolyTimeFn f) :
    ∃ (p : WProg) (c d : Nat), p.closedAt 1 = true ∧ 1 ≤ c ∧
      ComputesIn p f (fun n => c * (n + 1) ^ d) ∧
      (∀ x : Word, (f x).length ≤ (c + 1) * (x.length + 1) ^ (d + 1)) := by
  rcases hf with ⟨p, c, d, hcomp⟩
  refine ⟨p.sanitize 1, c + 1, d, p.closedAt_sanitize 1, by omega, ?_, ?_⟩
  · intro x
    obtain ⟨u, hu⟩ := hcomp x
    refine ⟨u, ?_⟩
    rw [evalW_sanitize_one]
    have hle : c * (x.length + 1) ^ d ≤ (c + 1) * (x.length + 1) ^ d :=
      Nat.mul_le_mul_right _ (Nat.le_succ c)
    exact evalW_fuel_mono hle hu
  · intro x
    obtain ⟨u, hu⟩ := hcomp x
    have hlen := evalW_length_le hu
    have hu_le : u ≤ c * (x.length + 1) ^ d := evalW_used_le hu
    simp only [envMaxLen, Nat.max_zero] at hlen
    have hpow : x.length + 1 ≤ (x.length + 1) ^ (d + 1) := by
      have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
      rw [pow_succ]; nlinarith
    have hpow2 : (x.length + 1) ^ d ≤ (x.length + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)
    have h1 : x.length + u ≤ (x.length + 1) + c * (x.length + 1) ^ d := by omega
    have h2 : (x.length + 1) + c * (x.length + 1) ^ d ≤
        (x.length + 1) ^ (d + 1) + c * (x.length + 1) ^ (d + 1) := by
      nlinarith
    have h3 : (x.length + 1) ^ (d + 1) + c * (x.length + 1) ^ (d + 1) =
        (c + 1) * (x.length + 1) ^ (d + 1) := by ring
    have h4 : (c + 1) * (x.length + 1) ^ (d + 1) ≤ (c + 1 + 1) * (x.length + 1) ^ (d + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega

/-- Concrete deterministic polynomial time `P`. -/
def InP (L : Lang) : Prop := PolyTimeFn (fun x => [L x])

/-- Concrete nondeterministic polynomial time `NP`: existence of a polynomial-time verifier
`V ∈ InP` and a polynomial witness length bound. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : Lang) (cw dw : Nat), InP V ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ dw ∧ V (pairWord x w) = true

/-- Concrete deterministic exponential time `E = DTIME(2^{O(n)})`. -/
def InE (L : Lang) : Prop :=
  ∃ (p : WProg) (c : Nat), ComputesIn p (fun x => [L x]) (fun n => 2 ^ (c * (n + 1)))

/-- Polynomial-time many-one reducibility `A ≤_m^p B`. -/
def RedM (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyTimeFn f ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-time 1-truth-table reducibility `A ≤_{1-tt}^p B`. -/
def Red1TT (A B : Lang) : Prop :=
  ∃ (q e : Word → Word), PolyTimeFn q ∧ PolyTimeFn e ∧
    ∀ x : Word, A x = wordToBool (e (pairWord x [B (q x)]))

/-- `S` is `≤_m^p`-hard for complexity class `C`. -/
def IsMHard (C : Lang → Prop) (S : Lang) : Prop :=
  ∀ L : Lang, C L → RedM L S

/-- `S` is `≤_m^p`-complete for complexity class `C`. -/
def IsMComplete (C : Lang → Prop) (S : Lang) : Prop :=
  C S ∧ IsMHard C S

/-- Identity function is `PolyTimeFn`. -/
theorem polyTimeFn_id : PolyTimeFn (fun x => x) :=
  ⟨.var 0, 1, 0, fun x => ⟨1, by simp [evalW]⟩⟩

/-- Constant function is `PolyTimeFn`. -/
theorem polyTimeFn_const (w : Word) : PolyTimeFn (fun _ => w) :=
  ⟨.const w, w.length + 1, 0, fun x => ⟨w.length + 1, by simp [evalW]⟩⟩

/-- Every unary primitive `evalWUnOp op` is `PolyTimeFn`. -/
theorem polyTimeFn_unary (op : WUnOp) {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => evalWUnOp op (f x)) := by
  rcases hf with ⟨p, c, d, hcomp⟩
  refine ⟨.unary op p, c + 1, d, fun x => ?_⟩
  obtain ⟨u, hu⟩ := hcomp x
  have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hle : c * (x.length + 1) ^ d ≤ (c + 1) * (x.length + 1) ^ d - 1 := by
    have : (c + 1) * (x.length + 1) ^ d = c * (x.length + 1) ^ d + (x.length + 1) ^ d := by ring
    omega
  have hu' := evalW_fuel_mono hle hu
  refine ⟨u + 1, ?_⟩
  have hpos : 0 < (c + 1) * (x.length + 1) ^ d := by nlinarith
  cases hT : (c + 1) * (x.length + 1) ^ d with
  | zero => omega
  | succ k =>
      have hk : k = (c + 1) * (x.length + 1) ^ d - 1 := by omega
      rw [← hk] at hu'
      show evalW ((c + 1) * (x.length + 1) ^ d) _ _ = _
      rw [hT]; simp [evalW, hu']

/-- Composition of two `PolyTimeFn`s is `PolyTimeFn`. -/
theorem polyTimeFn_comp {g f : Word → Word} (hg : PolyTimeFn g) (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => g (f x)) := by
  obtain ⟨pf, cf, df, _, _, hcompf, hlenf⟩ := hf.exists_closed
  obtain ⟨pg, cg, dg, hclg, _, hcompg, _⟩ := hg.exists_closed
  let C := cf + cg * (cf + 2) ^ dg + 2
  let D := df + (df + 1) * dg
  refine ⟨.letE pf pg, C, D, fun x => ?_⟩
  obtain ⟨uf, huf⟩ := hcompf x
  obtain ⟨ug, hug⟩ := hcompg (f x)
  have huf_le : uf ≤ cf * (x.length + 1) ^ df := evalW_used_le huf
  have hfx_le := hlenf x
  have h1 : (f x).length + 1 ≤ (cf + 2) * (x.length + 1) ^ (df + 1) := by
    have hpos : 1 ≤ (x.length + 1) ^ (df + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  have hg_bound : cg * ((f x).length + 1) ^ dg ≤
      cg * (cf + 2) ^ dg * (x.length + 1) ^ ((df + 1) * dg) := by
    calc cg * ((f x).length + 1) ^ dg
        ≤ cg * ((cf + 2) * (x.length + 1) ^ (df + 1)) ^ dg :=
          Nat.mul_le_mul_left cg (Nat.pow_le_pow_left h1 dg)
      _ = cg * (cf + 2) ^ dg * (x.length + 1) ^ ((df + 1) * dg) := by
          rw [Nat.mul_pow, ← pow_mul]; ring
  have hpow1 : (x.length + 1) ^ df ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)
  have hpow2 : (x.length + 1) ^ ((df + 1) * dg) ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _)
  have hpow3 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have htot : cf * (x.length + 1) ^ df + cg * ((f x).length + 1) ^ dg + 1 ≤
      C * (x.length + 1) ^ D := by
    dsimp only [C]
    have ha : cf * (x.length + 1) ^ df ≤ cf * (x.length + 1) ^ D :=
      Nat.mul_le_mul_left cf hpow1
    have hb : cg * (cf + 2) ^ dg * (x.length + 1) ^ ((df + 1) * dg) ≤
        cg * (cf + 2) ^ dg * (x.length + 1) ^ D :=
      Nat.mul_le_mul_left _ hpow2
    have hdist : (cf + cg * (cf + 2) ^ dg + 2) * (x.length + 1) ^ D =
        cf * (x.length + 1) ^ D + cg * (cf + 2) ^ dg * (x.length + 1) ^ D +
          2 * (x.length + 1) ^ D := by ring
    omega
  refine ⟨uf + ug + 1, ?_⟩
  cases hT : C * (x.length + 1) ^ D with
  | zero =>
      have htot' : cf * (x.length + 1) ^ df + cg * ((f x).length + 1) ^ dg + 1 ≤ 0 :=
        le_trans htot (Nat.le_of_eq hT)
      omega
  | succ k =>
      have htot' : cf * (x.length + 1) ^ df + cg * ((f x).length + 1) ^ dg + 1 ≤ k + 1 :=
        le_trans htot (Nat.le_of_eq hT)
      have hk1 : cf * (x.length + 1) ^ df ≤ k := by omega
      have huf' := evalW_fuel_mono hk1 huf
      have hk2 : cg * ((f x).length + 1) ^ dg ≤ k - uf := by omega
      have hug' := evalW_fuel_mono hk2 hug
      have hcl : evalW (k - uf) pg [f x, x] = evalW (k - uf) pg [f x] :=
        evalW_closedAt (env₁ := [f x]) (env₂ := [x]) hclg
      show evalW (C * (x.length + 1) ^ D) _ _ = _
      rw [hT]; simp only [evalW, huf', hcl, hug']

/-- Binary primitive applied to two `PolyTimeFn`s is `PolyTimeFn`. -/
theorem polyTimeFn_binary (op : WBinOp) {f₁ f₂ : Word → Word}
    (hf₁ : PolyTimeFn f₁) (hf₂ : PolyTimeFn f₂) :
    PolyTimeFn (fun x => evalWBinOp op (f₁ x) (f₂ x)) := by
  obtain ⟨p₁, c₁, d₁, _, _, hcomp₁, hlen₁⟩ := hf₁.exists_closed
  obtain ⟨p₂, c₂, d₂, _, _, hcomp₂, hlen₂⟩ := hf₂.exists_closed
  let D := max (d₁ + 1) (d₂ + 1)
  let C := c₁ + c₂ + 2 * (c₁ + 1) + (c₂ + 1) + 2
  refine ⟨.binary op p₁ p₂, C, D, fun x => ?_⟩
  obtain ⟨u₁, hu₁⟩ := hcomp₁ x
  obtain ⟨u₂, hu₂⟩ := hcomp₂ x
  have hu₁_le : u₁ ≤ c₁ * (x.length + 1) ^ d₁ := evalW_used_le hu₁
  have hu₂_le : u₂ ≤ c₂ * (x.length + 1) ^ d₂ := evalW_used_le hu₂
  have h1 := hlen₁ x
  have h2 := hlen₂ x
  have hcost : wBinOpCost op (f₁ x) (f₂ x) ≤ 2 * (f₁ x).length + (f₂ x).length := by
    cases op with
    | eqWord => simp [wBinOpCost]
    | appendW => simp [wBinOpCost]; omega
    | pairW => simp [wBinOpCost]
  have hp1 : (x.length + 1) ^ d₁ ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (Nat.le_succ d₁) (le_max_left _ _))
  have hp2 : (x.length + 1) ^ d₂ ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (Nat.le_succ d₂) (le_max_right _ _))
  have hp1s : (x.length + 1) ^ (d₁ + 1) ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hp2s : (x.length + 1) ^ (d₂ + 1) ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
  have hpos : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have htot : c₁ * (x.length + 1) ^ d₁ + c₂ * (x.length + 1) ^ d₂ +
      wBinOpCost op (f₁ x) (f₂ x) + 1 ≤ C * (x.length + 1) ^ D := by
    dsimp only [C]
    have ha : c₁ * (x.length + 1) ^ d₁ ≤ c₁ * (x.length + 1) ^ D := Nat.mul_le_mul_left _ hp1
    have hb : c₂ * (x.length + 1) ^ d₂ ≤ c₂ * (x.length + 1) ^ D := Nat.mul_le_mul_left _ hp2
    have hc : (f₁ x).length ≤ (c₁ + 1) * (x.length + 1) ^ D :=
      le_trans h1 (Nat.mul_le_mul_left _ hp1s)
    have hd : (f₂ x).length ≤ (c₂ + 1) * (x.length + 1) ^ D :=
      le_trans h2 (Nat.mul_le_mul_left _ hp2s)
    have hdist : (c₁ + c₂ + 2 * (c₁ + 1) + (c₂ + 1) + 2) * (x.length + 1) ^ D =
        c₁ * (x.length + 1) ^ D + c₂ * (x.length + 1) ^ D +
          2 * ((c₁ + 1) * (x.length + 1) ^ D) + (c₂ + 1) * (x.length + 1) ^ D +
          2 * (x.length + 1) ^ D := by ring
    omega
  refine ⟨u₁ + u₂ + wBinOpCost op (f₁ x) (f₂ x) + 1, ?_⟩
  cases hT : C * (x.length + 1) ^ D with
  | zero =>
      have htot' : c₁ * (x.length + 1) ^ d₁ + c₂ * (x.length + 1) ^ d₂ +
          wBinOpCost op (f₁ x) (f₂ x) + 1 ≤ 0 := le_trans htot (Nat.le_of_eq hT)
      omega
  | succ k =>
      have htot' : c₁ * (x.length + 1) ^ d₁ + c₂ * (x.length + 1) ^ d₂ +
          wBinOpCost op (f₁ x) (f₂ x) + 1 ≤ k + 1 := le_trans htot (Nat.le_of_eq hT)
      have hk1 : c₁ * (x.length + 1) ^ d₁ ≤ k := by omega
      have hu₁' := evalW_fuel_mono hk1 hu₁
      have hk2 : c₂ * (x.length + 1) ^ d₂ ≤ k - u₁ := by omega
      have hu₂' := evalW_fuel_mono hk2 hu₂
      have hcb : u₁ + u₂ + wBinOpCost op (f₁ x) (f₂ x) ≤ k := by omega
      show evalW (C * (x.length + 1) ^ D) _ _ = _
      rw [hT]; simp only [evalW, hu₁', hu₂', hcb, ↓reduceIte]

/-- Conditional branching of `PolyTimeFn`s is `PolyTimeFn`. -/
theorem polyTimeFn_ite {fc ft ff : Word → Word}
    (hc : PolyTimeFn fc) (ht : PolyTimeFn ft) (hf : PolyTimeFn ff) :
    PolyTimeFn (fun x => if wordToBool (fc x) then ft x else ff x) := by
  obtain ⟨pc, cc, dc, _, _, hcompc, _⟩ := hc.exists_closed
  obtain ⟨pt, ct, dt, _, _, hcompt, _⟩ := ht.exists_closed
  obtain ⟨pf, cf, df, _, _, hcompf, _⟩ := hf.exists_closed
  let D := max dc (max dt df)
  let C := cc + ct + cf + 2
  refine ⟨.ite pc pt pf, C, D, fun x => ?_⟩
  obtain ⟨uc, huc⟩ := hcompc x
  obtain ⟨ut, hut⟩ := hcompt x
  obtain ⟨uf, huf⟩ := hcompf x
  have huc_le : uc ≤ cc * (x.length + 1) ^ dc := evalW_used_le huc
  have hpc : (x.length + 1) ^ dc ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hpt : (x.length + 1) ^ dt ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hpf : (x.length + 1) ^ df ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hpos : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have htot : cc * (x.length + 1) ^ dc + ct * (x.length + 1) ^ dt + cf * (x.length + 1) ^ df + 1 ≤
      C * (x.length + 1) ^ D := by
    dsimp only [C]
    have ha := Nat.mul_le_mul_left cc hpc
    have hb := Nat.mul_le_mul_left ct hpt
    have hd := Nat.mul_le_mul_left cf hpf
    have hdist : (cc + ct + cf + 2) * (x.length + 1) ^ D =
        cc * (x.length + 1) ^ D + ct * (x.length + 1) ^ D +
          cf * (x.length + 1) ^ D + 2 * (x.length + 1) ^ D := by ring
    omega
  cases hT : C * (x.length + 1) ^ D with
  | zero =>
      have htot' : cc * (x.length + 1) ^ dc + ct * (x.length + 1) ^ dt +
          cf * (x.length + 1) ^ df + 1 ≤ 0 := le_trans htot (Nat.le_of_eq hT)
      omega
  | succ k =>
      have htot' : cc * (x.length + 1) ^ dc + ct * (x.length + 1) ^ dt +
          cf * (x.length + 1) ^ df + 1 ≤ k + 1 := le_trans htot (Nat.le_of_eq hT)
      have hk1 : cc * (x.length + 1) ^ dc ≤ k := by omega
      have huc' := evalW_fuel_mono hk1 huc
      by_cases hcond : wordToBool (fc x) = true
      · refine ⟨uc + ut + 1, ?_⟩
        have hk2 : ct * (x.length + 1) ^ dt ≤ k - uc := by omega
        have hut' := evalW_fuel_mono hk2 hut
        show evalW (C * (x.length + 1) ^ D) _ _ = _
        rw [hT]; simp only [evalW, huc', hcond, ↓reduceIte, hut']
      · refine ⟨uc + uf + 1, ?_⟩
        have hk2 : cf * (x.length + 1) ^ df ≤ k - uc := by omega
        have huf' := evalW_fuel_mono hk2 huf
        have hcondF : wordToBool (fc x) = false := Bool.eq_false_iff.mpr hcond
        show evalW (C * (x.length + 1) ^ D) _ _ = _
        rw [hT]; simp only [evalW, huc', hcondF, Bool.false_eq_true, ↓reduceIte, huf']

/-- Auxiliary bit-fold matching `WProg.loopBits` semantics. -/
def foldBitsWith (stepFn : Word → Word) (x : Word) : Word → Word → Word
  | [], acc => acc
  | b :: bs, acc => foldBitsWith stepFn x bs (stepFn (pairWord [b] (pairWord acc x)))

/-- Appending bit lists composes `foldBitsWith`. -/
theorem foldBitsWith_append (stepFn : Word → Word) (x : Word) (l₁ l₂ : Word) (acc : Word) :
    foldBitsWith stepFn x (l₁ ++ l₂) acc =
      foldBitsWith stepFn x l₂ (foldBitsWith stepFn x l₁ acc) := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons b bs ih => exact ih _

/-- Bounded-length polynomial-time iteration combinator: given `PolyTimeFn` bound `bFn`, initial
accumulator `initFn`, and 1-argument step function `stepFn : Word → Word` operating on
`pairWord [bit] (pairWord acc x)`, if every intermediate accumulator has length bounded by a
polynomial `ca * (|x| + 1)^da`, then the folded result is `PolyTimeFn`. -/
theorem polyTimeFn_foldBits {bFn initFn stepFn : Word → Word}
    (hb : PolyTimeFn bFn) (hinit : PolyTimeFn initFn) (hstep : PolyTimeFn stepFn)
    (ca da : Nat)
    (hacc_bound : ∀ (x : Word) (k : Nat),
      k ≤ (bFn x).length →
      (foldBitsWith stepFn x ((bFn x).take k) (initFn x)).length ≤ ca * (x.length + 1) ^ da) :
    PolyTimeFn (fun x => foldBitsWith stepFn x (bFn x) (initFn x)) := by
  obtain ⟨pb, cb, db, _, _, hcompb, hlenb⟩ := hb.exists_closed
  obtain ⟨pi, ci, di, _, _, hcompi, _⟩ := hinit.exists_closed
  obtain ⟨ps, cs, ds, hcls, _, hcomps, _⟩ := hstep.exists_closed
  let stepP : WProg :=
    .letE (.binary .pairW (.var 0) (.binary .pairW (.var 1) (.var 2))) ps
  let Dacc := max da 1
  let Cacc := ca + 1
  let Cin := 2 * Cacc + 6
  let Dstep := Dacc * (ds + 1)
  let Cstep := cs * Cin ^ ds + 6 * Cacc + 20
  let Dtot := max (max db di) ((db + 1) + Dstep)
  let Ctot := cb + ci + (cb + 1) * (Cstep + 1) + 4
  refine ⟨.loopBits pb pi stepP, Ctot, Dtot, fun x => ?_⟩
  let M := ca * (x.length + 1) ^ da
  let perStep := Cstep * (x.length + 1) ^ Dstep
  have hstep_run : ∀ (b : Bool) (acc : Word), acc.length ≤ M →
      ∃ u : Nat, u ≤ perStep ∧
        evalW perStep stepP ([b] :: acc :: [x]) =
          some (stepFn (pairWord [b] (pairWord acc x)), u) := by
    intro b acc hacc
    let arg := pairWord [b] (pairWord acc x)
    obtain ⟨us, hus⟩ := hcomps arg
    have hus_le : us ≤ cs * (arg.length + 1) ^ ds := evalW_used_le hus
    have harg_len : arg.length = 2 * acc.length + x.length + 4 := by
      simp [arg, pairWord_length]; omega
    have hpow_da : (x.length + 1) ^ da ≤ (x.length + 1) ^ Dacc :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hpow_1 : x.length + 1 ≤ (x.length + 1) ^ Dacc := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right da 1)
    have hpow_acc_step : (x.length + 1) ^ Dacc ≤ (x.length + 1) ^ Dstep :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [Dstep]; nlinarith)
    have hpow_ds_step : (x.length + 1) ^ (Dacc * ds) ≤ (x.length + 1) ^ Dstep :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [Dstep]; nlinarith)
    have hpos_step : 1 ≤ (x.length + 1) ^ Dstep := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hacc_ub : acc.length ≤ ca * (x.length + 1) ^ Dstep :=
      le_trans hacc (Nat.mul_le_mul_left ca (le_trans hpow_da hpow_acc_step))
    have hx_ub : x.length + 1 ≤ (x.length + 1) ^ Dstep := le_trans hpow_1 hpow_acc_step
    have harg_ub : arg.length + 1 ≤ Cin * (x.length + 1) ^ Dacc := by
      dsimp only [Cin, Cacc]
      have h1 : acc.length ≤ ca * (x.length + 1) ^ Dacc :=
        le_trans hacc (Nat.mul_le_mul_left ca hpow_da)
      nlinarith
    have hcs_ub : cs * (arg.length + 1) ^ ds ≤ cs * Cin ^ ds * (x.length + 1) ^ Dstep := by
      calc cs * (arg.length + 1) ^ ds
          ≤ cs * (Cin * (x.length + 1) ^ Dacc) ^ ds :=
            Nat.mul_le_mul_left cs (Nat.pow_le_pow_left harg_ub ds)
        _ = cs * Cin ^ ds * (x.length + 1) ^ (Dacc * ds) := by
            rw [Nat.mul_pow, ← pow_mul]; ring
        _ ≤ cs * Cin ^ ds * (x.length + 1) ^ Dstep :=
            Nat.mul_le_mul_left _ hpow_ds_step
    let pairCost1 := 2 * acc.length + x.length
    let pairCost2 := 2 + (2 * acc.length + x.length + 1)
    let buildUsed := 1 + (1 + 1 + pairCost1 + 1) + pairCost2 + 1
    have htot : buildUsed + cs * (arg.length + 1) ^ ds + 1 ≤ perStep := by
      dsimp only [perStep, Cstep, Cacc, buildUsed, pairCost1, pairCost2]
      have hdist : (cs * Cin ^ ds + 6 * (ca + 1) + 20) * (x.length + 1) ^ Dstep =
          cs * Cin ^ ds * (x.length + 1) ^ Dstep +
            6 * (ca * (x.length + 1) ^ Dstep) + 6 * (x.length + 1) ^ Dstep +
            20 * (x.length + 1) ^ Dstep := by ring
      omega
    refine ⟨buildUsed + us + 1, by omega, ?_⟩
    cases hP : perStep with
    | zero =>
        have htot' : buildUsed + cs * (arg.length + 1) ^ ds + 1 ≤ 0 :=
          le_trans htot (Nat.le_of_eq hP)
        omega
    | succ k =>
        have htot' : buildUsed + cs * (arg.length + 1) ^ ds + 1 ≤ k + 1 :=
          le_trans htot (Nat.le_of_eq hP)
        have hk_s : cs * (arg.length + 1) ^ ds ≤ k - buildUsed := by omega
        have hus' := evalW_fuel_mono hk_s hus
        have hcl : evalW (k - buildUsed) ps [arg, [b], acc, x] =
            evalW (k - buildUsed) ps [arg] :=
          evalW_closedAt (env₁ := [arg]) (env₂ := [[b], acc, x]) hcls
        have hbuild :
            evalW k (.binary .pairW (.var 0) (.binary .pairW (.var 1) (.var 2)))
              ([b] :: acc :: [x]) = some (arg, buildUsed) := by
          have hk_ge : 5 ≤ k := by dsimp only [buildUsed, pairCost1, pairCost2] at htot'; omega
          obtain ⟨k4, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
          have hc2 : 1 + (1 + 1 + (2 * acc.length + x.length) + 1) +
              (2 * 1 + (2 * acc.length + x.length + 1)) ≤ 4 + k4 := by
            dsimp only [buildUsed, pairCost1, pairCost2] at htot'; omega
          have he0 : evalW (4 + k4) (.var 0) ([b] :: acc :: [x]) = some ([b], 1) := by
            rw [show 4 + k4 = (3 + k4) + 1 by omega]; simp [evalW]
          have he1' : evalW (4 + k4 - 1) (.binary .pairW (.var 1) (.var 2)) ([b] :: acc :: [x]) =
              some (pairWord acc x, 1 + 1 + (2 * acc.length + x.length) + 1) := by
            have hv1 : evalW (2 + k4) (.var 1) ([b] :: acc :: [x]) = some (acc, 1) := by
              rw [show 2 + k4 = (1 + k4) + 1 by omega]; simp [evalW]
            have hv2 : evalW (2 + k4 - 1) (.var 2) ([b] :: acc :: [x]) = some (x, 1) := by
              rw [show 2 + k4 - 1 = k4 + 1 by omega]; simp [evalW]
            have hc1' : 1 + 1 + (2 * acc.length + x.length) ≤ 2 + k4 := by
              dsimp only [buildUsed, pairCost1, pairCost2] at htot'; omega
            rw [show 4 + k4 - 1 = (2 + k4) + 1 by omega, evalW, hv1]
            dsimp only; rw [hv2]; dsimp only
            simp only [evalWBinOp, wBinOpCost, hc1', ↓reduceIte]
          rw [show 5 + k4 = (4 + k4) + 1 by omega, evalW, he0]
          dsimp only; rw [he1']; dsimp only
          simp only [evalWBinOp, wBinOpCost, List.length_singleton, pairWord_length,
            hc2, ↓reduceIte, Option.some.injEq]
          exact Prod.ext rfl rfl
        simp only [stepP, evalW, hbuild, hcl, hus']
        rfl
  have hloop_run : ∀ (k : Nat) (acc : Word) (fuel : Nat),
      k ≤ (bFn x).length →
      acc = foldBitsWith stepFn x ((bFn x).take ((bFn x).length - k)) (initFn x) →
      k * (perStep + 1) ≤ fuel →
      ∃ u : Nat, u ≤ k * (perStep + 1) ∧
        evalLoop fuel ((bFn x).drop ((bFn x).length - k)) stepP [x] acc =
          some (foldBitsWith stepFn x (bFn x) (initFn x), u) := by
    intro k
    induction k with
    | zero =>
        intro acc fuel _ hacc _
        simp only [Nat.sub_zero, List.drop_length, List.take_length] at hacc ⊢
        subst hacc
        exact ⟨0, Nat.zero_le _, by simp [evalLoop]⟩
    | succ k ih =>
        intro acc fuel hk hacc hfuel
        have hidx : (bFn x).length - (k + 1) < (bFn x).length := by omega
        have hdrop : (bFn x).drop ((bFn x).length - (k + 1)) =
            (bFn x)[(bFn x).length - (k + 1)] :: (bFn x).drop ((bFn x).length - k) := by
          rw [List.drop_eq_getElem_cons hidx]
          congr 2; omega
        have htake : (bFn x).take ((bFn x).length - k) =
            (bFn x).take ((bFn x).length - (k + 1)) ++ [(bFn x)[(bFn x).length - (k + 1)]] := by
          have h1 : (bFn x).length - k = ((bFn x).length - (k + 1)) + 1 := by omega
          rw [h1, List.take_succ_eq_append_getElem hidx]
        have hacc_len : acc.length ≤ M := by
          rw [hacc]
          exact hacc_bound x ((bFn x).length - (k + 1)) (by omega)
        obtain ⟨u₁, hu₁_le, hu₁⟩ := hstep_run ((bFn x)[(bFn x).length - (k + 1)]) acc hacc_len
        cases fuel with
        | zero =>
            have : (k + 1) * (perStep + 1) = k * (perStep + 1) + perStep + 1 := by ring
            omega
        | succ f =>
            have hf1 : perStep ≤ f := by
              have : (k + 1) * (perStep + 1) = k * (perStep + 1) + perStep + 1 := by ring
              omega
            have hu₁' := evalW_fuel_mono hf1 hu₁
            have hacc' : stepFn (pairWord [(bFn x)[(bFn x).length - (k + 1)]] (pairWord acc x)) =
                foldBitsWith stepFn x ((bFn x).take ((bFn x).length - k)) (initFn x) := by
              rw [htake, foldBitsWith_append, ← hacc]; rfl
            have hf2 : k * (perStep + 1) ≤ f - u₁ := by
              have : (k + 1) * (perStep + 1) = k * (perStep + 1) + perStep + 1 := by ring
              omega
            obtain ⟨u₂, hu₂_le, hu₂⟩ := ih _ (f - u₁) (by omega) hacc' hf2
            refine ⟨u₁ + u₂ + 1, ?_, ?_⟩
            · have : (k + 1) * (perStep + 1) = k * (perStep + 1) + perStep + 1 := by ring
              omega
            · rw [hdrop]
              simp only [evalLoop, hu₁', hu₂]
  obtain ⟨ub, hub⟩ := hcompb x
  obtain ⟨ui, hui⟩ := hcompi x
  have hub_le : ub ≤ cb * (x.length + 1) ^ db := evalW_used_le hub
  have hui_le : ui ≤ ci * (x.length + 1) ^ di := evalW_used_le hui
  have hblen := hlenb x
  have hloop_bound : (bFn x).length * (perStep + 1) ≤
      (cb + 1) * (Cstep + 1) * (x.length + 1) ^ ((db + 1) + Dstep) := by
    have hps : perStep + 1 ≤ (Cstep + 1) * (x.length + 1) ^ Dstep := by
      have hpos : 1 ≤ (x.length + 1) ^ Dstep := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp only [perStep]; nlinarith
    calc (bFn x).length * (perStep + 1)
        ≤ ((cb + 1) * (x.length + 1) ^ (db + 1)) * ((Cstep + 1) * (x.length + 1) ^ Dstep) :=
          Nat.mul_le_mul hblen hps
      _ = (cb + 1) * (Cstep + 1) * (x.length + 1) ^ ((db + 1) + Dstep) := by
          rw [pow_add]; ring
  have hpb : (x.length + 1) ^ db ≤ (x.length + 1) ^ Dtot :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hpi : (x.length + 1) ^ di ≤ (x.length + 1) ^ Dtot :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hpl : (x.length + 1) ^ ((db + 1) + Dstep) ≤ (x.length + 1) ^ Dtot :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
  have hpos : 1 ≤ (x.length + 1) ^ Dtot := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have htot : cb * (x.length + 1) ^ db + ci * (x.length + 1) ^ di +
      (bFn x).length * (perStep + 1) + 1 ≤ Ctot * (x.length + 1) ^ Dtot := by
    dsimp only [Ctot]
    have ha := Nat.mul_le_mul_left cb hpb
    have hb' := Nat.mul_le_mul_left ci hpi
    have hc := Nat.mul_le_mul_left ((cb + 1) * (Cstep + 1)) hpl
    have hdist : (cb + ci + (cb + 1) * (Cstep + 1) + 4) * (x.length + 1) ^ Dtot =
        cb * (x.length + 1) ^ Dtot + ci * (x.length + 1) ^ Dtot +
          (cb + 1) * (Cstep + 1) * (x.length + 1) ^ Dtot + 4 * (x.length + 1) ^ Dtot := by ring
    omega
  cases hT : Ctot * (x.length + 1) ^ Dtot with
  | zero =>
      have htot' : cb * (x.length + 1) ^ db + ci * (x.length + 1) ^ di +
          (bFn x).length * (perStep + 1) + 1 ≤ 0 := le_trans htot (Nat.le_of_eq hT)
      omega
  | succ k =>
      have htot' : cb * (x.length + 1) ^ db + ci * (x.length + 1) ^ di +
          (bFn x).length * (perStep + 1) + 1 ≤ k + 1 := le_trans htot (Nat.le_of_eq hT)
      have hk1 : cb * (x.length + 1) ^ db ≤ k := by omega
      have hub' := evalW_fuel_mono hk1 hub
      have hk2 : ci * (x.length + 1) ^ di ≤ k - ub := by omega
      have hui' := evalW_fuel_mono hk2 hui
      have hk3 : (bFn x).length * (perStep + 1) ≤ k - ub - ui := by omega
      have h0 : initFn x = foldBitsWith stepFn x ((bFn x).take ((bFn x).length - (bFn x).length)) (initFn x) := by
        simp [foldBitsWith]
      obtain ⟨ul, _, hul⟩ := hloop_run (bFn x).length (initFn x) (k - ub - ui) (Nat.le_refl _) h0 hk3
      have hdrop0 : (bFn x).drop ((bFn x).length - (bFn x).length) = bFn x := by simp
      rw [hdrop0] at hul
      exact ⟨ub + ui + ul + 1, by
        show evalW (Ctot * (x.length + 1) ^ Dtot) _ _ = _
        rw [hT]; simp only [evalW, hub', hui', hul]⟩

/-- First projection of a `PolyTimeFn` is `PolyTimeFn`. -/
theorem polyTimeFn_fst {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => fstWord (f x)) := polyTimeFn_unary .fstW hf

/-- Second projection of a `PolyTimeFn` is `PolyTimeFn`. -/
theorem polyTimeFn_snd {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => sndWord (f x)) := polyTimeFn_unary .sndW hf

/-- Prepending a constant bit to a `PolyTimeFn` is `PolyTimeFn`. -/
theorem polyTimeFn_consBit (b : Bool) {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => b :: f x) := polyTimeFn_unary (.consBit b) hf

/-- Taking the head bit word of a `PolyTimeFn` is `PolyTimeFn`. -/
theorem polyTimeFn_headBit {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => evalWUnOp .headBit (f x)) := polyTimeFn_unary .headBit hf

/-- Taking the tail of a `PolyTimeFn` is `PolyTimeFn`. -/
theorem polyTimeFn_tailW {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => (f x).tail) := polyTimeFn_unary .tailW hf

/-- Emptiness test of a `PolyTimeFn` is `PolyTimeFn`. -/
theorem polyTimeFn_isNil {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => [(f x).isEmpty]) := polyTimeFn_unary .isNil hf

/-- Tally test of a `PolyTimeFn` is `PolyTimeFn`. -/
theorem polyTimeFn_isTally {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => [isTallyWord (f x)]) := polyTimeFn_unary .isTally hf

/-- Pairing two `PolyTimeFn`s is `PolyTimeFn`. -/
theorem polyTimeFn_pair {f₁ f₂ : Word → Word} (hf₁ : PolyTimeFn f₁) (hf₂ : PolyTimeFn f₂) :
    PolyTimeFn (fun x => pairWord (f₁ x) (f₂ x)) := polyTimeFn_binary .pairW hf₁ hf₂

/-- Appending two `PolyTimeFn`s is `PolyTimeFn`. -/
theorem polyTimeFn_append {f₁ f₂ : Word → Word} (hf₁ : PolyTimeFn f₁) (hf₂ : PolyTimeFn f₂) :
    PolyTimeFn (fun x => f₁ x ++ f₂ x) := polyTimeFn_binary .appendW hf₁ hf₂

/-- Word equality of two `PolyTimeFn`s is `PolyTimeFn`. -/
theorem polyTimeFn_eqWord {f₁ f₂ : Word → Word} (hf₁ : PolyTimeFn f₁) (hf₂ : PolyTimeFn f₂) :
    PolyTimeFn (fun x => [f₁ x == f₂ x]) := polyTimeFn_binary .eqWord hf₁ hf₂

/-- Boolean negation of a `PolyTimeFn` decision word is `PolyTimeFn`. -/
theorem polyTimeFn_notBool {f : Word → Bool} (hf : PolyTimeFn (fun x => [f x])) :
    PolyTimeFn (fun x => [!f x]) := by
  have h := polyTimeFn_ite hf (polyTimeFn_const [false]) (polyTimeFn_const [true])
  have heq : (fun x => if wordToBool [f x] then [false] else [true]) = fun x => [!f x] := by
    funext x; cases f x <;> rfl
  rwa [heq] at h

/-- Boolean conjunction of two `PolyTimeFn` decision predicates is `PolyTimeFn`. -/
theorem polyTimeFn_andBool {f g : Word → Bool}
    (hf : PolyTimeFn (fun x => [f x])) (hg : PolyTimeFn (fun x => [g x])) :
    PolyTimeFn (fun x => [f x && g x]) := by
  have h := polyTimeFn_ite hf hg (polyTimeFn_const [false])
  have heq : (fun x => if wordToBool [f x] then [g x] else [false]) = fun x => [f x && g x] := by
    funext x; cases f x <;> rfl
  rwa [heq] at h

/-- Boolean disjunction of two `PolyTimeFn` decision predicates is `PolyTimeFn`. -/
theorem polyTimeFn_orBool {f g : Word → Bool}
    (hf : PolyTimeFn (fun x => [f x])) (hg : PolyTimeFn (fun x => [g x])) :
    PolyTimeFn (fun x => [f x || g x]) := by
  have h := polyTimeFn_ite hf (polyTimeFn_const [true]) hg
  have heq : (fun x => if wordToBool [f x] then [true] else [g x]) = fun x => [f x || g x] := by
    funext x; cases f x <;> rfl
  rwa [heq] at h

/-- `InP` is closed under complementation. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (complLang L) := polyTimeFn_notBool hL

/-- `InP` is contained in `InNP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  refine ⟨fun z => L (fstWord z), 0, 0, polyTimeFn_comp hL (polyTimeFn_fst polyTimeFn_id), ?_⟩
  intro x
  constructor
  · intro hx; exact ⟨[], by simp, by simpa using hx⟩
  · rintro ⟨w, _, hw⟩; simpa using hw

/-- `InP` is contained in `InE`. -/
theorem inP_subset_inE {L : Lang} (hL : InP L) : InE L := by
  rcases hL with ⟨p, c, d, hcomp⟩
  obtain ⟨N₀, hN₀⟩ := poly_lt_two_pow_eventually c d
  let k₀ := c * (N₀ + 1) ^ d + 1
  refine ⟨p, k₀ + 1, fun x => ?_⟩
  obtain ⟨u, hu⟩ := hcomp x
  refine ⟨u, evalW_fuel_mono ?_ hu⟩
  dsimp only
  by_cases hle : N₀ ≤ x.length
  · have hlt := hN₀ x.length hle
    have hexp : 2 ^ x.length ≤ 2 ^ ((k₀ + 1) * (x.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    omega
  · have hlt : x.length ≤ N₀ := by omega
    have hpoly : c * (x.length + 1) ^ d ≤ k₀ := by
      have hp : (x.length + 1) ^ d ≤ (N₀ + 1) ^ d := Nat.pow_le_pow_left (by omega) d
      have := Nat.mul_le_mul_left c hp
      dsimp only [k₀]; omega
    have hpow : k₀ ≤ 2 ^ ((k₀ + 1) * (x.length + 1)) := by
      have h1 : k₀ < 2 ^ k₀ := lt_two_pow k₀
      have h2 : 2 ^ k₀ ≤ 2 ^ ((k₀ + 1) * (x.length + 1)) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith)
      omega
    omega

/-- `InE` is closed under complementation. -/
theorem inE_compl {L : Lang} (hL : InE L) : InE (complLang L) := by
  rcases hL with ⟨p, c, hcomp⟩
  refine ⟨.ite p (.const [false]) (.const [true]), c + 3, fun x => ?_⟩
  obtain ⟨u, hu⟩ := hcomp x
  have hu_le : u ≤ 2 ^ (c * (x.length + 1)) := evalW_used_le hu
  have hpow_ge : 2 ^ (c * (x.length + 1)) + 4 ≤ 2 ^ ((c + 3) * (x.length + 1)) := by
    have h1 : c * (x.length + 1) + 3 ≤ (c + 3) * (x.length + 1) := by nlinarith
    have h2 : 2 ^ (c * (x.length + 1) + 3) ≤ 2 ^ ((c + 3) * (x.length + 1)) :=
      Nat.pow_le_pow_right (by decide) h1
    rw [pow_add] at h2
    have hpos : 1 ≤ 2 ^ (c * (x.length + 1)) := Nat.one_le_two_pow
    omega
  cases hT : 2 ^ ((c + 3) * (x.length + 1)) with
  | zero => omega
  | succ k =>
      have hk : 2 ^ (c * (x.length + 1)) ≤ k := by omega
      have hu' := evalW_fuel_mono hk hu
      have hk2 : 1 ≤ k - u := by omega
      refine ⟨u + 2 + 1, ?_⟩
      cases hLx : L x with
      | true =>
          have hconst : evalW (k - u) (.const [false]) [x] = some ([false], 2) := by
            cases hku : k - u with
            | zero => omega
            | succ m =>
                cases m with
                | zero => omega
                | succ m' => simp [evalW]
          simp only [complLang, hLx, Bool.not_true]
          show evalW (2 ^ ((c + 3) * (x.length + 1))) _ _ = _
          rw [hT]; simp [evalW, hu', hLx, wordToBool, hconst]
      | false =>
          have hconst : evalW (k - u) (.const [true]) [x] = some ([true], 2) := by
            cases hku : k - u with
            | zero => omega
            | succ m =>
                cases m with
                | zero => omega
                | succ m' => simp [evalW]
          simp only [complLang, hLx, Bool.not_false]
          show evalW (2 ^ ((c + 3) * (x.length + 1))) _ _ = _
          rw [hT]; simp [evalW, hu', hLx, wordToBool, hconst]

/-- `RedM` is reflexive. -/
theorem redM_refl (A : Lang) : RedM A A := ⟨fun x => x, polyTimeFn_id, fun _ => rfl⟩

/-- `RedM` is transitive. -/
theorem redM_trans {A B C : Lang} (hAB : RedM A B) (hBC : RedM B C) : RedM A C := by
  rcases hAB with ⟨f, hf, hfeq⟩
  rcases hBC with ⟨g, hg, hgeq⟩
  exact ⟨fun x => g (f x), polyTimeFn_comp hg hf, fun x => (hfeq x).trans (hgeq (f x))⟩

/-- `InP` is closed downward under `RedM`. -/
theorem redM_inP_closed {A B : Lang} (hAB : RedM A B) (hB : InP B) : InP A := by
  rcases hAB with ⟨f, hf, hfeq⟩
  have hcomp := polyTimeFn_comp hB hf
  have heq : (fun x => [B (f x)]) = fun x => [A x] := by funext x; rw [hfeq x]
  rwa [heq] at hcomp

/-- `RedM` is preserved by complementation on both sides. -/
theorem redM_compl {A B : Lang} (hAB : RedM A B) : RedM (complLang A) (complLang B) := by
  rcases hAB with ⟨f, hf, hfeq⟩
  exact ⟨f, hf, fun x => by simp [complLang, hfeq x]⟩

/-- Every `≤_m^p` reduction is a `≤_{1-tt}^p` reduction. -/
theorem redM_implies_red1TT {A B : Lang} (hAB : RedM A B) : Red1TT A B := by
  rcases hAB with ⟨f, hf, hfeq⟩
  refine ⟨f, fun z => sndWord z, hf, polyTimeFn_snd polyTimeFn_id, fun x => ?_⟩
  simp only [sndWord_pairWord, hfeq x]
  cases B (f x) <;> rfl

/-- Every language reduces via `≤_{1-tt}^p` to its complement (`A ≤_{1-tt}^p Aᶜ`). -/
theorem red1TT_compl (A : Lang) : Red1TT A (complLang A) := by
  refine ⟨fun x => x, fun z => [!wordToBool (sndWord z)], polyTimeFn_id, ?_, fun x => ?_⟩
  · have h := polyTimeFn_ite (polyTimeFn_snd polyTimeFn_id)
      (polyTimeFn_const [false]) (polyTimeFn_const [true])
    have heq : (fun z => if wordToBool (sndWord z) then [false] else [true]) =
        fun z => [!wordToBool (sndWord z)] := by
      funext z; cases wordToBool (sndWord z) <;> rfl
    rwa [heq] at h
  · simp only [sndWord_pairWord, complLang]
    cases A x <;> rfl

/-- Single step of the generic polynomial-time word-list fold: unpacks `state = pairWord cur acc`
and advances `cur` by one valid `pairWord` cell, updating `acc` via `stepFn`. -/
def listFoldStep (stepFn : Word → Word) (z : Word) : Word :=
  let state := fstWord (sndWord z)
  let x := sndWord (sndWord z)
  let cur := fstWord state
  let acc := sndWord state
  if wordToBool [cur.isEmpty] then state
  else if wordToBool [pairWord (fstWord cur) (sndWord cur) == cur] then
    pairWord (sndWord cur) (stepFn (pairWord (fstWord cur) (pairWord acc x)))
  else state

/-- Reference functional semantics of `k` steps of `listFoldStep`. -/
def listFoldRun (stepFn : Word → Word) (x : Word) : Nat → Word → Word → Word × Word
  | 0, cur, acc => (cur, acc)
  | _ + 1, [], acc => ([], acc)
  | k + 1, cur@(_ :: _), acc =>
      match unpairWord cur with
      | none => (cur, acc)
      | some (w, rest) =>
          listFoldRun stepFn x k rest (stepFn (pairWord w (pairWord acc x)))

/-- Exact correspondence between `foldBitsWith (listFoldStep stepFn)` and `listFoldRun`. -/
theorem foldBitsWith_listFoldStep (stepFn : Word → Word) (x : Word) :
    ∀ (bs : Word) (cur acc : Word),
      foldBitsWith (listFoldStep stepFn) x bs (pairWord cur acc) =
        let res := listFoldRun stepFn x bs.length cur acc
        pairWord res.1 res.2
  | [], cur, acc => rfl
  | b :: bs, [], acc => by
      simp only [foldBitsWith, listFoldStep, fstWord_pairWord, sndWord_pairWord,
        List.isEmpty_nil, wordToBool, ↓reduceIte, List.length_cons, listFoldRun]
      have hnil : ∀ (l : Word),
          foldBitsWith (listFoldStep stepFn) x l (pairWord [] acc) = pairWord [] acc := by
        intro l
        induction l with
        | nil => rfl
        | cons _ tl ih =>
            simp only [foldBitsWith, listFoldStep, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_nil, wordToBool, ↓reduceIte]
            exact ih
      exact hnil bs
  | b :: bs, c :: cs, acc => by
      simp only [foldBitsWith, listFoldStep, fstWord_pairWord, sndWord_pairWord,
        List.isEmpty_cons, wordToBool, Bool.false_eq_true, ↓reduceIte, List.length_cons, listFoldRun]
      cases hu : unpairWord (c :: cs) with
      | none =>
          have hne : (pairWord (fstWord (c :: cs)) (sndWord (c :: cs)) == c :: cs) = false := by
            rw [beq_eq_false_iff_ne]
            intro heq
            obtain ⟨a, d, had⟩ := (is_valid_pair_iff (c :: cs)).mpr heq
            rw [hu] at had; cases had
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hstay : ∀ (l : Word),
              foldBitsWith (listFoldStep stepFn) x l (pairWord (c :: cs) acc) =
                pairWord (c :: cs) acc := by
            intro l
            induction l with
            | nil => rfl
            | cons _ tl ih =>
                simp only [foldBitsWith, listFoldStep, fstWord_pairWord, sndWord_pairWord,
                  List.isEmpty_cons, wordToBool, Bool.false_eq_true, ↓reduceIte, hne]
                exact ih
          exact hstay bs
      | some p =>
          rcases p with ⟨w, rest⟩
          have hs := unpairWord_sound hu
          have hfst : fstWord (c :: cs) = w := by rw [hs, fstWord_pairWord]
          have hsnd : sndWord (c :: cs) = rest := by rw [hs, sndWord_pairWord]
          simp only [hfst, hsnd]
          simp only [← hs, beq_self_eq_true, ↓reduceIte]
          exact foldBitsWith_listFoldStep stepFn x bs rest (stepFn (pairWord w (pairWord acc x)))

/-- On any validly encoded word list `encodeWordList ws` with `ws.length ≤ k`, `listFoldRun`
terminates at `cur = []` with exact `List.foldl` accumulator. -/
theorem listFoldRun_encodeWordList (stepFn : Word → Word) (x : Word) :
    ∀ (ws : List Word) (k : Nat) (acc : Word), ws.length ≤ k →
      listFoldRun stepFn x k (encodeWordList ws) acc =
        ([], ws.foldl (fun a w => stepFn (pairWord w (pairWord a x))) acc)
  | [], 0, acc, _ => rfl
  | [], _ + 1, acc, _ => rfl
  | w :: ws, k + 1, acc, hle => by
      have hne : encodeWordList (w :: ws) ≠ [] := encodeWordList_ne_nil
      cases he : encodeWordList (w :: ws) with
      | nil => exact absurd he hne
      | cons c cs =>
          simp only [listFoldRun]
          rw [← he, encodeWordList_cons, unpairWord_pairWord]
          dsimp only
          exact listFoldRun_encodeWordList stepFn x ws k _ (by simp at hle; omega)

/-- On any malformed word (`decodeWordList cur = none`), `listFoldRun` never empties `cur`. -/
theorem listFoldRun_malformed_ne_nil (stepFn : Word → Word) (x : Word) :
    ∀ (k : Nat) (cur acc : Word), (∀ ws, cur ≠ encodeWordList ws) →
      (listFoldRun stepFn x k cur acc).1 ≠ []
  | 0, cur, _, hmal => fun h => hmal [] h
  | _ + 1, [], _, hmal => absurd rfl (hmal [])
  | k + 1, c :: cs, acc, hmal => by
      simp only [listFoldRun]
      cases hu : unpairWord (c :: cs) with
      | none => simp
      | some p =>
          rcases p with ⟨w, rest⟩
          dsimp only
          refine listFoldRun_malformed_ne_nil stepFn x k rest _ ?_
          intro ws hrest
          apply hmal (w :: ws)
          rw [unpairWord_sound hu, hrest, encodeWordList_cons]

/-- `listFoldStep` is `PolyTimeFn` whenever `stepFn` is `PolyTimeFn`. -/
theorem polyTimeFn_listFoldStep {stepFn : Word → Word} (hs : PolyTimeFn stepFn) :
    PolyTimeFn (listFoldStep stepFn) := by
  have hstate : PolyTimeFn (fun z => fstWord (sndWord z)) :=
    polyTimeFn_fst (polyTimeFn_snd polyTimeFn_id)
  have hx : PolyTimeFn (fun z => sndWord (sndWord z)) :=
    polyTimeFn_snd (polyTimeFn_snd polyTimeFn_id)
  have hcur : PolyTimeFn (fun z => fstWord (fstWord (sndWord z))) :=
    polyTimeFn_fst hstate
  have hacc : PolyTimeFn (fun z => sndWord (fstWord (sndWord z))) :=
    polyTimeFn_snd hstate
  have hvalid : PolyTimeFn (fun z =>
      [pairWord (fstWord (fstWord (fstWord (sndWord z))))
        (sndWord (fstWord (fstWord (sndWord z)))) == fstWord (fstWord (sndWord z))]) :=
    polyTimeFn_eqWord (polyTimeFn_pair (polyTimeFn_fst hcur) (polyTimeFn_snd hcur)) hcur
  have hnext : PolyTimeFn (fun z =>
      pairWord (sndWord (fstWord (fstWord (sndWord z))))
        (stepFn (pairWord (fstWord (fstWord (fstWord (sndWord z))))
          (pairWord (sndWord (fstWord (sndWord z))) (sndWord (sndWord z)))))) :=
    polyTimeFn_pair (polyTimeFn_snd hcur)
      (polyTimeFn_comp hs (polyTimeFn_pair (polyTimeFn_fst hcur) (polyTimeFn_pair hacc hx)))
  exact polyTimeFn_ite (polyTimeFn_isNil hcur) hstate (polyTimeFn_ite hvalid hnext hstate)

/-- Generic polynomial-time word-list fold: runs `listFoldRun stepFn x (listFn x).length`
from `(listFn x, initFn x)`, returning `pairWord rem acc` in polynomial time whenever intermediate
accumulators stay bounded by `ca * (|x| + 1)^da`. -/
theorem polyTimeFn_listFold {listFn initFn stepFn : Word → Word}
    (hlist : PolyTimeFn listFn) (hinit : PolyTimeFn initFn) (hstep : PolyTimeFn stepFn)
    (ca da : Nat)
    (hacc_ub : ∀ (x : Word) (k : Nat), k ≤ (listFn x).length →
      (listFoldRun stepFn x k (listFn x) (initFn x)).2.length ≤ ca * (x.length + 1) ^ da) :
    PolyTimeFn (fun x =>
      let res := listFoldRun stepFn x (listFn x).length (listFn x) (initFn x)
      pairWord res.1 res.2) := by
  obtain ⟨_, cl, dl, _, _, _, hlenl⟩ := hlist.exists_closed
  let ca' := 2 * (cl + 1) + ca + 2
  let da' := max (dl + 1) da
  have hcur_le : ∀ (x : Word) (k : Nat) (cur acc : Word),
      (listFoldRun stepFn x k cur acc).1.length ≤ cur.length := by
    intro x k
    induction k with
    | zero => intro cur acc; exact Nat.le_refl _
    | succ k ih =>
        intro cur acc
        cases cur with
        | nil => simp [listFoldRun]
        | cons c cs =>
            simp only [listFoldRun]
            cases hu : unpairWord (c :: cs) with
            | none => exact Nat.le_refl _
            | some p =>
                rcases p with ⟨w, rest⟩
                dsimp only
                have hlt := sndWord_length_lt_of_unpair hu
                exact le_trans (ih rest _) (Nat.le_of_lt hlt)
  have hfold := polyTimeFn_foldBits hlist (polyTimeFn_pair hlist hinit)
    (polyTimeFn_listFoldStep hstep) ca' da' (fun x k hk => by
      rw [foldBitsWith_listFoldStep]
      have htk : ((listFn x).take k).length = k := by simp [Nat.min_eq_left hk]
      rw [htk]
      simp only [pairWord_length]
      have h1 := hcur_le x k (listFn x) (initFn x)
      have h2 := hlenl x
      have h3 := hacc_ub x k hk
      have hp1 : (x.length + 1) ^ (dl + 1) ≤ (x.length + 1) ^ da' :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have hp2 : (x.length + 1) ^ da ≤ (x.length + 1) ^ da' :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      have hpos : 1 ≤ (x.length + 1) ^ da' := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have ha : (listFn x).length ≤ (cl + 1) * (x.length + 1) ^ da' :=
        le_trans h2 (Nat.mul_le_mul_left _ hp1)
      have hb : (listFoldRun stepFn x k (listFn x) (initFn x)).2.length ≤
          ca * (x.length + 1) ^ da' :=
        le_trans h3 (Nat.mul_le_mul_left _ hp2)
      dsimp only [ca']
      have hdist : (2 * (cl + 1) + ca + 2) * (x.length + 1) ^ da' =
          2 * ((cl + 1) * (x.length + 1) ^ da') + ca * (x.length + 1) ^ da' +
            2 * (x.length + 1) ^ da' := by ring
      omega)
  have heq : (fun x => foldBitsWith (listFoldStep stepFn) x (listFn x) (pairWord (listFn x) (initFn x))) =
      fun x =>
        let res := listFoldRun stepFn x (listFn x).length (listFn x) (initFn x)
        pairWord res.1 res.2 := by
    funext x; exact foldBitsWith_listFoldStep stepFn x (listFn x) (listFn x) (initFn x)
  rwa [heq] at hfold

/-! ## Section 3: Concrete `CNF-SAT` and Disjunctive / Conjunctive Self-Reducibility -/

/-- A propositional literal `(pol, idx)` asserts variable `idx` takes truth value `pol`. -/
abbrev Lit := Bool × Nat

/-- A propositional clause is a disjunction of literals. -/
abbrev Clause := List Lit

/-- A propositional `CNF` formula with `numVars` active variables and a list of clauses. -/
abbrev CNF := Nat × List Clause

/-- Evaluate a literal against a binary assignment word (out-of-range variables default to `false`). -/
def evalLitWord (w : Word) (l : Lit) : Bool := w.getD l.2 false == l.1

/-- Evaluate a clause (disjunction of literals) against a binary assignment word. -/
def evalClauseWord (w : Word) (cl : Clause) : Bool := cl.any (evalLitWord w)

/-- Evaluate a `CNF` clause list (conjunction of clauses) against a binary assignment word. -/
def evalCNFWord (w : Word) (cls : List Clause) : Bool := cls.all (evalClauseWord w)

/-- Exact satisfiability of `(n, cls)` over all `2^n` assignments of length `n`. -/
def satCNF (n : Nat) (cls : List Clause) : Bool :=
  (allWords n).any (fun w => evalCNFWord w cls)

/-- Substitute `var 0 := b` into a single clause and shift remaining variables `i + 1 ↦ i`.
Returns `none` if the clause becomes identically satisfied, or `some cl'` otherwise. -/
def substClause (b : Bool) : Clause → Option Clause
  | [] => some []
  | (pol, 0) :: rest => if pol == b then none else substClause b rest
  | (pol, i + 1) :: rest => (substClause b rest).map ((pol, i) :: ·)

/-- Substitute `var 0 := b` into a `CNF` clause list, dropping satisfied clauses. -/
def substCNF (b : Bool) (cls : List Clause) : List Clause := cls.filterMap (substClause b)

/-- Evaluating a clause on `b :: w` agrees with evaluating `substClause b cl` on `w`. -/
theorem evalClauseWord_cons (b : Bool) (w : Word) (cl : Clause) :
    evalClauseWord (b :: w) cl =
      match substClause b cl with
      | none => true
      | some cl' => evalClauseWord w cl' := by
  induction cl with
  | nil => rfl
  | cons l rest ih =>
      rcases l with ⟨pol, idx⟩
      cases idx with
      | zero =>
          simp only [evalClauseWord, List.any_cons, evalLitWord, List.getD_cons_zero, substClause]
          by_cases hpb : pol = b
          · subst hpb; simp
          · have h1 : (b == pol) = false := beq_eq_false_iff_ne.mpr (Ne.symm hpb)
            have h2 : (pol == b) = false := beq_eq_false_iff_ne.mpr hpb
            simp only [h1, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            exact ih
      | succ i =>
          simp only [evalClauseWord, List.any_cons, evalLitWord, List.getD_cons_succ, substClause]
          cases hs : substClause b rest with
          | none =>
              rw [hs] at ih
              simp [evalClauseWord] at ih ⊢
              exact Or.inr ih
          | some cl' =>
              rw [hs] at ih
              simp only [Option.map_some, List.any_cons]
              exact congrArg (evalLitWord w (pol, i) || ·) ih

/-- Evaluating a `CNF` on `b :: w` agrees with evaluating `substCNF b cls` on `w`. -/
theorem evalCNFWord_cons (b : Bool) (w : Word) (cls : List Clause) :
    evalCNFWord (b :: w) cls = evalCNFWord w (substCNF b cls) := by
  induction cls with
  | nil => rfl
  | cons cl rest ih =>
      simp only [evalCNFWord, List.all_cons, substCNF, List.filterMap_cons]
      rw [evalClauseWord_cons]
      cases hs : substClause b cl with
      | none => simpa [evalCNFWord, substCNF] using ih
      | some cl' =>
          simp only [List.all_cons]
          exact congrArg (evalClauseWord w cl' && ·) ih

/-- Base case (`0` variables): `satCNF 0 cls = evalCNFWord [] cls`. -/
theorem satCNF_zero (cls : List Clause) : satCNF 0 cls = evalCNFWord [] cls := by
  simp [satCNF, allWords]

/-- Disjunctive self-reducibility of `satCNF`: branching on variable `0`. -/
theorem satCNF_succ (n : Nat) (cls : List Clause) :
    satCNF (n + 1) cls = (satCNF n (substCNF false cls) || satCNF n (substCNF true cls)) := by
  simp only [satCNF, allWords, List.any_append, List.any_map]
  have hL : (fun w => evalCNFWord (false :: w) cls) = fun w => evalCNFWord w (substCNF false cls) :=
    funext fun w => evalCNFWord_cons false w cls
  have hR : (fun w => evalCNFWord (true :: w) cls) = fun w => evalCNFWord w (substCNF true cls) :=
    funext fun w => evalCNFWord_cons true w cls
  simp only [Function.comp_def, hL, hR]

/-- Canonical binary encoding of a literal `(pol, idx)` as `pol :: 1^idx`. -/
def encodeLit (l : Lit) : Word := l.1 :: tallyWord l.2

/-- Strict decoder inverting `encodeLit`. -/
def decodeLit : Word → Option Lit
  | [] => none
  | pol :: rest => if isTallyWord rest then some (pol, rest.length) else none

/-- Round-trip law for `encodeLit`/`decodeLit`. -/
@[simp] theorem decodeLit_encodeLit (l : Lit) : decodeLit (encodeLit l) = some l := by
  rcases l with ⟨pol, i⟩
  simp [encodeLit, decodeLit]

/-- Soundness of `decodeLit`. -/
theorem decodeLit_sound {w : Word} {l : Lit} (h : decodeLit w = some l) : w = encodeLit l := by
  cases w with
  | nil => simp [decodeLit] at h
  | cons pol rest =>
      simp only [decodeLit] at h
      split at h
      · next ht =>
          simp only [Option.some.injEq] at h
          subst h
          simp only [encodeLit, List.cons.injEq, true_and]
          exact (isTallyWord_eq_true_iff rest).mp ht
      · simp at h

/-- Canonical binary encoding of a clause as an encoded word list of encoded literals. -/
def encodeClause (cl : Clause) : Word := encodeWordList (cl.map encodeLit)

/-- Strict decoder inverting `encodeClause`. -/
def decodeClause (xs : Word) : Option Clause :=
  (decodeWordList xs).bind (List.mapM decodeLit)

/-- Round-trip law for `encodeClause`/`decodeClause`. -/
@[simp] theorem decodeClause_encodeClause (cl : Clause) :
    decodeClause (encodeClause cl) = some cl := by
  unfold decodeClause encodeClause
  rw [decodeWordList_encodeWordList]
  simp only [Option.bind_some]
  induction cl with
  | nil => rfl
  | cons l rest ih =>
      simp [List.mapM_cons, ih]

/-- Soundness of `decodeClause`. -/
theorem decodeClause_sound {xs : Word} {cl : Clause} (h : decodeClause xs = some cl) :
    xs = encodeClause cl := by
  unfold decodeClause at h
  obtain ⟨ws, hws, hmap⟩ := Option.bind_eq_some_iff.mp h
  rw [decodeWordList_sound hws]
  have hrec : ∀ (ws : List Word) (cl : Clause), List.mapM decodeLit ws = some cl →
      ws = cl.map encodeLit := by
    intro ws
    induction ws with
    | nil =>
        intro cl hm; simp [List.mapM_nil] at hm; subst hm; rfl
    | cons w rest ih =>
        intro cl hm
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
        rcases hm with ⟨l, hl, ⟨cl', hcl', hpure⟩⟩
        simp only [pure, Option.some.injEq] at hpure
        subst hpure
        simp [decodeLit_sound hl, ih cl' hcl']
  rw [hrec ws cl hmap]; rfl

/-- Canonical binary encoding of a `CNF` formula `(n, cls)`. -/
def encodeCNF (n : Nat) (cls : List Clause) : Word :=
  pairWord (tallyWord n) (encodeWordList (cls.map encodeClause))

/-- Strict decoder inverting `encodeCNF`. -/
def decodeCNF (xs : Word) : Option CNF :=
  match unpairWord xs with
  | none => none
  | some (nW, clsW) =>
      if isTallyWord nW then
        (decodeWordList clsW).bind fun clWs =>
          (clWs.mapM decodeClause).map fun cls => (nW.length, cls)
      else none

/-- Round-trip law for `encodeCNF`/`decodeCNF`. -/
@[simp] theorem decodeCNF_encodeCNF (n : Nat) (cls : List Clause) :
    decodeCNF (encodeCNF n cls) = some (n, cls) := by
  unfold decodeCNF encodeCNF
  simp only [unpairWord_pairWord, isTallyWord_tallyWord, ↓reduceIte, decodeWordList_encodeWordList,
    Option.bind_some, tallyWord_length]
  have hm : List.mapM decodeClause (cls.map encodeClause) = some cls := by
    induction cls with
    | nil => rfl
    | cons cl rest ih => simp [List.mapM_cons, ih]
  simp [hm]

/-- Soundness of `decodeCNF`. -/
theorem decodeCNF_sound {xs : Word} {n : Nat} {cls : List Clause}
    (h : decodeCNF xs = some (n, cls)) : xs = encodeCNF n cls := by
  unfold decodeCNF at h
  cases hu : unpairWord xs with
  | none => simp [hu] at h
  | some p =>
      rcases p with ⟨nW, clsW⟩
      simp only [hu] at h
      split at h
      · next ht =>
          obtain ⟨clWs, hclWs, hmap⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨cls', hcls', hp⟩ := Option.map_eq_some_iff.mp hmap
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          rw [unpairWord_sound hu, (isTallyWord_eq_true_iff nW).mp ht,
              decodeWordList_sound hclWs]
          have hrec : ∀ (ws : List Word) (cls : List Clause),
              List.mapM decodeClause ws = some cls → ws = cls.map encodeClause := by
            intro ws
            induction ws with
            | nil => intro c hm; simp [List.mapM_nil] at hm; subst hm; rfl
            | cons w rest ih =>
                intro c hm
                simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
                rcases hm with ⟨cl, hcl, ⟨c', hc', hpure⟩⟩
                simp only [pure, Option.some.injEq] at hpure
                subst hpure
                simp [decodeClause_sound hcl, ih c' hc']
          rw [hrec clWs cls' hcls']
          simp [encodeCNF]
      · simp at h

/-- Strict length shrinkage under `substClause`: encoding never grows. -/
theorem encodeClause_subst_length_le (b : Bool) (cl : Clause) {cl' : Clause}
    (h : substClause b cl = some cl') : (encodeClause cl').length ≤ (encodeClause cl).length := by
  induction cl generalizing cl' with
  | nil => simp [substClause] at h; subst h; exact Nat.le_refl _
  | cons l rest ih =>
      rcases l with ⟨pol, idx⟩
      cases idx with
      | zero =>
          simp only [substClause] at h
          split at h
          · simp at h
          · have hle := ih h
            unfold encodeClause at hle ⊢
            simp only [List.map_cons, encodeWordList_cons, pairWord_length]
            omega
      | succ i =>
          simp only [substClause, Option.map_eq_some_iff] at h
          rcases h with ⟨r', hr', rfl⟩
          have hle := ih hr'
          unfold encodeClause at hle ⊢
          simp only [List.map_cons, encodeWordList_cons, pairWord_length,
            encodeLit, List.length_cons, tallyWord_length]
          omega

/-- Strict bit-length shrinkage of `encodeCNF` under single-variable substitution `substCNF b`. -/
theorem encodeCNF_subst_length_lt (b : Bool) (n : Nat) (cls : List Clause) :
    (encodeCNF n (substCNF b cls)).length < (encodeCNF (n + 1) cls).length := by
  have hcls_le : ∀ (cs : List Clause),
      (encodeWordList ((substCNF b cs).map encodeClause)).length ≤
        (encodeWordList (cs.map encodeClause)).length := by
    intro cs
    induction cs with
    | nil => exact Nat.le_refl _
    | cons cl rest ih =>
        simp only [substCNF, List.filterMap_cons]
        cases hs : substClause b cl with
        | none =>
            simp only [List.map_cons, encodeWordList_cons, pairWord_length]
            exact le_trans ih (by omega)
        | some cl' =>
            have hcl := encodeClause_subst_length_le b cl hs
            unfold substCNF at ih
            simp only [List.map_cons, encodeWordList_cons, pairWord_length]
            omega
  have h1 := hcls_le cls
  simp only [encodeCNF, pairWord_length, tallyWord_length]
  omega

/-- Concrete raw-word `CNF-SAT` language: accepts validly encoded satisfiable `CNF` formulas and
rejects unsatisfiable or malformed words. -/
def cnfSatLang (xs : Word) : Bool :=
  match decodeCNF xs with
  | none => false
  | some (n, cls) => satCNF n cls

/-- On valid encodings `encodeCNF n cls`, `cnfSatLang` agrees with `satCNF n cls`. -/
@[simp] theorem cnfSatLang_encodeCNF (n : Nat) (cls : List Clause) :
    cnfSatLang (encodeCNF n cls) = satCNF n cls := by
  simp [cnfSatLang]

/-- Disjunctive self-reducibility of a language `L` over concrete polynomial-time `WProg`
components (`left`, `right`, `isBase`, `baseDecide`) with strictly decreasing rank bounded by
input length and non-increasing child word lengths. -/
structure DisjSelfReducible (L : Lang) : Type where
  -- Well-founded self-reducibility rank bounded by input bit-length.
  rank : Word → Nat
  -- Left child map (`var 0 := false`).
  left : Word → Word
  -- Right child map (`var 0 := true`).
  right : Word → Word
  -- Polynomial-time base-case predicate (`rank x = 0`).
  isBase : Word → Bool
  -- Polynomial-time base-case decider (exact when `rank x = 0`).
  baseDecide : Word → Bool
  -- `left` is computable in polynomial time.
  left_poly : PolyTimeFn left
  -- `right` is computable in polynomial time.
  right_poly : PolyTimeFn right
  -- `isBase` is computable in polynomial time.
  isBase_inP : InP isBase
  -- `baseDecide` is computable in polynomial time.
  baseDecide_inP : InP baseDecide
  -- Rank is bounded by input bit-length.
  rank_le : ∀ x : Word, rank x ≤ x.length
  -- `isBase x = true` iff `rank x = 0`.
  isBase_iff : ∀ x : Word, isBase x = true ↔ rank x = 0
  -- `baseDecide` decides `L` on every base word.
  base_correct : ∀ x : Word, rank x = 0 → baseDecide x = L x
  -- Disjunctive self-reduction law on every non-base word.
  step_disj : ∀ x : Word, 0 < rank x → L x = (L (left x) || L (right x))
  -- Left child strictly decreases rank.
  rank_left_lt : ∀ x : Word, 0 < rank x → rank (left x) < rank x
  -- Right child strictly decreases rank.
  rank_right_lt : ∀ x : Word, 0 < rank x → rank (right x) < rank x
  -- Left child does not grow bit-length.
  len_left_le : ∀ x : Word, (left x).length ≤ x.length
  -- Right child does not grow bit-length.
  len_right_le : ∀ x : Word, (right x).length ≤ x.length

/-- Conjunctive self-reducibility of a language `L` (dual to `DisjSelfReducible`, e.g., `co-SAT`). -/
structure ConjSelfReducible (L : Lang) : Type where
  -- Well-founded self-reducibility rank bounded by input bit-length.
  rank : Word → Nat
  -- Left child map.
  left : Word → Word
  -- Right child map.
  right : Word → Word
  -- Polynomial-time base-case predicate (`rank x = 0`).
  isBase : Word → Bool
  -- Polynomial-time base-case decider (exact when `rank x = 0`).
  baseDecide : Word → Bool
  -- `left` is computable in polynomial time.
  left_poly : PolyTimeFn left
  -- `right` is computable in polynomial time.
  right_poly : PolyTimeFn right
  -- `isBase` is computable in polynomial time.
  isBase_inP : InP isBase
  -- `baseDecide` is computable in polynomial time.
  baseDecide_inP : InP baseDecide
  -- Rank is bounded by input bit-length.
  rank_le : ∀ x : Word, rank x ≤ x.length
  -- `isBase x = true` iff `rank x = 0`.
  isBase_iff : ∀ x : Word, isBase x = true ↔ rank x = 0
  -- `baseDecide` decides `L` on every base word.
  base_correct : ∀ x : Word, rank x = 0 → baseDecide x = L x
  -- Conjunctive self-reduction law on every non-base word.
  step_conj : ∀ x : Word, 0 < rank x → L x = (L (left x) && L (right x))
  -- Left child strictly decreases rank.
  rank_left_lt : ∀ x : Word, 0 < rank x → rank (left x) < rank x
  -- Right child strictly decreases rank.
  rank_right_lt : ∀ x : Word, 0 < rank x → rank (right x) < rank x
  -- Left child does not grow bit-length.
  len_left_le : ∀ x : Word, (left x).length ≤ x.length
  -- Right child does not grow bit-length.
  len_right_le : ∀ x : Word, (right x).length ≤ x.length

/-- Exact De Morgan duality: the complement of any disjunctively self-reducible language is
conjunctively self-reducible. -/
def DisjSelfReducible.compl_conj {L : Lang} (d : DisjSelfReducible L) :
    ConjSelfReducible (complLang L) where
  rank := d.rank
  left := d.left
  right := d.right
  isBase := d.isBase
  baseDecide := complLang d.baseDecide
  left_poly := d.left_poly
  right_poly := d.right_poly
  isBase_inP := d.isBase_inP
  baseDecide_inP := inP_compl d.baseDecide_inP
  rank_le := d.rank_le
  isBase_iff := d.isBase_iff
  base_correct := fun x hx => by simp [complLang, d.base_correct x hx]
  step_conj := fun x hx => by simp [complLang, d.step_disj x hx]
  rank_left_lt := d.rank_left_lt
  rank_right_lt := d.rank_right_lt
  len_left_le := d.len_left_le
  len_right_le := d.len_right_le

/-- Coercing a `PolyTimeFn` output to its 1-bit truthiness `[wordToBool (f x)]` is `PolyTimeFn`. -/
theorem polyTimeFn_wordToBool {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => [wordToBool (f x)]) := by
  have h := polyTimeFn_ite hf (polyTimeFn_const [true]) (polyTimeFn_const [false])
  have heq : (fun x => if wordToBool (f x) then [true] else [false]) =
      fun x => [wordToBool (f x)] := by
    funext x; cases wordToBool (f x) <;> rfl
  rwa [heq] at h

/-- Drop `u.length` bits from `v` via `foldBitsWith` (`WUnOp.tailW`). -/
def dropByWord (z : Word) : Word :=
  foldBitsWith (fun t => (fstWord (sndWord t)).tail) z (fstWord z) (sndWord z)

/-- Exact functional semantics of `dropByWord`: drops `u.length` elements from `v`. -/
theorem dropByWord_pairWord (u v : Word) : dropByWord (pairWord u v) = v.drop u.length := by
  have hgen : ∀ (bs acc : Word),
      foldBitsWith (fun t => (fstWord (sndWord t)).tail) (pairWord u v) bs acc = acc.drop bs.length := by
    intro bs; induction bs with
    | nil => intro acc; simp [foldBitsWith]
    | cons _ tl ih =>
        intro acc; simp only [foldBitsWith, fstWord_pairWord, sndWord_pairWord, ih, List.length_cons]
        cases acc <;> simp
  simpa [dropByWord] using hgen u v

/-- `dropByWord` is computable in polynomial time. -/
theorem polyTimeFn_dropByWord : PolyTimeFn dropByWord := by
  have hgen : ∀ (x bs acc : Word),
      (foldBitsWith (fun t => (fstWord (sndWord t)).tail) x bs acc).length ≤ acc.length := by
    intro x bs; induction bs with
    | nil => intro acc; exact Nat.le_refl _
    | cons _ tl ih =>
        intro acc; simp only [foldBitsWith, fstWord_pairWord, sndWord_pairWord]
        exact le_trans (ih acc.tail) (by cases acc <;> simp)
  exact polyTimeFn_foldBits (polyTimeFn_fst polyTimeFn_id) (polyTimeFn_snd polyTimeFn_id)
    (polyTimeFn_tailW (polyTimeFn_fst (polyTimeFn_snd polyTimeFn_id))) 1 1 (fun x k _ => by
      have h1 := hgen x ((fstWord x).take k) (sndWord x)
      have h2 := sndWord_length_le x
      simp only [pow_one, one_mul]; omega)

/-- `wordToBool (w.drop i) = w.getD i false`. -/
theorem wordToBool_drop (w : Word) (i : Nat) : wordToBool (w.drop i) = w.getD i false := by
  induction i generalizing w with
  | zero => cases w with | nil => rfl | cons b _ => cases b <;> rfl
  | succ i ih => cases w with | nil => rfl | cons _ bs => simpa using ih bs

/-- Step function for validating and evaluating a literal list against assignment `w`. -/
def evalClauseStep (z : Word) : Word :=
  let lit := fstWord z
  let acc := fstWord (sndWord z)
  let w := sndWord (sndWord (sndWord z))
  if wordToBool [acc.isEmpty] then []
  else if wordToBool [!lit.isEmpty && isTallyWord lit.tail] then
    [wordToBool acc || (wordToBool (dropByWord (pairWord lit.tail w)) == wordToBool lit)]
  else []

/-- `evalClauseStep` is computable in polynomial time. -/
theorem polyTimeFn_evalClauseStep : PolyTimeFn evalClauseStep := by
  have hlit := polyTimeFn_fst polyTimeFn_id
  have hacc := polyTimeFn_fst (polyTimeFn_snd polyTimeFn_id)
  have hw := polyTimeFn_snd (polyTimeFn_snd (polyTimeFn_snd polyTimeFn_id))
  have hok := polyTimeFn_andBool (polyTimeFn_notBool (polyTimeFn_isNil hlit))
    (polyTimeFn_isTally (polyTimeFn_tailW hlit))
  have hbit := polyTimeFn_wordToBool (polyTimeFn_comp polyTimeFn_dropByWord
    (polyTimeFn_pair (polyTimeFn_tailW hlit) hw))
  have hsat : PolyTimeFn (fun z =>
      [wordToBool (dropByWord (pairWord (fstWord z).tail (sndWord (sndWord (sndWord z))))) ==
        wordToBool (fstWord z)]) := by
    have he := polyTimeFn_eqWord hbit (polyTimeFn_wordToBool hlit)
    have heq : (fun z => [[wordToBool (dropByWord (pairWord (fstWord z).tail
        (sndWord (sndWord (sndWord z)))))] == [wordToBool (fstWord z)]]) =
        fun z => [wordToBool (dropByWord (pairWord (fstWord z).tail
          (sndWord (sndWord (sndWord z))))) == wordToBool (fstWord z)] := by
      funext z; cases wordToBool (dropByWord _) <;> cases wordToBool (fstWord z) <;> rfl
    rwa [heq] at he
  exact polyTimeFn_ite (polyTimeFn_isNil hacc) (polyTimeFn_const [])
    (polyTimeFn_ite hok (polyTimeFn_orBool (polyTimeFn_wordToBool hacc) hsat) (polyTimeFn_const []))

/-- Validate and evaluate an encoded clause `fstWord p` under assignment `sndWord p`. -/
def evalClauseRaw (p : Word) : Word :=
  let res := listFoldRun evalClauseStep p (fstWord p).length (fstWord p) [false]
  if wordToBool [res.1.isEmpty] then res.2 else []

/-- `evalClauseRaw` is computable in polynomial time. -/
theorem polyTimeFn_evalClauseRaw : PolyTimeFn evalClauseRaw := by
  have hstep_le : ∀ z, (evalClauseStep z).length ≤ 1 := fun z => by
    unfold evalClauseStep; dsimp only; split
    · simp
    · split <;> simp
  have hrun_le : ∀ x k cur acc, acc.length ≤ 1 →
      (listFoldRun evalClauseStep x k cur acc).2.length ≤ 1 := by
    intro x k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
        intro cur acc h; cases cur with
        | nil => exact h
        | cons c cs =>
            simp only [listFoldRun]; cases unpairWord (c :: cs) with
            | none => exact h | some q => exact ih q.2 _ (hstep_le _)
  have hf := polyTimeFn_listFold (polyTimeFn_fst polyTimeFn_id) (polyTimeFn_const [false])
    polyTimeFn_evalClauseStep 1 0 (fun x k _ => by simpa using hrun_le x k (fstWord x) [false] (by simp))
  have hf1 : PolyTimeFn (fun x => (listFoldRun evalClauseStep x (fstWord x).length (fstWord x) [false]).1) := by
    simpa only [fstWord_pairWord] using polyTimeFn_fst hf
  have hf2 : PolyTimeFn (fun x => (listFoldRun evalClauseStep x (fstWord x).length (fstWord x) [false]).2) := by
    simpa only [sndWord_pairWord] using polyTimeFn_snd hf
  exact polyTimeFn_ite (polyTimeFn_isNil hf1) hf2 (polyTimeFn_const [])

/-- Exact specification of `evalClauseRaw (pairWord clW w)`. -/
theorem evalClauseRaw_spec (clW w : Word) :
    evalClauseRaw (pairWord clW w) =
      match decodeClause clW with | none => [] | some cl => [evalClauseWord w cl] := by
  have hstep_ok : ∀ (pol : Bool) (idx : Nat) (b : Bool),
      evalClauseStep (pairWord (encodeLit (pol, idx)) (pairWord [b] (pairWord clW w))) =
        [b || evalLitWord w (pol, idx)] := by
    intro pol idx b
    simp only [evalClauseStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
      encodeLit, List.tail_cons, isTallyWord_tallyWord, Bool.not_false, Bool.true_and,
      dropByWord_pairWord, tallyWord_length, evalLitWord]
    rw [wordToBool_drop]
    cases b <;> cases pol <;> cases w.getD idx false <;> rfl
  have hfold_valid : ∀ (cl : Clause) (b : Bool),
      (cl.map encodeLit).foldl (fun a lit => evalClauseStep (pairWord lit (pairWord a (pairWord clW w)))) [b] =
        [b || evalClauseWord w cl] := by
    intro cl; induction cl with
    | nil => intro b; simp [evalClauseWord]
    | cons l rest ih =>
        intro b; rcases l with ⟨pol, idx⟩
        simp only [List.map_cons, List.foldl_cons, hstep_ok, ih, evalClauseWord, List.any_cons, Bool.or_assoc]
  have hfold_nil : ∀ (ws : List Word),
      ws.foldl (fun a lit => evalClauseStep (pairWord lit (pairWord a (pairWord clW w)))) [] = [] := by
    intro ws; induction ws with
    | nil => rfl
    | cons u rest ih =>
        have hs : evalClauseStep (pairWord u (pairWord [] (pairWord clW w))) = [] := by
          simp [evalClauseStep, wordToBool]
        simp only [List.foldl_cons, hs, ih]
  have hfold_bad : ∀ (ws : List Word) (b : Bool), List.mapM decodeLit ws = none →
      ws.foldl (fun a lit => evalClauseStep (pairWord lit (pairWord a (pairWord clW w)))) [b] = [] := by
    intro ws; induction ws with
    | nil => intro _ h; simp [List.mapM_nil] at h
    | cons u rest ih =>
        intro b h; simp only [List.mapM_cons, Option.bind_eq_bind] at h
        cases hdu : decodeLit u with
        | none =>
            have hbad : (!u.isEmpty && isTallyWord u.tail) = false := by
              cases u with | nil => rfl | cons pol tl =>
                simp only [decodeLit] at hdu; split at hdu
                · simp at hdu
                · next ht => simp [Bool.eq_false_iff.mpr ht]
            have hs : evalClauseStep (pairWord u (pairWord [b] (pairWord clW w))) = [] := by
              simp [evalClauseStep, hbad, wordToBool]
            simp only [List.foldl_cons, hs, hfold_nil]
        | some l =>
            rw [hdu] at h; simp only [Option.bind_some] at h
            cases hm : List.mapM decodeLit rest with
            | some _ => rw [hm] at h; simp at h
            | none =>
                rw [decodeLit_sound hdu]
                simp only [List.foldl_cons, hstep_ok]; exact ih _ hm
  unfold evalClauseRaw; simp only [fstWord_pairWord]
  cases hdw : decodeWordList clW with
  | none =>
      have hne := listFoldRun_malformed_ne_nil evalClauseStep (pairWord clW w) clW.length clW [false]
        (fun ws h => by rw [h, decodeWordList_encodeWordList] at hdw; cases hdw)
      have his : (listFoldRun evalClauseStep (pairWord clW w) clW.length clW [false]).1.isEmpty = false := by
        cases h1 : (listFoldRun evalClauseStep (pairWord clW w) clW.length clW [false]).1 with
        | nil => exact absurd h1 hne | cons _ _ => rfl
      simp [decodeClause, hdw, his, wordToBool]
  | some ws =>
      have hrun := listFoldRun_encodeWordList evalClauseStep (pairWord clW w) ws (encodeWordList ws).length
        [false] (list_length_le_encodeWordList ws)
      rw [← decodeWordList_sound hdw] at hrun
      simp only [hrun, List.isEmpty_nil, wordToBool, ↓reduceIte, decodeClause, hdw, Option.bind_some]
      cases hm : List.mapM decodeLit ws with
      | none => exact hfold_bad ws false hm
      | some cl =>
          have hws_eq : ws = cl.map encodeLit := by
            have hs := decodeClause_sound (show decodeClause (encodeWordList ws) = some cl by
              simp [decodeClause, hm])
            simpa [encodeClause] using congrArg decodeWordList hs
          rw [hws_eq]; simpa using hfold_valid cl false

/-- Step function for validating and evaluating a `CNF` clause list against assignment `w`. -/
def evalCNFStep (z : Word) : Word :=
  let clW := fstWord z
  let acc := fstWord (sndWord z)
  let w := sndWord (sndWord (sndWord z))
  if wordToBool [acc.isEmpty] then []
  else
    let ev := evalClauseRaw (pairWord clW w)
    if wordToBool [ev.isEmpty] then [] else [wordToBool acc && wordToBool ev]

/-- `evalCNFStep` is computable in polynomial time. -/
theorem polyTimeFn_evalCNFStep : PolyTimeFn evalCNFStep := by
  have hcl := polyTimeFn_fst polyTimeFn_id
  have hacc := polyTimeFn_fst (polyTimeFn_snd polyTimeFn_id)
  have hw := polyTimeFn_snd (polyTimeFn_snd (polyTimeFn_snd polyTimeFn_id))
  have hev := polyTimeFn_comp polyTimeFn_evalClauseRaw (polyTimeFn_pair hcl hw)
  exact polyTimeFn_ite (polyTimeFn_isNil hacc) (polyTimeFn_const [])
    (polyTimeFn_ite (polyTimeFn_isNil hev) (polyTimeFn_const [])
      (polyTimeFn_andBool (polyTimeFn_wordToBool hacc) (polyTimeFn_wordToBool hev)))

/-- Validate and evaluate an encoded clause list `fstWord p` under assignment `sndWord p`. -/
def evalCNFRaw (p : Word) : Word :=
  let res := listFoldRun evalCNFStep p (fstWord p).length (fstWord p) [true]
  if wordToBool [res.1.isEmpty] then res.2 else []

/-- `evalCNFRaw` is computable in polynomial time. -/
theorem polyTimeFn_evalCNFRaw : PolyTimeFn evalCNFRaw := by
  have hstep_le : ∀ z, (evalCNFStep z).length ≤ 1 := fun z => by
    unfold evalCNFStep; dsimp only; split
    · simp
    · split <;> simp
  have hrun_le : ∀ x k cur acc, acc.length ≤ 1 →
      (listFoldRun evalCNFStep x k cur acc).2.length ≤ 1 := by
    intro x k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
        intro cur acc h; cases cur with
        | nil => exact h
        | cons c cs =>
            simp only [listFoldRun]; cases unpairWord (c :: cs) with
            | none => exact h | some q => exact ih q.2 _ (hstep_le _)
  have hf := polyTimeFn_listFold (polyTimeFn_fst polyTimeFn_id) (polyTimeFn_const [true])
    polyTimeFn_evalCNFStep 1 0 (fun x k _ => by simpa using hrun_le x k (fstWord x) [true] (by simp))
  have hf1 : PolyTimeFn (fun x => (listFoldRun evalCNFStep x (fstWord x).length (fstWord x) [true]).1) := by
    simpa only [fstWord_pairWord] using polyTimeFn_fst hf
  have hf2 : PolyTimeFn (fun x => (listFoldRun evalCNFStep x (fstWord x).length (fstWord x) [true]).2) := by
    simpa only [sndWord_pairWord] using polyTimeFn_snd hf
  exact polyTimeFn_ite (polyTimeFn_isNil hf1) hf2 (polyTimeFn_const [])

/-- Exact specification of `evalCNFRaw (pairWord clsW w)`. -/
theorem evalCNFRaw_spec (clsW w : Word) :
    evalCNFRaw (pairWord clsW w) =
      match (decodeWordList clsW).bind (List.mapM decodeClause) with
      | none => []
      | some cls => [evalCNFWord w cls] := by
  have hstep_ok : ∀ (cl : Clause) (b : Bool),
      evalCNFStep (pairWord (encodeClause cl) (pairWord [b] (pairWord clsW w))) =
        [b && evalClauseWord w cl] := by
    intro cl b
    simp only [evalCNFStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
      evalClauseRaw_spec, decodeClause_encodeClause]
    cases b <;> cases evalClauseWord w cl <;> rfl
  have hfold_valid : ∀ (cls : List Clause) (b : Bool),
      (cls.map encodeClause).foldl (fun a c => evalCNFStep (pairWord c (pairWord a (pairWord clsW w)))) [b] =
        [b && evalCNFWord w cls] := by
    intro cls; induction cls with
    | nil => intro b; simp [evalCNFWord]
    | cons cl rest ih =>
        intro b
        simp only [List.map_cons, List.foldl_cons, hstep_ok, ih, evalCNFWord, List.all_cons, Bool.and_assoc]
  have hfold_nil : ∀ (ws : List Word),
      ws.foldl (fun a c => evalCNFStep (pairWord c (pairWord a (pairWord clsW w)))) [] = [] := by
    intro ws; induction ws with
    | nil => rfl
    | cons u rest ih =>
        have hs : evalCNFStep (pairWord u (pairWord [] (pairWord clsW w))) = [] := by
          simp [evalCNFStep, wordToBool]
        simp only [List.foldl_cons, hs, ih]
  have hfold_bad : ∀ (ws : List Word) (b : Bool), List.mapM decodeClause ws = none →
      ws.foldl (fun a c => evalCNFStep (pairWord c (pairWord a (pairWord clsW w)))) [b] = [] := by
    intro ws; induction ws with
    | nil => intro _ h; simp [List.mapM_nil] at h
    | cons u rest ih =>
        intro b h; simp only [List.mapM_cons, Option.bind_eq_bind] at h
        cases hdu : decodeClause u with
        | none =>
            have hs : evalCNFStep (pairWord u (pairWord [b] (pairWord clsW w))) = [] := by
              simp [evalCNFStep, evalClauseRaw_spec, hdu, wordToBool]
            simp only [List.foldl_cons, hs, hfold_nil]
        | some cl =>
            rw [hdu] at h; simp only [Option.bind_some] at h
            cases hm : List.mapM decodeClause rest with
            | some _ => rw [hm] at h; simp at h
            | none =>
                rw [decodeClause_sound hdu]
                simp only [List.foldl_cons, hstep_ok]; exact ih _ hm
  unfold evalCNFRaw; simp only [fstWord_pairWord]
  cases hdw : decodeWordList clsW with
  | none =>
      have hne := listFoldRun_malformed_ne_nil evalCNFStep (pairWord clsW w) clsW.length clsW [true]
        (fun ws h => by rw [h, decodeWordList_encodeWordList] at hdw; cases hdw)
      have his : (listFoldRun evalCNFStep (pairWord clsW w) clsW.length clsW [true]).1.isEmpty = false := by
        cases h1 : (listFoldRun evalCNFStep (pairWord clsW w) clsW.length clsW [true]).1 with
        | nil => exact absurd h1 hne | cons _ _ => rfl
      simp [his, wordToBool]
  | some ws =>
      have hrun := listFoldRun_encodeWordList evalCNFStep (pairWord clsW w) ws (encodeWordList ws).length
        [true] (list_length_le_encodeWordList ws)
      rw [← decodeWordList_sound hdw] at hrun
      simp only [hrun, List.isEmpty_nil, wordToBool, ↓reduceIte, Option.bind_some]
      cases hm : List.mapM decodeClause ws with
      | none => exact hfold_bad ws true hm
      | some cls =>
          have hws_eq : ws = cls.map encodeClause := by
            have hrec : ∀ (l : List Word) (c : List Clause),
                List.mapM decodeClause l = some c → l = c.map encodeClause := by
              intro l; induction l with
              | nil => intro c hm'; simp [List.mapM_nil] at hm'; subst hm'; rfl
              | cons u tl ih =>
                  intro c hm'
                  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm'
                  rcases hm' with ⟨cl, hcl, ⟨c', hc', hp⟩⟩
                  simp only [pure, Option.some.injEq] at hp; subst hp
                  simp [decodeClause_sound hcl, ih c' hc']
            exact hrec ws cls hm
          rw [hws_eq]; simpa using hfold_valid cls true

/-- Concrete polynomial-time `CNF-SAT` witness verifier `V (pairWord x w)`. -/
def cnfVerifierLang (z : Word) : Bool :=
  let x := fstWord z
  let w := sndWord z
  let nW := fstWord x
  let clsW := sndWord x
  (pairWord nW clsW == x) && isTallyWord nW &&
    (dropByWord (pairWord nW w)).isEmpty && (dropByWord (pairWord w nW)).isEmpty &&
    wordToBool (evalCNFRaw (pairWord clsW w))

/-- `cnfSatLang` belongs to concrete `InNP` via `cnfVerifierLang` and linear witness bound `|x|`. -/
theorem cnfSatLang_inNP : InNP cnfSatLang := by
  have hV : InP cnfVerifierLang := by
    have hx := polyTimeFn_fst polyTimeFn_id
    have hw := polyTimeFn_snd polyTimeFn_id
    have hnW := polyTimeFn_fst hx
    have hclsW := polyTimeFn_snd hx
    have hp1 := polyTimeFn_eqWord (polyTimeFn_pair hnW hclsW) hx
    have hp2 := polyTimeFn_isTally hnW
    have hp3 := polyTimeFn_isNil (polyTimeFn_comp polyTimeFn_dropByWord (polyTimeFn_pair hnW hw))
    have hp4 := polyTimeFn_isNil (polyTimeFn_comp polyTimeFn_dropByWord (polyTimeFn_pair hw hnW))
    have hp5 := polyTimeFn_wordToBool (polyTimeFn_comp polyTimeFn_evalCNFRaw (polyTimeFn_pair hclsW hw))
    exact polyTimeFn_andBool (polyTimeFn_andBool (polyTimeFn_andBool (polyTimeFn_andBool hp1 hp2) hp3) hp4) hp5
  refine ⟨cnfVerifierLang, 1, 1, hV, fun x => ?_⟩
  simp only [cnfSatLang, cnfVerifierLang, fstWord_pairWord, sndWord_pairWord, dropByWord_pairWord,
    pow_one, one_mul]
  cases hd : decodeCNF x with
  | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w _ h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hpair, htally⟩, _⟩, _⟩, hev⟩ := h
      rw [evalCNFRaw_spec] at hev
      cases hcl : (decodeWordList (sndWord x)).bind (List.mapM decodeClause) with
      | none => rw [hcl] at hev; simp [wordToBool] at hev
      | some cls =>
          have hdec : decodeCNF x = some ((fstWord x).length, cls) := by
            unfold decodeCNF
            have hu : unpairWord x = some (fstWord x, sndWord x) := by
              conv_lhs => rw [← hpair]
              exact unpairWord_pairWord _ _
            rw [hu]; simp only [htally, ↓reduceIte]
            cases hdw : decodeWordList (sndWord x) with
            | none => rw [hdw] at hcl; cases hcl
            | some clWs =>
                rw [hdw] at hcl; simp only [Option.bind_some] at hcl ⊢
                rw [hcl]; rfl
          rw [hdec] at hd; cases hd
  | some nc =>
      rcases nc with ⟨n, cls⟩
      have hx_eq := decodeCNF_sound hd
      rw [hx_eq]
      simp only [encodeCNF, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
        isTallyWord_tallyWord, Bool.true_and, tallyWord_length, evalCNFRaw_spec,
        decodeWordList_encodeWordList, Option.bind_some, pairWord_length]
      have hm : List.mapM decodeClause (cls.map encodeClause) = some cls := by
        clear hd hx_eq; induction cls with
        | nil => rfl
        | cons cl rest ih => simp [List.mapM_cons, ih]
      rw [hm]
      simp only [satCNF, List.any_eq_true, mem_allWords_iff, Bool.and_eq_true,
        List.isEmpty_iff, List.drop_eq_nil_iff, tallyWord_length]
      constructor
      · rintro ⟨w, hwn, hev⟩
        exact ⟨w, by omega, ⟨⟨by omega, by omega⟩, by simp [wordToBool, hev]⟩⟩
      · rintro ⟨w, _, ⟨⟨h1, h2⟩, hev⟩⟩
        refine ⟨w, by omega, ?_⟩
        cases h : evalCNFWord w cls <;> simp [wordToBool, h] at hev ⊢

end PNP.Berman78TallyDensityAndSelfRedCore

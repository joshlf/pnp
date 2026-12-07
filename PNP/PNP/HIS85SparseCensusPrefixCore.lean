/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OgiwaraWatanabeLeftSetCore

/-!
# Hartmanis–Immerman–Sewelson (1985) Sparse Census, Prefix Trees, and Tally-Bit Core

This module builds the combinatorial foundation for Juris Hartmanis, Neil Immerman, and
Vivian Sewelson, *"Sparse sets in NP-P: EXPTIME versus NEXPTIME"*, *Information and Control*
**65**(2–3):158–181 (1985), `doi:10.1016/s0019-9958(85)80004-8`:

1. **Exact Length Slices, Census, Sparsity, and Tally Sets (`sliceOf`, `census`,
   `IsSparseSlice`, `IsTally`):**
   - Formalizes exact length-`n` slices `sliceOf S n := (wordsOfLen n).filter S` and their
     census `census S n := (sliceOf S n).length`, proves `isTally_to_isSparse`, and proves exact
     equivalence with the cumulative polynomial sparsity predicate `OgiwaraWatanabeLeftSetCore.IsSparse`.
2. **Strict Lexicographic Ordering & Exact-Census Uniqueness (`wordLexLt`,
   `strictlyIncreasing_exact_eq_sliceOf`):**
   - Proves that `wordsOfLen n` and `sliceOf S n` are strictly increasing under `wordLexLt`, and
     that any strictly increasing list of `census S n` strings in `S ∩ {0,1}^n` coincides
     verbatim with `sliceOf S n`.
3. **Bijective Polynomial Cantor Pairing for Pure Tally Tuples (`natPair2`, `natUnpair2`,
   `natPair4`, `natUnpair4`):**
   - Encodes pairs `(n, k)` and quadruples `(n, c, i, j)` as unary tally strings `1^m` with
     polynomial length bounds and exact round-trip inverses computable via `cantorStep`.
4. **Census Language `censusLang`, Prefix-Tree Language `PrefixWithCensus`, Prefix-Tree
   Enumeration `prefixTreeEnum`, and Tally-Index Bit Language `tallyBitLang`:**
   - Proves `prefixWithCensus_exact` (both exact prefix-extension equivalence and exact
     `NP`-witnessed negation at `c = census S n`), exact `prefixTreeEnum_eq_sliceOf` with node
     count `≤ 2 * n * census S n + 1`, exact `tallyBitLang_iff_exists_witness`, and exact
     bit-by-bit slice reconstruction `reconstructSliceExec_eq_sliceOf`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HIS85SparseCensusPrefixCore

open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup
  wordsUpTo mem_wordsUpTo_iff exists_not_mem_of_nodup_length_lt)
open PNP.OgiwaraWatanabeLeftSetCore (SparseWitness IsSparse IsTally sparseWitness_nodup_length_le
  sparseWitness_of_nodup_bound isTally_implies_isSparse)

/-- Binary string over `{false, true}`. -/
abbrev Word := List Bool

/-! ## Section 1: Exact Length Slices, Census, Sparsity, and Tally Languages -/

/-- The canonical ordered list of all length-`n` words accepted by `S`. -/
def sliceOf (S : Word → Bool) (n : Nat) : List Word :=
  (wordsOfLen n).filter S

/-- Exact length-`n` census `|S ∩ {0,1}^n|`. -/
def census (S : Word → Bool) (n : Nat) : Nat :=
  (sliceOf S n).length

/-- Membership in `sliceOf S n` is equivalent to having length `n` and `S w = true`. -/
theorem mem_sliceOf_iff (S : Word → Bool) (n : Nat) (w : Word) :
    w ∈ sliceOf S n ↔ w.length = n ∧ S w = true := by
  simp only [sliceOf, List.mem_filter, mem_wordsOfLen_iff]

/-- Every slice `sliceOf S n` is duplicate-free. -/
theorem sliceOf_nodup (S : Word → Bool) (n : Nat) : (sliceOf S n).Nodup :=
  (wordsOfLen_nodup n).filter S

/-- The length-`n` census never exceeds `2 ^ n`. -/
theorem census_le_two_pow (S : Word → Bool) (n : Nat) : census S n ≤ 2 ^ n := by
  calc census S n = ((wordsOfLen n).filter S).length := rfl
    _ ≤ (wordsOfLen n).length := List.length_filter_le S (wordsOfLen n)
    _ = 2 ^ n := wordsOfLen_length n

/-- Any duplicate-free list of accepted length-`n` words has length at most `census S n`. -/
theorem nodup_length_le_census {S : Word → Bool} {n : Nat} {ws : List Word}
    (hnodup : ws.Nodup) (hmem : ∀ w ∈ ws, w.length = n ∧ S w = true) :
    ws.length ≤ census S n := by
  by_contra hlt
  have hgt : (sliceOf S n).length < ws.length := Nat.lt_of_not_le hlt
  obtain ⟨w, hw_ws, hw_not⟩ := exists_not_mem_of_nodup_length_lt hnodup hgt
  exact hw_not ((mem_sliceOf_iff S n w).mpr (hmem w hw_ws))

/-- Any duplicate-free list of `census S n` accepted length-`n` words contains every word
in `S ∩ {0,1}^n`. -/
theorem nodup_exact_census_mem_iff {S : Word → Bool} {n : Nat} {ws : List Word}
    (hnodup : ws.Nodup) (hlen : ws.length = census S n)
    (hmem : ∀ w ∈ ws, w.length = n ∧ S w = true) (w : Word) :
    w ∈ ws ↔ w ∈ sliceOf S n := by
  constructor
  · intro hw
    exact (mem_sliceOf_iff S n w).mpr (hmem w hw)
  · intro hw
    by_contra hnot
    have hnd' : (w :: ws).Nodup := List.nodup_cons.mpr ⟨hnot, hnodup⟩
    have hmem' : ∀ u ∈ w :: ws, u.length = n ∧ S u = true := by
      intro u hu
      rcases List.mem_cons.mp hu with hu' | hu'
      · rw [hu']; exact (mem_sliceOf_iff S n w).mp hw
      · exact hmem u hu'
    have hle := nodup_length_le_census hnd' hmem'
    simp only [List.length_cons] at hle
    omega

/-- Slice-level polynomial sparsity: `∃ c d, ∀ n, |S ∩ {0,1}^n| ≤ c * n^d + c`. -/
def IsSparseSlice (S : Word → Bool) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, census S n ≤ c * n ^ d + c

/-- Every tally set has at most one accepted string of each length `n`. -/
theorem isTally_census_le_one {T : Word → Bool} (hT : IsTally T) (n : Nat) :
    census T n ≤ 1 := by
  have hsub : ∀ w ∈ sliceOf T n, w = List.replicate n true := by
    intro w hw
    obtain ⟨hlen, hTw⟩ := (mem_sliceOf_iff T n w).mp hw
    exact List.eq_replicate_iff.mpr ⟨hlen, hT w hTw⟩
  cases h : sliceOf T n with
  | nil => simp [census, h]
  | cons a rest =>
      cases rest with
      | nil => simp [census, h]
      | cons b tl =>
          have hnd := sliceOf_nodup T n
          rw [h] at hnd
          have ha : a = List.replicate n true := hsub a (by rw [h]; exact List.mem_cons_self ..)
          have hb : b = List.replicate n true :=
            hsub b (by rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hne : a ≠ b := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..)
          exact absurd (ha.trans hb.symm) hne

/-- Every tally language is polynomially sparse (`census T n ≤ 1 ≤ 1 * n^0 + 1`). -/
theorem isTally_to_isSparse {T : Word → Bool} (hT : IsTally T) : IsSparseSlice T :=
  ⟨1, 0, fun n => Nat.le_trans (isTally_census_le_one hT n) (by simp)⟩

private theorem filter_wordsUpTo_length_le_sum (S : Word → Bool) :
    ∀ n : Nat, ((wordsUpTo n).filter S).length =
      ((List.range (n + 1)).map (census S)).sum
  | 0 => by simp [wordsUpTo, census, sliceOf, wordsOfLen]
  | n + 1 => by
      rw [wordsUpTo, List.filter_append, List.length_append, filter_wordsUpTo_length_le_sum S n]
      conv_rhs => rw [List.range_succ]
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rfl

private theorem sum_map_le_mul_max (f : Nat → Nat) (B : Nat) :
    ∀ (xs : List Nat), (∀ k ∈ xs, f k ≤ B) → (xs.map f).sum ≤ xs.length * B
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hx := h x (List.mem_cons_self ..)
      have hxs := sum_map_le_mul_max f B xs (fun k hk => h k (List.mem_cons_of_mem _ hk))
      omega

/-- Exact equivalence between cumulative sparsity `OgiwaraWatanabeLeftSetCore.IsSparse`
and per-length slice sparsity `IsSparseSlice`. -/
theorem isSparse_iff_isSparseSlice (S : Word → Bool) :
    IsSparse S ↔ IsSparseSlice S := by
  constructor
  · rintro ⟨cs, ks, hS⟩
    refine ⟨cs * 2 ^ ks, ks, fun n => ?_⟩
    have hle : census S n ≤ ((wordsUpTo n).filter S).length := by
      have hnd := sliceOf_nodup S n
      by_contra hlt
      have hgt : ((wordsUpTo n).filter S).length < (sliceOf S n).length := Nat.lt_of_not_le hlt
      obtain ⟨w, hw_s, hw_not⟩ := exists_not_mem_of_nodup_length_lt hnd hgt
      obtain ⟨hlen, hSw⟩ := (mem_sliceOf_iff S n w).mp hw_s
      exact hw_not (List.mem_filter.mpr ⟨(mem_wordsUpTo_iff n w).mpr (le_of_eq hlen), hSw⟩)
    have hpow : (n + 1) ^ ks ≤ 2 ^ ks * n ^ ks + 2 ^ ks := by
      cases n with
      | zero =>
          have hpos : 1 ≤ 2 ^ ks := Nat.one_le_pow ks 2 (by decide)
          simp only [Nat.zero_add, one_pow]
          omega
      | succ m =>
          have h2 : m + 1 + 1 ≤ 2 * (m + 1) := by omega
          have hp := Nat.pow_le_pow_left h2 ks
          rw [Nat.mul_pow] at hp
          exact Nat.le_add_right_of_le hp
    calc census S n ≤ cs * (n + 1) ^ ks := Nat.le_trans hle (hS n)
      _ ≤ cs * (2 ^ ks * n ^ ks + 2 ^ ks) := Nat.mul_le_mul_left cs hpow
      _ = cs * 2 ^ ks * n ^ ks + cs * 2 ^ ks := by rw [Nat.mul_add, Nat.mul_assoc]
  · rintro ⟨c, d, hS⟩
    refine ⟨2 * c, d + 1, fun n => ?_⟩
    rw [filter_wordsUpTo_length_le_sum]
    have hbound : ∀ k ∈ List.range (n + 1), census S k ≤ 2 * c * (n + 1) ^ d := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
      have hp1 : k ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (by omega) d
      have hp2 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
      have hk_le := hS k
      calc census S k ≤ c * k ^ d + c := hk_le
        _ ≤ c * (n + 1) ^ d + c * (n + 1) ^ d :=
            Nat.add_le_add (Nat.mul_le_mul_left c hp1) (Nat.le_mul_of_pos_right c hp2)
        _ = 2 * c * (n + 1) ^ d := by
            rw [Nat.two_mul, Nat.add_mul]
    have hsum := sum_map_le_mul_max (census S) (2 * c * (n + 1) ^ d) (List.range (n + 1)) hbound
    rw [List.length_range] at hsum
    calc ((List.range (n + 1)).map (census S)).sum
        ≤ (n + 1) * (2 * c * (n + 1) ^ d) := hsum
      _ = 2 * c * (n + 1) ^ (d + 1) := by
          rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm (n + 1) ((n + 1) ^ d)]

/-! ## Section 2: Lexicographic Strict Order and Canonical Exact-Census Uniqueness -/

/-- Strict lexicographic order on binary words (`false < true`, shorter prefix `<` longer). -/
def wordLexLt : Word → Word → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then wordLexLt as bs else (!a) && b

/-- `wordLexLt` is irreflexive. -/
theorem wordLexLt_irrefl : ∀ w : Word, wordLexLt w w = false
  | [] => rfl
  | b :: bs => by simp [wordLexLt, wordLexLt_irrefl bs]

/-- `wordLexLt` is transitive. -/
theorem wordLexLt_trans : ∀ {u v w : Word},
    wordLexLt u v = true → wordLexLt v w = true → wordLexLt u w = true
  | [], [], _, h1, _ => by cases h1
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
      simp only [wordLexLt] at h1 h2 ⊢
      cases a <;> cases b <;> cases c <;> simp at h1 h2 ⊢
      · exact wordLexLt_trans h1 h2
      · exact wordLexLt_trans h1 h2

/-- `wordLexLt` is asymmetric. -/
theorem wordLexLt_asymm {u v : Word} (h1 : wordLexLt u v = true) (h2 : wordLexLt v u = true) :
    False := by
  have hirr := wordLexLt_trans h1 h2
  rw [wordLexLt_irrefl] at hirr
  cases hirr

/-- `wordLexLt` is trichotomous on all binary words. -/
theorem wordLexLt_total : ∀ u v : Word,
    u = v ∨ wordLexLt u v = true ∨ wordLexLt v u = true
  | [], [] => Or.inl rfl
  | [], _ :: _ => Or.inr (Or.inl rfl)
  | _ :: _, [] => Or.inr (Or.inr rfl)
  | a :: as, b :: bs => by
      cases a <;> cases b
      · rcases wordLexLt_total as bs with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simpa [wordLexLt] using h))
        · exact Or.inr (Or.inr (by simpa [wordLexLt] using h))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rcases wordLexLt_total as bs with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simpa [wordLexLt] using h))
        · exact Or.inr (Or.inr (by simpa [wordLexLt] using h))

/-- Every strictly `wordLexLt`-increasing list is duplicate-free. -/
theorem pairwise_lexLt_nodup {ws : List Word}
    (hp : ws.Pairwise (fun u v => wordLexLt u v = true)) : ws.Nodup :=
  hp.imp (fun {a b} h heq => by subst heq; rw [wordLexLt_irrefl] at h; cases h)

private theorem pairwise_map_cons_lexLt (b : Bool) {ws : List Word}
    (hp : ws.Pairwise (fun u v => wordLexLt u v = true)) :
    (ws.map (b :: ·)).Pairwise (fun u v => wordLexLt u v = true) := by
  rw [List.pairwise_map]
  exact hp.imp fun h => by simpa [wordLexLt] using h

/-- `wordsOfLen n` is strictly increasing in `wordLexLt`. -/
theorem wordsOfLen_pairwise_lexLt :
    ∀ n : Nat, (wordsOfLen n).Pairwise (fun u v => wordLexLt u v = true)
  | 0 => List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | n + 1 => by
      have ih := wordsOfLen_pairwise_lexLt n
      simp only [wordsOfLen, List.pairwise_append]
      refine ⟨pairwise_map_cons_lexLt false ih, pairwise_map_cons_lexLt true ih, ?_⟩
      intro u hu v hv
      rcases List.mem_map.mp hu with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hv with ⟨b, _, rfl⟩
      rfl

/-- Every exact slice `sliceOf S n` is strictly increasing in `wordLexLt`. -/
theorem sliceOf_pairwise_lexLt (S : Word → Bool) (n : Nat) :
    (sliceOf S n).Pairwise (fun u v => wordLexLt u v = true) :=
  (wordsOfLen_pairwise_lexLt n).filter S

/-- Two strictly `wordLexLt`-increasing lists with identical membership are identical. -/
theorem pairwise_lexLt_eq_of_mem_iff :
    ∀ {xs ys : List Word},
      xs.Pairwise (fun u v => wordLexLt u v = true) →
      ys.Pairwise (fun u v => wordLexLt u v = true) →
      (∀ w, w ∈ xs ↔ w ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hmem => absurd ((hmem y).mpr (List.mem_cons_self ..)) (by simp)
  | x :: _, [], _, _, hmem => absurd ((hmem x).mp (List.mem_cons_self ..)) (by simp)
  | x :: xs, y :: ys, hpx, hpy, hmem => by
      have hx_in : x ∈ y :: ys := (hmem x).mp (List.mem_cons_self ..)
      have hy_in : y ∈ x :: xs := (hmem y).mpr (List.mem_cons_self ..)
      have hxy : x = y := by
        rcases List.mem_cons.mp hx_in with h | hx_ys
        · exact h
        · rcases List.mem_cons.mp hy_in with h | hy_xs
          · exact h.symm
          · exact False.elim (wordLexLt_asymm
              ((List.pairwise_cons.mp hpx).1 y hy_xs)
              ((List.pairwise_cons.mp hpy).1 x hx_ys))
      subst hxy
      congr 1
      refine pairwise_lexLt_eq_of_mem_iff (List.pairwise_cons.mp hpx).2
        (List.pairwise_cons.mp hpy).2 fun w => ?_
      have hnx : ∀ u ∈ xs, u ≠ x := fun u hu heq => by
        subst heq
        have hlt := (List.pairwise_cons.mp hpx).1 u hu
        rw [wordLexLt_irrefl] at hlt; cases hlt
      have hny : ∀ u ∈ ys, u ≠ x := fun u hu heq => by
        subst heq
        have hlt := (List.pairwise_cons.mp hpy).1 u hu
        rw [wordLexLt_irrefl] at hlt; cases hlt
      constructor
      · intro hw
        rcases List.mem_cons.mp ((hmem w).mp (List.mem_cons_of_mem _ hw)) with rfl | hwy
        · exact absurd rfl (hnx w hw)
        · exact hwy
      · intro hw
        rcases List.mem_cons.mp ((hmem w).mpr (List.mem_cons_of_mem _ hw)) with rfl | hwx
        · exact absurd rfl (hny w hw)
        · exact hwx

/-- **Canonical Exact-Census Uniqueness:** any strictly `wordLexLt`-increasing list `ws` of
length `census S n` whose entries lie in `S ∩ {0,1}^n` equals `sliceOf S n` verbatim. -/
theorem strictlyIncreasing_exact_eq_sliceOf {S : Word → Bool} {n : Nat} {ws : List Word}
    (hlen : ws.length = census S n)
    (hp : ws.Pairwise (fun u v => wordLexLt u v = true))
    (hmem : ∀ w ∈ ws, w.length = n ∧ S w = true) :
    ws = sliceOf S n :=
  pairwise_lexLt_eq_of_mem_iff hp (sliceOf_pairwise_lexLt S n)
    (nodup_exact_census_mem_iff (pairwise_lexLt_nodup hp) hlen hmem)

/-- Checking strict lexicographic increase via adjacent pairs matches `List.Pairwise wordLexLt`. -/
def isStrictlyIncreasing : List Word → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => wordLexLt a b && isStrictlyIncreasing (b :: rest)

/-- Equivalence between adjacent-pair check `isStrictlyIncreasing` and `List.Pairwise wordLexLt`. -/
theorem isStrictlyIncreasing_iff_pairwise :
    ∀ ws : List Word,
      isStrictlyIncreasing ws = true ↔ ws.Pairwise (fun u v => wordLexLt u v = true)
  | [] => by simp [isStrictlyIncreasing]
  | [_] => by simp [isStrictlyIncreasing]
  | a :: b :: rest => by
      simp only [isStrictlyIncreasing, Bool.and_eq_true, isStrictlyIncreasing_iff_pairwise (b :: rest)]
      constructor
      · rintro ⟨hab, hp⟩
        refine List.pairwise_cons.mpr ⟨fun w hw => ?_, hp⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hab
        · exact wordLexLt_trans hab ((List.pairwise_cons.mp hp).1 w hw')
      · intro hp
        have h1 := List.pairwise_cons.mp hp
        exact ⟨h1.1 b (List.mem_cons_self ..), h1.2⟩

/-! ## Section 3: Bijective Polynomial Cantor Pairing for Pure Tally Tuples -/

/-- Test whether every bit of `w` is `true` (`w ∈ 1*`). -/
def isAllTrue (w : Word) : Bool :=
  w.all (· == true)

/-- `isAllTrue w = true` iff every bit in `w` is `true`. -/
theorem isAllTrue_iff_forall (w : Word) :
    isAllTrue w = true ↔ ∀ b ∈ w, b = true := by
  simp [isAllTrue]

/-- `isAllTrue w = true` iff `w = List.replicate w.length true`. -/
theorem isAllTrue_iff_replicate (w : Word) :
    isAllTrue w = true ↔ w = List.replicate w.length true := by
  rw [isAllTrue_iff_forall, List.eq_replicate_iff]
  exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-- Every unary string `List.replicate m true` satisfies `isAllTrue = true`. -/
@[simp] theorem isAllTrue_replicate (m : Nat) :
    isAllTrue (List.replicate m true) = true := by
  rw [isAllTrue_iff_forall]
  intro b hb
  exact List.eq_of_mem_replicate hb

/-- Single step of the Cantor diagonal enumeration `(0,0) → (1,0) → (0,1) → (2,0) → ...`. -/
def cantorStep : Nat × Nat → Nat × Nat
  | (0, b) => (b + 1, 0)
  | (a + 1, b) => (a, b + 1)

/-- Bijective Cantor pairing `Nat × Nat → Nat` of quadratic growth `O((a + b)^2)`. -/
def natPair2 (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

/-- Exact inverse of `natPair2` obtained by iterating `cantorStep` `m` times from `(0, 0)`. -/
def natUnpair2 (m : Nat) : Nat × Nat :=
  Nat.rec (0, 0) (fun _ p => cantorStep p) m

private theorem mul_succ_div_two_succ (s : Nat) :
    (s + 1) * (s + 2) / 2 = s * (s + 1) / 2 + s + 1 := by
  have heven : 2 ∣ s * (s + 1) := by
    rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  rcases heven with ⟨q, hq⟩
  have h1 : (s + 1) * (s + 2) = 2 * (q + s + 1) := by
    have : (s + 1) * (s + 2) = s * (s + 1) + 2 * s + 2 := by ring
    omega
  omega

/-- Each `cantorStep` advances `natPair2` by exactly `1`. -/
theorem natPair2_cantorStep (p : Nat × Nat) :
    natPair2 (cantorStep p).1 (cantorStep p).2 = natPair2 p.1 p.2 + 1 := by
  rcases p with ⟨a, b⟩
  cases a with
  | zero =>
      simp only [cantorStep, natPair2, Nat.zero_add, Nat.add_zero]
      exact mul_succ_div_two_succ b
  | succ a' =>
      simp only [cantorStep, natPair2]
      have hs : a' + (b + 1) = a' + 1 + b := by omega
      rw [hs]
      omega

/-- Right-inverse law: `natPair2` recovers `m` from `natUnpair2 m`. -/
@[simp] theorem natPair2_natUnpair2 (m : Nat) :
    natPair2 (natUnpair2 m).1 (natUnpair2 m).2 = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      change natPair2 (cantorStep (natUnpair2 k)).1 (cantorStep (natUnpair2 k)).2 = k + 1
      rw [natPair2_cantorStep, ih]

private theorem natPair2_lt_of_sum_lt {a₁ b₁ a₂ b₂ : Nat} (h : a₁ + b₁ < a₂ + b₂) :
    natPair2 a₁ b₁ < natPair2 a₂ b₂ := by
  have hmono : ∀ s t : Nat, s ≤ t → s * (s + 1) / 2 ≤ t * (t + 1) / 2 := fun s t hst =>
    Nat.div_le_div_right (Nat.mul_le_mul hst (Nat.succ_le_succ hst))
  have hstep := mul_succ_div_two_succ (a₁ + b₁)
  have hle := hmono (a₁ + b₁ + 1) (a₂ + b₂) h
  unfold natPair2
  have h1 : (a₁ + b₁) * (a₁ + b₁ + 1) / 2 + b₁ < (a₁ + b₁ + 1) * (a₁ + b₁ + 2) / 2 := by
    rw [hstep]; omega
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans hle (Nat.le_add_right _ _))

/-- `natPair2` is injective on `Nat × Nat`. -/
theorem natPair2_injective {a₁ b₁ a₂ b₂ : Nat} (h : natPair2 a₁ b₁ = natPair2 a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.ne_of_lt (natPair2_lt_of_sum_lt hlt) h
    · exact Nat.ne_of_gt (natPair2_lt_of_sum_lt hgt) h
  unfold natPair2 at h
  rw [hsum] at h
  have hb : b₁ = b₂ := by omega
  exact ⟨by omega, hb⟩

/-- Left-inverse law: `natUnpair2 (natPair2 a b) = (a, b)`. -/
@[simp] theorem natUnpair2_natPair2 (a b : Nat) :
    natUnpair2 (natPair2 a b) = (a, b) := by
  have h := natPair2_natUnpair2 (natPair2 a b)
  rcases natPair2_injective h with ⟨h1, h2⟩
  exact Prod.ext h1 h2

/-- First component bound: `a ≤ natPair2 a b`. -/
theorem fst_le_natPair2 (a b : Nat) : a ≤ natPair2 a b := by
  unfold natPair2
  have htri : ∀ s : Nat, s ≤ s * (s + 1) / 2 := by
    intro s
    have h2 : 2 * s ≤ s * (s + 1) := by
      cases s with
      | zero => simp
      | succ k =>
          have : (k + 1) * 2 ≤ (k + 1) * (k + 2) := Nat.mul_le_mul_left (k + 1) (by omega)
          rw [Nat.mul_comm] at this
          exact this
    omega
  have := htri (a + b)
  omega

/-- Second component bound: `b ≤ natPair2 a b`. -/
theorem snd_le_natPair2 (a b : Nat) : b ≤ natPair2 a b := by
  unfold natPair2; omega

/-- Quadratic upper bound on `natPair2`. -/
theorem natPair2_le_sq (a b : Nat) : natPair2 a b ≤ (a + b + 1) ^ 2 := by
  unfold natPair2
  have h1 : (a + b) * (a + b + 1) / 2 ≤ (a + b) * (a + b + 1) := Nat.div_le_self _ _
  have h2 : (a + b) * (a + b + 1) + b ≤ (a + b + 1) ^ 2 := by nlinarith
  omega

/-- Bijective polynomial 4-tuple Cantor pairing `Nat^4 → Nat`. -/
def natPair4 (n c i j : Nat) : Nat :=
  natPair2 (natPair2 n c) (natPair2 i j)

/-- Exact inverse of `natPair4`. -/
def natUnpair4 (m : Nat) : Nat × Nat × Nat × Nat :=
  let pq := natUnpair2 m
  let nc := natUnpair2 pq.1
  let ij := natUnpair2 pq.2
  (nc.1, nc.2, ij.1, ij.2)

/-- Left-inverse law for `natPair4`. -/
@[simp] theorem natUnpair4_natPair4 (n c i j : Nat) :
    natUnpair4 (natPair4 n c i j) = (n, c, i, j) := by
  simp [natPair4, natUnpair4]

/-- Right-inverse law for `natPair4`. -/
@[simp] theorem natPair4_natUnpair4 (m : Nat) :
    let t := natUnpair4 m
    natPair4 t.1 t.2.1 t.2.2.1 t.2.2.2 = m := by
  simp [natPair4, natUnpair4]

/-- All four decoded components of `natUnpair4 m` are bounded by `m`. -/
theorem natUnpair4_le (m : Nat) :
    let t := natUnpair4 m
    t.1 ≤ m ∧ t.2.1 ≤ m ∧ t.2.2.1 ≤ m ∧ t.2.2.2 ≤ m := by
  dsimp only [natUnpair4]
  have hpq := natPair2_natUnpair2 m
  have hp : (natUnpair2 m).1 ≤ m := Nat.le_trans (fst_le_natPair2 _ _) (le_of_eq hpq)
  have hq : (natUnpair2 m).2 ≤ m := Nat.le_trans (snd_le_natPair2 _ _) (le_of_eq hpq)
  have hnc := natPair2_natUnpair2 (natUnpair2 m).1
  have hij := natPair2_natUnpair2 (natUnpair2 m).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (Nat.le_trans (fst_le_natPair2 _ _) (le_of_eq hnc)) hp
  · exact le_trans (Nat.le_trans (snd_le_natPair2 _ _) (le_of_eq hnc)) hp
  · exact le_trans (Nat.le_trans (fst_le_natPair2 _ _) (le_of_eq hij)) hq
  · exact le_trans (Nat.le_trans (snd_le_natPair2 _ _) (le_of_eq hij)) hq

/-- Degree-4 polynomial upper bound on `natPair4`. -/
theorem natPair4_le_poly (n c i j : Nat) :
    natPair4 n c i j ≤ ((n + c + 1) ^ 2 + (i + j + 1) ^ 2 + 1) ^ 2 := by
  unfold natPair4
  have h1 := natPair2_le_sq n c
  have h2 := natPair2_le_sq i j
  have h3 := natPair2_le_sq (natPair2 n c) (natPair2 i j)
  exact le_trans h3 (Nat.pow_le_pow_left (by omega) 2)

/-! ## Section 4: Census Language, Prefix-Tree Language, and Tally-Index Bit Language -/

/-- The pure-tally census threshold language `C_S`: accepts `1^(natPair2 n k)` iff
`k ≤ |S ∩ {0,1}^n|`. -/
def censusLang (S : Word → Bool) (y : Word) : Bool :=
  isAllTrue y && decide ((natUnpair2 y.length).2 ≤ census S (natUnpair2 y.length).1)

/-- `censusLang S` is a tally language for every language `S`. -/
theorem censusLang_isTally (S : Word → Bool) : IsTally (censusLang S) := by
  intro w hw
  simp only [censusLang, Bool.and_eq_true] at hw
  exact (isAllTrue_iff_forall w).mp hw.1

/-- Exact membership characterization of `censusLang S` on canonical tally encodings. -/
theorem censusLang_mem_iff (S : Word → Bool) (n k : Nat) :
    censusLang S (List.replicate (natPair2 n k) true) = true ↔ k ≤ census S n := by
  simp [censusLang]

/-- Exact census equals `c` iff `censusLang S` accepts `(n, c)` and rejects `(n, c + 1)`. -/
theorem census_eq_iff_censusLang (S : Word → Bool) (n c : Nat) :
    census S n = c ↔
      censusLang S (List.replicate (natPair2 n c) true) = true ∧
      censusLang S (List.replicate (natPair2 n (c + 1)) true) = false := by
  rw [censusLang_mem_iff]
  have hfalse : censusLang S (List.replicate (natPair2 n (c + 1)) true) = false ↔
      ¬(c + 1 ≤ census S n) := by
    rw [← Bool.not_eq_true, censusLang_mem_iff]
  rw [hfalse]
  omega

/-- Boolean prefix test: `isPrefix u w = true` iff `u` is a prefix of `w`. -/
def isPrefix (u w : Word) : Bool :=
  decide (u.length ≤ w.length) && (w.take u.length == u)

/-- `isPrefix u w = true` iff `∃ suffix, u ++ suffix = w`. -/
theorem isPrefix_iff_append (u w : Word) :
    isPrefix u w = true ↔ ∃ suf : Word, u ++ suf = w := by
  simp only [isPrefix, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨_, htake⟩
    have h := List.take_append_drop u.length w
    rw [htake] at h
    exact ⟨w.drop u.length, h⟩
  · rintro ⟨suf, rfl⟩
    exact ⟨by simp, by simp⟩

/-- Exact-census prefix-extension witness predicate `PrefixWithCensus S n c u`:
there exist `c` strictly increasing strings `w_0 < ... < w_{c-1}` in `S ∩ {0,1}^n`
such that at least one `w_i` extends prefix `u`. -/
def PrefixWithCensus (S : Word → Bool) (n c : Nat) (u : Word) : Prop :=
  ∃ ws : List Word,
    ws.length = c ∧
    ws.Pairwise (fun a b => wordLexLt a b = true) ∧
    (∀ w ∈ ws, w.length = n ∧ S w = true) ∧
    (∃ w ∈ ws, isPrefix u w = true)

/-- Exact-census negative prefix witness `NotPrefixWithCensusWitness S n c u`:
there exist `c` strictly increasing strings `w_0 < ... < w_{c-1}` in `S ∩ {0,1}^n`
such that NONE of them extends prefix `u`. -/
def NotPrefixWithCensusWitness (S : Word → Bool) (n c : Nat) (u : Word) : Prop :=
  ∃ ws : List Word,
    ws.length = c ∧
    ws.Pairwise (fun a b => wordLexLt a b = true) ∧
    (∀ w ∈ ws, w.length = n ∧ S w = true) ∧
    (∀ w ∈ ws, isPrefix u w = false)

/-- **Key Combinatorial Identity (`prefixWithCensus_exact`):**
At exact census `c = census S n`, `PrefixWithCensus S n c u` holds iff `u` extends to some
string in `S ∩ {0,1}^n`, AND its negation `¬ PrefixWithCensus S n c u` is equivalent to the
explicit positive `NP` witness `NotPrefixWithCensusWitness S n c u`. -/
theorem prefixWithCensus_exact (S : Word → Bool) (n : Nat) (u : Word) :
    (PrefixWithCensus S n (census S n) u ↔
      ∃ w : Word, w.length = n ∧ S w = true ∧ isPrefix u w = true) ∧
    (¬ PrefixWithCensus S n (census S n) u ↔
      NotPrefixWithCensusWitness S n (census S n) u) := by
  have h1 : PrefixWithCensus S n (census S n) u ↔
      ∃ w : Word, w.length = n ∧ S w = true ∧ isPrefix u w = true := by
    constructor
    · rintro ⟨ws, _, _, hmem, w, hw_ws, hpre⟩
      obtain ⟨hlen, hSw⟩ := hmem w hw_ws
      exact ⟨w, hlen, hSw, hpre⟩
    · rintro ⟨w, hlen, hSw, hpre⟩
      exact ⟨sliceOf S n, rfl, sliceOf_pairwise_lexLt S n,
        fun v hv => (mem_sliceOf_iff S n v).mp hv,
        w, (mem_sliceOf_iff S n w).mpr ⟨hlen, hSw⟩, hpre⟩
  refine ⟨h1, ?_⟩
  constructor
  · intro hnot
    refine ⟨sliceOf S n, rfl, sliceOf_pairwise_lexLt S n,
      fun v hv => (mem_sliceOf_iff S n v).mp hv, fun w hw => ?_⟩
    by_contra hne
    have hpre : isPrefix u w = true := Bool.eq_true_of_not_eq_false hne
    obtain ⟨hlen, hSw⟩ := (mem_sliceOf_iff S n w).mp hw
    exact hnot (h1.mpr ⟨w, hlen, hSw, hpre⟩)
  · rintro ⟨ws, hlen, hp, hmem, hall⟩ hpos
    have hws_eq := strictlyIncreasing_exact_eq_sliceOf hlen hp hmem
    obtain ⟨w, hwl, hSw, hpre⟩ := h1.mp hpos
    have hw_ws : w ∈ ws := hws_eq ▸ (mem_sliceOf_iff S n w).mpr ⟨hwl, hSw⟩
    have hf := hall w hw_ws
    rw [hpre] at hf
    cases hf

/-- Exact prefix-extension oracle for `S ∩ {0,1}^n`. -/
def hasPrefixExt (S : Word → Bool) (n : Nat) (u : Word) : Bool :=
  (sliceOf S n).any (isPrefix u)

/-- `hasPrefixExt S n u = true` iff `u` is a prefix of some string in `S ∩ {0,1}^n`. -/
theorem hasPrefixExt_iff (S : Word → Bool) (n : Nat) (u : Word) :
    hasPrefixExt S n u = true ↔ ∃ w : Word, w.length = n ∧ S w = true ∧ isPrefix u w = true := by
  simp only [hasPrefixExt, List.any_eq_true, mem_sliceOf_iff]
  constructor
  · rintro ⟨w, ⟨hlen, hSw⟩, hpre⟩; exact ⟨w, hlen, hSw, hpre⟩
  · rintro ⟨w, hlen, hSw, hpre⟩; exact ⟨w, ⟨hlen, hSw⟩, hpre⟩

/-- One depth-expansion step of the binary prefix-tree enumerator. -/
def prefixTreeStep (hasExt : Word → Bool) (frontier : List Word) : List Word :=
  frontier.flatMap fun u =>
    (if hasExt (u ++ [false]) then [u ++ [false]] else []) ++
    (if hasExt (u ++ [true]) then [u ++ [true]] else [])

/-- Breadth-first prefix-tree descent of depth `d` guided by prefix oracle `hasExt`. -/
def prefixTreeLevel (hasExt : Word → Bool) : Nat → List Word
  | 0 => if hasExt [] then [[]] else []
  | d + 1 => prefixTreeStep hasExt (prefixTreeLevel hasExt d)

/-- Total number of prefix-tree nodes generated across depths `0..n`. -/
def prefixTreeTotalNodes (hasExt : Word → Bool) (n : Nat) : Nat :=
  ((List.range (n + 1)).map (fun d => (prefixTreeLevel hasExt d).length)).sum

private theorem wordLexLt_append_right {u₁ u₂ : Word} (hlen : u₁.length = u₂.length)
    (hlt : wordLexLt u₁ u₂ = true) (s₁ s₂ : Word) :
    wordLexLt (u₁ ++ s₁) (u₂ ++ s₂) = true := by
  induction u₁ generalizing u₂ with
  | nil =>
      cases u₂ with
      | nil => cases hlt
      | cons _ _ => simp at hlen
  | cons a as ih =>
      cases u₂ with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.cons_append, wordLexLt] at hlt ⊢
          cases a <;> cases b <;> simp at hlt ⊢
          · exact ih (Nat.succ.inj hlen) hlt
          · exact ih (Nat.succ.inj hlen) hlt

private theorem wordLexLt_append_same_prefix (u : Word) :
    wordLexLt (u ++ [false]) (u ++ [true]) = true := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [wordLexLt, ih]

private theorem prefixTreeStep_mem_iff (hasExt : Word → Bool) (F : List Word) (v : Word) :
    v ∈ prefixTreeStep hasExt F ↔
      ∃ u ∈ F, (v = u ++ [false] ∨ v = u ++ [true]) ∧ hasExt v = true := by
  simp only [prefixTreeStep, List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨u, hu, h | h⟩
    · split at h
      · rename_i he; simp only [List.mem_singleton] at h; subst h
        exact ⟨u, hu, Or.inl rfl, he⟩
      · cases h
    · split at h
      · rename_i he; simp only [List.mem_singleton] at h; subst h
        exact ⟨u, hu, Or.inr rfl, he⟩
      · cases h
  · rintro ⟨u, hu, rfl | rfl, he⟩
    · exact ⟨u, hu, Or.inl (by simp [he])⟩
    · exact ⟨u, hu, Or.inr (by simp [he])⟩

private theorem prefixTreeStep_pairwise (hasExt : Word → Bool) {d : Nat} {F : List Word}
    (hlen : ∀ u ∈ F, u.length = d)
    (hp : F.Pairwise (fun a b => wordLexLt a b = true)) :
    (prefixTreeStep hasExt F).Pairwise (fun a b => wordLexLt a b = true) := by
  induction F with
  | nil => simp [prefixTreeStep]
  | cons u us ih =>
      simp only [prefixTreeStep, List.flatMap_cons]
      have hpu := List.pairwise_cons.mp hp
      have hlen_u : u.length = d := hlen u (List.mem_cons_self ..)
      have hlen_us : ∀ v ∈ us, v.length = d := fun v hv => hlen v (List.mem_cons_of_mem _ hv)
      have hlocal :
          ((if hasExt (u ++ [false]) then [u ++ [false]] else []) ++
           (if hasExt (u ++ [true]) then [u ++ [true]] else [])).Pairwise
            (fun a b => wordLexLt a b = true) := by
        cases hasExt (u ++ [false]) <;> cases hasExt (u ++ [true]) <;>
          simp [wordLexLt_append_same_prefix]
      refine List.pairwise_append.mpr ⟨hlocal, ih hlen_us hpu.2, ?_⟩
      intro x hx y hy
      have hx' : x = u ++ [false] ∨ x = u ++ [true] := by
        cases h1 : hasExt (u ++ [false]) <;> cases h2 : hasExt (u ++ [true]) <;>
          simp [h1, h2] at hx
        · exact Or.inr hx
        · exact Or.inl hx
        · exact hx
      obtain ⟨v, hv, hy', _⟩ := (prefixTreeStep_mem_iff hasExt us y).mp hy
      have huv : wordLexLt u v = true := hpu.1 v hv
      have hlv : u.length = v.length := hlen_u.trans (hlen_us v hv).symm
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
        exact wordLexLt_append_right hlv huv _ _

private theorem prefixTreeLevel_invariant (S : Word → Bool) (n : Nat) :
    ∀ d : Nat, d ≤ n →
      (∀ u ∈ prefixTreeLevel (hasPrefixExt S n) d, u.length = d) ∧
      (prefixTreeLevel (hasPrefixExt S n) d).Pairwise (fun a b => wordLexLt a b = true) ∧
      (∀ u : Word, u ∈ prefixTreeLevel (hasPrefixExt S n) d ↔
        u.length = d ∧ hasPrefixExt S n u = true)
  | 0, _ => by
      simp only [prefixTreeLevel]
      cases h0 : hasPrefixExt S n []
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun u hu => (by cases hu), List.Pairwise.nil, fun u => ?_⟩
        simp only [List.not_mem_nil, false_iff, not_and]
        intro hl
        have : u = [] := List.eq_nil_of_length_eq_zero hl
        subst this; simp [h0]
      · simp only [↓reduceIte]
        refine ⟨fun u hu => (by simp at hu; subst hu; rfl),
          List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil, fun u => ?_⟩
        simp only [List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨rfl, h0⟩
        · rintro ⟨hl, _⟩; exact List.eq_nil_of_length_eq_zero hl
  | d + 1, hd => by
      obtain ⟨hlen_d, hp_d, hmem_d⟩ := prefixTreeLevel_invariant S n d (Nat.le_of_succ_le hd)
      refine ⟨?_, prefixTreeStep_pairwise (hasPrefixExt S n) hlen_d hp_d, ?_⟩
      · intro v hv
        obtain ⟨u, hu, rfl | rfl, _⟩ := (prefixTreeStep_mem_iff _ _ v).mp hv <;>
          simp [hlen_d u hu]
      · intro v
        rw [prefixTreeLevel, prefixTreeStep_mem_iff]
        constructor
        · rintro ⟨u, hu, rfl | rfl, he⟩
          exact ⟨by simp [hlen_d u hu], he⟩
          exact ⟨by simp [hlen_d u hu], he⟩
        · rintro ⟨hvlen, hve⟩
          have hne : v ≠ [] := fun h0 => by subst h0; simp at hvlen
          let u := v.dropLast
          let b := v.getLast hne
          have hvu : u ++ [b] = v := List.dropLast_append_getLast hne
          have hulen : u.length = d := by
            have := congrArg List.length hvu
            simp only [List.length_append, List.length_singleton] at this
            omega
          have hu_ext : hasPrefixExt S n u = true := by
            obtain ⟨w, hwl, hSw, hpre⟩ := (hasPrefixExt_iff S n v).mp hve
            obtain ⟨suf, hsuf⟩ := (isPrefix_iff_append v w).mp hpre
            refine (hasPrefixExt_iff S n u).mpr ⟨w, hwl, hSw, (isPrefix_iff_append u w).mpr ?_⟩
            exact ⟨b :: suf, by rw [← hsuf, ← hvu, List.append_assoc]; rfl⟩
          refine ⟨u, (hmem_d u).mpr ⟨hulen, hu_ext⟩, ?_, hve⟩
          cases hb : b
          · left; rw [← hvu, hb]
          · right; rw [← hvu, hb]

private theorem prefixTreeLevel_length_le_census (S : Word → Bool) (n d : Nat) (hd : d ≤ n) :
    (prefixTreeLevel (hasPrefixExt S n) d).length ≤ census S n := by
  obtain ⟨_, hp, hmem⟩ := prefixTreeLevel_invariant S n d hd
  have hnd := pairwise_lexLt_nodup hp
  let takes : List Word := (sliceOf S n).map (·.take d)
  have hsub : ∀ u ∈ prefixTreeLevel (hasPrefixExt S n) d, u ∈ takes := by
    intro u hu
    obtain ⟨hulen, hext⟩ := (hmem u).mp hu
    obtain ⟨w, hwl, hSw, hpre⟩ := (hasPrefixExt_iff S n u).mp hext
    have htake : w.take d = u := by
      simp only [isPrefix, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre
      rw [← hulen]; exact hpre.2
    exact List.mem_map.mpr ⟨w, (mem_sliceOf_iff S n w).mpr ⟨hwl, hSw⟩, htake⟩
  have hle : (prefixTreeLevel (hasPrefixExt S n) d).length ≤ takes.length := by
    by_contra hlt
    have hgt : takes.length < (prefixTreeLevel (hasPrefixExt S n) d).length := Nat.lt_of_not_le hlt
    obtain ⟨u, hu, hnot⟩ := exists_not_mem_of_nodup_length_lt hnd hgt
    exact hnot (hsub u hu)
  simpa [takes, census] using hle

/-- **Prefix-Tree Enumeration Theorem (`prefixTreeEnum_eq_sliceOf`):**
Descending the binary prefix tree for `n` levels guided by `hasPrefixExt S n` recovers the
exact sorted slice `sliceOf S n`, visiting at most `(n + 1) * census S n ≤ 2 * n * census S n + 1`
active nodes (with at most `census S n` active nodes at every level). -/
theorem prefixTreeEnum_eq_sliceOf (S : Word → Bool) (n : Nat) :
    prefixTreeLevel (hasPrefixExt S n) n = sliceOf S n ∧
    (∀ d ≤ n, (prefixTreeLevel (hasPrefixExt S n) d).length ≤ census S n) ∧
    prefixTreeTotalNodes (hasPrefixExt S n) n ≤ (n + 1) * census S n := by
  obtain ⟨_, hp, hmem⟩ := prefixTreeLevel_invariant S n n (le_refl n)
  have heq : prefixTreeLevel (hasPrefixExt S n) n = sliceOf S n := by
    refine pairwise_lexLt_eq_of_mem_iff hp (sliceOf_pairwise_lexLt S n) fun w => ?_
    rw [hmem w, hasPrefixExt_iff, mem_sliceOf_iff]
    constructor
    · rintro ⟨hlen, w', hwl', hSw', hpre⟩
      obtain ⟨suf, hsuf⟩ := (isPrefix_iff_append w w').mp hpre
      have hsuf0 : suf = [] := by
        have := congrArg List.length hsuf
        rw [List.length_append, hlen, hwl'] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hsuf0
      rw [List.append_nil] at hsuf
      subst hsuf
      exact ⟨hlen, hSw'⟩
    · rintro ⟨hlen, hSw⟩
      exact ⟨hlen, w, hlen, hSw, (isPrefix_iff_append w w).mpr ⟨[], List.append_nil w⟩⟩
  have hlevels := fun d hd => prefixTreeLevel_length_le_census S n d hd
  have htot : prefixTreeTotalNodes (hasPrefixExt S n) n ≤ (n + 1) * census S n := by
    unfold prefixTreeTotalNodes
    have hsum := sum_map_le_mul_max (fun d => (prefixTreeLevel (hasPrefixExt S n) d).length)
      (census S n) (List.range (n + 1)) fun d hd =>
      hlevels d (Nat.lt_succ_iff.mp (List.mem_range.mp hd))
    simpa [List.length_range] using hsum
  exact ⟨heq, hlevels, htot⟩

/-- Computable index-window test: checks whether `c ≤ slice.length`, `i < c`, and some entry
`slice[idx]` with `i ≤ idx` and `idx + (c - 1 - i) < slice.length` has bit `j` equal to `true`. -/
def tallyBitCheck (slice : List Word) (c i j : Nat) : Bool :=
  decide (c ≤ slice.length ∧ i < c) &&
    (List.range slice.length).any fun idx =>
      decide (i ≤ idx ∧ idx + (c - 1 - i) < slice.length) &&
        ((slice[idx]?.bind (·[j]?)) == some true)

/-- The pure-tally HIS85 bit-index language `TallyBit_S`: accepts `1^(natPair4 n c i j)` iff
there exist `c` strictly increasing strings `w_0 < ... < w_{c-1}` in `S ∩ {0,1}^n` with
`i < c` and bit `j` of `w_i` equal to `true`. -/
def tallyBitLang (S : Word → Bool) (y : Word) : Bool :=
  let t := natUnpair4 y.length
  isAllTrue y && tallyBitCheck (sliceOf S t.1) t.2.1 t.2.2.1 t.2.2.2

/-- `tallyBitLang S` is a tally language for every language `S`. -/
theorem tallyBitLang_isTally (S : Word → Bool) : IsTally (tallyBitLang S) := by
  intro w hw
  simp only [tallyBitLang, Bool.and_eq_true] at hw
  exact (isAllTrue_iff_forall w).mp hw.1

private theorem pairwise_lexLt_getElem_lt {xs : List Word}
    (hp : xs.Pairwise (fun u v => wordLexLt u v = true))
    {a b : Nat} (ha : a < xs.length) (hb : b < xs.length) (hab : a < b) :
    wordLexLt xs[a] xs[b] = true :=
  (List.pairwise_iff_getElem.mp hp) a b ha hb hab

private theorem pairwise_lexLt_idxOf_strictMono {xs ys : List Word}
    (hpx : xs.Pairwise (fun u v => wordLexLt u v = true))
    (hpy : ys.Pairwise (fun u v => wordLexLt u v = true))
    (hsub : ∀ w ∈ xs, w ∈ ys)
    {a b : Nat} (ha : a < xs.length) (hb : b < xs.length) (hab : a < b) :
    ys.idxOf xs[a] < ys.idxOf xs[b] := by
  have hma : xs[a] ∈ ys := hsub _ (List.getElem_mem ha)
  have hmb : xs[b] ∈ ys := hsub _ (List.getElem_mem hb)
  have hia : ys.idxOf xs[a] < ys.length := List.idxOf_lt_length_iff.mpr hma
  have hib : ys.idxOf xs[b] < ys.length := List.idxOf_lt_length_iff.mpr hmb
  have hlt_ab : wordLexLt xs[a] xs[b] = true := pairwise_lexLt_getElem_lt hpx ha hb hab
  by_contra hge
  have hle : ys.idxOf xs[b] ≤ ys.idxOf xs[a] := Nat.le_of_not_lt hge
  rcases Nat.eq_or_lt_of_le hle with heq | hgt
  · have hEq : ys[ys.idxOf xs[a]] = ys[ys.idxOf xs[b]] := by
      congr 1; exact heq.symm
    rw [List.getElem_idxOf hia, List.getElem_idxOf hib] at hEq
    rw [hEq, wordLexLt_irrefl] at hlt_ab
    cases hlt_ab
  · have hlt_ba := pairwise_lexLt_getElem_lt hpy hib hia hgt
    rw [List.getElem_idxOf hib, List.getElem_idxOf hia] at hlt_ba
    exact wordLexLt_asymm hlt_ab hlt_ba

private theorem strictMono_index_window {f : Nat → Nat} {c L : Nat}
    (hmono : ∀ a b, a < b → b < c → f a < f b) (hlt : ∀ a, a < c → f a < L)
    {i : Nat} (hi : i < c) :
    i ≤ f i ∧ f i + (c - 1 - i) < L := by
  have hlo : ∀ a, a < c → a ≤ f a := by
    intro a ha
    induction a with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have hk := ih (Nat.lt_of_succ_lt ha)
        have hlt' := hmono k (k + 1) (Nat.lt_succ_self k) ha
        omega
  have hhi : ∀ k, i + k < c → f i + k ≤ f (i + k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ r ih =>
        have hr := ih (by omega)
        have hlt' := hmono (i + r) (i + r + 1) (by omega) (by omega)
        have hadd : i + (r + 1) = i + r + 1 := by omega
        rw [hadd]
        omega
  have hlast := hhi (c - 1 - i) (by omega)
  have hlast_lt := hlt (i + (c - 1 - i)) (by omega)
  exact ⟨hlo i hi, by omega⟩

/-- **Exact `NP`-Witness Equivalence for `tallyBitLang S`:**
`tallyBitLang S (1^(natPair4 n c i j)) = true` holds if and only if there exist `c` strictly
increasing strings `w_0 < ... < w_{c-1}` in `S ∩ {0,1}^n` with `i < c` and `w_i[j]? = some true`. -/
theorem tallyBitLang_iff_exists_witness (S : Word → Bool) (n c i j : Nat) :
    tallyBitLang S (List.replicate (natPair4 n c i j) true) = true ↔
      ∃ ws : List Word,
        ws.length = c ∧
        ws.Pairwise (fun a b => wordLexLt a b = true) ∧
        (∀ w ∈ ws, w.length = n ∧ S w = true) ∧
        i < c ∧
        (ws[i]?.bind (·[j]?)) = some true := by
  simp only [tallyBitLang, isAllTrue_replicate, List.length_replicate, natUnpair4_natPair4,
    Bool.true_and, tallyBitCheck, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨hcL, hic⟩, idx, hidxL, ⟨hi_le, hwin⟩, hbit⟩
    let sl := sliceOf S n
    have hsl : sl.length = (sliceOf S n).length := rfl
    let idxs : List Nat :=
      List.range i ++ [idx] ++ (List.range (c - 1 - i)).map (fun r => idx + 1 + r)
    let ws : List Word := idxs.filterMap (fun k => sl[k]?)
    have hidxs_lt : ∀ k ∈ idxs, k < sl.length := by
      intro k hk
      simp only [idxs, List.mem_append, List.mem_range, List.mem_singleton, List.mem_map] at hk
      rcases hk with (h | rfl) | ⟨r, hr, rfl⟩
      · omega
      · exact hidxL
      · omega
    have hidxs_sorted : idxs.Pairwise (· < ·) := by
      simp only [idxs, List.pairwise_append]
      refine ⟨⟨List.pairwise_lt_range,
          List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil, ?_⟩,
        ?_, ?_⟩
      · intro a ha b hb
        rw [List.mem_range] at ha; rw [List.mem_singleton] at hb; subst hb; omega
      · rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp fun h => by omega
      · intro a ha b hb
        simp only [List.mem_append, List.mem_range, List.mem_singleton] at ha
        rcases List.mem_map.mp hb with ⟨r, _, rfl⟩
        rcases ha with ha | rfl <;> omega
    have hws_map : ws = idxs.map (fun k => sl.getD k []) := by
      have haux : ∀ ks : List Nat, (∀ k ∈ ks, k < sl.length) →
          ks.filterMap (fun k => sl[k]?) = ks.map (fun k => sl.getD k []) := by
        intro ks hks
        induction ks with
        | nil => rfl
        | cons k ks ih =>
            have hk := hks k (List.mem_cons_self ..)
            simp only [List.filterMap_cons, List.map_cons, List.getElem?_eq_getElem hk,
              List.getD_eq_getElem?_getD, Option.getD_some]
            exact congrArg _ (ih fun m hm => hks m (List.mem_cons_of_mem _ hm))
      exact haux idxs hidxs_lt
    have hidxs_len : idxs.length = c := by
      simp only [idxs, List.length_append, List.length_range, List.length_singleton, List.length_map]
      omega
    have hws_len : ws.length = c := by rw [hws_map, List.length_map, hidxs_len]
    have hws_pw : ws.Pairwise (fun a b => wordLexLt a b = true) := by
      rw [hws_map, List.pairwise_map]
      have haux : ∀ ks : List Nat, (∀ k ∈ ks, k < sl.length) → ks.Pairwise (· < ·) →
          ks.Pairwise (fun a b => wordLexLt (sl.getD a []) (sl.getD b []) = true) := by
        intro ks hks hp
        induction ks with
        | nil => exact List.Pairwise.nil
        | cons k ks ih =>
            have hk := hks k (List.mem_cons_self ..)
            have hp' := List.pairwise_cons.mp hp
            refine List.pairwise_cons.mpr ⟨fun m hm => ?_,
              ih (fun m hm => hks m (List.mem_cons_of_mem _ hm)) hp'.2⟩
            have hmL := hks m (List.mem_cons_of_mem _ hm)
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
              List.getElem?_eq_getElem hmL, Option.getD_some]
            exact pairwise_lexLt_getElem_lt (sliceOf_pairwise_lexLt S n) hk hmL (hp'.1 m hm)
      exact haux idxs hidxs_lt hidxs_sorted
    have hws_mem : ∀ w ∈ ws, w.length = n ∧ S w = true := by
      intro w hw
      rw [hws_map] at hw
      rcases List.mem_map.mp hw with ⟨k, hk, rfl⟩
      have hkL := hidxs_lt k hk
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL, Option.getD_some]
      exact (mem_sliceOf_iff S n _).mp (List.getElem_mem hkL)
    have hget_i : ws[i]? = sl[idx]? := by
      have hi_idxs : i < idxs.length := by omega
      have hidxs_i : idxs[i] = idx := by
        have hi_lt : i < (List.range i ++ [idx]).length := by simp
        simp only [idxs]
        rw [List.getElem_append_left hi_lt]
        rw [List.getElem_append_right (by simp)]
        simp
      rw [hws_map, List.getElem?_map, List.getElem?_eq_getElem hi_idxs, hidxs_i]
      simp only [Option.map_some, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem hidxL]; rfl
    refine ⟨ws, hws_len, hws_pw, hws_mem, hic, ?_⟩
    rw [hget_i]; exact hbit
  · rintro ⟨ws, hlen, hp, hmem, hic, hbit⟩
    let sl := sliceOf S n
    have hsub : ∀ w ∈ ws, w ∈ sl := fun w hw => (mem_sliceOf_iff S n w).mpr (hmem w hw)
    have hcL : c ≤ sl.length := by
      rw [← hlen]; exact nodup_length_le_census (pairwise_lexLt_nodup hp) hmem
    refine ⟨⟨hcL, hic⟩, ?_⟩
    have hi_ws : i < ws.length := by omega
    let idx := sl.idxOf ws[i]
    have hidxL : idx < sl.length := List.idxOf_lt_length_iff.mpr (hsub _ (List.getElem_mem hi_ws))
    have hwin := strictMono_index_window
      (f := fun k => if hk : k < ws.length then sl.idxOf ws[k] else 0)
      (c := c) (L := sl.length)
      (fun a b hab hbc => by
        have ha : a < ws.length := by omega
        have hb : b < ws.length := by omega
        simp only [ha, hb, ↓reduceDIte]
        exact pairwise_lexLt_idxOf_strictMono hp (sliceOf_pairwise_lexLt S n) hsub ha hb hab)
      (fun a ha => by
        have ha' : a < ws.length := by omega
        simp only [ha', ↓reduceDIte]
        exact List.idxOf_lt_length_iff.mpr (hsub _ (List.getElem_mem ha')))
      hic
    simp only [hi_ws, ↓reduceDIte] at hwin
    refine ⟨idx, hidxL, hwin, ?_⟩
    rw [List.getElem?_eq_getElem hidxL, List.getElem_idxOf hidxL]
    simpa [List.getElem?_eq_getElem hi_ws] using hbit

/-- **Exact-Census Bit Recovery:** when `c = census S n`, `tallyBitLang S (1^(natPair4 n c i j))`
returns `true` iff `i < c` and bit `j` of the `i`-th lexicographically smallest string in
`S ∩ {0,1}^n` is `true`. -/
theorem tallyBitLang_exact_census (S : Word → Bool) (n i j : Nat) :
    tallyBitLang S (List.replicate (natPair4 n (census S n) i j) true) = true ↔
      i < census S n ∧ (let sl := sliceOf S n; sl[i]?.bind fun w => w[j]?) = some true := by
  rw [tallyBitLang_iff_exists_witness]
  constructor
  · rintro ⟨ws, hlen, hp, hmem, hic, hbit⟩
    have heq := strictlyIncreasing_exact_eq_sliceOf hlen hp hmem
    subst heq
    exact ⟨hic, hbit⟩
  · rintro ⟨hic, hbit⟩
    exact ⟨sliceOf S n, rfl, sliceOf_pairwise_lexLt S n,
      fun w hw => (mem_sliceOf_iff S n w).mp hw, hic, hbit⟩

/-! ## Section 5: Executable Bit-by-Bit Sparse Slice Reconstruction -/

/-- Find the exact census `c ≤ cap` by querying the tally census oracle `cOracle` on
`1^(natPair2 n k)` for `k = 0, ..., cap`. -/
def findCensusExec (cOracle : Word → Bool) (n cap : Nat) : Nat :=
  (List.range (cap + 1)).foldl
    (fun acc k => if cOracle (List.replicate (natPair2 n k) true) then k else acc) 0

/-- Exactness of `findCensusExec` when `census S n ≤ cap`. -/
theorem findCensusExec_eq_census (S : Word → Bool) (n cap : Nat) (hcap : census S n ≤ cap) :
    findCensusExec (censusLang S) n cap = census S n := by
  have haux : ∀ m : Nat,
      (List.range m).foldl
        (fun acc k => if censusLang S (List.replicate (natPair2 n k) true) then k else acc) 0 =
        min (m - 1) (census S n) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        cases hc : censusLang S (List.replicate (natPair2 n k) true) with
        | true =>
            have hk : k ≤ census S n := (censusLang_mem_iff S n k).mp hc
            simp only [↓reduceIte]
            omega
        | false =>
            have hk : ¬(k ≤ census S n) := by
              intro hle; have := (censusLang_mem_iff S n k).mpr hle; rw [hc] at this; cases this
            simp only [Bool.false_eq_true, ↓reduceIte]
            omega
  unfold findCensusExec
  rw [haux (cap + 1)]
  omega

/-- Reconstruct the `i`-th string of length `n` bit-by-bit using `bOracle` at census `c`. -/
def reconstructWordExec (bOracle : Word → Bool) (n c i : Nat) : Word :=
  (List.range n).map fun j => bOracle (List.replicate (natPair4 n c i j) true)

/-- Reconstruct the entire sorted length-`n` slice `S ∩ {0,1}^n` using `cOracle` and `bOracle`. -/
def reconstructSliceExec (cOracle bOracle : Word → Bool) (n cap : Nat) : List Word :=
  let c := findCensusExec cOracle n cap
  (List.range c).map fun i => reconstructWordExec bOracle n c i

/-- **Exact Bit-by-Bit Slice Reconstruction (`reconstructSliceExec_eq_sliceOf`):**
Given `censusLang S`, `tallyBitLang S`, and any upper bound `cap ≥ census S n`,
`reconstructSliceExec` recovers `sliceOf S n` verbatim. -/
theorem reconstructSliceExec_eq_sliceOf (S : Word → Bool) (n cap : Nat) (hcap : census S n ≤ cap) :
    reconstructSliceExec (censusLang S) (tallyBitLang S) n cap = sliceOf S n := by
  unfold reconstructSliceExec
  rw [findCensusExec_eq_census S n cap hcap]
  let sl := sliceOf S n
  change (List.range (census S n)).map (fun i => reconstructWordExec (tallyBitLang S) n (census S n) i) = sl
  refine List.ext_getElem (by simp [census, sl]) fun i hi1 hi2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  have hi_sl : i < sl.length := hi2
  let w := sl[i]
  have hw_len : w.length = n :=
    ((mem_sliceOf_iff S n w).mp (List.getElem_mem hi_sl)).1
  refine List.ext_getElem
    (by simp only [reconstructWordExec, List.length_map, List.length_range]; exact hw_len.symm)
    fun j hj1 hj2 => ?_
  simp only [reconstructWordExec, List.getElem_map, List.getElem_range]
  have hbit := tallyBitLang_exact_census S n i j
  dsimp only at hbit
  change tallyBitLang S (List.replicate (natPair4 n (census S n) i j) true) = true ↔
    i < sl.length ∧ (sl[i]?.bind fun u => u[j]?) = some true at hbit
  rw [List.getElem?_eq_getElem hi_sl, Option.bind_some, List.getElem?_eq_getElem hj2] at hbit
  cases hb : w[j] with
  | true =>
      exact hbit.mpr ⟨hi_sl, by simp [w, hb]⟩
  | false =>
      cases ht : tallyBitLang S (List.replicate (natPair4 n (census S n) i j) true) with
      | false => rfl
      | true =>
          have ⟨_, hEq⟩ := hbit.mp ht
          change some w[j] = some true at hEq
          simp [hb] at hEq

end PNP.HIS85SparseCensusPrefixCore

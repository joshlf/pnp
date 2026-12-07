/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hartmanis83TimeBoundedKolmCore
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

/-!
# Sparse Sets, P-Printability, and `K^t` Decidability vs. Unbounded `K` Undecidability (Hartmanis 1983)

This module proves Flagship Theorems 1 and 2 of Juris Hartmanis,
*"Generalized Kolmogorov complexity and the structure of feasible computations"*,
*24th Annual Symposium on Foundations of Computer Science (FOCS '83)*, pp. 439–445 (1983),
`doi:10.1109/sfcs.1983.21`, directly over the concrete clocked word machine `HProg` and universal
machine `evalU` constructed in `PNP.Hartmanis83TimeBoundedKolmCore`.

## Main Contents

1. **Concrete Complexity & Density Classes (Section 1):**
   - `IsSparse S`: polynomial census bound `|S ∩ {0,1}^n| ≤ c * n^d + c` (proved equivalent to
     `Finset.card` filtering via `isSparse_iff_finset_card`).
   - `IsTally S`: every word in `S` is a unary string `1^n`.
   - `InP S`: concrete `HProg` decider `D` running in `c * |x|^d + c` steps.
   - `IsPPrintable S`: concrete `HProg` enumerator `E` running on `1^n` in `c * n^d + c` steps
     and printing an encoded duplicate-free list `L` of all elements of `S ∩ {0,1}^n`.
2. **Flagship Theorem 1 — Hartmanis's Sparse & P-Printable Characterization (Section 2):**
   - **Forward Inclusion (`pPrintable_subset_K_log_poly`, `tally_subset_K_log_poly`):**
     every P-printable set `S` (and every tally set `T`) satisfies
     `S ⊆ K[c * log₂(n + 1) + c, n^c + c]` by compressing `x ∈ S ∩ {0,1}^n` to its `(n, rank)`
     index of `O(log n)` bits and decompressing via the concrete program `pPrintableDecomp E`.
   - **Unconditional Converse Sparsity (`subset_K_log_poly_is_sparse`,
     `subset_KLen_log_poly_is_sparse`):** for ANY time bound `g : ℕ → ℕ` (not even computable),
     `S ⊆ K[c * log₂(n + 1) + c, g(n)]` forces `IsSparse S`.
   - **Exact P-Printable Equivalence (`inP_and_K_log_poly_iff_pPrintable`):**
     `IsPPrintable S ↔ InP S ∧ ∃ c, S ⊆ K[c * log₂(n + 1) + c, n^c + c]`, proved in the reverse
     direction by constructing the concrete polynomial-time enumerator `pPrintableEnum D c`
     that exhaustively simulates all `≤ 2^(c * log₂(n + 1) + c + 1) - 1 = poly(n)` seeds on
     `evalU`, filters by length `n` and `D`, and deduplicates.
3. **Flagship Theorem 2 — Decidability of `K^t` vs. Undecidability of Unbounded `K` (Section 3):**
   - **Constructive Decidability of `K^t` (`decideKBounded_iff`, `hprog_decides_KBounded`):**
     for every time budget `t`, `decideKBounded x k t = true ↔ HasTimeBoundedK x k t`, and for
     every `HProg`-computable time bound `t : ℕ → ℕ`, an explicit total `HProg` machine decides
     `HasTimeBoundedK x k (t |x|)`.
   - **Unconditional Undecidability of Unbounded `K` (`unbounded_K_undecidable`):**
     Berry's-paradox diagonalization via `Nat.Partrec.Code.exists_code` proves that no
     Mathlib-`Computable` function `f : Word × ℕ → Bool` decides `HasK x k`, contrasted directly
     with `decideKBounded_iff` in `hartmanis83_decidable_Kt_vs_undecidable_K`.

## Scope Disclosure

- `InP` and `IsPPrintable` are defined concretely using finite-syntax `HProg` programs with
  explicit polynomial step bounds; no vacuous wrappers are used.
- `unbounded_K_undecidable` rules out every `Computable` predicate in Mathlib's full
  partial-recursive model via `HProg.partrec`.
-/

set_option autoImplicit false

namespace PNP.Hartmanis83SparseKolmCompressCore

open PNP.Hartmanis83TimeBoundedKolmCore

/-! ## Section 1: Concrete Sparse Sets, Tally Sets, `InP`, and `IsPPrintable` -/

/-- A language `S : Set Word` is **sparse** if at every length `n`, every duplicate-free list of
elements of `S ∩ {0,1}^n` has length at most `c * n^d + c` for fixed constants `c, d : ℕ`. -/
def IsSparse (S : Set Word) : Prop :=
  ∃ c d : ℕ, ∀ n : ℕ, ∀ L : List Word,
    L.Nodup → (∀ x ∈ L, x ∈ S ∧ x.length = n) → L.length ≤ c * n ^ d + c

/-- Classical `Finset.card` characterization of `IsSparse`:
`IsSparse S ↔ ∃ c d, ∀ n, |{x ∈ {0,1}^n | x ∈ S}| ≤ c * n^d + c`. -/
theorem isSparse_iff_finset_card (S : Set Word) :
    IsSparse S ↔
      ∃ c d : ℕ, ∀ n : ℕ,
        (@Finset.filter Word (· ∈ S) (Classical.decPred _) (allWordsOfLen n).toFinset).card ≤
          c * n ^ d + c := by
  constructor
  · rintro ⟨c, d, hS⟩
    refine ⟨c, d, fun n => ?_⟩
    let L := (allWordsOfLen n).filter (fun x => @decide (x ∈ S) (Classical.decPred _ x))
    have hnd : L.Nodup := List.Nodup.filter _ (allWordsOfLen_nodup n)
    have hmem : ∀ x ∈ L, x ∈ S ∧ x.length = n := by
      intro x hx
      rw [List.mem_filter, mem_allWordsOfLen_iff] at hx
      exact ⟨@of_decide_eq_true (x ∈ S) (Classical.decPred _ x) hx.2, hx.1⟩
    have hlen := hS n L hnd hmem
    have hcard :
        (@Finset.filter Word (· ∈ S) (Classical.decPred _) (allWordsOfLen n).toFinset).card =
        L.length := by
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext x
      rw [@Finset.mem_filter Word (· ∈ S) (Classical.decPred _) (allWordsOfLen n).toFinset]
      simp [L]
    rw [hcard]
    exact hlen
  · rintro ⟨c, d, hC⟩
    refine ⟨c, d, fun n L hnd hmem => ?_⟩
    have hsub : L.toFinset ⊆
        @Finset.filter Word (· ∈ S) (Classical.decPred _) (allWordsOfLen n).toFinset := by
      intro x hx
      have hxL : x ∈ L := List.mem_toFinset.mp hx
      obtain ⟨hxS, hxlen⟩ := hmem x hxL
      rw [@Finset.mem_filter Word (· ∈ S) (Classical.decPred _) (allWordsOfLen n).toFinset,
        List.mem_toFinset, mem_allWordsOfLen_iff]
      exact ⟨hxlen, hxS⟩
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at hle
    exact Nat.le_trans hle (hC n)

/-- A language `S : Set Word` is a **tally set** if every word in `S` consists solely of `true`
bits (`1^n`). -/
def IsTally (S : Set Word) : Prop :=
  ∀ x ∈ S, x = List.replicate x.length true

/-- Concrete polynomial-time decidability (`InP S`): there exists an executable `HProg` decider
`D` halting within `c * |x|^d + c` steps whose output is non-empty iff `x ∈ S`. -/
def InP (S : Set Word) : Prop :=
  ∃ (D : HProg) (c d : ℕ), ∀ x : Word, ∃ out rem,
    runHProg (c * x.length ^ d + c) D x [] = some (out, rem) ∧ (out.isEmpty = false ↔ x ∈ S)

/-- Concrete polynomial-time printability (`IsPPrintable S`): there exists an executable `HProg`
enumerator `E` halting on `1^n` within `c * n^d + c` steps and outputting `encodeWordList L` for
some duplicate-free list `L` containing exactly `S ∩ {0,1}^n`. -/
def IsPPrintable (S : Set Word) : Prop :=
  ∃ (E : HProg) (c d : ℕ), ∀ n : ℕ, ∃ out rem L,
    runHProg (c * n ^ d + c) E (List.replicate n true) [] = some (out, rem) ∧
    decodeWordList out = some L ∧
    L.Nodup ∧
    ∀ x : Word, x ∈ L ↔ x ∈ S ∧ x.length = n

/-! ### Elementary Polynomial and Logarithmic Growth Lemmas -/

/-- Elementary linear-vs-exponential bound: `t + 1 ≤ 2 ^ t` for all `t : ℕ`. -/
theorem succ_le_two_pow (t : ℕ) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => decide
  | succ k ih =>
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- Exponent monotonicity with `+ 1` guard covering the `0^0 = 1` corner case. -/
theorem pow_le_pow_add_one {n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) : n ^ d₁ ≤ n ^ d₂ + 1 := by
  cases n with
  | zero => cases d₁ <;> simp
  | succ m =>
      have hpos : 0 < m + 1 := by omega
      have h := Nat.pow_le_pow_right hpos hd
      omega

/-- Every polynomial `a * n^d + a` is dominated everywhere by `n^c + c` for a single exponent `c`. -/
theorem poly_le_pow_add (a d : ℕ) : ∃ c : ℕ, ∀ n : ℕ, a * n ^ d + a ≤ n ^ c + c := by
  refine ⟨d + 2 * a + 2, fun n => ?_⟩
  cases n with
  | zero =>
      rw [Nat.zero_pow (by omega : 0 < d + 2 * a + 2)]
      cases d with
      | zero => simp; omega
      | succ d' => simp; omega
  | succ m =>
      cases m with
      | zero => simp; omega
      | succ k =>
          have hge2 : 2 ≤ k + 2 := by omega
          have hpow1 : 2 * a ≤ 2 ^ (2 * a + 2) :=
            Nat.le_trans (by omega) (succ_le_two_pow (2 * a + 2))
          have hpow2 : 2 ^ (2 * a + 2) ≤ (k + 2) ^ (2 * a + 2) :=
            Nat.pow_le_pow_left hge2 _
          have h1 : a * (k + 2) ^ d + a ≤ (2 * a) * (k + 2) ^ d := by
            have hpos : 1 ≤ (k + 2) ^ d := Nat.one_le_pow d (k + 2) (by omega)
            have ha : a ≤ a * (k + 2) ^ d := by simpa using Nat.mul_le_mul_left a hpos
            have h2a : (2 * a) * (k + 2) ^ d = a * (k + 2) ^ d + a * (k + 2) ^ d := by
              rw [Nat.two_mul, Nat.add_mul]
            omega
          have h2 : (2 * a) * (k + 2) ^ d ≤ (k + 2) ^ (2 * a + 2) * (k + 2) ^ d :=
            Nat.mul_le_mul_right _ (Nat.le_trans hpow1 hpow2)
          have h3 : (k + 2) ^ (2 * a + 2) * (k + 2) ^ d = (k + 2) ^ (d + 2 * a + 2) := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [h3] at h2
          exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_add_right _ _))

/-- Power-of-two bound for logarithmic multiples:
`2 ^ (c * Nat.log 2 (n + 1) + c₀) ≤ 2 ^ c₀ * (n + 1) ^ c`. -/
theorem two_pow_mul_log_le (c c₀ n : ℕ) :
    2 ^ (c * Nat.log 2 (n + 1) + c₀) ≤ 2 ^ c₀ * (n + 1) ^ c := by
  rw [Nat.pow_add, Nat.mul_comm c (Nat.log 2 (n + 1)), Nat.pow_mul, Nat.mul_comm _ (2 ^ c₀)]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.pow_log_le_self 2 (by omega : n + 1 ≠ 0)

/-- Shifting `(n + 1)^c` into standard polynomial form `2^c * n^c + 2^c`. -/
theorem succ_pow_le_poly (c n : ℕ) : (n + 1) ^ c ≤ 2 ^ c * n ^ c + 2 ^ c := by
  cases n with
  | zero =>
      simp only [Nat.zero_add, one_pow]
      have hpos : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      omega
  | succ m =>
      have hle : (m + 1) + 1 ≤ 2 * (m + 1) := by omega
      have hpow : ((m + 1) + 1) ^ c ≤ (2 * (m + 1)) ^ c := Nat.pow_le_pow_left hle c
      rw [Nat.mul_pow] at hpow
      exact Nat.le_trans hpow (Nat.le_add_right _ _)

/-- Logarithmic upper bound on polynomials:
`Nat.log 2 (a * n^d + a + 1) ≤ d * Nat.log 2 (n + 1) + d + Nat.log 2 (2 * a + 1) + 1`. -/
theorem log_poly_le (a d n : ℕ) :
    Nat.log 2 (a * n ^ d + a + 1) ≤ d * Nat.log 2 (n + 1) + d + Nat.log 2 (2 * a + 1) + 1 := by
  have h1 : a * n ^ d + a + 1 ≤ (2 * a + 1) * (n + 1) ^ d := by
    have hpow : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (by omega : n ≤ n + 1) d
    have hpos : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    have ha : a * n ^ d ≤ a * (n + 1) ^ d := Nat.mul_le_mul_left a hpow
    have hb : a + 1 ≤ (a + 1) * (n + 1) ^ d := by
      simpa using Nat.mul_le_mul_left (a + 1) hpos
    have hsum : (2 * a + 1) * (n + 1) ^ d = a * (n + 1) ^ d + (a + 1) * (n + 1) ^ d := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hlt1 : 2 * a + 1 < 2 ^ (Nat.log 2 (2 * a + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * a + 1)
  have hlt2 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)
  have hpow2 : (n + 1) ^ d ≤ (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d :=
    Nat.pow_le_pow_left (Nat.le_of_lt hlt2) d
  have hprod : (2 * a + 1) * (n + 1) ^ d <
      2 ^ (Nat.log 2 (2 * a + 1) + 1) * (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d := by
    have hpos : 0 < (n + 1) ^ d := Nat.pow_pos (Nat.succ_pos n)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt1 hpos)
      (Nat.mul_le_mul_left _ hpow2)
  have hexp : 2 ^ (Nat.log 2 (2 * a + 1) + 1) * (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d =
      2 ^ (d * Nat.log 2 (n + 1) + d + Nat.log 2 (2 * a + 1) + 1) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (Nat.log 2 (n + 1)) d]
    omega
  have hlt : a * n ^ d + a + 1 <
      2 ^ (d * Nat.log 2 (n + 1) + d + Nat.log 2 (2 * a + 1) + 1) := by
    rw [← hexp]; exact Nat.lt_of_le_of_lt h1 hprod
  have hlog := Nat.log_lt_of_lt_pow (by omega : a * n ^ d + a + 1 ≠ 0) hlt
  omega

/-- Exponential dominates linear: `2 * C + 2 ≤ 2 ^ (C + 2)` for every `C : ℕ`. -/
theorem two_mul_add_two_le_two_pow (C : ℕ) : 2 * C + 2 ≤ 2 ^ (C + 2) := by
  induction C with
  | zero => decide
  | succ C ih =>
      have hpow : 2 ^ (C + 1 + 2) = 2 * 2 ^ (C + 2) := by
        rw [show C + 1 + 2 = (C + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega

/-- Helper: `Nat.log 2 (n + 1) ≤ n`. -/
theorem log2_succ_le_self (n : ℕ) : Nat.log 2 (n + 1) ≤ n := by
  have hlt : n + 1 < 2 ^ (n + 1) := by
    have h1 := succ_le_two_pow n
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  have h := Nat.log_lt_of_lt_pow (by omega : n + 1 ≠ 0) hlt
  omega

/-! ## Section 2: Flagship Theorem 1 — Hartmanis's Sparse & P-Printable Characterization -/

/-- Concrete `HProg` decompressor for a P-printable enumerator `E`:
given `pairWords (natToWord n) (natToWord r)`, constructs `1^n`, runs `E(1^n)` to produce the
encoded list `L` of `S ∩ {0,1}^n`, and indexes `L[r]?`. -/
def pPrintableDecomp (E : HProg) : HProg :=
  .comp (.pair (.comp (.comp .fst (.op .unaryOfNat)) E) .snd) (.op .listNth)

/-- **Hartmanis (1983) Forward Inclusion (`pPrintable_subset_K_log_poly`):**
Every P-printable set `S` is contained in `K[c * log₂(n + 1) + c, n^c + c]` for an explicit
constant `c : ℕ`: each `x ∈ S ∩ {0,1}^n` is compressed to its `O(log n)`-bit `(n, rank)` seed
and decompressed in polynomial time via `pPrintableDecomp E`. -/
theorem pPrintable_subset_K_log_poly {S : Set Word} (hP : IsPPrintable S) :
    ∃ c : ℕ, S ⊆ KClass (fun n => c * Nat.log 2 (n + 1) + c) (fun n => n ^ c + c) := by
  rcases hP with ⟨E, a, d, hE⟩
  let M : ClockedMachine := ⟨pPrintableDecomp E⟩
  let cM := simConst M
  -- Build a single polynomial envelope covering decompression + universal simulation overhead.
  let A : ℕ := 16 * a + 40
  let D : ℕ := d + 1
  obtain ⟨cT, hcT⟩ := poly_le_pow_add (cM * A + cM) D
  let cL : ℕ := d + 2 + Nat.log 2 (2 * a + 1) + 4 + cM
  refine ⟨max cL (cT + 1), fun x hxS => ?_⟩
  let n := x.length
  obtain ⟨out, remE, L, hrunE, hdec, _, hmemL⟩ := hE n
  have hxL : x ∈ L := (hmemL x).mpr ⟨hxS, rfl⟩
  obtain ⟨r, hrlt, hrget⟩ := List.getElem_of_mem hxL
  have hLlen : L.length ≤ out.length := decodeWordList_length_le hdec
  have houtLen : out.length ≤ a * n ^ d + a := runHProg_output_length_le_steps hrunE
  have hrle : r ≤ a * n ^ d + a := by omega
  let nW := natToWord n
  let rW := natToWord r
  let seed := pairWords nW rW
  -- Step-by-step execution of `pPrintableDecomp E` on `(seed, [])`.
  have hstep1 : runHProg (seed.length + 1) .fst seed [] = some (nW, 0) := by
    have h := runHProg_fst (t := seed.length + 1) (a := nW) (b := rW) (aux := []) (Nat.le_refl _)
    rw [Nat.sub_self] at h
    exact h
  have hstep2 : runHProg (nW.length + n + 1) (.op .unaryOfNat) nW [] =
      some (List.replicate n true, 0) := by
    have hev : evalWordOp .unaryOfNat nW = some (List.replicate n true) := by
      simp [evalWordOp, nW]
    have h := runHProg_op hev (t := nW.length + (List.replicate n true).length + 1)
      (aux := []) (Nat.le_refl _)
    rw [List.length_replicate, Nat.sub_self] at h
    exact h
  have hstep12 := runHProg_comp hstep1 hstep2
  have hstep123 := runHProg_comp hstep12 hrunE
  have hstepSnd : runHProg (seed.length + 1) .snd seed [] = some (rW, 0) := by
    have h := runHProg_snd (t := seed.length + 1) (a := nW) (b := rW) (aux := []) (Nat.le_refl _)
    rw [Nat.sub_self] at h
    exact h
  have hpair := runHProg_pair hstep123 hstepSnd
  have hevNth : evalWordOp .listNth (pairWords out rW) = some x := by
    simp only [evalWordOp, unpairWords_pairWords, hdec, rW, wordToNat_natToWord]
    rw [List.getElem?_eq_getElem hrlt, hrget]
  have hstepNth : runHProg ((pairWords out rW).length + n + 1) (.op .listNth)
      (pairWords out rW) [] = some (x, 0) := by
    have h := runHProg_op hevNth (t := (pairWords out rW).length + x.length + 1)
      (aux := []) (Nat.le_refl _)
    rw [Nat.sub_self] at h
    exact h
  have hfull := runHProg_comp hpair hstepNth
  -- Bound the total runtime of `pPrintableDecomp E` by `A * n^D + A`.
  have hnWlen : nW.length ≤ n := by simp only [nW, natToWord_length]; exact log2_succ_le_self n
  have hrWlen : rW.length ≤ a * n ^ d + a := by
    simp only [rW, natToWord_length]
    exact Nat.le_trans (log2_succ_le_self r) hrle
  have hpow_le : n ^ d ≤ n ^ D + 1 := pow_le_pow_add_one (by dsimp only [D]; omega)
  have hn_le : n ≤ n ^ D + 1 := by
    have := pow_le_pow_add_one (n := n) (d₁ := 1) (d₂ := D) (by dsimp only [D]; omega)
    simpa using this
  have hseedLen_lin : seed.length ≤ 2 * n + 2 + (a * n ^ d + a) := by
    simp only [seed, pairWords_length]; omega
  have hpairLen_lin : (pairWords out rW).length ≤ 3 * (a * n ^ d + a) + 2 := by
    simp only [pairWords_length]; omega
  have ht_le :
      ((seed.length + 1 + (nW.length + n + 1) + 1 + (a * n ^ d + a) + 1) +
        (seed.length + 1) + out.length + 3) +
      ((pairWords out rW).length + n + 1) + 1 ≤ A * n ^ D + A := by
    have had : a * n ^ d ≤ a * n ^ D + a := by
      have h1 := Nat.mul_le_mul_left a hpow_le
      rw [Nat.mul_add, Nat.mul_one] at h1
      exact h1
    have hAexp : A * n ^ D = 16 * (a * n ^ D) + 40 * n ^ D := by
      dsimp only [A]; rw [Nat.add_mul, Nat.mul_assoc]
    dsimp only [A] at hAexp ⊢
    omega
  obtain ⟨remFinal, hrunM⟩ := runHProg_mono ht_le hfull
  have hM : HasMachineTimeBoundedK M [] x seed.length (A * n ^ D + A) :=
    ⟨seed, Nat.le_refl _, by dsimp only [ClockedMachine.eval, M, pPrintableDecomp]; rw [hrunM]; rfl⟩
  have hU := timeBounded_invariance M hM
  -- Bound the seed length logarithmically and the universal time bound by `n^c + c`.
  have hseedLog : seed.length + cM ≤ max cL (cT + 1) * Nat.log 2 (n + 1) + max cL (cT + 1) := by
    have hrLog : rW.length ≤ d * Nat.log 2 (n + 1) + d + Nat.log 2 (2 * a + 1) + 1 := by
      simp only [rW, natToWord_length]
      have hrmono : Nat.log 2 (r + 1) ≤ Nat.log 2 (a * n ^ d + a + 1) :=
        Nat.log_mono_right (by omega)
      exact Nat.le_trans hrmono (log_poly_le a d n)
    have hbase : seed.length + cM ≤ cL * Nat.log 2 (n + 1) + cL := by
      simp only [seed, pairWords_length, nW, natToWord_length]
      have hmul : (d + 2) * Nat.log 2 (n + 1) ≤ cL * Nat.log 2 (n + 1) :=
        Nat.mul_le_mul_right _ (by dsimp only [cL]; omega)
      have hlin : 2 * Nat.log 2 (n + 1) + d * Nat.log 2 (n + 1) = (d + 2) * Nat.log 2 (n + 1) := by
        rw [Nat.add_mul]; omega
      dsimp only [cL] at hmul ⊢
      omega
    have hmax : cL ≤ max cL (cT + 1) := le_max_left _ _
    have hmul2 : cL * Nat.log 2 (n + 1) ≤ max cL (cT + 1) * Nat.log 2 (n + 1) :=
      Nat.mul_le_mul_right _ hmax
    omega
  have htimeU : cM * (A * n ^ D + A) + cM ≤ n ^ max cL (cT + 1) + max cL (cT + 1) := by
    have h1 : cM * (A * n ^ D + A) + cM = (cM * A) * n ^ D + (cM * A + cM) := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have h2 : cM * (A * n ^ D + A) + cM ≤ (cM * A + cM) * n ^ D + (cM * A + cM) := by
      rw [h1]
      have : cM * A * n ^ D ≤ (cM * A + cM) * n ^ D := Nat.mul_le_mul_right _ (by omega)
      omega
    have h3 := Nat.le_trans h2 (hcT n)
    have hpowM : n ^ cT ≤ n ^ max cL (cT + 1) + 1 :=
      pow_le_pow_add_one (Nat.le_trans (Nat.le_succ cT) (le_max_right _ _))
    have hmax : cT + 1 ≤ max cL (cT + 1) := le_max_right _ _
    omega
  exact hasTimeBoundedK_mono hseedLog htimeU hU

/-- **Hartmanis (1983) Tally Inclusion (`tally_subset_K_log_poly`):**
Every tally set `T` (regardless of decidability) lies inside `K[c * log₂(n + 1) + c, n^c + c]`. -/
theorem tally_subset_K_log_poly {T : Set Word} (hT : IsTally T) :
    ∃ c : ℕ, T ⊆ KClass (fun n => c * Nat.log 2 (n + 1) + c) (fun n => n ^ c + c) := by
  let M : ClockedMachine := ⟨.op .unaryOfNat⟩
  let cM := simConst M
  obtain ⟨cT, hcT⟩ := poly_le_pow_add (cM * 2 + cM) 1
  let c := max (cM + 2) (cT + 1)
  refine ⟨c, fun x hxT => ?_⟩
  let n := x.length
  have hxEq : x = List.replicate n true := hT x hxT
  let nW := natToWord n
  have hev : evalWordOp .unaryOfNat nW = some x := by
    simp [evalWordOp, nW, hxEq]
  have hrun : runHProg (nW.length + n + 1) (.op .unaryOfNat) nW [] = some (x, 0) := by
    have h := runHProg_op hev (t := nW.length + x.length + 1) (aux := []) (Nat.le_refl _)
    simpa [n] using h
  have hnW : nW.length ≤ n := by simp only [nW, natToWord_length]; exact log2_succ_le_self n
  have hle : nW.length + n + 1 ≤ 2 * n + 2 := by omega
  obtain ⟨rem, hrun2⟩ := runHProg_mono hle hrun
  have hM : HasMachineTimeBoundedK M [] x nW.length (2 * n + 2) :=
    ⟨nW, Nat.le_refl _, by rw [ClockedMachine.eval, hrun2]; rfl⟩
  have hU := timeBounded_invariance M hM
  have hlenU : nW.length + cM ≤ c * Nat.log 2 (n + 1) + c := by
    simp only [nW, natToWord_length]
    have hc1 : 1 ≤ c := by omega
    have hmul : 1 * Nat.log 2 (n + 1) ≤ c * Nat.log 2 (n + 1) := Nat.mul_le_mul_right _ hc1
    omega
  have htimeU : cM * (2 * n + 2) + cM ≤ n ^ c + c := by
    have h1 : cM * (2 * n + 2) + cM ≤ (cM * 2 + cM) * n ^ 1 + (cM * 2 + cM) := by
      simp only [Nat.pow_one]
      rw [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc]
      omega
    have h2 := Nat.le_trans h1 (hcT n)
    have hpow : n ^ cT ≤ n ^ c + 1 := pow_le_pow_add_one (by dsimp only [c]; omega)
    dsimp only [c] at hpow ⊢
    omega
  exact hasTimeBoundedK_mono hlenU htimeU hU

/-- **Hartmanis (1983) Unconditional Sparsity Converse (`subset_K_log_poly_is_sparse`):**
EVERY language `S ⊆ K[c * log₂(n + 1) + c, g(n)]`—for ANY time bound `g : ℕ → ℕ` whatsoever—is
unconditionally sparse (`|S ∩ {0,1}^n| ≤ C * n^c + C`). -/
theorem subset_K_log_poly_is_sparse {S : Set Word} {c : ℕ} {g : ℕ → ℕ}
    (hsub : S ⊆ KClass (fun n => c * Nat.log 2 (n + 1) + c) g) :
    IsSparse S := by
  refine ⟨2 ^ (c + 1) * 2 ^ c, c, fun n L hnd hmem => ?_⟩
  have hcomp : ∀ x ∈ L, ∃ p : Word, p.length < c * Nat.log 2 (n + 1) + c + 1 ∧
      ∃ t, evalU t p [] = some x := by
    intro x hx
    obtain ⟨hxS, hxlen⟩ := hmem x hx
    obtain ⟨p, hplen, hev⟩ := hsub hxS
    dsimp only at hplen
    rw [hxlen] at hplen hev
    exact ⟨p, by omega, g n, hev⟩
  have hle := unbounded_compressible_nodup_le [] (c * Nat.log 2 (n + 1) + c + 1) L hnd hcomp
  have hpow1 := two_pow_mul_log_le c (c + 1) n
  have hpow2 := succ_pow_le_poly c n
  have hmul : 2 ^ (c + 1) * (n + 1) ^ c ≤ 2 ^ (c + 1) * (2 ^ c * n ^ c + 2 ^ c) :=
    Nat.mul_le_mul_left _ hpow2
  rw [Nat.mul_add, ← Nat.mul_assoc] at hmul
  exact Nat.le_trans hle (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hpow1 hmul))

/-- Length-conditional variant of the sparsity converse:
`S ⊆ KLenClass (fun n => c * log₂(n + 1) + c) g` also forces `IsSparse S` for any `g`. -/
theorem subset_KLen_log_poly_is_sparse {S : Set Word} {c : ℕ} {g : ℕ → ℕ}
    (hsub : S ⊆ KLenClass (fun n => c * Nat.log 2 (n + 1) + c) g) :
    IsSparse S := by
  refine ⟨2 ^ (c + 1) * 2 ^ c, c, fun n L hnd hmem => ?_⟩
  have hcomp : ∀ x ∈ L, ∃ p : Word, p.length < c * Nat.log 2 (n + 1) + c + 1 ∧
      ∃ t, evalU t p (List.replicate n true) = some x := by
    intro x hx
    obtain ⟨hxS, hxlen⟩ := hmem x hx
    obtain ⟨p, hplen, hev⟩ := hsub hxS
    dsimp only at hplen
    rw [hxlen] at hplen hev
    exact ⟨p, by omega, g n, hev⟩
  have hle := unbounded_compressible_nodup_le (List.replicate n true)
    (c * Nat.log 2 (n + 1) + c + 1) L hnd hcomp
  have hpow1 := two_pow_mul_log_le c (c + 1) n
  have hpow2 := succ_pow_le_poly c n
  have hmul : 2 ^ (c + 1) * (n + 1) ^ c ≤ 2 ^ (c + 1) * (2 ^ c * n ^ c + 2 ^ c) :=
    Nat.mul_le_mul_left _ hpow2
  rw [Nat.mul_add, ← Nat.mul_assoc] at hmul
  exact Nat.le_trans hle (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hpow1 hmul))

/-- Concrete `HProg` polynomial-time decider derived from a P-printable enumerator `E`:
on input `x`, runs `E(1^|x|)` and tests list membership `x ∈ L`. -/
def pPrintableDecider (E : HProg) : HProg :=
  .comp (.pair .copy (.comp (.comp (.op .len) (.op .unaryOfNat)) E)) (.op .listMem)

/-- Every P-printable set lies in `InP`. -/
theorem pPrintable_inP {S : Set Word} (hP : IsPPrintable S) : InP S := by
  rcases hP with ⟨E, a, d, hE⟩
  refine ⟨pPrintableDecider E, 6 * a + 32, d + 1, fun x => ?_⟩
  let n := x.length
  obtain ⟨out, remE, L, hrunE, hdec, _, hmemL⟩ := hE n
  have houtLen : out.length ≤ a * n ^ d + a := runHProg_output_length_le_steps hrunE
  let nW := natToWord n
  have hcopy : runHProg (n + 1) .copy x [] = some (x, 0) := by
    simpa [n] using runHProg_copy (t := x.length + 1) (inp := x) (aux := []) (Nat.le_refl _)
  have hlen : runHProg (n + nW.length + 1) (.op .len) x [] = some (nW, 0) := by
    have hev : evalWordOp .len x = some nW := rfl
    have h := runHProg_op hev (t := x.length + nW.length + 1) (aux := []) (Nat.le_refl _)
    simpa [n] using h
  have hunary : runHProg (nW.length + n + 1) (.op .unaryOfNat) nW [] =
      some (List.replicate n true, 0) := by
    have hev : evalWordOp .unaryOfNat nW = some (List.replicate n true) := by
      simp [evalWordOp, nW]
    have h := runHProg_op hev (t := nW.length + (List.replicate n true).length + 1)
      (aux := []) (Nat.le_refl _)
    simpa [List.length_replicate] using h
  have hbranch := runHProg_comp (runHProg_comp hlen hunary) hrunE
  have hpair := runHProg_pair hcopy hbranch
  let ans : Word := if x ∈ L then [true] else []
  have hevMem : evalWordOp .listMem (pairWords x out) = some ans := by
    simp [evalWordOp, hdec, ans]
  have hmemStep : runHProg ((pairWords x out).length + ans.length + 1)
      (.op .listMem) (pairWords x out) [] = some (ans, 0) := by
    simpa using runHProg_op hevMem (t := (pairWords x out).length + ans.length + 1)
      (aux := []) (Nat.le_refl _)
  have hfull := runHProg_comp hpair hmemStep
  have hnW : nW.length ≤ n := by simp only [nW, natToWord_length]; exact log2_succ_le_self n
  have hansLen : ans.length ≤ 1 := by by_cases h : x ∈ L <;> simp [ans, h]
  have hpow_le : n ^ d ≤ n ^ (d + 1) + 1 := pow_le_pow_add_one (Nat.le_succ d)
  have hn_le : n ≤ n ^ (d + 1) + 1 := by
    have := pow_le_pow_add_one (n := n) (d₁ := 1) (d₂ := d + 1) (Nat.succ_pos d)
    simpa using this
  have hpairLen : (pairWords x out).length ≤ 2 * n + 2 + (a * n ^ d + a) := by
    have hxn : x.length = n := rfl
    simp only [pairWords_length, hxn]; omega
  have htime :
      (n + 1 + (n + nW.length + 1 + (nW.length + n + 1) + 1 + (a * n ^ d + a) + 1) +
        x.length + 3) +
      ((pairWords x out).length + ans.length + 1) + 1 ≤
      (6 * a + 32) * n ^ (d + 1) + (6 * a + 32) := by
    have had : a * n ^ d ≤ a * n ^ (d + 1) + a := by
      have h1 := Nat.mul_le_mul_left a hpow_le
      rw [Nat.mul_add, Nat.mul_one] at h1
      exact h1
    have hexp : (6 * a + 32) * n ^ (d + 1) = 6 * (a * n ^ (d + 1)) + 32 * n ^ (d + 1) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hxn : x.length = n := rfl
    omega
  obtain ⟨remFinal, hrunFinal⟩ := runHProg_mono htime hfull
  refine ⟨ans, remFinal, hrunFinal, ?_⟩
  by_cases hxL : x ∈ L
  · simp [ans, hxL, (hmemL x).mp hxL]
  · have hnotS : x ∉ S := fun hxS => hxL ((hmemL x).mpr ⟨hxS, rfl⟩)
    simp [ans, hxL, hnotS]

/-! ### Concrete Polynomial-Time Enumerator for `InP S ∧ S ⊆ K[c log n, n^c]` -/

/-- `HProg` computing `natToWord (n^c + c)` from input `1^n`. -/
def polyTimeProg (c : ℕ) : HProg :=
  .comp
    (.pair
      (.comp (.pair (.op .len) (.const (natToWord c))) (.op .powNat))
      (.const (natToWord c)))
    (.op .addNat)

/-- `HProg` computing the seed count `natToWord (2 ^ (c * Nat.log 2 (n + 1) + c + 1) - 1)`
from input `1^n`. -/
def seedCountProg (c : ℕ) : HProg :=
  let logN : HProg := .comp (.op .len) (.op .log2Succ)
  let cLogN : HProg := .comp (.pair (.const (natToWord c)) logN) (.op .mulNat)
  let expW : HProg := .comp (.pair cLogN (.const (natToWord (c + 1)))) (.op .addNat)
  let pow2 : HProg := .comp (.pair (.const (natToWord 2)) expW) (.op .powNat)
  .comp (.pair pow2 (.const (natToWord 1))) (.op .subNat)

/-- Loop step program of the Hartmanis enumerator:
given `inp = pairWords p acc` and `aux = pairWords (natToWord n) (natToWord T)`,
simulates `evalU T p []` once into `optW`, then checks `|x| = n`, `D(x)` accepts (under
`aux = []`), and `x ∉ acc`, prepending `x` onto `acc` when all checks succeed. -/
def pPrintableEnumStep (D : HProg) : HProg :=
  let optX : HProg :=
    .comp (.pair .fst (.pair (.const []) (.comp .readAux .snd))) .simUniv
  let xProg : HProg := .comp .fst (.op .unwrapOpt)
  let lenOk : HProg :=
    .comp (.pair (.comp xProg (.op .len)) (.comp .readAux .fst)) (.op .eqPair)
  let inS : HProg := .comp xProg (.withAux (.const []) D)
  let memAcc : HProg := .comp (.pair xProg .snd) (.op .listMem)
  let addIfNew : HProg := .cond memAcc .snd (.comp (.pair xProg .snd) (.op .listCons))
  let checkS : HProg := .cond inS addIfNew .snd
  let checkLen : HProg := .cond lenOk checkS .snd
  let body : HProg := .cond (.comp .fst (.op .isSomeOpt)) checkLen .snd
  .comp (.pair optX .snd) body

/-- Concrete `HProg` enumerator for `S ∈ InP` with `S ⊆ K[c * log₂(n + 1) + c, n^c + c]`. -/
def pPrintableEnum (D : HProg) (c : ℕ) : HProg :=
  .withAux
    (.pair (.op .len) (polyTimeProg c))
    (.iter (seedCountProg c) (.const [false]) (pPrintableEnumStep D))

/-- Helper: running `polyTimeProg c` on `1^n` produces `natToWord (n^c + c)` in polynomial time. -/
private theorem runHProg_polyTimeProg (c n : ℕ) :
    ∃ r, runHProg ((12 * c + 24) * n + (12 * c + 48)) (polyTimeProg c)
      (List.replicate n true) [] = some (natToWord (n ^ c + c), r) := by
  let inp := List.replicate n true
  let nW := natToWord n
  let cW := natToWord c
  let pW := natToWord (n ^ c)
  let tW := natToWord (n ^ c + c)
  have hlen : runHProg (n + nW.length + 1) (.op .len) inp [] = some (nW, 0) := by
    have hev : evalWordOp .len inp = some nW := by simp [evalWordOp, inp, nW]
    have h := runHProg_op hev (t := inp.length + nW.length + 1) (aux := []) (Nat.le_refl _)
    simpa [inp] using h
  have hcW : runHProg (cW.length + 1) (.const cW) inp [] = some (cW, 0) := by
    simpa using runHProg_const (t := cW.length + 1) (w := cW) (inp := inp) (aux := []) (Nat.le_refl _)
  have hp1 := runHProg_pair hlen hcW
  have hevPow : evalWordOp .powNat (pairWords nW cW) = some pW := by
    simp [evalWordOp, nW, cW, pW]
  have hpow := runHProg_op hevPow (t := (pairWords nW cW).length + pW.length + 1)
    (aux := []) (Nat.le_refl _)
  have hpowComp := runHProg_comp hp1 hpow
  have hp2 := runHProg_pair hpowComp hcW
  have hevAdd : evalWordOp .addNat (pairWords pW cW) = some tW := by
    simp [evalWordOp, pW, cW, tW]
  have hadd := runHProg_op hevAdd (t := (pairWords pW cW).length + tW.length + 1)
    (aux := []) (Nat.le_refl _)
  have hfull := runHProg_comp hp2 hadd
  have hnW : nW.length ≤ n := by simp only [nW, natToWord_length]; exact log2_succ_le_self n
  have hcWlen : cW.length ≤ c := by simp only [cW, natToWord_length]; exact log2_succ_le_self c
  have hnc_pow : n ^ c ≤ 2 ^ (c * n) := by
    calc n ^ c ≤ (n + 1) ^ c := Nat.pow_le_pow_left (by omega : n ≤ n + 1) c
      _ ≤ (2 ^ n) ^ c := Nat.pow_le_pow_left (succ_le_two_pow n) c
      _ = 2 ^ (c * n) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hpWlen : pW.length ≤ c * n + 1 := by
    simp only [pW, natToWord_length]
    have hpow2 : 2 ^ (c * n + 2) = 4 * 2 ^ (c * n) := by
      rw [show c * n + 2 = (c * n + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ]; omega
    have hpos : 1 ≤ 2 ^ (c * n) := Nat.one_le_two_pow
    have hlt : n ^ c + 1 < 2 ^ (c * n + 2) := by omega
    have h := Nat.log_lt_of_lt_pow (by omega : n ^ c + 1 ≠ 0) hlt
    omega
  have htWlen : tW.length ≤ c * n + c + 2 := by
    simp only [tW, natToWord_length]
    have hc2 : c + 1 ≤ 2 ^ c := succ_le_two_pow c
    have ha : 2 ^ (c * n) ≤ 2 ^ (c * n + c) := Nat.pow_le_pow_right (by decide) (by omega)
    have hb : 2 ^ c ≤ 2 ^ (c * n + c) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow3 : 2 ^ (c * n + c + 3) = 8 * 2 ^ (c * n + c) := by
      rw [show c * n + c + 3 = (c * n + c + 2) + 1 by omega,
        Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
    have hlt : n ^ c + c + 1 < 2 ^ (c * n + c + 3) := by omega
    have h := Nat.log_lt_of_lt_pow (by omega : n ^ c + c + 1 ≠ 0) hlt
    omega
  refine runHProg_mono ?_ hfull
  have hexp : (12 * c + 24) * n = 12 * (c * n) + 24 * n := by rw [Nat.add_mul, Nat.mul_assoc]
  simp only [pairWords_length]
  omega

/-- Helper: running `seedCountProg c` on `1^n` produces `natToWord (2^(c * log₂(n+1) + c + 1) - 1)`
in linear time in `n`. -/
private theorem runHProg_seedCountProg (c n : ℕ) (aux : Word) :
    ∃ r, runHProg ((24 * c + 48) * n + (24 * c + 96)) (seedCountProg c)
      (List.replicate n true) aux =
      some (natToWord (2 ^ (c * Nat.log 2 (n + 1) + c + 1) - 1), r) := by
  let inp := List.replicate n true
  let nW := natToWord n
  let lN := Nat.log 2 (n + 1)
  let lW := natToWord lN
  let cW := natToWord c
  let clW := natToWord (c * lN)
  let c1W := natToWord (c + 1)
  let eVal := c * lN + (c + 1)
  let eW := natToWord eVal
  let twoW := natToWord 2
  let powVal := 2 ^ eVal
  let powW := natToWord powVal
  let oneW := natToWord 1
  let resW := natToWord (powVal - 1)
  have hlen : runHProg (n + nW.length + 1) (.op .len) inp aux = some (nW, 0) := by
    have hev : evalWordOp .len inp = some nW := by simp [evalWordOp, inp, nW]
    simpa [inp] using runHProg_op hev (t := inp.length + nW.length + 1) (aux := aux) (Nat.le_refl _)
  have hlog : runHProg (nW.length + lW.length + 1) (.op .log2Succ) nW aux = some (lW, 0) := by
    have hev : evalWordOp .log2Succ nW = some lW := by simp [evalWordOp, nW, lW, lN]
    simpa using runHProg_op hev (t := nW.length + lW.length + 1) (aux := aux) (Nat.le_refl _)
  have hlogN := runHProg_comp hlen hlog
  have hcW := runHProg_const (t := cW.length + 1) (w := cW) (inp := inp) (aux := aux) (Nat.le_refl _)
  have hpair1 := runHProg_pair hcW hlogN
  have hevMul : evalWordOp .mulNat (pairWords cW lW) = some clW := by
    simp [evalWordOp, cW, lW, clW]
  have hmul := runHProg_comp hpair1
    (runHProg_op hevMul (t := (pairWords cW lW).length + clW.length + 1) (aux := aux) (Nat.le_refl _))
  have hc1W := runHProg_const (t := c1W.length + 1) (w := c1W) (inp := inp) (aux := aux) (Nat.le_refl _)
  have hpair2 := runHProg_pair hmul hc1W
  have hevAdd : evalWordOp .addNat (pairWords clW c1W) = some eW := by
    simp [evalWordOp, clW, c1W, eW, eVal]
  have hadd := runHProg_comp hpair2
    (runHProg_op hevAdd (t := (pairWords clW c1W).length + eW.length + 1) (aux := aux) (Nat.le_refl _))
  have htwoW := runHProg_const (t := twoW.length + 1) (w := twoW) (inp := inp) (aux := aux) (Nat.le_refl _)
  have hpair3 := runHProg_pair htwoW hadd
  have hevPow : evalWordOp .powNat (pairWords twoW eW) = some powW := by
    simp [evalWordOp, twoW, eW, powW, powVal]
  have hpow := runHProg_comp hpair3
    (runHProg_op hevPow (t := (pairWords twoW eW).length + powW.length + 1) (aux := aux) (Nat.le_refl _))
  have honeW := runHProg_const (t := oneW.length + 1) (w := oneW) (inp := inp) (aux := aux) (Nat.le_refl _)
  have hpair4 := runHProg_pair hpow honeW
  have hevSub : evalWordOp .subNat (pairWords powW oneW) = some resW := by
    simp [evalWordOp, powW, oneW, resW]
  have hfull := runHProg_comp hpair4
    (runHProg_op hevSub (t := (pairWords powW oneW).length + resW.length + 1) (aux := aux) (Nat.le_refl _))
  -- Elementary bit-length bounds for all intermediate values.
  have hnW : nW.length ≤ n := by simp only [nW, natToWord_length]; exact log2_succ_le_self n
  have hlN : lN ≤ n := log2_succ_le_self n
  have hlW : lW.length ≤ n := by simp only [lW, natToWord_length]; exact Nat.le_trans (log2_succ_le_self lN) hlN
  have hcWlen : cW.length ≤ c := by simp only [cW, natToWord_length]; exact log2_succ_le_self c
  have hc1Wlen : c1W.length ≤ c + 1 := by simp only [c1W, natToWord_length]; exact log2_succ_le_self (c + 1)
  have hclW : clW.length ≤ c * n := by
    simp only [clW, natToWord_length]
    exact Nat.le_trans (log2_succ_le_self (c * lN)) (Nat.mul_le_mul_left c hlN)
  have heW : eW.length ≤ c * n + c + 1 := by
    simp only [eW, natToWord_length]
    exact Nat.le_trans (log2_succ_le_self eVal) (by
      have := Nat.mul_le_mul_left c hlN; dsimp only [eVal]; omega)
  have htwoLen : twoW.length = 1 := rfl
  have honeLen : oneW.length = 1 := rfl
  have hpowW : powW.length ≤ eVal := by
    simp only [powW, natToWord_length, powVal]
    have hpowS : 2 ^ (eVal + 1) = 2 * 2 ^ eVal := by rw [Nat.pow_succ, Nat.mul_comm]
    have hge2 : 2 ≤ 2 ^ eVal := by
      have hge : 1 ≤ eVal := by dsimp only [eVal]; omega
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ eVal := Nat.pow_le_pow_right (by decide) hge
    have hlt : 2 ^ eVal + 1 < 2 ^ (eVal + 1) := by omega
    have h := Nat.log_lt_of_lt_pow (by omega : 2 ^ eVal + 1 ≠ 0) hlt
    omega
  have hresW : resW.length ≤ eVal := by
    simp only [resW, natToWord_length, powVal]
    have hpos : 1 ≤ 2 ^ eVal := Nat.one_le_two_pow
    have heq : 2 ^ eVal - 1 + 1 = 2 ^ eVal := by omega
    rw [heq, Nat.log_pow (by decide : 1 < 2)]
  have heVal_le : eVal ≤ c * n + c + 1 := by
    have := Nat.mul_le_mul_left c hlN; dsimp only [eVal]; omega
  have heqRes : resW = natToWord (2 ^ (c * Nat.log 2 (n + 1) + c + 1) - 1) := by
    simp only [resW, powVal, eVal, lN, Nat.add_assoc]
  rw [heqRes] at hfull hresW
  refine runHProg_mono ?_ hfull
  have hexp : (24 * c + 48) * n = 24 * (c * n) + 48 * n := by rw [Nat.add_mul, Nat.mul_assoc]
  simp only [pairWords_length]
  omega

/-- **Hartmanis (1983) Converse P-Printability Theorem (`inP_and_K_log_poly_imp_pPrintable`):**
If `S ∈ InP` and `S ⊆ K[c * log₂(n + 1) + c, n^c + c]`, then `S` is P-printable via the
concrete polynomial-time enumerator `pPrintableEnum D c`. -/
theorem inP_and_K_log_poly_imp_pPrintable {S : Set Word} (hP : InP S)
    (hK : ∃ c : ℕ, S ⊆ KClass (fun n => c * Nat.log 2 (n + 1) + c) (fun n => n ^ c + c)) :
    IsPPrintable S := by
  rcases hP with ⟨D, b, e, hD⟩
  rcases hK with ⟨c, hsub⟩
  -- Build a single polynomial envelope covering all `N ≤ 2^(c+1) * (n+1)^c` iterations.
  let Kseed : ℕ := 2 ^ (c + 1) * 2 ^ c
  let degM : ℕ := max c (max e 1)
  let stepA : ℕ := 160 * Kseed + 24 * b + 80 * c + 300
  let stepDeg : ℕ := c + degM + 2
  let totA : ℕ := 6 * Kseed * stepA + 100 * c + 300
  let totDeg : ℕ := c + stepDeg + 1
  refine ⟨pPrintableEnum D c, totA, totDeg, fun n => ?_⟩
  let inp := List.replicate n true
  let T := n ^ c + c
  let nW := natToWord n
  let tW := natToWord T
  let auxW := pairWords nW tW
  let N := 2 ^ (c * Nat.log 2 (n + 1) + c + 1) - 1
  -- Define the exact loop invariant accumulator list `listAt i` for `0 ≤ i ≤ N`.
  let inSBool : Word → Bool := fun x => @decide (x ∈ S) (Classical.decPred (· ∈ S) x)
  let stepList : ℕ → List Word → List Word := fun i acc =>
    match evalU T (natToWord i) [] with
    | none => acc
    | some x =>
        if x.length = n then
          if inSBool x = true then
            if x ∈ acc then acc else x :: acc
          else acc
        else acc
  let listAt : ℕ → List Word := fun i => Nat.rec [] stepList i
  have hlistAt_succ : ∀ i, listAt (i + 1) = stepList i (listAt i) := fun _ => rfl
  -- Prove the invariant: `listAt i` is duplicate-free, has length `≤ i`, and holds all length-`n`
  -- elements of `S` produced by seeds `j < i`.
  have hinv : ∀ i, (listAt i).Nodup ∧ (listAt i).length ≤ i ∧
      (∀ x, x ∈ listAt i ↔ x.length = n ∧ x ∈ S ∧ ∃ j < i, evalU T (natToWord j) [] = some x) := by
    intro i
    induction i with
    | zero =>
        refine ⟨List.nodup_nil, Nat.le_refl 0, fun x => ?_⟩
        simp [listAt]
    | succ i ih =>
        obtain ⟨hnd, hlen, hmem⟩ := ih
        rw [hlistAt_succ]
        dsimp only [stepList]
        cases hev : evalU T (natToWord i) [] with
        | none =>
            dsimp only
            refine ⟨hnd, by omega, fun x => ?_⟩
            rw [hmem x]
            constructor
            · rintro ⟨hxlen, hxS, j, hj, hjv⟩
              exact ⟨hxlen, hxS, j, by omega, hjv⟩
            · rintro ⟨hxlen, hxS, j, hj, hjv⟩
              by_cases hji : j = i
              · subst hji; rw [hev] at hjv; cases hjv
              · exact ⟨hxlen, hxS, j, by omega, hjv⟩
        | some x0 =>
            dsimp only
            by_cases hx0len : x0.length = n
            · simp only [hx0len, ↓reduceIte]
              by_cases hx0S : x0 ∈ S
              · have hx0Sb : inSBool x0 = true := by
                  dsimp only [inSBool]; exact @decide_eq_true _ (Classical.decPred (· ∈ S) x0) hx0S
                simp only [hx0Sb, ↓reduceIte]
                rcases Classical.em (x0 ∈ listAt i) with hx0mem | hx0mem
                · simp only [hx0mem, ↓reduceIte]
                  refine ⟨hnd, by omega, fun x => ?_⟩
                  rw [hmem x]
                  constructor
                  · rintro ⟨hxlen, hxS, j, hj, hjv⟩
                    exact ⟨hxlen, hxS, j, by omega, hjv⟩
                  · rintro ⟨hxlen, hxS, j, hj, hjv⟩
                    by_cases hji : j = i
                    · subst hji; rw [hev] at hjv; cases hjv; exact (hmem x0).mp hx0mem
                    · exact ⟨hxlen, hxS, j, by omega, hjv⟩
                · simp only [hx0mem, ↓reduceIte]
                  refine ⟨List.nodup_cons.mpr ⟨hx0mem, hnd⟩, by simp; omega, fun x => ?_⟩
                  rw [List.mem_cons, hmem x]
                  constructor
                  · rintro (rfl | ⟨hxlen, hxS, j, hj, hjv⟩)
                    · exact ⟨hx0len, hx0S, i, Nat.lt_succ_self i, hev⟩
                    · exact ⟨hxlen, hxS, j, by omega, hjv⟩
                  · rintro ⟨hxlen, hxS, j, hj, hjv⟩
                    by_cases hji : j = i
                    · subst hji; rw [hev] at hjv; cases hjv; exact Or.inl rfl
                    · exact Or.inr ⟨hxlen, hxS, j, by omega, hjv⟩
              · have hx0Sb : inSBool x0 = false := by
                  dsimp only [inSBool]; exact @decide_eq_false _ (Classical.decPred (· ∈ S) x0) hx0S
                simp only [hx0Sb, Bool.false_eq_true, ↓reduceIte]
                refine ⟨hnd, by omega, fun x => ?_⟩
                rw [hmem x]
                constructor
                · rintro ⟨hxlen, hxS, j, hj, hjv⟩
                  exact ⟨hxlen, hxS, j, by omega, hjv⟩
                · rintro ⟨hxlen, hxS, j, hj, hjv⟩
                  by_cases hji : j = i
                  · subst hji; rw [hev] at hjv; cases hjv; exact absurd hxS hx0S
                  · exact ⟨hxlen, hxS, j, by omega, hjv⟩
            · simp only [hx0len, ↓reduceIte]
              refine ⟨hnd, by omega, fun x => ?_⟩
              rw [hmem x]
              constructor
              · rintro ⟨hxlen, hxS, j, hj, hjv⟩
                exact ⟨hxlen, hxS, j, by omega, hjv⟩
              · rintro ⟨hxlen, hxS, j, hj, hjv⟩
                by_cases hji : j = i
                · subst hji; rw [hev] at hjv; cases hjv; exact absurd hxlen hx0len
                · exact ⟨hxlen, hxS, j, by omega, hjv⟩
  -- Bound the encoded accumulator length at every iteration `i ≤ N`.
  have hencLen : ∀ i, (encodeWordList (listAt i)).length ≤ (2 * n + 3) * i + 1 := by
    intro i
    have hall : ∀ x ∈ listAt i, x.length = n := fun x hx => ((hinv i).2.2 x).mp hx |>.1
    have hcard := (hinv i).2.1
    have hgen : ∀ ws : List Word, (∀ x ∈ ws, x.length = n) →
        (encodeWordList ws).length ≤ (2 * n + 3) * ws.length + 1 := by
      intro ws hws
      induction ws with
      | nil => simp [encodeWordList]
      | cons w ws ih =>
          have hw := hws w (by simp)
          have hih := ih (fun x hx => hws x (by simp [hx]))
          simp only [encodeWordList, List.length_cons, List.length_append, encodeDelim_length, hw]
          rw [Nat.mul_succ]; omega
    have h1 := hgen (listAt i) hall
    have h2 := Nat.mul_le_mul_left (2 * n + 3) hcard
    omega
  -- Polynomial upper bounds on `N`, `T`, `nW`, `tW`, and `auxW`.
  have hN_le : N ≤ Kseed * n ^ c + Kseed := by
    have h1 := two_pow_mul_log_le c (c + 1) n
    have h2 := succ_pow_le_poly c n
    have h3 : 2 ^ (c + 1) * (n + 1) ^ c ≤ 2 ^ (c + 1) * (2 ^ c * n ^ c + 2 ^ c) :=
      Nat.mul_le_mul_left _ h2
    rw [Nat.mul_add, ← Nat.mul_assoc] at h3
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans h1 h3)
  have hnW : nW.length ≤ n := by simp only [nW, natToWord_length]; exact log2_succ_le_self n
  have htW : tW.length ≤ T := by simp only [tW, natToWord_length]; exact log2_succ_le_self T
  -- Uniform polynomial budget `S_step` for each iteration of `pPrintableEnumStep D`.
  let S_step : ℕ := stepA * n ^ stepDeg + stepA
  -- Helper power-dominance facts at `n`.
  have hpow_c_step : n ^ c ≤ n ^ stepDeg + 1 :=
    pow_le_pow_add_one (by dsimp only [stepDeg]; omega)
  have hpow_e_step : n ^ e ≤ n ^ stepDeg + 1 :=
    pow_le_pow_add_one (by
      have he : e ≤ degM := Nat.le_trans (le_max_left _ _) (le_max_right _ _)
      dsimp only [stepDeg]; omega)
  have hpow_c1_step : n ^ (c + 1) ≤ n ^ stepDeg + 1 :=
    pow_le_pow_add_one (by
      have h1 : 1 ≤ degM := Nat.le_trans (le_max_right _ _) (le_max_right _ _)
      dsimp only [stepDeg]; omega)
  have hmul_n_nc : n * n ^ c ≤ n ^ stepDeg + 1 := by
    rw [Nat.mul_comm, ← Nat.pow_succ]; exact hpow_c1_step
  have hT_le : T ≤ n ^ stepDeg + c + 1 := by dsimp only [T]; omega
  have hbe_le : b * n ^ e ≤ b * n ^ stepDeg + b := by
    have h1 := Nat.mul_le_mul_left b hpow_e_step
    rw [Nat.mul_add, Nat.mul_one] at h1
    exact h1
  have hn_le_step : n ≤ n ^ stepDeg + 1 := by
    have := pow_le_pow_add_one (n := n) (d₁ := 1) (d₂ := stepDeg) (by dsimp only [stepDeg]; omega)
    simpa using this
  have hcn_step : c * n ≤ c * n ^ stepDeg + c := by
    have h1 := Nat.mul_le_mul_left c hn_le_step
    rw [Nat.mul_add, Nat.mul_one] at h1
    exact h1
  have hSstep_exp : S_step =
      160 * (Kseed * n ^ stepDeg) + 24 * (b * n ^ stepDeg) + 80 * (c * n ^ stepDeg) +
      300 * n ^ stepDeg + 160 * Kseed + 24 * b + 80 * c + 300 := by
    dsimp only [S_step, stepA]
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  -- Shared bound on `acc.length` for any `i < N`.
  have haccBound_of_lt : ∀ i < N, (encodeWordList (listAt i)).length ≤
      7 * (Kseed * n ^ stepDeg) + 12 * Kseed + 1 := by
    intro i hiN
    have h1 := hencLen i
    have h2 : (2 * n + 3) * i ≤ (2 * n + 3) * (Kseed * n ^ c + Kseed) :=
      Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_lt hiN) hN_le)
    have h3 : (2 * n + 3) * (Kseed * n ^ c + Kseed) =
        2 * (Kseed * (n * n ^ c)) + 3 * (Kseed * n ^ c) + 2 * (Kseed * n) + 3 * Kseed := by
      have ha : (2 * n + 3) * (Kseed * n ^ c + Kseed) =
          (2 * n) * (Kseed * n ^ c) + (2 * n) * Kseed + 3 * (Kseed * n ^ c) + 3 * Kseed := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [ha]
      have h1a : 2 * n * (Kseed * n ^ c) = 2 * (Kseed * (n * n ^ c)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm n Kseed]
      have h1b : 2 * n * Kseed = 2 * (Kseed * n) := by
        rw [Nat.mul_assoc, Nat.mul_comm n Kseed]
      rw [h1a, h1b]; omega
    have h4 : Kseed * (n * n ^ c) ≤ Kseed * n ^ stepDeg + Kseed := by
      have := Nat.mul_le_mul_left Kseed hmul_n_nc
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    have h5 : Kseed * n ^ c ≤ Kseed * n ^ stepDeg + Kseed := by
      have := Nat.mul_le_mul_left Kseed hpow_c_step
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    have h6 : Kseed * n ≤ Kseed * n ^ stepDeg + Kseed := by
      have := Nat.mul_le_mul_left Kseed hn_le_step
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    omega
  -- Prove every iteration `i < N` transforms `encodeWordList (listAt i)` into
  -- `encodeWordList (listAt (i + 1))` within budget `S_step`.
  have hstepExec : ∀ i < N, ∃ r,
      runHProg S_step (pPrintableEnumStep D)
        (pairWords (natToWord i) (encodeWordList (listAt i))) auxW =
      some (encodeWordList (listAt (i + 1)), r) := by
    intro i hiN
    let p := natToWord i
    let acc := encodeWordList (listAt i)
    let pairIn := pairWords p acc
    have hpLen : p.length ≤ c * Nat.log 2 (n + 1) + c := by
      exact (length_le_iff_wordToNat_lt p _).mpr (by simpa [p] using hiN)
    have hpLen_lin : p.length ≤ c * n + c := by
      have h1 := Nat.mul_le_mul_left c (log2_succ_le_self n)
      omega
    have haccBound := haccBound_of_lt i hiN
    -- Evaluate `optX` once and pair with `acc`: `mid = pairWords optW acc`.
    let optW := encodeOptWord (evalU T p [])
    let mid := pairWords optW acc
    have hfstIn := runHProg_fst (t := pairIn.length + 1) (a := p) (b := acc) (aux := auxW) (Nat.le_refl _)
    have hsndIn := runHProg_snd (t := pairIn.length + 1) (a := p) (b := acc) (aux := auxW) (Nat.le_refl _)
    have hconstNil := runHProg_const (t := 1) (w := []) (inp := pairIn) (aux := auxW) (Nat.le_refl _)
    have hreadAux := runHProg_readAux (t := auxW.length + 1) (inp := pairIn) (aux := auxW) (Nat.le_refl _)
    have hsndAux := runHProg_snd (t := auxW.length + 1) (a := nW) (b := tW) (aux := auxW) (Nat.le_refl _)
    have hgetT := runHProg_comp hreadAux hsndAux
    have hpairNilT := runHProg_pair hconstNil hgetT
    have hsimArg := runHProg_pair hfstIn hpairNilT
    let simArgW := pairWords p (pairWords [] tW)
    have hsim := runHProg_simUniv (t := T + simArgW.length + 1) (cap := T)
      (prog := p) (arg := []) (aux := auxW) (Nat.le_refl _)
    have hoptX := runHProg_comp hsimArg hsim
    have hpairMid := runHProg_pair hoptX hsndIn
    -- Common operations on `mid = pairWords optW acc`.
    have hfstMid := runHProg_fst (t := mid.length + 1) (a := optW) (b := acc) (aux := auxW) (Nat.le_refl _)
    have hsndMid := runHProg_snd (t := mid.length + 1) (a := optW) (b := acc) (aux := auxW) (Nat.le_refl _)
    have hreadAuxM := runHProg_readAux (t := auxW.length + 1) (inp := mid) (aux := auxW) (Nat.le_refl _)
    have hfstAux := runHProg_fst (t := auxW.length + 1) (a := nW) (b := tW) (aux := auxW) (Nat.le_refl _)
    have hgetN := runHProg_comp hreadAuxM hfstAux
    cases hev : evalU T p [] with
    | none =>
        have hoptEq : optW = [] := by simp [optW, hev, encodeOptWord]
        have hisSome := runHProg_comp hfstMid
          (runHProg_op (by simp [evalWordOp, hoptEq] : evalWordOp .isSomeOpt optW = some [])
            (t := optW.length + 0 + 1) (aux := auxW) (Nat.le_refl _))
        have hlistEq : listAt (i + 1) = listAt i := by
          rw [hlistAt_succ]; simp [stepList, p, hev]
        rw [hlistEq]
        refine runHProg_mono ?_ (runHProg_comp hpairMid (runHProg_cond_false hisSome hsndMid))
        rw [hSstep_exp]
        simp only [pairIn, simArgW, mid, auxW, optW, acc, hev, encodeOptWord,
          pairWords_length, List.length_nil]
        omega
    | some x0 =>
        have hoptEq : optW = true :: x0 := by simp [optW, hev, encodeOptWord]
        have hx0Len_lt : x0.length < T := evalU_output_length_lt hev
        have hisSome := runHProg_comp hfstMid
          (runHProg_op (by simp [evalWordOp, hoptEq] : evalWordOp .isSomeOpt optW = some [true])
            (t := optW.length + 1 + 1) (aux := auxW) (Nat.le_refl _))
        have hxProg := runHProg_comp hfstMid
          (runHProg_op (by simp [evalWordOp, hoptEq] : evalWordOp .unwrapOpt optW = some x0)
            (t := optW.length + x0.length + 1) (aux := auxW) (Nat.le_refl _))
        let x0LenW := natToWord x0.length
        have hx0LenW_le : x0LenW.length ≤ T := by
          simp only [x0LenW, natToWord_length]
          exact Nat.le_trans (log2_succ_le_self x0.length) (Nat.le_of_lt hx0Len_lt)
        have hx0LenStep := runHProg_comp hxProg
          (runHProg_op (rfl : evalWordOp .len x0 = some x0LenW)
            (t := x0.length + x0LenW.length + 1) (aux := auxW) (Nat.le_refl _))
        have hpairLen := runHProg_pair hx0LenStep hgetN
        have hx0LenEqIff : x0LenW = nW ↔ x0.length = n := by
          constructor
          · intro h; exact natToWord_injective h
          · intro h; simp [x0LenW, nW, h]
        by_cases hxlen : x0.length = n
        · have heqPairEv : evalWordOp .eqPair (pairWords x0LenW nW) = some [true] := by
            simp [evalWordOp, hx0LenEqIff.mpr hxlen]
          have hlenOk := runHProg_comp hpairLen
            (runHProg_op heqPairEv (t := (pairWords x0LenW nW).length + 1 + 1)
              (aux := auxW) (Nat.le_refl _))
          -- Evaluate `inS` = `.comp xProg (.withAux (.const []) D)`.
          obtain ⟨outD, remD, hrunD, hDspec⟩ := hD x0
          rw [hxlen] at hrunD
          have hconstNilD := runHProg_const (t := 1) (w := []) (inp := x0) (aux := auxW) (Nat.le_refl _)
          have hwithD := runHProg_withAux hconstNilD hrunD
          have hinS := runHProg_comp hxProg hwithD
          by_cases hxS : x0 ∈ S
          · have hxSb : inSBool x0 = true := by
              dsimp only [inSBool]; exact @decide_eq_true _ (Classical.decPred (· ∈ S) x0) hxS
            have hDne : outD.isEmpty = false := hDspec.mpr hxS
            -- Evaluate `memAcc` = `x0 ∈ listAt i`.
            have hpairMem := runHProg_pair hxProg hsndMid
            rcases Classical.em (x0 ∈ listAt i) with hxMem | hxMem
            · have hmemEv : evalWordOp .listMem (pairWords x0 acc) = some [true] := by
                simp [evalWordOp, acc, hxMem]
              have hmemProg := runHProg_comp hpairMem
                (runHProg_op hmemEv (t := (pairWords x0 acc).length + 1 + 1)
                  (aux := auxW) (Nat.le_refl _))
              have hlistEq : listAt (i + 1) = listAt i := by
                rw [hlistAt_succ]
                simp [stepList, p, hev, hxlen, hxSb, hxMem]
              rw [hlistEq]
              refine runHProg_mono ?_
                (runHProg_comp hpairMid
                  (runHProg_cond_true hisSome rfl
                    (runHProg_cond_true hlenOk rfl
                      (runHProg_cond_true hinS hDne
                        (runHProg_cond_true hmemProg rfl hsndMid)))))
              rw [hSstep_exp]
              have hx0LenW_le' : (natToWord x0.length).length ≤ T := hx0LenW_le
              simp only [pairIn, simArgW, mid, auxW, optW, acc, x0LenW, hev, encodeOptWord,
                pairWords_length, List.length_cons, List.length_nil]
              omega
            · have hmemEv : evalWordOp .listMem (pairWords x0 acc) = some [] := by
                simp [evalWordOp, acc, hxMem]
              have hmemProg := runHProg_comp hpairMem
                (runHProg_op hmemEv (t := (pairWords x0 acc).length + 0 + 1)
                  (aux := auxW) (Nat.le_refl _))
              have hconsEv : evalWordOp .listCons (pairWords x0 acc) =
                  some (encodeWordList (x0 :: listAt i)) := by
                simp [evalWordOp, encodeWordList, acc]
              have hconsProg := runHProg_comp hpairMem
                (runHProg_op hconsEv
                  (t := (pairWords x0 acc).length + (encodeWordList (x0 :: listAt i)).length + 1)
                  (aux := auxW) (Nat.le_refl _))
              have hlistEq : listAt (i + 1) = x0 :: listAt i := by
                rw [hlistAt_succ]
                simp [stepList, p, hev, hxlen, hxSb, hxMem]
              rw [hlistEq]
              refine runHProg_mono ?_
                (runHProg_comp hpairMid
                  (runHProg_cond_true hisSome rfl
                    (runHProg_cond_true hlenOk rfl
                      (runHProg_cond_true hinS hDne
                        (runHProg_cond_false hmemProg hconsProg)))))
              rw [hSstep_exp]
              have hx0LenW_le' : (natToWord x0.length).length ≤ T := hx0LenW_le
              simp only [pairIn, simArgW, mid, auxW, optW, acc, x0LenW, hev, encodeOptWord,
                encodeWordList, pairWords_length, List.length_cons, List.length_append,
                encodeDelim_length, List.length_nil]
              omega
          · have hxSb : inSBool x0 = false := by
              dsimp only [inSBool]; exact @decide_eq_false _ (Classical.decPred (· ∈ S) x0) hxS
            have hDnil : outD = [] := by
              cases hout : outD with
              | nil => rfl
              | cons hd tl =>
                  have : outD.isEmpty = false := by simp [hout]
                  exact absurd (hDspec.mp this) hxS
            subst hDnil
            have hlistEq : listAt (i + 1) = listAt i := by
              rw [hlistAt_succ]
              simp [stepList, p, hev, hxlen, hxSb]
            rw [hlistEq]
            refine runHProg_mono ?_
              (runHProg_comp hpairMid
                (runHProg_cond_true hisSome rfl
                  (runHProg_cond_true hlenOk rfl
                    (runHProg_cond_false hinS hsndMid))))
            rw [hSstep_exp]
            have hx0LenW_le' : (natToWord x0.length).length ≤ T := hx0LenW_le
            simp only [pairIn, simArgW, mid, auxW, optW, acc, x0LenW, hev, encodeOptWord,
              pairWords_length, List.length_cons, List.length_nil]
            omega
        · have heqPairEv : evalWordOp .eqPair (pairWords x0LenW nW) = some [] := by
            have hne : x0LenW ≠ nW := fun h => hxlen (hx0LenEqIff.mp h)
            simp [evalWordOp, hne]
          have hlenOk := runHProg_comp hpairLen
            (runHProg_op heqPairEv (t := (pairWords x0LenW nW).length + 0 + 1)
              (aux := auxW) (Nat.le_refl _))
          have hlistEq : listAt (i + 1) = listAt i := by
            rw [hlistAt_succ]; simp [stepList, p, hev, hxlen]
          rw [hlistEq]
          refine runHProg_mono ?_
            (runHProg_comp hpairMid
              (runHProg_cond_true hisSome rfl
                (runHProg_cond_false hlenOk hsndMid)))
          rw [hSstep_exp]
          have hx0LenW_le' : (natToWord x0.length).length ≤ T := hx0LenW_le
          simp only [pairIn, simArgW, mid, auxW, optW, acc, x0LenW, hev, encodeOptWord,
            pairWords_length, List.length_cons, List.length_nil]
          omega
  -- Assemble the full `pPrintableEnum D c` run via `runHProg_iter_of_step` and `runHProg_withAux`.
  have hlenTop : runHProg (n + nW.length + 1) (.op .len) inp [] = some (nW, 0) := by
    have hev : evalWordOp .len inp = some nW := by simp [evalWordOp, inp, nW]
    have h := runHProg_op hev (t := inp.length + nW.length + 1) (aux := []) (Nat.le_refl _)
    rw [List.length_replicate, Nat.sub_self] at h
    exact h
  obtain ⟨rPoly, hpoly⟩ := runHProg_polyTimeProg c n
  have hauxComp := runHProg_pair hlenTop hpoly
  obtain ⟨rSeed, hseed⟩ := runHProg_seedCountProg c n auxW
  have hinit := runHProg_const (t := 2) (w := [false]) (inp := inp) (aux := auxW) (Nat.le_refl _)
  have hiter := runHProg_iter_of_step
    (acc := fun i => encodeWordList (listAt i))
    hseed hinit hstepExec
  obtain ⟨rIter, hiterRun⟩ := hiter
  have hwhole := runHProg_withAux hauxComp hiterRun
  -- Bound the total runtime by `totA * n ^ totDeg + totA`.
  have htotBound :
      ((n + nW.length + 1) + ((12 * c + 24) * n + (12 * c + 48)) + nW.length + 3) +
      (((24 * c + 48) * n + (24 * c + 96)) + 2 + N * S_step + 1) + 1 ≤
      totA * n ^ totDeg + totA := by
    have hNstep : N * S_step ≤ (Kseed * n ^ c + Kseed) * (stepA * n ^ stepDeg + stepA) :=
      Nat.mul_le_mul hN_le (Nat.le_refl _)
    have hexpand : (Kseed * n ^ c + Kseed) * (stepA * n ^ stepDeg + stepA) =
        (Kseed * stepA) * (n ^ c * n ^ stepDeg) + (Kseed * stepA) * n ^ c +
        (Kseed * stepA) * n ^ stepDeg + Kseed * stepA := by
      have ha : (Kseed * n ^ c + Kseed) * (stepA * n ^ stepDeg + stepA) =
          (Kseed * n ^ c) * (stepA * n ^ stepDeg) + (Kseed * n ^ c) * stepA +
          Kseed * (stepA * n ^ stepDeg) + Kseed * stepA := by
        rw [Nat.add_mul (Kseed * n ^ c) Kseed, Nat.mul_add (Kseed * n ^ c), Nat.mul_add Kseed,
          ← Nat.add_assoc]
      rw [ha]
      have h1 : Kseed * n ^ c * (stepA * n ^ stepDeg) = (Kseed * stepA) * (n ^ c * n ^ stepDeg) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (n ^ c) stepA, ← Nat.mul_assoc]
      have h2 : Kseed * n ^ c * stepA = (Kseed * stepA) * n ^ c := by
        rw [Nat.mul_assoc, Nat.mul_comm (n ^ c) stepA, ← Nat.mul_assoc]
      have h3 : Kseed * (stepA * n ^ stepDeg) = (Kseed * stepA) * n ^ stepDeg :=
        (Nat.mul_assoc Kseed stepA _).symm
      rw [h1, h2, h3]
    have hpowProd : n ^ c * n ^ stepDeg ≤ n ^ totDeg + 1 := by
      rw [← Nat.pow_add]
      exact pow_le_pow_add_one (by dsimp only [totDeg]; omega)
    have hpowC_tot : n ^ c ≤ n ^ totDeg + 1 :=
      pow_le_pow_add_one (by dsimp only [totDeg]; omega)
    have hpowS_tot : n ^ stepDeg ≤ n ^ totDeg + 1 :=
      pow_le_pow_add_one (by dsimp only [totDeg]; omega)
    have hn_tot : n ≤ n ^ totDeg + 1 := by
      have := pow_le_pow_add_one (n := n) (d₁ := 1) (d₂ := totDeg) (by dsimp only [totDeg]; omega)
      simpa using this
    let KS : ℕ := Kseed * stepA
    have hm1 : KS * (n ^ c * n ^ stepDeg) ≤ KS * n ^ totDeg + KS := by
      have h := Nat.mul_le_mul_left KS hpowProd
      rw [Nat.mul_add, Nat.mul_one] at h; exact h
    have hm2 : KS * n ^ c ≤ KS * n ^ totDeg + KS := by
      have h := Nat.mul_le_mul_left KS hpowC_tot
      rw [Nat.mul_add, Nat.mul_one] at h; exact h
    have hm3 : KS * n ^ stepDeg ≤ KS * n ^ totDeg + KS := by
      have h := Nat.mul_le_mul_left KS hpowS_tot
      rw [Nat.mul_add, Nat.mul_one] at h; exact h
    have hNstep_bound : N * S_step ≤ 3 * (KS * n ^ totDeg) + 4 * KS := by
      have h1 : N * S_step ≤
          KS * (n ^ c * n ^ stepDeg) + KS * n ^ c + KS * n ^ stepDeg + KS := by
        calc N * S_step ≤ (Kseed * n ^ c + Kseed) * (stepA * n ^ stepDeg + stepA) := hNstep
          _ = KS * (n ^ c * n ^ stepDeg) + KS * n ^ c + KS * n ^ stepDeg + KS := hexpand
      omega
    have hcn : c * n ≤ c * n ^ totDeg + c := by
      have h := Nat.mul_le_mul_left c hn_tot
      rw [Nat.mul_add, Nat.mul_one] at h; exact h
    have h12c : (12 * c + 24) * n = 12 * (c * n) + 24 * n := by rw [Nat.add_mul, Nat.mul_assoc]
    have h24c : (24 * c + 48) * n = 24 * (c * n) + 48 * n := by rw [Nat.add_mul, Nat.mul_assoc]
    have htotExp : totA * n ^ totDeg =
        6 * (KS * n ^ totDeg) + 100 * (c * n ^ totDeg) + 300 * n ^ totDeg := by
      dsimp only [totA, KS]
      simp only [Nat.add_mul, Nat.mul_assoc]
    have htotAExp : totA = 6 * KS + 100 * c + 300 := by
      dsimp only [totA, KS]; rw [Nat.mul_assoc]
    rw [htotExp, htotAExp, h12c, h24c]
    omega
  obtain ⟨rFinal, hfinalRun⟩ := runHProg_mono htotBound hwhole
  refine ⟨encodeWordList (listAt N), rFinal, listAt N, hfinalRun,
    decodeWordList_encodeWordList _, (hinv N).1, fun x => ?_⟩
  rw [(hinv N).2.2 x]
  constructor
  · rintro ⟨hxlen, hxS, _⟩; exact ⟨hxS, hxlen⟩
  · rintro ⟨hxS, hxlen⟩
    refine ⟨hxlen, hxS, ?_⟩
    obtain ⟨p, hplen, hev⟩ := hsub hxS
    rw [hxlen] at hplen hev
    refine ⟨wordToNat p, (length_le_iff_wordToNat_lt p _).mp hplen, ?_⟩
    simpa using hev

/-- **Flagship Theorem 1 (Hartmanis 1983 Exact P-Printable Characterization):**
A language `S` is P-printable if and only if `S ∈ InP` and
`S ⊆ K[c * log₂(n + 1) + c, n^c + c]` for some constant `c : ℕ`.
Moreover, every such language is unconditionally sparse (`subset_K_log_poly_is_sparse`). -/
theorem inP_and_K_log_poly_iff_pPrintable (S : Set Word) :
    IsPPrintable S ↔
      InP S ∧ ∃ c : ℕ, S ⊆ KClass (fun n => c * Nat.log 2 (n + 1) + c) (fun n => n ^ c + c) :=
  ⟨fun h => ⟨pPrintable_inP h, pPrintable_subset_K_log_poly h⟩,
   fun ⟨hP, hK⟩ => inP_and_K_log_poly_imp_pPrintable hP hK⟩

/-- Alias highlighting Hartmanis's forward compression of P-printable (hence sparse in P) sets
into `K[c * log₂(n + 1) + c, n^c + c]`. -/
theorem sparse_in_P_subset_K_log_poly {S : Set Word} (hP : IsPPrintable S) :
    IsSparse S ∧
      ∃ c : ℕ, S ⊆ KClass (fun n => c * Nat.log 2 (n + 1) + c) (fun n => n ^ c + c) := by
  have hK := pPrintable_subset_K_log_poly hP
  rcases hK with ⟨c, hc⟩
  exact ⟨subset_K_log_poly_is_sparse hc, c, hc⟩

/-! ## Section 3: Flagship Theorem 2 — Decidability of `K^t` vs. Undecidability of Unbounded `K` -/

/-- Exact computable decision procedure for conditional time-bounded Kolmogorov complexity
`K^t(x | aux) ≤ k`, exhaustively simulating all `2^(k + 1) - 1` seeds of length `≤ k` for `t`
steps on `evalU`. -/
def decideCondKBounded (aux x : Word) (k t : ℕ) : Bool :=
  (allWordsLeLen k).any (fun p => evalU t p aux == some x)

/-- Exact computable decision procedure for unconditional time-bounded Kolmogorov complexity
`K^t(x) ≤ k`. -/
def decideKBounded (x : Word) (k t : ℕ) : Bool :=
  decideCondKBounded [] x k t

/-- Soundness and completeness of `decideCondKBounded`:
`decideCondKBounded aux x k t = true ↔ HasTimeBoundedCondK aux x k t`. -/
theorem decideCondKBounded_iff (aux x : Word) (k t : ℕ) :
    decideCondKBounded aux x k t = true ↔ HasTimeBoundedCondK aux x k t := by
  unfold decideCondKBounded HasTimeBoundedCondK
  simp only [List.any_eq_true, mem_allWordsLeLen_iff, beq_iff_eq]

/-- Soundness and completeness of `decideKBounded`:
`decideKBounded x k t = true ↔ HasTimeBoundedK x k t`. -/
theorem decideKBounded_iff (x : Word) (k t : ℕ) :
    decideKBounded x k t = true ↔ HasTimeBoundedK x k t :=
  decideCondKBounded_iff [] x k t

/-- Concrete `HProg` decider for `HasTimeBoundedK x k (t |x|)` given an `HProg` `TProg`
computing the time bound `t : ℕ → ℕ` on `natToWord n`.
Input: `pairWords x (natToWord k)`. Output: `[true]` iff `HasTimeBoundedK x k (t |x|)`. -/
def kBoundedDeciderProg (TProg : HProg) : HProg :=
  let tVal : HProg := .comp (.comp .fst (.op .len)) TProg
  let seedCount : HProg :=
    .comp
      (.pair
        (.comp (.pair (.const (natToWord 2))
          (.comp (.pair .snd (.const (natToWord 1))) (.op .addNat))) (.op .powNat))
        (.const (natToWord 1)))
      (.op .subNat)
  let simOut : HProg :=
    .comp (.pair .fst (.pair (.const []) (.comp .readAux .snd))) .simUniv
  let hit : HProg :=
    .comp (.pair simOut (.comp (.comp .readAux .fst) (.op .wrapSome))) (.op .eqPair)
  let step : HProg := .cond .snd .snd (.cond hit (.const [true]) .snd)
  .withAux (.pair .fst tVal) (.iter seedCount (.const []) step)

/-- **Computable Machine Decidability of `K^t` (`hprog_decides_KBounded`):**
For ANY time bound `t : ℕ → ℕ` computed by an executable `HProg` `TProg`, the explicit program
`kBoundedDeciderProg TProg` halts on every `(x, k)` and outputs `[true]` iff
`HasTimeBoundedK x k (t x.length)`. -/
theorem hprog_decides_KBounded (TProg : HProg) (t : ℕ → ℕ)
    (hT : ∀ n, ∃ B r, runHProg B TProg (natToWord n) [] = some (natToWord (t n), r)) :
    ∀ (x : Word) (k : ℕ), ∃ B out r,
      runHProg B (kBoundedDeciderProg TProg) (pairWords x (natToWord k)) [] = some (out, r) ∧
      (out = [true] ↔ HasTimeBoundedK x k (t x.length)) := by
  intro x k
  let kW := natToWord k
  let inp := pairWords x kW
  let n := x.length
  let nW := natToWord n
  let T := t n
  let tW := natToWord T
  let auxW := pairWords x tW
  let N := 2 ^ (k + 1) - 1
  obtain ⟨BT, rT, hrunT⟩ := hT n
  have hfst := runHProg_fst (t := inp.length + 1) (a := x) (b := kW) (aux := []) (Nat.le_refl _)
  have hlen := runHProg_op (rfl : evalWordOp .len x = some nW)
    (t := x.length + nW.length + 1) (aux := []) (Nat.le_refl _)
  have htVal := runHProg_comp (runHProg_comp hfst hlen) hrunT
  have haux := runHProg_pair hfst htVal
  -- Compute `seedCount` = `natToWord N`.
  have hsnd := runHProg_snd (t := inp.length + 1) (a := x) (b := kW) (aux := auxW) (Nat.le_refl _)
  have h1W := runHProg_const (t := 2) (w := natToWord 1) (inp := inp) (aux := auxW) (Nat.le_refl _)
  have h2W := runHProg_const (t := 2) (w := natToWord 2) (inp := inp) (aux := auxW) (Nat.le_refl _)
  have hk1 := runHProg_comp (runHProg_pair hsnd h1W)
    (runHProg_op (by simp [evalWordOp, kW] :
      evalWordOp .addNat (pairWords kW (natToWord 1)) = some (natToWord (k + 1)))
      (t := (pairWords kW (natToWord 1)).length + (natToWord (k + 1)).length + 1)
      (aux := auxW) (Nat.le_refl _))
  have hpow := runHProg_comp (runHProg_pair h2W hk1)
    (runHProg_op (by simp [evalWordOp] :
      evalWordOp .powNat (pairWords (natToWord 2) (natToWord (k + 1))) =
        some (natToWord (2 ^ (k + 1))))
      (t := (pairWords (natToWord 2) (natToWord (k + 1))).length +
        (natToWord (2 ^ (k + 1))).length + 1)
      (aux := auxW) (Nat.le_refl _))
  have hsc := runHProg_comp (runHProg_pair hpow h1W)
    (runHProg_op (by simp [evalWordOp, N] :
      evalWordOp .subNat (pairWords (natToWord (2 ^ (k + 1))) (natToWord 1)) = some (natToWord N))
      (t := (pairWords (natToWord (2 ^ (k + 1))) (natToWord 1)).length + (natToWord N).length + 1)
      (aux := auxW) (Nat.le_refl _))
  -- Define accumulator word `acc i`: `[true]` iff some seed `j < i` produces `x` in `T` steps.
  let acc : ℕ → Word := fun i =>
    if (List.range i).any (fun j => evalU T (natToWord j) [] == some x) then [true] else []
  have hacc0 : acc 0 = [] := rfl
  let S : ℕ := 20 * (k + T + auxW.length + x.length + 20)
  have hstep : ∀ i < N, ∃ r,
      runHProg S (.cond .snd .snd
        (.cond (.comp (.pair (.comp (.pair .fst (.pair (.const []) (.comp .readAux .snd))) .simUniv)
          (.comp (.comp .readAux .fst) (.op .wrapSome))) (.op .eqPair))
          (.const [true]) .snd))
        (pairWords (natToWord i) (acc i)) auxW = some (acc (i + 1), r) := by
    intro i hiN
    let p := natToWord i
    let pairIn := pairWords p (acc i)
    have hpLen : p.length ≤ k := (length_le_iff_wordToNat_lt p k).mpr (by simpa [p] using hiN)
    have haccLen : (acc i).length ≤ 1 := by
      dsimp only [acc]; split <;> simp
    have hsndI := runHProg_snd (t := pairIn.length + 1) (a := p) (b := acc i) (aux := auxW) (Nat.le_refl _)
    have hstepEq : (List.range (i + 1)).any (fun j => evalU T (natToWord j) [] == some x) =
        ((List.range i).any (fun j => evalU T (natToWord j) [] == some x) ||
         (evalU T p [] == some x)) := by
      rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    by_cases halready : (List.range i).any (fun j => evalU T (natToWord j) [] == some x) = true
    · have haccI : acc i = [true] := by dsimp only [acc]; rw [halready]; rfl
      have haccNext : acc (i + 1) = [true] := by dsimp only [acc]; rw [hstepEq, halready]; rfl
      have hcond := runHProg_cond_true
        (fProg := .cond (.comp (.pair (.comp (.pair .fst (.pair (.const []) (.comp .readAux .snd))) .simUniv)
          (.comp (.comp .readAux .fst) (.op .wrapSome))) (.op .eqPair)) (.const [true]) .snd)
        hsndI (by simp [haccI]) hsndI
      have haccEq : acc (i + 1) = acc i := by rw [haccNext, haccI]
      rw [haccEq]
      have hle : (pairIn.length + 1) + (pairIn.length + 1) + 1 ≤ S := by
        simp only [S, pairIn, pairWords_length]
        omega
      exact runHProg_mono hle hcond
    · have hfalse : (List.range i).any (fun j => evalU T (natToWord j) [] == some x) = false :=
        Bool.eq_false_iff.mpr halready
      have haccI : acc i = [] := by dsimp only [acc]; rw [hfalse]; rfl
      have hfstI := runHProg_fst (t := pairIn.length + 1) (a := p) (b := acc i) (aux := auxW) (Nat.le_refl _)
      have hnilI := runHProg_const (t := 1) (w := []) (inp := pairIn) (aux := auxW) (Nat.le_refl _)
      have hreadA := runHProg_readAux (t := auxW.length + 1) (inp := pairIn) (aux := auxW) (Nat.le_refl _)
      have hsndA := runHProg_snd (t := auxW.length + 1) (a := x) (b := tW) (aux := auxW) (Nat.le_refl _)
      have hfstA := runHProg_fst (t := auxW.length + 1) (a := x) (b := tW) (aux := auxW) (Nat.le_refl _)
      let simArgW := pairWords p (pairWords [] tW)
      have hsim := runHProg_comp (runHProg_pair hfstI (runHProg_pair hnilI (runHProg_comp hreadA hsndA)))
        (runHProg_simUniv (t := T + simArgW.length + 1) (cap := T) (prog := p) (arg := []) (aux := auxW)
          (Nat.le_refl _))
      let optW := encodeOptWord (evalU T p [])
      have hoptLen : optW.length ≤ T := by
        cases hev : evalU T p [] with
        | none => simp [optW, hev, encodeOptWord]
        | some w =>
            have := evalU_output_length_lt hev
            simp [optW, hev, encodeOptWord]; omega
      have hwrap := runHProg_comp (runHProg_comp hreadA hfstA)
        (runHProg_op (rfl : evalWordOp .wrapSome x = some (true :: x))
          (t := x.length + (true :: x).length + 1) (aux := auxW) (Nat.le_refl _))
      have hpairCmp := runHProg_pair hsim hwrap
      have htrueC := runHProg_const (t := 2) (w := [true]) (inp := pairIn) (aux := auxW) (Nat.le_refl _)
      by_cases hhit : evalU T p [] = some x
      · have heqOpt : optW = true :: x := by simp [optW, hhit, encodeOptWord]
        have heqEv : evalWordOp .eqPair (pairWords optW (true :: x)) = some [true] := by
          simp [evalWordOp, heqOpt]
        have hcmp := runHProg_comp hpairCmp
          (runHProg_op heqEv (t := (pairWords optW (true :: x)).length + 1 + 1)
            (aux := auxW) (Nat.le_refl _))
        have hinner := runHProg_cond_true (fProg := .snd) hcmp rfl htrueC
        have houter := runHProg_cond_false (tProg := .snd) (by simpa [haccI] using hsndI) hinner
        have haccNext : acc (i + 1) = [true] := by
          dsimp only [acc]
          rw [hstepEq, hfalse, beq_iff_eq.mpr hhit]
          rfl
        rw [haccNext]
        refine runHProg_mono ?_ houter
        have hoptLen' : (encodeOptWord (evalU T p [])).length ≤ T := hoptLen
        have htWle : tW.length ≤ T := by simp only [tW, natToWord_length]; exact log2_succ_le_self T
        simp only [S, pairIn, simArgW, pairWords_length, List.length_cons, List.length_nil]
        omega
      · have hneOpt : optW ≠ true :: x := by
          intro h
          have hd := congrArg decodeOptWord h
          simp [optW] at hd
          exact hhit hd
        have heqEv : evalWordOp .eqPair (pairWords optW (true :: x)) = some [] := by
          simp [evalWordOp, hneOpt]
        have hcmp := runHProg_comp hpairCmp
          (runHProg_op heqEv (t := (pairWords optW (true :: x)).length + 0 + 1)
            (aux := auxW) (Nat.le_refl _))
        have hinner := runHProg_cond_false (tProg := .const [true]) hcmp hsndI
        have houter := runHProg_cond_false (tProg := .snd) (by simpa [haccI] using hsndI) hinner
        have haccNext : acc (i + 1) = [] := by
          dsimp only [acc]
          rw [hstepEq, hfalse, beq_false_of_ne hhit]
          rfl
        have haccEq : acc (i + 1) = acc i := by rw [haccNext, haccI]
        rw [haccEq]
        refine runHProg_mono ?_ houter
        have hoptLen' : (encodeOptWord (evalU T p [])).length ≤ T := hoptLen
        have htWle : tW.length ≤ T := by simp only [tW, natToWord_length]; exact log2_succ_le_self T
        simp only [S, pairIn, simArgW, pairWords_length, List.length_cons, List.length_nil]
        omega
  have hinit := runHProg_const (t := 1) (w := []) (inp := inp) (aux := auxW) (Nat.le_refl _)
  obtain ⟨rIter, hiterRun⟩ := runHProg_iter_of_step (acc := acc) hsc (by simpa [hacc0] using hinit) hstep
  have hwhole := runHProg_withAux haux hiterRun
  refine ⟨_, acc N, _, hwhole, ?_⟩
  have hiff : (List.range N).any (fun j => evalU T (natToWord j) [] == some x) = true ↔
      HasTimeBoundedK x k T := by
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq, HasTimeBoundedK, HasTimeBoundedCondK]
    constructor
    · rintro ⟨j, hjN, hev⟩
      exact ⟨natToWord j, (length_le_iff_wordToNat_lt (natToWord j) k).mpr (by simpa [N] using hjN), hev⟩
    · rintro ⟨p, hplen, hev⟩
      exact ⟨wordToNat p, (length_le_iff_wordToNat_lt p k).mp hplen, by simpa using hev⟩
  dsimp only [acc]
  split
  · rename_i ht
    exact ⟨fun _ => hiff.mp ht, fun _ => rfl⟩
  · rename_i hf
    have hnot : ¬ HasTimeBoundedK x k T := fun h => hf (hiff.mpr h)
    exact ⟨fun h => (by cases h), fun h => absurd h hnot⟩

/-! ### Unconditional Undecidability of Unbounded `K(x) ≤ k` via Berry's Paradox -/

/-- `wordToNat` expressed as a right fold over `List Bool`. -/
theorem wordToNat_eq_foldr (w : Word) :
    wordToNat w = w.foldr (fun b acc => 2 * acc + if b then 2 else 1) 0 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [wordToNat, ih]

/-- `wordToNat : Word → ℕ` is primitive recursive. -/
theorem primrec_wordToNat : Primrec wordToNat := by
  have hstep : Primrec₂ (fun (_ : Word) (p : Bool × ℕ) => 2 * p.2 + if p.1 then 2 else 1) := by
    have h1 : Primrec (fun q : Word × (Bool × ℕ) => 2 * q.2.2) :=
      Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
    have h2 : Primrec (fun q : Word × (Bool × ℕ) => if q.2.1 then 2 else 1) :=
      (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const 2) (Primrec.const 1)).of_eq
        fun q => by cases q.2.1 <;> rfl
    exact Primrec.nat_add.comp h1 h2
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep).of_eq fun w =>
    (wordToNat_eq_foldr w).symm

/-- **Flagship Theorem 2 (Unconditional Undecidability of Unbounded `K(x) ≤ k`):**
No Mathlib-`Computable` function `f : Word × ℕ → Bool` decides the unbounded Kolmogorov
complexity predicate `HasK x k`. Proved by Berry's-paradox diagonalization through
`Nat.Partrec.Code.exists_code` and `HProg.partrec`. -/
theorem unbounded_K_undecidable :
    ¬ ∃ f : Word × ℕ → Bool, Computable f ∧ ∀ x k, f (x, k) = true ↔ HasK x k := by
  rintro ⟨f, hfComp, hfSpec⟩
  -- Define computable search candidate `cand m e`: decodes `e` to `w : Word`, returning
  -- `some (wordToNat w)` iff `f (w, m) = false` (i.e. `¬ HasK w m`).
  let cand : ℕ → ℕ → Option ℕ := fun m e =>
    (Encodable.decode (α := Word) e).bind fun w =>
      if f (w, m) then none else some (wordToNat w)
  have hcandComp : Computable₂ cand := by
    have hdec : Computable (fun p : ℕ × ℕ => Encodable.decode (α := Word) p.2) :=
      (Primrec.decode (α := Word)).to_comp.comp Computable.snd
    have hbody : Computable (fun q : (ℕ × ℕ) × Word =>
        if f (q.2, q.1.1) then (none : Option ℕ) else some (wordToNat q.2)) := by
      have hf' : Computable (fun q : (ℕ × ℕ) × Word => f (q.2, q.1.1)) :=
        hfComp.comp (Computable.pair Computable.snd (Computable.fst.comp Computable.fst))
      have hsome : Computable (fun q : (ℕ × ℕ) × Word => some (wordToNat q.2)) :=
        Primrec.option_some.to_comp.comp (primrec_wordToNat.to_comp.comp Computable.snd)
      exact (Computable.cond hf' (Computable.const none) hsome).of_eq
        fun q => by cases f (q.2, q.1.1) <;> rfl
    exact Computable.option_bind hdec hbody
  have hrfind : Nat.Partrec (fun m => Nat.rfindOpt (cand m)) := by
    have h1 : Partrec (fun m : ℕ => Nat.rfindOpt (cand m)) :=
      Partrec.rfindOpt hcandComp
    exact Partrec.nat_iff.mp h1
  obtain ⟨c, hcEval⟩ := Nat.Partrec.Code.exists_code.mp hrfind
  -- Set the diagonal threshold `m = 2 ^ (C + 2)` where `C = simConst ⟨.partrec c⟩`.
  let M : ClockedMachine := ⟨.partrec c⟩
  let C := simConst M
  let m := 2 ^ (C + 2)
  -- By counting incompressibility, `cand m` hits `some (wordToNat w₀)` at `e₀ = Encodable.encode w₀`.
  obtain ⟨w0, _, hw0NotK⟩ := exists_word_not_hasK m
  have hw0False : f (w0, m) = false := by
    cases h : f (w0, m) with
    | false => rfl
    | true => exact absurd ((hfSpec w0 m).mp h) hw0NotK
  have hcandHit : cand m (Encodable.encode w0) = some (wordToNat w0) := by
    simp [cand, Encodable.encodek, hw0False]
  have hdom : (Nat.rfindOpt (cand m)).Dom :=
    Nat.rfindOpt_dom.mpr ⟨Encodable.encode w0, wordToNat w0, hcandHit⟩
  obtain ⟨y, hyMem⟩ := Part.dom_iff_mem.mp hdom
  -- Soundness of `rfindOpt`: `natToWord y` satisfies `¬ HasK (natToWord y) m`.
  have hyNotK : ¬ HasK (natToWord y) m := by
    obtain ⟨e, heHit⟩ := Nat.rfindOpt_spec hyMem
    simp only [cand, Option.mem_def, Option.bind_eq_some_iff] at heHit
    rcases heHit with ⟨w, _, hite⟩
    cases hfval : f (w, m) with
    | true => simp [hfval] at hite
    | false =>
        simp only [hfval, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hite
        subst hite
        rw [natToWord_wordToNat]
        intro hK
        have := (hfSpec w m).mpr hK
        rw [hfval] at this
        cases this
  -- Yet `c` computes `y` on input `m`, so `evalU` produces `natToWord y` from seed `natToWord m`
  -- of total length `Nat.log 2 (m + 1) + C ≤ m`!
  have hyEval : y ∈ c.eval m := by rw [hcEval]; exact hyMem
  obtain ⟨k, hkEval⟩ := Nat.Partrec.Code.evaln_complete.mp hyEval
  have hkEval' : Nat.Partrec.Code.evaln k c (wordToNat (natToWord m)) = some y := by
    simpa using hkEval
  obtain ⟨r, hrun⟩ := runHProg_partrec_of_evaln (aux := []) hkEval'
  have hM : HasMachineTimeBoundedK M [] (natToWord y) (natToWord m).length
      (k + (natToWord y).length + 1) :=
    ⟨natToWord m, Nat.le_refl _, by rw [ClockedMachine.eval, hrun]; rfl⟩
  have hU := timeBounded_invariance M hM
  have hlenLe : (natToWord m).length + C ≤ m := by
    simp only [natToWord_length, m]
    have hpow3 : 2 ^ (C + 3) = 2 * 2 ^ (C + 2) := by
      rw [show C + 3 = (C + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hge2 : 2 ≤ 2 ^ (C + 2) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (C + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : 2 ^ (C + 2) + 1 < 2 ^ (C + 3) := by omega
    have hlog : Nat.log 2 (2 ^ (C + 2) + 1) ≤ C + 2 := by
      have h := Nat.log_lt_of_lt_pow (by omega : 2 ^ (C + 2) + 1 ≠ 0) hlt
      omega
    have hexp := two_mul_add_two_le_two_pow C
    omega
  have hyK : HasK (natToWord y) m :=
    hasTimeBoundedK_imp_hasK (hasTimeBoundedK_mono hlenLe (Nat.le_refl _) hU)
  exact hyNotK hyK

/-- **Flagship Theorem 2 Combined Statement (`hartmanis83_decidable_Kt_vs_undecidable_K`):**
Direct sharp contrast between:
1. Exact computable decidability of time-bounded `K^t(x) ≤ k` (`decideKBounded_iff`),
2. Concrete `HProg` decidability for any `HProg`-computable time bound (`hprog_decides_KBounded`),
3. Unconditional non-computability of unbounded `K(x) ≤ k` (`unbounded_K_undecidable`). -/
theorem hartmanis83_decidable_Kt_vs_undecidable_K :
    (∀ x k t, decideKBounded x k t = true ↔ HasTimeBoundedK x k t) ∧
    (∀ (TProg : HProg) (t : ℕ → ℕ),
      (∀ n, ∃ B r, runHProg B TProg (natToWord n) [] = some (natToWord (t n), r)) →
      ∀ (x : Word) (k : ℕ), ∃ B out r,
        runHProg B (kBoundedDeciderProg TProg) (pairWords x (natToWord k)) [] = some (out, r) ∧
        (out = [true] ↔ HasTimeBoundedK x k (t x.length))) ∧
    (¬ ∃ f : Word × ℕ → Bool, Computable f ∧ ∀ x k, f (x, k) = true ↔ HasK x k) :=
  ⟨decideKBounded_iff, hprog_decides_KBounded, unbounded_K_undecidable⟩

end PNP.Hartmanis83SparseKolmCompressCore

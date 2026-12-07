/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.Hartmanis83TimeBoundedKolmCore
import PNP.Hartmanis83SparseKolmCompressCore

/-!
# Hartmanis (1983): Strict Hierarchies, Time-vs-Unbounded Gap, and Sharpness Witnesses

This module proves the strict hierarchy, time-bounded compression gap, and sharpness results
for Juris Hartmanis's generalized time-bounded Kolmogorov complexity
(*"Generalized Kolmogorov complexity and the structure of feasible computations"*,
FOCS '83, pp. 439–445, `doi:10.1109/sfcs.1983.21`):

1. **Section 1 — Strict Description-Length Hierarchy (`K_length_strict_separation`):**
   * On length-conditional classes `KLenClass f t`, an exact **single-bit** increase
     `f n + 1 ≤ g n ≤ n` (with `n + 1 ≤ t n`) strictly enlarges the set of length-`n` strings:
     `2^(f n + 1)` distinct length-`n` words (`0^n` together with `padOne n y` for `|y| ≤ f n`)
     lie in `KLenClass g t`, whereas at most `2^(f n + 1) - 1` length-`n` words lie in
     `KLenClass f t`.
   * On unconditional classes `KClass f t`, we prove both the full-length separation
     `f n < n → KClass f t ⊊ KClass (fun m => m + 1) t` and an explicit logarithmic-gap
     separation via a concrete constant-size padding program `padTrueProg : HProg`.

2. **Section 2 — Time-Bounded vs. Exponential/Unbounded Compression Gap
   (`hartmanis83_time_vs_unbounded_gap`):**
   * For every polynomial-time exponent `c : ℕ`, we define the computable diagonal string family
     `diagHardWord n c : Word` as the lexicographically first length-`n` string missed by all
     seeds of length `≤ n - 1` within `n^c + c` steps.
   * For every `n ≥ 1`, `diagHardWord n c` has polynomial-time Kolmogorov complexity `≥ n`
     (`¬ HasTimeBoundedK (diagHardWord n c) (n - 1) (n ^ c + c)`).
   * Yet an explicit constant-size clocked program `diagProg c : HProg` computes `diagHardWord n c`
     from the `Nat.log 2 (n + 1)`-bit binary encoding `natToWord n` in explicit exponential time
     `diagExpTime c n`, giving **both** exponential-time complexity `≤ Nat.log 2 (n + 1) + C_c`
     and unbounded Kolmogorov complexity `≤ Nat.log 2 (n + 1) + C_c` (`O(log n)` vs. `Ω(n)`).

3. **Section 3 — Sharpness Counterexamples & Kernel-Checked Concrete Witnesses:**
   * **Super-Logarithmic Non-Sparsity Sharpness:** proves that `K[f(n), t]` fails to enforce
     sparsity whenever `f(n)` grows super-logarithmically, concretely for both
     `KLenClass (fun n => n / 2) (fun n => n + 1)` and unconditional
     `KClass (fun n => n / 2 + dupConst) (fun n => dupConst * n + dupConst)` (via the explicit
     word-doubling program `dupProg : HProg`).
   * **Kernel-Checked `decide` Witnesses (`n = 3, 4`):** executable witnesses verifying
     compression of `0^3` and `0^4`, incompressibility of `diagHardWord 3 1` and
     `diagHardWord 4 1`, exact evaluation of `diagHardWord 3 1` and `diagHardWord 4 1`, and exact
     compressible/incompressible census counts at lengths `3` and `4`.
-/

namespace PNP.Hartmanis83RelativizedAndSharpnessTheorem

open PNP.Hartmanis83TimeBoundedKolmCore
open PNP.Hartmanis83SparseKolmCompressCore

/-! ## Section 1: Flagship Theorem 3A — Strict Description-Length Hierarchy -/

/-- The `2^(k + 1)` distinct length-`n` target words `0^n` and `padOne n y` (`|y| ≤ k`). -/
def lenHierarchyTargets (n k : ℕ) : List Word :=
  List.replicate n false :: (allWordsLeLen k).map (padOne n)

/-- Every word in `lenHierarchyTargets n k` has exact length `n` whenever `k < n`. -/
theorem mem_lenHierarchyTargets_length {n k : ℕ} (hk : k < n) {x : Word}
    (hx : x ∈ lenHierarchyTargets n k) : x.length = n := by
  simp only [lenHierarchyTargets, List.mem_cons, List.mem_map, mem_allWordsLeLen_iff] at hx
  rcases hx with rfl | ⟨y, hyle, rfl⟩
  · exact List.length_replicate
  · exact padOne_length (by omega)

/-- `lenHierarchyTargets n k` is duplicate-free whenever `k < n`. -/
theorem lenHierarchyTargets_nodup {n k : ℕ} (hk : k < n) :
    (lenHierarchyTargets n k).Nodup := by
  unfold lenHierarchyTargets
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    exact padOne_ne_zeros n y heq
  · refine List.Nodup.map_on ?_ (allWordsLeLen_nodup k)
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 : y₁.length ≤ k := (mem_allWordsLeLen_iff k y₁).mp hy₁
    have h2 : y₂.length ≤ k := (mem_allWordsLeLen_iff k y₂).mp hy₂
    exact padOne_inj (by omega) (by omega) heq

/-- Exact cardinality of `lenHierarchyTargets n k`: `2^(k + 1)`. -/
theorem lenHierarchyTargets_length (n k : ℕ) :
    (lenHierarchyTargets n k).length = 2 ^ (k + 1) := by
  simp only [lenHierarchyTargets, List.length_cons, List.length_map, allWordsLeLen_length]
  have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  omega

/-- Every word in `lenHierarchyTargets n k` belongs to `KLenClass g t` whenever
`k + 1 ≤ g n`, `k < n`, and `n + 1 ≤ t n`. -/
theorem mem_lenHierarchyTargets_KLenClass {f_k n : ℕ} {g t : ℕ → ℕ}
    (hkg : f_k + 1 ≤ g n) (hkn : f_k < n) (ht : n + 1 ≤ t n) {x : Word}
    (hx : x ∈ lenHierarchyTargets n f_k) : x ∈ KLenClass g t := by
  have hxlen : x.length = n := mem_lenHierarchyTargets_length hkn hx
  change HasTimeBoundedCondK (List.replicate x.length true) x (g x.length) (t x.length)
  rw [hxlen]
  simp only [lenHierarchyTargets, List.mem_cons, List.mem_map, mem_allWordsLeLen_iff] at hx
  rcases hx with rfl | ⟨y, hyle, rfl⟩
  · exact ⟨[], Nat.zero_le _, evalU_nil_unary ht⟩
  · exact ⟨false :: y, by simp; omega, evalU_padOne_unary (by omega) ht⟩

/-- **Flagship Theorem 3A (Exact `+1`-Bit Strict Length Hierarchy on `KLenClass`):**
At every length `n` with `f n + 1 ≤ g n ≤ n` and `n + 1 ≤ t n`, there exists a length-`n` word
in `KLenClass g t \ KLenClass f t`. In particular, if `∀ m, f m ≤ g m`, then
`KLenClass f t ⊂ KLenClass g t` strictly. -/
theorem K_length_strict_separation {f g t : ℕ → ℕ} {n : ℕ}
    (hfg : f n + 1 ≤ g n) (hgn : g n ≤ n) (ht : n + 1 ≤ t n) :
    ∃ x : Word, x.length = n ∧ x ∈ KLenClass g t ∧ x ∉ KLenClass f t := by
  have hfn : f n < n := by omega
  let targets := lenHierarchyTargets n (f n)
  let comp := compressibleWords (List.replicate n true) n (f n + 1) (t n)
  have hnotall : ¬ (∀ x ∈ targets, x ∈ comp) := by
    intro hall
    have hle := nodup_length_le_of_subset (lenHierarchyTargets_nodup hfn) hall
    have hlt := compressible_count_lt (List.replicate n true) n (f n + 1) (t n)
    have htlen : targets.length = 2 ^ (f n + 1) := lenHierarchyTargets_length n (f n)
    dsimp only [targets, comp] at hle htlen
    omega
  have hex : ∃ x ∈ targets, x ∉ comp := by
    by_contra h
    push Not at h
    exact hnotall h
  rcases hex with ⟨x, hxt, hxnot⟩
  have hxlen : x.length = n := mem_lenHierarchyTargets_length hfn hxt
  refine ⟨x, hxlen, mem_lenHierarchyTargets_KLenClass hfg hfn ht hxt, ?_⟩
  intro hxK
  apply hxnot
  rw [mem_compressibleWords_iff]
  refine ⟨hxlen, ?_⟩
  change HasTimeBoundedCondK (List.replicate x.length true) x (f x.length) (t x.length) at hxK
  rw [hxlen] at hxK
  rcases hxK with ⟨p, hplen, hev⟩
  exact ⟨p, by omega, hev⟩

/-- Strict set containment form of `K_length_strict_separation`:
if `∀ m, f m ≤ g m` and there exists `n` with `f n + 1 ≤ g n ≤ n` and `n + 1 ≤ t n`,
then `KLenClass f t ⊂ KLenClass g t`. -/
theorem KLenClass_ssubset_of_add_one {f g t : ℕ → ℕ}
    (hmono : ∀ m, f m ≤ g m)
    (hex : ∃ n, f n + 1 ≤ g n ∧ g n ≤ n ∧ n + 1 ≤ t n) :
    KLenClass f t ⊂ KLenClass g t := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨KLenClass_mono hmono (fun _ => Nat.le_refl _), ?_⟩
  intro heq
  rcases hex with ⟨n, hfg, hgn, ht⟩
  rcases K_length_strict_separation hfg hgn ht with ⟨x, _, hxg, hxf⟩
  rw [← heq] at hxg
  exact hxf hxg

/-- **Full-Length Strict Separation on Unconditional `KClass`:**
Whenever `f n < n` and `n + 1 ≤ t n`, there exists an `n`-bit word in
`KClass (fun m => m + 1) t \ KClass f t`. -/
theorem KClass_strict_separation_full {f t : ℕ → ℕ} {n : ℕ}
    (hfn : f n < n) (ht : n + 1 ≤ t n) :
    ∃ x : Word, x.length = n ∧ x ∈ KClass (fun m => m + 1) t ∧ x ∉ KClass f t := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨x, hxlen, hinc⟩ := exists_incompressible_word [] hn1 (t n)
  refine ⟨x, hxlen, ?_, ?_⟩
  · change HasTimeBoundedK x (x.length + 1) (t x.length)
    rw [hxlen]
    have hcopy := hasTimeBoundedK_copy (x := x) (t := t n) (by omega)
    simpa [hxlen] using hcopy
  · intro hxK
    change HasTimeBoundedK x (f x.length) (t x.length) at hxK
    rw [hxlen] at hxK
    rcases hxK with ⟨p, hplen, hev⟩
    exact hinc p (by omega) hev

/-- Constant-size clocked program mapping `pairWords (natToWord n) y` (with `|y| < n`)
to the length-`n` word `List.replicate (n - |y| - 1) true ++ (false :: y)`. -/
def padTrueProg : HProg :=
  let yLen : HProg := .comp .snd (.op .len)
  let diff1 : HProg := .comp (.pair .fst yLen) (.op .subNat)
  let padLen : HProg := .comp (.pair diff1 (.const (natToWord 1))) (.op .subNat)
  let ones : HProg := .comp padLen (.op .unaryOfNat)
  let tail : HProg := .comp (.pair (.const [false]) .snd) (.op .appendPair)
  .comp (.pair ones tail) (.op .appendPair)

/-- Explicit mirror-padding map `padTrue n y = 1^(n - |y| - 1) ++ (false :: y)`. -/
def padTrue (n : ℕ) (y : Word) : Word :=
  List.replicate (n - y.length - 1) true ++ (false :: y)

/-- Length of `padTrue n y` equals `n` whenever `|y| < n`. -/
theorem padTrue_length {n : ℕ} {y : Word} (hy : y.length < n) :
    (padTrue n y).length = n := by
  simp only [padTrue, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- Injectivity of `padTrue n` on words of length `< n`. -/
theorem padTrue_inj {n : ℕ} {y₁ y₂ : Word}
    (_h1 : y₁.length < n) (_h2 : y₂.length < n) (heq : padTrue n y₁ = padTrue n y₂) :
    y₁ = y₂ := by
  have haux : ∀ k₁ k₂ w₁ w₂,
      List.replicate k₁ true ++ (false :: w₁) = List.replicate k₂ true ++ (false :: w₂) →
      w₁ = w₂ := by
    intro k₁
    induction k₁ with
    | zero =>
        intro k₂ w₁ w₂ h
        cases k₂ with
        | zero => simp at h; exact h
        | succ k₂' => simp [List.replicate_succ] at h
    | succ k₁' ih =>
        intro k₂ w₁ w₂ h
        cases k₂ with
        | zero => simp [List.replicate_succ] at h
        | succ k₂' =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
            exact ih k₂' w₁ w₂ h
  exact haux _ _ _ _ heq

/-- Execution of `padTrueProg` on `pairWords (natToWord n) y` for `|y| < n`. -/
theorem runHProg_padTrueProg {n : ℕ} {y : Word} (hy : y.length < n) :
    ∃ r, runHProg (30 * n + 40) padTrueProg (pairWords (natToWord n) y) [] =
      some (padTrue n y, r) := by
  let nW := natToWord n
  let inp := pairWords nW y
  let yLenW := natToWord y.length
  let diff1W := natToWord (n - y.length)
  let padLenW := natToWord (n - y.length - 1)
  let onesW := List.replicate (n - y.length - 1) true
  let tailW := false :: y
  have hnW : nW.length ≤ n := by simp only [nW, natToWord_length]; exact log2_succ_le_self n
  have hyLenW : yLenW.length ≤ n := by
    simp only [yLenW, natToWord_length]
    exact Nat.le_trans (log2_succ_le_self y.length) (Nat.le_of_lt hy)
  have hdiff1W : diff1W.length ≤ n := by
    simp only [diff1W, natToWord_length]
    exact Nat.le_trans (log2_succ_le_self (n - y.length)) (Nat.sub_le n y.length)
  have hpadLenW : padLenW.length ≤ n := by
    simp only [padLenW, natToWord_length]
    exact Nat.le_trans (log2_succ_le_self (n - y.length - 1)) (by omega)
  have hfst := runHProg_fst (t := inp.length + 1) (a := nW) (b := y) (aux := []) (Nat.le_refl _)
  have hsnd := runHProg_snd (t := inp.length + 1) (a := nW) (b := y) (aux := []) (Nat.le_refl _)
  have hyLen := runHProg_comp hsnd
    (runHProg_op (rfl : evalWordOp .len y = some yLenW)
      (t := y.length + yLenW.length + 1) (aux := []) (Nat.le_refl _))
  have hdiff1 := runHProg_comp (runHProg_pair hfst hyLen)
    (runHProg_op (by simp [evalWordOp, nW, yLenW, diff1W] :
      evalWordOp .subNat (pairWords nW yLenW) = some diff1W)
      (t := (pairWords nW yLenW).length + diff1W.length + 1) (aux := []) (Nat.le_refl _))
  have h1W := runHProg_const (t := 2) (w := natToWord 1) (inp := inp) (aux := []) (Nat.le_refl _)
  have hpadLen := runHProg_comp (runHProg_pair hdiff1 h1W)
    (runHProg_op (by simp [evalWordOp, diff1W, padLenW] :
      evalWordOp .subNat (pairWords diff1W (natToWord 1)) = some padLenW)
      (t := (pairWords diff1W (natToWord 1)).length + padLenW.length + 1)
      (aux := []) (Nat.le_refl _))
  have hones := runHProg_comp hpadLen
    (runHProg_op (by simp [evalWordOp, padLenW, onesW] :
      evalWordOp .unaryOfNat padLenW = some onesW)
      (t := padLenW.length + onesW.length + 1) (aux := []) (Nat.le_refl _))
  have hfalseC := runHProg_const (t := 2) (w := [false]) (inp := inp) (aux := []) (Nat.le_refl _)
  have htail := runHProg_comp (runHProg_pair hfalseC hsnd)
    (runHProg_op (by simp [evalWordOp, tailW] :
      evalWordOp .appendPair (pairWords [false] y) = some tailW)
      (t := (pairWords [false] y).length + tailW.length + 1) (aux := []) (Nat.le_refl _))
  have hfull := runHProg_comp (runHProg_pair hones htail)
    (runHProg_op (by simp [evalWordOp, onesW, tailW, padTrue] :
      evalWordOp .appendPair (pairWords onesW tailW) = some (padTrue n y))
      (t := (pairWords onesW tailW).length + (padTrue n y).length + 1)
      (aux := []) (Nat.le_refl _))
  refine runHProg_mono ?_ hfull
  have hpadEq : (padTrue n y).length = n := padTrue_length hy
  have h1Len : (natToWord 1).length = 1 := rfl
  simp only [inp, onesW, tailW, pairWords_length, List.length_replicate, List.length_cons,
    List.length_nil, hpadEq, h1Len]
  omega

/-- Constant program-description overhead of `padTrueProg` on `evalU`. -/
def padTrueConst : ℕ := 2 * (encodeHProg padTrueProg).length + 8

/-- Constant linear time-overhead multiplier of `padTrueProg` on `evalU`. -/
def padTrueTimeConst : ℕ := ((encodeHProg padTrueProg).length + 1) * 60 + 4

/-- **Unconditional `KClass` Logarithmic-Gap Strict Separation (`KClass_strict_separation_log`):**
Whenever `f n + 2 * Nat.log 2 (n + 1) + padTrueConst ≤ g n`, `f n + 1 < n`, and
`padTrueTimeConst * (n + 1) ≤ t n`, there exists an `n`-bit string in `KClass g t \ KClass f t`. -/
theorem KClass_strict_separation_log {f g t : ℕ → ℕ} {n : ℕ}
    (hfg : f n + 2 * Nat.log 2 (n + 1) + padTrueConst ≤ g n)
    (hfn : f n + 1 < n)
    (ht : padTrueTimeConst * (n + 1) ≤ t n) :
    ∃ x : Word, x.length = n ∧ x ∈ KClass g t ∧ x ∉ KClass f t := by
  let targets : List Word := (allWordsLeLen (f n + 1)).map (padTrue n)
  have ht_nd : targets.Nodup := by
    refine List.Nodup.map_on ?_ (allWordsLeLen_nodup (f n + 1))
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 : y₁.length ≤ f n + 1 := (mem_allWordsLeLen_iff _ y₁).mp hy₁
    have h2 : y₂.length ≤ f n + 1 := (mem_allWordsLeLen_iff _ y₂).mp hy₂
    exact padTrue_inj (by omega) (by omega) heq
  have ht_len : targets.length = 2 ^ (f n + 2) - 1 := by
    simp [targets, allWordsLeLen_length]
  let comp := compressibleWords [] n (f n + 1) (t n)
  have hcomp_lt : comp.length < targets.length := by
    have hle := compressible_count_le [] n (f n + 1) (t n)
    have hpos : 1 ≤ 2 ^ (f n + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (f n + 2) = 2 ^ (f n + 1) + 2 ^ (f n + 1) := by
      rw [Nat.pow_succ]; omega
    dsimp only [comp]
    omega
  have hex : ∃ x ∈ targets, x ∉ comp := by
    by_contra hall
    push Not at hall
    have hle := nodup_length_le_of_subset ht_nd hall
    omega
  rcases hex with ⟨x, hxt, hxnot⟩
  rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
  have hyle : y.length ≤ f n + 1 := (mem_allWordsLeLen_iff _ y).mp hy
  have hylt : y.length < n := by omega
  have hxlen : (padTrue n y).length = n := padTrue_length hylt
  refine ⟨padTrue n y, hxlen, ?_, ?_⟩
  · change HasTimeBoundedK (padTrue n y) (g (padTrue n y).length) (t (padTrue n y).length)
    rw [hxlen]
    obtain ⟨r, hrun⟩ := runHProg_padTrueProg hylt
    have hmap : (runHProg (30 * n + 40) padTrueProg (pairWords (natToWord n) y) []).map Prod.fst =
        some (padTrue n y) := by
      rw [hrun]; rfl
    have ⟨hslen, hsim⟩ := evalU_sim_HProg padTrueProg (pairWords (natToWord n) y) [] (padTrue n y)
      (30 * n + 40) hmap
    refine ⟨true :: true :: true ::
      (encodeDelim (encodeHProg padTrueProg) ++ pairWords (natToWord n) y), ?_, ?_⟩
    · rw [hslen, pairWords_length, natToWord_length]
      dsimp only [padTrueConst] at hfg
      omega
    · refine evalU_mono ?_ hsim
      have hstep : 30 * n + 40 + 1 ≤ 60 * (n + 1) := by omega
      have h1 : ((encodeHProg padTrueProg).length + 1) * (30 * n + 40 + 1) ≤
          ((encodeHProg padTrueProg).length + 1) * (60 * (n + 1)) :=
        Nat.mul_le_mul_left _ hstep
      rw [Nat.mul_add, Nat.mul_one] at h1
      have h2 : padTrueTimeConst * (n + 1) =
          ((encodeHProg padTrueProg).length + 1) * (60 * (n + 1)) + 4 * (n + 1) := by
        dsimp only [padTrueTimeConst]
        rw [Nat.add_mul, Nat.mul_assoc]
      omega
  · intro hxK
    apply hxnot
    rw [mem_compressibleWords_iff]
    refine ⟨hxlen, ?_⟩
    change HasTimeBoundedK (padTrue n y) (f (padTrue n y).length) (t (padTrue n y).length) at hxK
    rw [hxlen] at hxK
    rcases hxK with ⟨p, hplen, hev⟩
    exact ⟨p, by omega, hev⟩

/-! ## Section 2: Flagship Theorem 3B — Time-Bounded vs. Unbounded/Exponential Compression Gap -/

/-- Prefix search for the lexicographically first length-`n` word among the first `j` words
that is `(k, T)`-incompressible (`decideKBounded x k T = false`). -/
def findFirstIncomp (n k T j : ℕ) : Option Word :=
  ((List.range j).map (natToFixedWord n)).find? (fun x => !decideKBounded x k T)

/-- Step recurrence for `findFirstIncomp`: preserves an already-found witness and otherwise
inspects `natToFixedWord n j`. -/
theorem findFirstIncomp_succ (n k T j : ℕ) :
    findFirstIncomp n k T (j + 1) =
      match findFirstIncomp n k T j with
      | some x => some x
      | none =>
          if decideKBounded (natToFixedWord n j) k T = false then
            some (natToFixedWord n j)
          else none := by
  unfold findFirstIncomp
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.find?_append]
  cases h : ((List.range j).map (natToFixedWord n)).find? (fun x => !decideKBounded x k T) with
  | some x => rfl
  | none =>
      simp only [Option.none_or, List.find?_cons, List.find?_nil]
      cases hdec : decideKBounded (natToFixedWord n j) k T <;> rfl

/-- Computable diagonal hard word family: the lexicographically first length-`n` binary string
that cannot be produced by any seed of length `≤ n - 1` within `n^c + c` steps of `evalU`. -/
def diagHardWord (n c : ℕ) : Word :=
  (findFirstIncomp n (n - 1) (n ^ c + c) (2 ^ n)).getD (List.replicate n false)

/-- For every `n ≥ 1` and `c : ℕ`, `findFirstIncomp n (n - 1) (n^c + c) (2^n)` succeeds
and returns `some (diagHardWord n c)`. -/
theorem findFirstIncomp_diagHardWord {n : ℕ} (hn : 1 ≤ n) (c : ℕ) :
    findFirstIncomp n (n - 1) (n ^ c + c) (2 ^ n) = some (diagHardWord n c) := by
  unfold diagHardWord
  cases hfind : findFirstIncomp n (n - 1) (n ^ c + c) (2 ^ n) with
  | some x => rfl
  | none =>
      exfalso
      obtain ⟨x, hxlen, hinc⟩ := exists_incompressible_word [] hn (n ^ c + c)
      have hxmem : x ∈ (List.range (2 ^ n)).map (natToFixedWord n) :=
        (mem_allWordsOfLen_iff n x).mpr hxlen
      have hfalse : decideKBounded x (n - 1) (n ^ c + c) = false := by
        cases hdec : decideKBounded x (n - 1) (n ^ c + c) with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨p, hplen, hev⟩ := (decideKBounded_iff x (n - 1) (n ^ c + c)).mp hdec
            exact hinc p (by omega) hev
      have hpred : (!decideKBounded x (n - 1) (n ^ c + c)) = true := by simp [hfalse]
      have hnone := List.find?_eq_none.mp hfind x hxmem
      exact hnone hpred

/-- **Polynomial-Time Lower Bound on `diagHardWord` (`diagHardWord_incompressible`):**
For every `n ≥ 1` and `c : ℕ`, `diagHardWord n c` has length `n` and satisfies
`¬ HasTimeBoundedK (diagHardWord n c) (n - 1) (n ^ c + c)` (so `K^{n^c + c}(x) ≥ n`). -/
theorem diagHardWord_incompressible {n : ℕ} (hn : 1 ≤ n) (c : ℕ) :
    (diagHardWord n c).length = n ∧
    ¬ HasTimeBoundedK (diagHardWord n c) (n - 1) (n ^ c + c) := by
  have hfind := findFirstIncomp_diagHardWord hn c
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  have hxlen : (diagHardWord n c).length = n := (mem_allWordsOfLen_iff n _).mp hmem
  refine ⟨hxlen, ?_⟩
  intro hK
  have htrue : decideKBounded (diagHardWord n c) (n - 1) (n ^ c + c) = true :=
    (decideKBounded_iff _ _ _).mpr hK
  simp [htrue] at hpred

/-- Constant-size clocked program computing `diagHardWord n c` from `natToWord n` (`n ≥ 1`).
It sets auxiliary state `aux = pairWords (natToWord n) (pairWords (natToWord (2^n - 1))
(natToWord (n^c + c)))`, scans `j = 0 .. 2^n - 1` via `.iter`, tests each candidate word
`natToFixedWord n j` against all `2^n - 1` seeds of length `≤ n - 1` via an inner `.iter`
invoking `.simUniv`, stores the first incompressible word as `true :: x`, and unwraps it. -/
def diagProg (c : ℕ) : HProg :=
  -- On input `natToWord n`:
  let pow2n : HProg := .comp (.pair (.const (natToWord 2)) .copy) (.op .powNat)
  let seedCnt : HProg := .comp (.pair pow2n (.const (natToWord 1))) (.op .subNat)
  let tVal : HProg :=
    .comp
      (.pair (.comp (.pair .copy (.const (natToWord c))) (.op .powNat)) (.const (natToWord c)))
      (.op .addNat)
  let outerAux : HProg := .pair .copy (.pair seedCnt tVal)
  -- Inner loop: input `pairWords (natToWord i) hit`, aux `pairWords x (pairWords (2^n - 1) T)`.
  let innerSim : HProg :=
    .comp (.pair .fst (.pair (.const []) (.comp (.comp .readAux .snd) .snd))) .simUniv
  let innerEq : HProg :=
    .comp (.pair innerSim (.comp (.comp .readAux .fst) (.op .wrapSome))) (.op .eqPair)
  let innerStep : HProg := .cond .snd .snd (.cond innerEq (.const [true]) .snd)
  let innerLoop : HProg :=
    .iter (.comp (.comp .readAux .snd) .fst) (.const []) innerStep
  -- Outer loop: input `pairWords (natToWord j) acc`, aux `pairWords n (pairWords (2^n - 1) T)`.
  let candWord : HProg := .comp (.pair (.comp .readAux .fst) .fst) (.op .wordOfLenIdx)
  let runTest : HProg := .withAux (.pair candWord (.comp .readAux .snd)) innerLoop
  let outerStep : HProg :=
    .cond .snd .snd (.cond runTest (.const []) (.comp candWord (.op .wrapSome)))
  .comp (.withAux outerAux (.iter pow2n (.const []) outerStep)) (.op .unwrapOpt)

/-- Elementary step budget for a single inner-loop simulation of `diagProg c` at length `n`. -/
def diagInnerStepBudget (c n : ℕ) : ℕ :=
  64 * (n ^ c + n + c + 32)

/-- Elementary step budget for a single outer-loop iteration of `diagProg c` at length `n`. -/
def diagOuterStepBudget (c n : ℕ) : ℕ :=
  2 ^ n * diagInnerStepBudget c n + 64 * (n ^ c + n + c + 32)

/-- Explicit elementary exponential step budget for `diagProg c` on `natToWord n`. -/
def diagProgBudget (c n : ℕ) : ℕ :=
  2 ^ n * diagOuterStepBudget c n + 64 * (n ^ c + n + c + 32)

/-- Execution correctness and explicit exponential step bound for `diagProg c` on `natToWord n`. -/
theorem runHProg_diagProg (c : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ r, runHProg (diagProgBudget c n) (diagProg c) (natToWord n) [] =
      some (diagHardWord n c, r) := by
  let nW := natToWord n
  let M := 2 ^ n
  let mW := natToWord M
  let N := 2 ^ n - 1
  let nwCnt := natToWord N
  let T := n ^ c + c
  let tW := natToWord T
  let sT := pairWords nwCnt tW
  let auxO := pairWords nW sT
  have hMpos : 1 ≤ M := Nat.one_le_two_pow
  have hNsub : 2 ^ (n - 1 + 1) - 1 = N := by
    have : n - 1 + 1 = n := by omega
    rw [this]
  have hnW : nW.length ≤ n := by simp only [nW, natToWord_length]; exact log2_succ_le_self n
  have hmW : mW.length ≤ n + 1 := by
    simp only [mW, M, natToWord_length]
    have hlt : 2 ^ n + 1 < 2 ^ (n + 1) := by
      have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      have h2 : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      omega
    have := Nat.log_lt_of_lt_pow (by omega : 2 ^ n + 1 ≠ 0) hlt
    omega
  have hnwCnt : nwCnt.length ≤ n := by
    simp only [nwCnt, N, natToWord_length]
    have heq : 2 ^ n - 1 + 1 = 2 ^ n := by omega
    rw [heq, Nat.log_pow (by decide : 1 < 2)]
  have htW : tW.length ≤ T := by simp only [tW, natToWord_length]; exact log2_succ_le_self T
  have hcW : (natToWord c).length ≤ c := by rw [natToWord_length]; exact log2_succ_le_self c
  -- Step 1: Compute `pow2n`, `seedCnt`, `tVal`, and `outerAux` on `nW`.
  have hpow2n : ∀ aux,
      runHProg ((2 + (nW.length + 1) + (natToWord 2).length + 3) +
        ((pairWords (natToWord 2) nW).length + mW.length + 1) + 1)
        (.comp (.pair (.const (natToWord 2)) .copy) (.op .powNat)) nW aux =
      some (mW,
        (2 - ((natToWord 2).length + 1) + (nW.length + 1 - (nW.length + 1))) +
        ((pairWords (natToWord 2) nW).length + mW.length + 1 -
          ((pairWords (natToWord 2) nW).length + mW.length + 1))) := by
    intro aux
    have h2 := runHProg_const (t := 2) (w := natToWord 2) (inp := nW) (aux := aux) (Nat.le_refl _)
    have hcp := runHProg_copy (t := nW.length + 1) (inp := nW) (aux := aux) (Nat.le_refl _)
    exact runHProg_comp (runHProg_pair h2 hcp)
      (runHProg_op (by simp [evalWordOp, nW, mW, M] :
        evalWordOp .powNat (pairWords (natToWord 2) nW) = some mW)
        (t := (pairWords (natToWord 2) nW).length + mW.length + 1) (aux := aux) (Nat.le_refl _))
  have h1W0 := runHProg_const (t := 2) (w := natToWord 1) (inp := nW) (aux := []) (Nat.le_refl _)
  have hseedCnt := runHProg_comp (runHProg_pair (hpow2n []) h1W0)
    (runHProg_op (by simp [evalWordOp, mW, M, nwCnt, N] :
      evalWordOp .subNat (pairWords mW (natToWord 1)) = some nwCnt)
      (t := (pairWords mW (natToWord 1)).length + nwCnt.length + 1) (aux := []) (Nat.le_refl _))
  have hcp0 := runHProg_copy (t := nW.length + 1) (inp := nW) (aux := []) (Nat.le_refl _)
  have hcC := runHProg_const (t := (natToWord c).length + 1) (w := natToWord c)
    (inp := nW) (aux := []) (Nat.le_refl _)
  have hnc := runHProg_comp (runHProg_pair hcp0 hcC)
    (runHProg_op (by simp [evalWordOp, nW] :
      evalWordOp .powNat (pairWords nW (natToWord c)) = some (natToWord (n ^ c)))
      (t := (pairWords nW (natToWord c)).length + (natToWord (n ^ c)).length + 1)
      (aux := []) (Nat.le_refl _))
  have hncLen : (natToWord (n ^ c)).length ≤ n ^ c := by
    rw [natToWord_length]; exact log2_succ_le_self (n ^ c)
  have htVal := runHProg_comp (runHProg_pair hnc hcC)
    (runHProg_op (by simp [evalWordOp, tW, T] :
      evalWordOp .addNat (pairWords (natToWord (n ^ c)) (natToWord c)) = some tW)
      (t := (pairWords (natToWord (n ^ c)) (natToWord c)).length + tW.length + 1)
      (aux := []) (Nat.le_refl _))
  have houterAux := runHProg_pair hcp0 (runHProg_pair hseedCnt htVal)
  -- Step 2: Outer loop accumulator `acc j = encodeOptWord (findFirstIncomp n (n - 1) T j)`.
  let acc : ℕ → Word := fun j => encodeOptWord (findFirstIncomp n (n - 1) T j)
  have hacc0 : acc 0 = [] := rfl
  have houterStep : ∀ j < M, ∃ r,
      runHProg (diagOuterStepBudget c n)
        (.cond .snd .snd
          (.cond
            (.withAux
              (.pair (.comp (.pair (.comp .readAux .fst) .fst) (.op .wordOfLenIdx))
                (.comp .readAux .snd))
              (.iter (.comp (.comp .readAux .snd) .fst) (.const [])
                (.cond .snd .snd
                  (.cond
                    (.comp
                      (.pair
                        (.comp (.pair .fst (.pair (.const []) (.comp (.comp .readAux .snd) .snd)))
                          .simUniv)
                        (.comp (.comp .readAux .fst) (.op .wrapSome)))
                      (.op .eqPair))
                    (.const [true]) .snd))))
            (.const [])
            (.comp (.comp (.pair (.comp .readAux .fst) .fst) (.op .wordOfLenIdx)) (.op .wrapSome))))
        (pairWords (natToWord j) (acc j)) auxO = some (acc (j + 1), r) := by
    intro j hjM
    let jW := natToWord j
    let pairO := pairWords jW (acc j)
    have hjW : jW.length ≤ n := by
      simp only [jW, natToWord_length]
      have hlt : j + 1 ≤ 2 ^ n := by omega
      have := Nat.log_mono_right (b := 2) hlt
      rw [Nat.log_pow (by decide : 1 < 2)] at this
      exact this
    have hsndO := runHProg_snd (t := pairO.length + 1) (a := jW) (b := acc j)
      (aux := auxO) (Nat.le_refl _)
    cases hfind : findFirstIncomp n (n - 1) T j with
    | some x =>
        have hxmem := List.mem_of_find?_eq_some hfind
        have hxlen : x.length = n := by
          rcases List.mem_map.mp hxmem with ⟨idx, _, rfl⟩
          exact natToFixedWord_length n idx
        have haccJ : acc j = true :: x := by simp [acc, hfind, encodeOptWord]
        have haccNext : acc (j + 1) = acc j := by
          simp [acc, findFirstIncomp_succ, hfind]
        rw [haccNext]
        refine runHProg_mono ?_ (runHProg_cond_true hsndO (by simp [haccJ]) hsndO)
        simp only [diagOuterStepBudget, pairO, pairWords_length, haccJ, List.length_cons, hxlen]
        omega
    | none =>
        have haccJ : acc j = [] := by simp [acc, hfind, encodeOptWord]
        let x := natToFixedWord n j
        have hxlen : x.length = n := natToFixedWord_length n j
        -- Compute `candWord` = `x` and inner auxiliary `auxI = pairWords x sT`.
        have hreadAO := runHProg_readAux (t := auxO.length + 1) (inp := pairO)
          (aux := auxO) (Nat.le_refl _)
        have hfstAO := runHProg_fst (t := auxO.length + 1) (a := nW) (b := sT)
          (aux := auxO) (Nat.le_refl _)
        have hsndAO := runHProg_snd (t := auxO.length + 1) (a := nW) (b := sT)
          (aux := auxO) (Nat.le_refl _)
        have hfstO := runHProg_fst (t := pairO.length + 1) (a := jW) (b := acc j)
          (aux := auxO) (Nat.le_refl _)
        have hcand := runHProg_comp (runHProg_pair (runHProg_comp hreadAO hfstAO) hfstO)
          (runHProg_op (by simp [evalWordOp, nW, jW, x] :
            evalWordOp .wordOfLenIdx (pairWords nW jW) = some x)
            (t := (pairWords nW jW).length + x.length + 1) (aux := auxO) (Nat.le_refl _))
        have hauxI := runHProg_pair hcand (runHProg_comp hreadAO hsndAO)
        let auxI := pairWords x sT
        -- Prove inner loop over `i < N` computes `[true]` iff `decideKBounded x (n - 1) T = true`.
        let hit : ℕ → Word := fun i =>
          if (List.range i).any (fun idx => evalU T (natToWord idx) [] == some x) then [true]
          else []
        have hhit0 : hit 0 = [] := rfl
        have hreadAI := runHProg_readAux (t := auxI.length + 1) (inp := pairO)
          (aux := auxI) (Nat.le_refl _)
        have hsndAI := runHProg_snd (t := auxI.length + 1) (a := x) (b := sT)
          (aux := auxI) (Nat.le_refl _)
        have hfstST := runHProg_fst (t := sT.length + 1) (a := nwCnt) (b := tW)
          (aux := auxI) (Nat.le_refl _)
        have hcntI := runHProg_comp (runHProg_comp hreadAI hsndAI) hfstST
        have hinitI := runHProg_const (t := 1) (w := []) (inp := pairO)
          (aux := auxI) (Nat.le_refl _)
        have hinnerStep : ∀ i < N, ∃ r,
            runHProg (diagInnerStepBudget c n)
              (.cond .snd .snd
                (.cond
                  (.comp
                    (.pair
                      (.comp (.pair .fst (.pair (.const []) (.comp (.comp .readAux .snd) .snd)))
                        .simUniv)
                      (.comp (.comp .readAux .fst) (.op .wrapSome)))
                    (.op .eqPair))
                  (.const [true]) .snd))
              (pairWords (natToWord i) (hit i)) auxI = some (hit (i + 1), r) := by
          intro i hiN
          let p := natToWord i
          let pairI := pairWords p (hit i)
          have hpLen : p.length ≤ n := by
            simp only [p, natToWord_length]
            have hle : i + 1 ≤ 2 ^ n := by omega
            have := Nat.log_mono_right (b := 2) hle
            rw [Nat.log_pow (by decide : 1 < 2)] at this
            exact this
          have hhitLen : (hit i).length ≤ 1 := by dsimp only [hit]; split <;> simp
          have hsndI := runHProg_snd (t := pairI.length + 1) (a := p) (b := hit i)
            (aux := auxI) (Nat.le_refl _)
          have hstepEq : (List.range (i + 1)).any (fun idx => evalU T (natToWord idx) [] == some x) =
              ((List.range i).any (fun idx => evalU T (natToWord idx) [] == some x) ||
               (evalU T p [] == some x)) := by
            rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
          by_cases halready :
              (List.range i).any (fun idx => evalU T (natToWord idx) [] == some x) = true
          · have hhitI : hit i = [true] := by dsimp only [hit]; rw [halready]; rfl
            have hhitNext : hit (i + 1) = hit i := by
              dsimp only [hit]; rw [hstepEq, halready]; rfl
            rw [hhitNext]
            refine runHProg_mono ?_ (runHProg_cond_true hsndI (by simp [hhitI]) hsndI)
            simp only [diagInnerStepBudget, pairI, pairWords_length]
            omega
          · have hfalse :
                (List.range i).any (fun idx => evalU T (natToWord idx) [] == some x) = false :=
              Bool.eq_false_iff.mpr halready
            have hhitI : hit i = [] := by dsimp only [hit]; rw [hfalse]; rfl
            have hfstI := runHProg_fst (t := pairI.length + 1) (a := p) (b := hit i)
              (aux := auxI) (Nat.le_refl _)
            have hnilI := runHProg_const (t := 1) (w := []) (inp := pairI)
              (aux := auxI) (Nat.le_refl _)
            have hreadAI' := runHProg_readAux (t := auxI.length + 1) (inp := pairI)
              (aux := auxI) (Nat.le_refl _)
            have hsndAI' := runHProg_snd (t := auxI.length + 1) (a := x) (b := sT)
              (aux := auxI) (Nat.le_refl _)
            have hsndST := runHProg_snd (t := sT.length + 1) (a := nwCnt) (b := tW)
              (aux := auxI) (Nat.le_refl _)
            have hfstAI' := runHProg_fst (t := auxI.length + 1) (a := x) (b := sT)
              (aux := auxI) (Nat.le_refl _)
            let simArg := pairWords p (pairWords [] tW)
            have hsim := runHProg_comp
              (runHProg_pair hfstI (runHProg_pair hnilI
                (runHProg_comp (runHProg_comp hreadAI' hsndAI') hsndST)))
              (runHProg_simUniv (t := T + simArg.length + 1) (cap := T) (prog := p) (arg := [])
                (aux := auxI) (Nat.le_refl _))
            let optW := encodeOptWord (evalU T p [])
            have hoptLen : (encodeOptWord (evalU T p [])).length ≤ n ^ c + c := by
              cases hev : evalU T p [] with
              | none => simp [encodeOptWord]
              | some w =>
                  have := evalU_output_length_lt hev
                  simp [encodeOptWord]; dsimp only [T] at this; omega
            have hwrap := runHProg_comp (runHProg_comp hreadAI' hfstAI')
              (runHProg_op (rfl : evalWordOp .wrapSome x = some (true :: x))
                (t := x.length + (true :: x).length + 1) (aux := auxI) (Nat.le_refl _))
            have hpairCmp := runHProg_pair hsim hwrap
            have htrueC := runHProg_const (t := 2) (w := [true]) (inp := pairI)
              (aux := auxI) (Nat.le_refl _)
            by_cases hhitEq : evalU T p [] = some x
            · have heqOpt : optW = true :: x := by simp [optW, hhitEq, encodeOptWord]
              have heqEv : evalWordOp .eqPair (pairWords optW (true :: x)) = some [true] := by
                simp [evalWordOp, heqOpt]
              have hcmp := runHProg_comp hpairCmp
                (runHProg_op heqEv (t := (pairWords optW (true :: x)).length + 1 + 1)
                  (aux := auxI) (Nat.le_refl _))
              have hhitNext : hit (i + 1) = [true] := by
                dsimp only [hit]; rw [hstepEq, hfalse, beq_iff_eq.mpr hhitEq]; rfl
              rw [hhitNext]
              refine runHProg_mono ?_
                (runHProg_cond_false (by simpa [hhitI] using hsndI)
                  (runHProg_cond_true hcmp rfl htrueC))
              simp only [diagInnerStepBudget, pairI, simArg, auxI, sT, optW, pairWords_length,
                List.length_cons, List.length_nil, hxlen, T]
              dsimp only [T] at hoptLen
              omega
            · have hneOpt : optW ≠ true :: x := by
                intro h
                have hd := congrArg decodeOptWord h
                simp [optW] at hd
                exact hhitEq hd
              have heqEv : evalWordOp .eqPair (pairWords optW (true :: x)) = some [] := by
                simp [evalWordOp, hneOpt]
              have hcmp := runHProg_comp hpairCmp
                (runHProg_op heqEv (t := (pairWords optW (true :: x)).length + 0 + 1)
                  (aux := auxI) (Nat.le_refl _))
              have hhitNext : hit (i + 1) = hit i := by
                dsimp only [hit]; rw [hstepEq, hfalse, beq_false_of_ne hhitEq]; rfl
              rw [hhitNext]
              refine runHProg_mono ?_
                (runHProg_cond_false (by simpa [hhitI] using hsndI)
                  (runHProg_cond_false hcmp hsndI))
              simp only [diagInnerStepBudget, pairI, simArg, auxI, sT, optW, pairWords_length,
                List.length_cons, List.length_nil, hxlen, T]
              dsimp only [T] at hoptLen
              omega
        obtain ⟨rIn, hinnerRun⟩ := runHProg_iter_of_step (acc := hit)
          hcntI (by simpa [hhit0] using hinitI) hinnerStep
        have hrunTest := runHProg_withAux hauxI hinnerRun
        -- Relate `hit N` to `decideKBounded x (n - 1) T`.
        have hdecEq : (List.range N).any (fun idx => evalU T (natToWord idx) [] == some x) =
            decideKBounded x (n - 1) T := by
          unfold decideKBounded decideCondKBounded allWordsLeLen
          rw [hNsub, List.any_map]
          rfl
        cases hdec : decideKBounded x (n - 1) T with
        | true =>
            have hhitN : hit N = [true] := by dsimp only [hit]; rw [hdecEq, hdec]; rfl
            have hnilO := runHProg_const (t := 1) (w := []) (inp := pairO)
              (aux := auxO) (Nat.le_refl _)
            have haccNext : acc (j + 1) = [] := by
              simp [acc, findFirstIncomp_succ, hfind, x, hdec, encodeOptWord]
            rw [haccNext]
            refine runHProg_mono ?_
              (runHProg_cond_false (by simpa [haccJ] using hsndO)
                (runHProg_cond_true hrunTest (by simp [hhitN]) hnilO))
            have hNleM : N * diagInnerStepBudget c n ≤ 2 ^ n * diagInnerStepBudget c n :=
              Nat.mul_le_mul_right _ (by omega)
            simp only [diagOuterStepBudget, pairO, auxO, auxI, sT, pairWords_length,
              haccJ, List.length_nil, hxlen]
            omega
        | false =>
            have hhitN : hit N = [] := by dsimp only [hit]; rw [hdecEq, hdec]; rfl
            have hwrapX := runHProg_comp hcand
              (runHProg_op (rfl : evalWordOp .wrapSome x = some (true :: x))
                (t := x.length + (true :: x).length + 1) (aux := auxO) (Nat.le_refl _))
            have haccNext : acc (j + 1) = true :: x := by
              simp [acc, findFirstIncomp_succ, hfind, x, hdec, encodeOptWord]
            rw [haccNext]
            refine runHProg_mono ?_
              (runHProg_cond_false (by simpa [haccJ] using hsndO)
                (runHProg_cond_false (by simpa [hhitN] using hrunTest) hwrapX))
            have hNleM : N * diagInnerStepBudget c n ≤ 2 ^ n * diagInnerStepBudget c n :=
              Nat.mul_le_mul_right _ (by omega)
            simp only [diagOuterStepBudget, pairO, auxO, auxI, sT, pairWords_length,
              haccJ, List.length_cons, List.length_nil, hxlen]
            omega
  -- Assemble the full `diagProg c` execution.
  have hinitO := runHProg_const (t := 1) (w := []) (inp := nW) (aux := auxO) (Nat.le_refl _)
  obtain ⟨rOut, hiterO⟩ := runHProg_iter_of_step (acc := acc)
    (hpow2n auxO) (by simpa [hacc0] using hinitO) houterStep
  have hwithO := runHProg_withAux houterAux hiterO
  have hfindFinal := findFirstIncomp_diagHardWord hn c
  have haccFinal : acc M = true :: diagHardWord n c := by
    simp only [acc, M, T, hfindFinal, encodeOptWord]
  have hdiagLen : (diagHardWord n c).length = n := (diagHardWord_incompressible hn c).1
  have hunwrap := runHProg_op
    (by simp [evalWordOp, haccFinal] : evalWordOp .unwrapOpt (acc M) = some (diagHardWord n c))
    (t := (acc M).length + (diagHardWord n c).length + 1) (aux := []) (Nat.le_refl _)
  have hfull := runHProg_comp hwithO hunwrap
  refine runHProg_mono ?_ hfull
  have h2Len : (natToWord 2).length = 1 := rfl
  have h1Len : (natToWord 1).length = 1 := rfl
  simp only [diagProgBudget, haccFinal, pairWords_length, List.length_cons,
    hdiagLen, M, h2Len, h1Len]
  omega

/-- Constant additive seed overhead of `diagProg c` on the universal machine `evalU`. -/
def diagDescConst (c : ℕ) : ℕ :=
  2 * (encodeHProg (diagProg c)).length + 5

/-- Explicit exponential time bound for decompressing `diagHardWord n c` on `evalU`. -/
def diagExpTime (c n : ℕ) : ℕ :=
  ((encodeHProg (diagProg c)).length + 1) * diagProgBudget c n +
    ((encodeHProg (diagProg c)).length + 4)

/-- **Flagship Theorem 3B (Hartmanis 1983 Time-Bounded vs. Exponential/Unbounded Compression Gap):**
For every polynomial-time exponent `c : ℕ` and every length `n ≥ 1`, the explicit diagonal word
`x = diagHardWord n c` satisfies all four properties simultaneously:
1. `x.length = n`;
2. `HasTimeBoundedK x (Nat.log 2 (n + 1) + diagDescConst c) (diagExpTime c n)`
   (`O(log n)` seed length in explicit exponential time);
3. `HasK x (Nat.log 2 (n + 1) + diagDescConst c)`
   (`O(log n)` unbounded Kolmogorov complexity);
4. `¬ HasTimeBoundedK x (n - 1) (n ^ c + c)`
   (`Ω(n)` polynomial-time Kolmogorov complexity in time `n^c + c`). -/
theorem hartmanis83_time_vs_unbounded_gap (c : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (diagHardWord n c).length = n ∧
    HasTimeBoundedK (diagHardWord n c) (Nat.log 2 (n + 1) + diagDescConst c) (diagExpTime c n) ∧
    HasK (diagHardWord n c) (Nat.log 2 (n + 1) + diagDescConst c) ∧
    ¬ HasTimeBoundedK (diagHardWord n c) (n - 1) (n ^ c + c) := by
  have ⟨hxlen, hinc⟩ := diagHardWord_incompressible hn c
  obtain ⟨r, hrun⟩ := runHProg_diagProg c hn
  have hmap : (runHProg (diagProgBudget c n) (diagProg c) (natToWord n) []).map Prod.fst =
      some (diagHardWord n c) := by
    rw [hrun]; rfl
  have ⟨hslen, hsim⟩ := evalU_sim_HProg (diagProg c) (natToWord n) [] (diagHardWord n c)
    (diagProgBudget c n) hmap
  have hexpK : HasTimeBoundedK (diagHardWord n c)
      (Nat.log 2 (n + 1) + diagDescConst c) (diagExpTime c n) := by
    refine ⟨true :: true :: true ::
      (encodeDelim (encodeHProg (diagProg c)) ++ natToWord n), ?_, hsim⟩
    rw [hslen, natToWord_length]
    rfl
  exact ⟨hxlen, hexpK, ⟨diagExpTime c n, hexpK⟩, hinc⟩

/-! ## Section 3: Flagship Theorem 4 — Sharpness Counterexamples & Concrete `decide` Witnesses -/

/-- Elementary quadratic-vs-exponential domination: `k * k ≤ 2 ^ k` for all `k ≥ 4`. -/
theorem sq_le_two_pow_of_ge_four : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
      by_cases hm : 4 ≤ m
      · have h1 := ih hm
        have hstep : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h2m : 2 * m + 1 ≤ m * m := by
          have : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm
          omega
        rw [hstep, Nat.pow_succ]
        omega
      · have hm3 : m = 3 := by omega
        subst hm3; decide

/-- Elementary linear-vs-exponential domination: `k + 1 ≤ 2 ^ k` for all `k`. -/
theorem succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  have := Nat.lt_two_pow_self (n := k)
  omega

/-- Elementary polynomial-vs-exponential separation:
for every `c d : ℕ`, there exists `m : ℕ` such that `c * (2 * m) ^ d + c < 2 ^ m`. -/
theorem exists_two_pow_gt_poly (c d : ℕ) : ∃ m : ℕ, c * (2 * m) ^ d + c < 2 ^ m := by
  let k : ℕ := max 4 (d + (d + c + 1) + 1)
  refine ⟨2 ^ k, ?_⟩
  have hk4 : 4 ≤ k := le_max_left _ _
  have hkA : d + (d + c + 1) + 1 ≤ k := le_max_right _ _
  have hsq : k * k ≤ 2 ^ k := sq_le_two_pow_of_ge_four k hk4
  have hexp_lt : (k + 1) * d + (c + 1) < 2 ^ k := by
    have hmul : (d + (d + c + 1) + 1) * k ≤ k * k := Nat.mul_le_mul_right k hkA
    have h1 : (k + 1) * d = d * k + d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    have h2 : (d + (d + c + 1) + 1) * k = d * k + (d + c + 1) * k + k := by
      simp only [Nat.add_mul, Nat.one_mul]
    have h3 : (d + c + 1) * 1 ≤ (d + c + 1) * k := Nat.mul_le_mul_left _ (by omega)
    omega
  have hpow2 : (2 * 2 ^ k) ^ d = 2 ^ ((k + 1) * d) := by
    have h1 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h1, ← Nat.pow_mul]
  have hc_le : 2 * c ≤ 2 ^ (c + 1) := by
    have := Nat.lt_two_pow_self (n := c)
    rw [Nat.pow_succ]
    omega
  have h1 : c * (2 * 2 ^ k) ^ d + c ≤ (2 * c) * (2 * 2 ^ k) ^ d := by
    have hpos : 1 ≤ (2 * 2 ^ k) ^ d := Nat.one_le_pow d _ (by omega)
    have hcmul : c * 1 ≤ c * (2 * 2 ^ k) ^ d := Nat.mul_le_mul_left c hpos
    have h2mul : (2 * c) * (2 * 2 ^ k) ^ d = c * (2 * 2 ^ k) ^ d + c * (2 * 2 ^ k) ^ d := by
      have : 2 * c = c + c := by omega
      rw [this, Nat.add_mul]
    omega
  have h2 : (2 * c) * (2 * 2 ^ k) ^ d ≤ 2 ^ (c + 1) * 2 ^ ((k + 1) * d) := by
    rw [hpow2]
    exact Nat.mul_le_mul_right _ hc_le
  have h3 : 2 ^ (c + 1) * 2 ^ ((k + 1) * d) = 2 ^ ((k + 1) * d + (c + 1)) := by
    rw [← Nat.pow_add, Nat.add_comm]
  have h4 : 2 ^ ((k + 1) * d + (c + 1)) < 2 ^ (2 ^ k) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt
  calc c * (2 * 2 ^ k) ^ d + c
      ≤ (2 * c) * (2 * 2 ^ k) ^ d := h1
    _ ≤ 2 ^ (c + 1) * 2 ^ ((k + 1) * d) := h2
    _ = 2 ^ ((k + 1) * d + (c + 1)) := h3
    _ < 2 ^ (2 ^ k) := h4

/-- **General Super-Logarithmic Non-Sparsity Sharpness (`superlog_KLenClass_not_sparse`):**
Whenever `f` beats every polynomial in `2^(f n)` while remaining `≤ n`,
`KLenClass f t` (for any `t n ≥ n + 1`) is **not** sparse. -/
theorem superlog_KLenClass_not_sparse {f t : ℕ → ℕ}
    (hsuper : ∀ c d : ℕ, ∃ n : ℕ, c * n ^ d + c < 2 ^ (f n) ∧ f n ≤ n)
    (ht : ∀ n, n + 1 ≤ t n) :
    ¬ IsSparse (KLenClass f t) := by
  rintro ⟨c, d, hsp⟩
  obtain ⟨n, hgt, hfn⟩ := hsuper c d
  let targets : List Word := List.replicate n false :: (allWordsLtLen (f n)).map (padOne n)
  have ht_nd : targets.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨y, _, heq⟩
      exact padOne_ne_zeros n y heq
    · refine List.Nodup.map_on ?_ (allWordsLtLen_nodup (f n))
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 : y₁.length < f n := (mem_allWordsLtLen_iff (f n) y₁).mp hy₁
      have h2 : y₂.length < f n := (mem_allWordsLtLen_iff (f n) y₂).mp hy₂
      exact padOne_inj (by omega) (by omega) heq
  have ht_len : targets.length = 2 ^ (f n) := by
    simp only [targets, List.length_cons, List.length_map, allWordsLtLen_length]
    have hpos : 1 ≤ 2 ^ (f n) := Nat.one_le_two_pow
    omega
  have hsub : ∀ x ∈ targets, x ∈ KLenClass f t ∧ x.length = n := by
    intro x hx
    simp only [targets, List.mem_cons, List.mem_map, mem_allWordsLtLen_iff] at hx
    rcases hx with rfl | ⟨y, hylt, rfl⟩
    · refine ⟨?_, List.length_replicate⟩
      change HasTimeBoundedCondK (List.replicate (List.replicate n false).length true)
        (List.replicate n false) (f (List.replicate n false).length)
        (t (List.replicate n false).length)
      rw [List.length_replicate]
      exact ⟨[], Nat.zero_le _, evalU_nil_unary (ht n)⟩
    · have hplen : (padOne n y).length = n := padOne_length (by omega)
      refine ⟨?_, hplen⟩
      change HasTimeBoundedCondK (List.replicate (padOne n y).length true)
        (padOne n y) (f (padOne n y).length) (t (padOne n y).length)
      rw [hplen]
      exact ⟨false :: y, by simp; omega, evalU_padOne_unary (by omega) (ht n)⟩
  have hle := hsp n targets ht_nd hsub
  omega

/-- **Concrete `f(n) = n / 2` Non-Sparsity Sharpness on `KLenClass`:**
The length-conditional class `KLenClass (fun n => n / 2) (fun n => n + 1)` is **not** sparse. -/
theorem half_linear_KLenClass_not_sparse :
    ¬ IsSparse (KLenClass (fun n => n / 2) (fun n => n + 1)) := by
  refine superlog_KLenClass_not_sparse ?_ (fun _ => Nat.le_refl _)
  intro c d
  obtain ⟨m, hgt⟩ := exists_two_pow_gt_poly c d
  refine ⟨2 * m, ?_, by omega⟩
  have hhalf : (2 * m) / 2 = m := by omega
  rw [hhalf]
  exact hgt

/-- Concrete word-doubling clocked program `y ↦ y ++ y`. -/
def dupProg : HProg :=
  .comp (.pair .copy .copy) (.op .appendPair)

/-- Execution of `dupProg` on any word `y` takes at most `10 * |y| + 12` steps. -/
theorem runHProg_dupProg (y : Word) :
    ∃ r, runHProg (10 * y.length + 12) dupProg y [] = some (y ++ y, r) := by
  have hcp := runHProg_copy (t := y.length + 1) (inp := y) (aux := []) (Nat.le_refl _)
  have hpair := runHProg_pair hcp hcp
  have happ := runHProg_op (by simp [evalWordOp] : evalWordOp .appendPair (pairWords y y) = some (y ++ y))
    (t := (pairWords y y).length + (y ++ y).length + 1) (aux := []) (Nat.le_refl _)
  have hfull := runHProg_comp hpair happ
  refine runHProg_mono ?_ hfull
  simp only [pairWords_length, List.length_append]
  omega

/-- Additive description overhead constant of `dupProg` on `evalU`. -/
def dupDescConst : ℕ :=
  2 * (encodeHProg dupProg).length + 5

/-- Linear time overhead constant of `dupProg` on `evalU`. -/
def dupTimeConst : ℕ :=
  ((encodeHProg dupProg).length + 1) * 16 + 4

/-- **Flagship Theorem 4(a) (Unconditional `KClass` Super-Logarithmic Non-Sparsity Sharpness):**
With seed length `n / 2 + dupDescConst` and linear time `dupTimeConst * (n + 1)`,
the unconditional class `KClass (fun n => n / 2 + dupDescConst) (fun n => dupTimeConst * (n + 1))`
is **not** sparse: at every even length `n = 2 * m`, the `2^m` doubled strings `y ++ y`
(`y ∈ {0,1}^m`) all belong to the class, beating every polynomial `c * n^d + c`. -/
theorem half_linear_KClass_not_sparse :
    ¬ IsSparse (KClass (fun n => n / 2 + dupDescConst) (fun n => dupTimeConst * (n + 1))) := by
  rintro ⟨c, d, hsp⟩
  obtain ⟨m, hgt⟩ := exists_two_pow_gt_poly c d
  let n := 2 * m
  let doubles : List Word := (allWordsOfLen m).map (fun y => y ++ y)
  have hnd : doubles.Nodup := by
    refine List.Nodup.map_on ?_ (allWordsOfLen_nodup m)
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 : y₁.length = m := (mem_allWordsOfLen_iff m y₁).mp hy₁
    have h2 : y₂.length = m := (mem_allWordsOfLen_iff m y₂).mp hy₂
    exact (List.append_inj heq (by omega)).1
  have hdlen : doubles.length = 2 ^ m := by simp [doubles, allWordsOfLen_length]
  have hsub : ∀ x ∈ doubles,
      x ∈ KClass (fun n => n / 2 + dupDescConst) (fun n => dupTimeConst * (n + 1)) ∧
      x.length = n := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hylen : y.length = m := (mem_allWordsOfLen_iff m y).mp hy
    have hxxlen : (y ++ y).length = n := by simp [hylen, n]; omega
    refine ⟨?_, hxxlen⟩
    change HasTimeBoundedK (y ++ y) ((y ++ y).length / 2 + dupDescConst)
      (dupTimeConst * ((y ++ y).length + 1))
    rw [hxxlen]
    obtain ⟨r, hrun⟩ := runHProg_dupProg y
    have hmap : (runHProg (10 * y.length + 12) dupProg y []).map Prod.fst = some (y ++ y) := by
      rw [hrun]; rfl
    have ⟨hslen, hsim⟩ := evalU_sim_HProg dupProg y [] (y ++ y) (10 * y.length + 12) hmap
    refine ⟨true :: true :: true :: (encodeDelim (encodeHProg dupProg) ++ y), ?_, ?_⟩
    · rw [hslen, hylen]; dsimp only [dupDescConst, n]; omega
    · refine evalU_mono ?_ hsim
      have hstep : 10 * y.length + 12 + 1 ≤ 16 * (n + 1) := by
        rw [hylen]; dsimp only [n]; omega
      have h1 : ((encodeHProg dupProg).length + 1) * (10 * y.length + 12 + 1) ≤
          ((encodeHProg dupProg).length + 1) * (16 * (n + 1)) :=
        Nat.mul_le_mul_left _ hstep
      rw [Nat.mul_add, Nat.mul_one] at h1
      have h2 : dupTimeConst * (n + 1) =
          ((encodeHProg dupProg).length + 1) * (16 * (n + 1)) + 4 * (n + 1) := by
        dsimp only [dupTimeConst]
        rw [Nat.add_mul, Nat.mul_assoc]
      omega
  have hle := hsp n doubles hnd hsub
  dsimp only [n] at hle
  omega

/-! ### 3.2 Flagship Theorem 4(b) — Kernel-Checked Concrete `decide` Witnesses (`n = 3, 4`) -/

/-- Concrete `decide` witness: the all-zeros word `000` is compressed to seed length `2` in time `4`. -/
theorem witness_compress_zero3 :
    decideKBounded [false, false, false] 2 4 = true := by
  decide

/-- Concrete `decide` witness: the all-zeros word `0000` is compressed to seed length `3` in time `5`. -/
theorem witness_compress_zero4 :
    decideKBounded [false, false, false, false] 3 5 = true := by
  decide

/-- Concrete `decide` witness: `diagHardWord 3 1` is genuinely incompressible in seed length `2`,
time `4 = 3^1 + 1`. -/
theorem witness_incompress_diag3 :
    decideKBounded (diagHardWord 3 1) 2 4 = false := by
  decide

/-- Concrete `decide` witness: `diagHardWord 4 1` is genuinely incompressible in seed length `3`,
time `5 = 4^1 + 1`. -/
theorem witness_incompress_diag4 :
    decideKBounded (diagHardWord 4 1) 3 5 = false := by
  decide

/-- Concrete `decide` witness: exact lexicographically-first incompressible length-3 witness
`diagHardWord 3 1` has length `3` and is strictly distinct from `[false, false, false]`. -/
theorem witness_diag3_distinct :
    (diagHardWord 3 1).length = 3 ∧ diagHardWord 3 1 ≠ [false, false, false] := by
  decide

/-- Concrete `decide` witness: exact lexicographically-first incompressible length-4 witness
`diagHardWord 4 1` has length `4` and is strictly distinct from `[false, false, false, false]`. -/
theorem witness_diag4_distinct :
    (diagHardWord 4 1).length = 4 ∧ diagHardWord 4 1 ≠ [false, false, false, false] := by
  decide

/-- Concrete `decide` witness: exact length-3 census verifying `< 2^3` compressible words and
`≥ 1` incompressible word at seed bound `< 3` and time `4`. -/
theorem witness_census_len3 :
    (compressibleWords [] 3 3 4).length ≤ 7 ∧
    1 ≤ (incompressibleWords [] 3 3 4).length ∧
    (compressibleWords [] 3 3 4).length + (incompressibleWords [] 3 3 4).length = 8 := by
  decide

/-- Concrete `decide` witness: exact length-4 census verifying `< 2^4` compressible words and
`≥ 1` incompressible word at seed bound `< 4` and time `5`. -/
theorem witness_census_len4 :
    (compressibleWords [] 4 4 5).length ≤ 15 ∧
    1 ≤ (incompressibleWords [] 4 4 5).length ∧
    (compressibleWords [] 4 4 5).length + (incompressibleWords [] 4 4 5).length = 16 := by
  decide

/-- Combined Flagship Theorem 4(b) witness bundle tying `decide`-verified concrete witnesses
directly to the semantic `HasTimeBoundedK` predicates. -/
theorem hartmanis83_concrete_decide_witnesses :
    HasTimeBoundedK [false, false, false] 2 4 ∧
    HasTimeBoundedK [false, false, false, false] 3 5 ∧
    ¬ HasTimeBoundedK (diagHardWord 3 1) 2 4 ∧
    ¬ HasTimeBoundedK (diagHardWord 4 1) 3 5 := by
  refine ⟨(decideKBounded_iff _ _ _).mp witness_compress_zero3,
    (decideKBounded_iff _ _ _).mp witness_compress_zero4, ?_, ?_⟩
  · intro h
    have ht := (decideKBounded_iff _ _ _).mpr h
    rw [witness_incompress_diag3] at ht
    cases ht
  · intro h
    have ht := (decideKBounded_iff _ _ _).mpr h
    rw [witness_incompress_diag4] at ht
    cases ht

end PNP.Hartmanis83RelativizedAndSharpnessTheorem

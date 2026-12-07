/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Allender87PRGAndKolmDistCore
import PNP.Allender87SparsePPrintableCore

/-!
# Allender (1987) Consequences, Range-Distinguisher Sharpness, and Kernel-Checked Witnesses

This module proves Flagship Theorems 2 and 3 of our formalization of Eric W. Allender, *Some
consequences of the existence of pseudorandom generators* (STOC 1987, pp. 151–159,
`doi:10.1145/28395.28412`; *J. Comput. System Sci.* 39(1):101–124, 1989):

1. **Flagship Theorem 2A — `P`-Printable ↔ Sparse + Index-Compressible Characterization
   (`pPrintable_iff_sparse_and_compressible`, `pPrintable_subset_kt_log`):**
   - A language `L : BitLang` is `P`-printable iff `L` admits a polynomially bounded index decoder
     `Fin (D.bound n) → Option (Fin (2 ^ n))` whose image is exact `slice L n`, placing every
     accepting string inside `K^t(O(log n))` under the induced decompressor.
2. **Flagship Theorem 2B — PRGs Yield Constructive High-`K^t` Incompressible Strings
   (`allender87_prg_implies_incompressible_complement`):**
   - Any PRG fooling `K^t`-compressibility tests below the sparsity threshold outputs exclusively
     `(U, k(n), t(n))`-incompressible strings while simultaneously avoiding every easy sparse set.
3. **Flagship Theorem 2C & 3A — Range-Distinguisher Sharpness & Circuit Separation
   (`prg_cannot_fool_own_range`, `log_seed_prg_separates_range_from_fooled_class`,
   `allender87_prg_implies_not_in_ppoly`):**
   - Unconditionally, for EVERY generator `G : PRG s n` with `s < n`, the range indicator
     `setTest G.image` achieves exact distinguishing advantage `1 - |G.image| / 2 ^ n ≥ 1 - 2 ^ s / 2 ^ n ≥ 1 / 2`.
   - Hence no stretching PRG can fool a distinguisher class containing its own range language
     `prgRangeLang G`, yielding `prgRangeLang G ∉ SIZE(S)` (and `prgRangeLang G ∉ P/poly` when `G`
     fools all polynomial-size circuits).
4. **Flagship Theorem 3B — Concrete Kernel-Checked `decide` Witnesses & Orthogonal-Array Sharpness:**
   - `parityPRG2to3 : PRG 2 3` (`Fin 4 → Fin 8`): fools all 1-bit projections and all distinct
     2-bit parities with exact bias `0`.
   - `linearPRG2to4 : PRG 2 4` (`Fin 4 → Fin 16`): `|Range| = 4`, density `1 / 4`, fools all
     1-bit projections and all 2-bit parities on `{0, 1, 2}` with exact bias `0`, distinguished
     with exact advantage `3 / 4` by `Range` and `3 / 16` by `{G(0)}`.
   - `no_fin4_to_fin16_zero_bias_all_pairs`: exact sharpness proof that NO generator
     `Fin 4 → Fin 16` can simultaneously have bias `0` on all four 1-bit projections and all six
     2-bit parities (Rao / Plackett–Burman pairwise-independence bound `4 < 4 + 1`).
   - `hadamardPRG3to5 : PRG 3 5` (`Fin 8 → Fin 32`): `|Range| = 8`, density `1 / 4`, fools ALL
     5 1-bit projections AND ALL 10 distinct 2-bit parities with exact bias `0`, distinguished with
     exact advantage `3 / 4` by `Range` and `3 / 32` by `{G(0)}`.
   - Concrete `decide` verification of `allender87_prg_hitting_set_derand` majority vote on
     explicit `BPP`-margin predicates over `Fin 16`.
-/

set_option autoImplicit false

namespace PNP.Allender87PRGConsequencesAndSharpnessTheorem

open PNP.Allender87PRGAndKolmDistCore
open PNP.Allender87SparsePPrintableCore

/-! ## Section 1: Flagship Theorem 2A — `P`-Printable ↔ Sparse + Low-Complexity Index -/

/-- A concrete polynomially bounded index decoder: assigns to each length `n` a polynomial index
range `Fin (bound n)` and maps each short index to an optional `n`-bit string. -/
structure BoundedIndexDecoder where
  -- Explicit polynomial index-space size `bound n`.
  bound : ℕ → ℕ
  -- Leading coefficient of the polynomial bound.
  polyC : ℕ
  -- Exponent of the polynomial bound.
  polyK : ℕ
  -- Polynomial growth certificate: `bound n ≤ polyC * (n + 1) ^ polyK + polyC`.
  bound_le_poly : ∀ n, bound n ≤ polyC * (n + 1) ^ polyK + polyC
  -- Index-to-string decompression function.
  decode : ∀ n, Fin (bound n) → Option (Fin (2 ^ n))

/-- Language `L` is sparse and index-compressible when some `BoundedIndexDecoder` surjects onto
`slice L n` at every length `n`. -/
def IsSparseAndIndexCompressible (L : BitLang) : Prop :=
  ∃ D : BoundedIndexDecoder,
    ∀ n x, L n x = true ↔ ∃ i : Fin (D.bound n), D.decode n i = some x

/-- Every language with a `BoundedIndexDecoder` is polynomially sparse. -/
theorem isSparseAndIndexCompressible_implies_polySparse {L : BitLang}
    (h : IsSparseAndIndexCompressible L) :
    IsPolySparse L := by
  rcases h with ⟨D, hD⟩
  refine ⟨D.polyC, D.polyK, fun n => ?_⟩
  have hsub : slice L n ⊆ Finset.univ.biUnion (fun i : Fin (D.bound n) => (D.decode n i).toFinset) := by
    intro x hx
    rw [mem_slice_iff, hD n x] at hx
    rcases hx with ⟨i, hi⟩
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, Option.mem_toFinset.mpr hi⟩
  calc (slice L n).card
      ≤ (Finset.univ.biUnion (fun i : Fin (D.bound n) => (D.decode n i).toFinset)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i : Fin (D.bound n), ((D.decode n i).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin (D.bound n), 1 := by
        apply Finset.sum_le_sum
        intro i _
        cases D.decode n i <;> simp
    _ = D.bound n := by simp
    _ ≤ D.polyC * (n + 1) ^ D.polyK + D.polyC := D.bound_le_poly n

/-- **Flagship Theorem 2A (`pPrintable_iff_sparse_and_compressible`):**
A language `L : BitLang` is `P`-printable iff `L` is sparse and every `x ∈ slice L n` admits a
polynomially bounded (`O(log n)`-bit) index seed recoverable by a `BoundedIndexDecoder`. -/
theorem pPrintable_iff_sparse_and_compressible (L : BitLang) :
    IsPPrintable L ↔ IsSparseAndIndexCompressible L := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨{
      bound := fun n => (P.enum n).length
      polyC := P.polyC
      polyK := P.polyK
      bound_le_poly := fun n => le_trans (P.length_le_steps n) (P.steps_le_poly n)
      decode := fun n i => some ((P.enum n)[i.val]'i.isLt)
    }, fun n x => ?_⟩
    rw [hP n x]
    constructor
    · intro hmem
      rcases List.getElem_of_mem hmem with ⟨i, hi, hget⟩
      exact ⟨⟨i, hi⟩, congrArg some hget⟩
    · rintro ⟨i, hi⟩
      simp only [Option.some.injEq] at hi
      rw [← hi]
      exact List.getElem_mem i.isLt
  · rintro ⟨D, hD⟩
    refine ⟨{
      enum := fun n => (List.finRange (D.bound n)).filterMap (D.decode n)
      steps := D.bound
      polyC := D.polyC
      polyK := D.polyK
      length_le_steps := fun n => by
        calc ((List.finRange (D.bound n)).filterMap (D.decode n)).length
            ≤ (List.finRange (D.bound n)).length := List.length_filterMap_le _ _
          _ = D.bound n := List.length_finRange
      steps_le_poly := D.bound_le_poly
    }, fun n x => ?_⟩
    rw [hD n x, List.mem_filterMap]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, List.mem_finRange i, hi⟩
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩

/-- Concrete `Decompressor` induced by a `PPrinter`: interprets an `m`-bit seed as an index into
`P.enum n` and outputs `(P.enum n)[p.val]?` within time `P.steps n`. -/
def pPrinterDecompressor (P : PPrinter) : Decompressor where
  decomp n _ p := (P.enum n)[p.val]?
  time n _ := P.steps n

/-- Every accepting string of a `P`-printable language has `O(log n)` time-bounded description
complexity (`≤ Nat.log 2 (P.steps n) + 1` bits in time `P.steps n`). -/
theorem pPrintable_subset_kt_log {L : BitLang} {P : PPrinter}
    (hP : IsPrintedBy L P) (n : ℕ) (x : Fin (2 ^ n)) (hx : L n x = true) :
    IsKtCompressible (pPrinterDecompressor P) (Nat.log 2 (P.steps n) + 1) (P.steps n) x := by
  rcases isPPrintable_implies_compressible_index hP n x hx with ⟨i, hi, _, hget, hpow⟩
  refine ⟨Nat.log 2 (P.steps n) + 1, ⟨i, hpow⟩, le_refl _, le_refl _, ?_⟩
  unfold pPrinterDecompressor
  dsimp only
  rw [List.getElem?_eq_getElem hi, hget]

/-! ## Section 2: Flagship Theorem 2B — PRGs Yield Constructive High-`K^t` Incompressible Strings -/

/-- **Flagship Theorem 2B (`allender87_prg_implies_incompressible_complement`):**
If a PRG `G : PRGFamily` fools a distinguisher class `𝒞` at length `n` to error `ε n`, and the
`K^t`-compressibility indicator `setTest (ktCompressibleSet U n (k n) (t n))` lies in `𝒞 n` with
`ε n + 2 ^ (k n + 1) / 2 ^ n < 1 / 2 ^ (G.seedLen n)`, then:
1. Every pseudorandom output `(G.gen n).eval z` is `(U, k n, t n)`-incompressible!
2. Simultaneously, `PRGImageSet G n` avoids every `p`-sparse language `L` with `L n ∈ 𝒞 n` and
   `ε n + p / 2 ^ n < 1 / 2 ^ (G.seedLen n)`. -/
theorem allender87_prg_implies_incompressible_complement
    (G : PRGFamily) (U : Decompressor) (𝒞 : DistClass)
    (k t : ℕ → ℕ) (ε : ℕ → ℚ) (n : ℕ)
    (hFoolsClass : ∀ D : Fin (2 ^ n) → Bool, 𝒞 n D → Fools (G.gen n) D (ε n))
    (hCompInClass : 𝒞 n (setTest (ktCompressibleSet U n (k n) (t n))))
    (hKtGap : ε n + ((2 ^ (k n + 1) : ℕ) : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ G.seedLen n : ℚ)) :
    (∀ z : Fin (2 ^ G.seedLen n), ¬ IsKtCompressible U (k n) (t n) ((G.gen n).eval z)) ∧
    (∀ (p : ℕ) (L : BitLang),
      𝒞 n (L n) →
      (slice L n).card ≤ p →
      ε n + (p : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ G.seedLen n : ℚ) →
      Disjoint (PRGImageSet G n) (slice L n)) := by
  have hFoolKt : Fools (G.gen n) (setTest (ktCompressibleSet U n (k n) (t n))) (ε n) :=
    hFoolsClass _ hCompInClass
  have hCardKt : (ktCompressibleSet U n (k n) (t n)).card ≤ 2 ^ (k n + 1) :=
    le_of_lt (card_ktCompressibleSet_lt U n (k n) (t n))
  have hDisjKt : Disjoint (G.gen n).image (ktCompressibleSet U n (k n) (t n)) :=
    fools_card_bounded_sparse_implies_disjoint (G.gen n) (ktCompressibleSet U n (k n) (t n))
      (ε n) hCardKt hFoolKt hKtGap
  refine ⟨fun z hComp => ?_, fun p L hLC hSparse hGap => ?_⟩
  · have hMemKt : (G.gen n).eval z ∈ ktCompressibleSet U n (k n) (t n) :=
      (mem_ktCompressibleSet_iff U n (k n) (t n) _).mpr hComp
    exact Finset.disjoint_left.mp hDisjKt ((G.gen n).eval_mem_image z) hMemKt
  · exact (allender87_prg_misses_every_easy_sparse_set G 𝒞 ε (fun _ => p) n
      hFoolsClass hGap L hLC hSparse).1

/-- Clean exponent-arithmetic form of `allender87_prg_implies_incompressible_complement`:
whenever `ε n ≤ 1 / (2 * 2 ^ G.seedLen n)` and `k n + G.seedLen n + 2 ≤ n`, every output of
`G.gen n` is `(U, k n, t n)`-incompressible! -/
theorem allender87_prg_incompressible_of_exponent_gap
    (G : PRGFamily) (U : Decompressor) (k t : ℕ → ℕ) (ε : ℕ → ℚ) (n : ℕ)
    (hFoolKt : Fools (G.gen n) (setTest (ktCompressibleSet U n (k n) (t n))) (ε n))
    (hEps : ε n ≤ (1 : ℚ) / (2 * (2 ^ G.seedLen n : ℚ)))
    (hExp : k n + G.seedLen n + 2 ≤ n) :
    ∀ z : Fin (2 ^ G.seedLen n), ¬ IsKtCompressible U (k n) (t n) ((G.gen n).eval z) := by
  have hCardKt : (ktCompressibleSet U n (k n) (t n)).card < 2 ^ (k n + 1) :=
    card_ktCompressibleSet_lt U n (k n) (t n)
  have hPow : 2 * 2 ^ (k n + 1) * 2 ^ G.seedLen n ≤ 2 ^ n := by
    calc 2 * 2 ^ (k n + 1) * 2 ^ G.seedLen n
        = 2 ^ (1 + (k n + 1) + G.seedLen n) := by
            rw [pow_add, pow_add, pow_one]
            ring
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hIntGap : 2 * (ktCompressibleSet U n (k n) (t n)).card * 2 ^ G.seedLen n < 2 ^ n := by
    have h1 : 2 * (ktCompressibleSet U n (k n) (t n)).card < 2 * 2 ^ (k n + 1) := by omega
    have h2 : 2 * (ktCompressibleSet U n (k n) (t n)).card * 2 ^ G.seedLen n <
        2 * 2 ^ (k n + 1) * 2 ^ G.seedLen n :=
      Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
    omega
  have hGap :
      ε n + ((ktCompressibleSet U n (k n) (t n)).card : ℚ) / (2 ^ n : ℚ) <
        (1 : ℚ) / (2 ^ G.seedLen n : ℚ) := by
    have h2s : (0 : ℚ) < (2 ^ G.seedLen n : ℚ) := two_pow_pos_rat (G.seedLen n)
    have h2n : (0 : ℚ) < (2 ^ n : ℚ) := two_pow_pos_rat n
    have hq :
        (2 : ℚ) * ((ktCompressibleSet U n (k n) (t n)).card : ℚ) * (2 ^ G.seedLen n : ℚ) <
          (2 ^ n : ℚ) := by
      exact_mod_cast hIntGap
    have hlt :
        ((ktCompressibleSet U n (k n) (t n)).card : ℚ) / (2 ^ n : ℚ) <
          (1 : ℚ) / (2 * (2 ^ G.seedLen n : ℚ)) := by
      rw [div_lt_div_iff₀ h2n (by positivity)]
      linarith
    have hHalf :
        (1 : ℚ) / (2 * (2 ^ G.seedLen n : ℚ)) + (1 : ℚ) / (2 * (2 ^ G.seedLen n : ℚ)) =
        (1 : ℚ) / (2 ^ G.seedLen n : ℚ) := by
      field_simp [ne_of_gt h2s]
      ring
    linarith
  have hDisj := fools_sparse_test_implies_disjoint (G.gen n) (ktCompressibleSet U n (k n) (t n))
    (ε n) hFoolKt hGap
  intro z hComp
  exact Finset.disjoint_left.mp hDisj ((G.gen n).eval_mem_image z)
    ((mem_ktCompressibleSet_iff U n (k n) (t n) _).mpr hComp)

/-! ## Section 3: Flagship Theorem 3A & 2C — Range-Distinguisher Sharpness & Lower Bounds -/

/-- **Flagship Theorem 3A (Range-Distinguisher Sharpness, `prg_cannot_fool_own_range`):**
For EVERY stretching generator `G : PRG s n` (`s < n`), the range indicator `setTest G.image`
achieves:
1. `genProb G (setTest G.image) = 1`
2. Exact distinguishing advantage `distAdv G (setTest G.image) = 1 - |G.image| / 2 ^ n`
3. Unconditional lower bounds `1 - 2 ^ s / 2 ^ n ≤ distAdv G (setTest G.image)` and
   `1 / 2 ≤ distAdv G (setTest G.image)`. -/
theorem prg_cannot_fool_own_range {s n : ℕ} (G : PRG s n) (hStretch : s < n) :
    genProb G (setTest G.image) = 1 ∧
    distAdv G (setTest G.image) = 1 - (G.image.card : ℚ) / (2 ^ n : ℚ) ∧
    1 - (2 ^ s : ℚ) / (2 ^ n : ℚ) ≤ distAdv G (setTest G.image) ∧
    (1 : ℚ) / 2 ≤ distAdv G (setTest G.image) := by
  have hGenOne : genProb G (setTest G.image) = 1 := by
    unfold genProb setTest
    rw [probAccept_congr (D₂ := fun _ => true) (fun z => decide_eq_true (G.eval_mem_image z))]
    exact probAccept_const_true s
  have hProbImg : probAccept (setTest G.image) = (G.image.card : ℚ) / (2 ^ n : ℚ) :=
    probAccept_setTest G.image
  have hCardLe : G.image.card ≤ 2 ^ s := G.card_image_le
  have hTwoPowLe : 2 * 2 ^ s ≤ 2 ^ n := by
    calc 2 * 2 ^ s = 2 ^ (s + 1) := by rw [pow_succ']
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hStretch
  have hRatioLeHalf : (2 ^ s : ℚ) / (2 ^ n : ℚ) ≤ (1 : ℚ) / 2 := by
    rw [div_le_div_iff₀ (two_pow_pos_rat n) (by positivity)]
    have hq : ((2 * 2 ^ s : ℕ) : ℚ) ≤ ((2 ^ n : ℕ) : ℚ) := by exact_mod_cast hTwoPowLe
    push_cast at hq
    linarith
  have hImgRatioLe : (G.image.card : ℚ) / (2 ^ n : ℚ) ≤ (2 ^ s : ℚ) / (2 ^ n : ℚ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt (two_pow_pos_rat n))
    exact_mod_cast hCardLe
  have hDiffNonneg : 0 ≤ 1 - (G.image.card : ℚ) / (2 ^ n : ℚ) := by linarith
  have hAdvEq : distAdv G (setTest G.image) = 1 - (G.image.card : ℚ) / (2 ^ n : ℚ) := by
    unfold distAdv
    rw [hGenOne, hProbImg, abs_of_nonneg hDiffNonneg]
  refine ⟨hGenOne, hAdvEq, ?_, ?_⟩
  · rw [hAdvEq]; linarith
  · rw [hAdvEq]; linarith

/-- The range-membership language `prgRangeLang G n x := decide (x ∈ PRGImageSet G n)`. -/
def prgRangeLang (G : PRGFamily) : BitLang :=
  fun n => setTest (PRGImageSet G n)

/-- **No PRG Can Fool Any Distinguisher Class Containing Its Own Range:**
If `G.seedLen n < n` and `G.gen n` fools every distinguisher in `𝒞 n` to error `< 1 / 2`, then
`prgRangeLang G n ∉ 𝒞 n`. -/
theorem log_seed_prg_separates_range_from_fooled_class
    (G : PRGFamily) (𝒞 : DistClass) (ε : ℕ → ℚ) (n : ℕ)
    (hStretch : G.seedLen n < n)
    (hFoolsClass : ∀ D : Fin (2 ^ n) → Bool, 𝒞 n D → Fools (G.gen n) D (ε n))
    (hEps : ε n < (1 : ℚ) / 2) :
    ¬ 𝒞 n (prgRangeLang G n) := by
  intro hIn
  have hFool := hFoolsClass (prgRangeLang G n) hIn
  have hHalf := (prg_cannot_fool_own_range (G.gen n) hStretch).2.2.2
  unfold Fools at hFool
  unfold prgRangeLang PRGImageSet at hFool
  linarith

/-- **PRG ⇒ Explicit Circuit Lower Bound (`allender87_prg_implies_not_in_circuit_size`):**
If `G.gen n` stretches (`G.seedLen n < n`) and fools every `BoolCircuit n` of size `≤ S n` to error
`< 1 / 2`, then `prgRangeLang G n` has no Boolean circuit of size `≤ S n`. -/
theorem allender87_prg_implies_not_in_circuit_size
    (G : PRGFamily) (S : ℕ → ℕ) (ε : ℕ → ℚ) (n : ℕ)
    (hStretch : G.seedLen n < n)
    (hFoolsCirc : ∀ C : BoolCircuit n, C.size ≤ S n → Fools (G.gen n) C.eval (ε n))
    (hEps : ε n < (1 : ℚ) / 2) :
    ¬ InCircuitSize S n (prgRangeLang G n) := by
  apply log_seed_prg_separates_range_from_fooled_class G (InCircuitSize S) ε n hStretch _ hEps
  intro D ⟨C, hsz, hev⟩
  unfold Fools
  rw [← distAdv_congr (G.gen n) hev]
  exact hFoolsCirc C hsz

/-- **`E ⊄ SIZE(poly)` / `P/poly` Separation from a PRG Fooling All Polynomial-Size Circuits:**
If a stretching `PRGFamily G` fools every polynomial-size circuit family (for every `(c, k)`, there
is some `n` with `G.seedLen n < n` where `G.gen n` fools `SIZE(c · (n + 1)^k + c)` to error `< 1/2`),
then `prgRangeLang G` does NOT have polynomial-size circuits (`¬ HasPolyCircuits (prgRangeLang G)`),
even though `prgRangeLang G` is decidable deterministically by enumerating all `2 ^ (G.seedLen n)`
seeds in time `2 ^ (G.seedLen n) * G.timeBound n`! -/
theorem allender87_prg_implies_not_in_ppoly
    (G : PRGFamily)
    (hFoolsPoly : ∀ c k : ℕ, ∃ (n : ℕ) (ε : ℚ),
      G.seedLen n < n ∧ ε < (1 : ℚ) / 2 ∧
      ∀ C : BoolCircuit n, C.size ≤ c * (n + 1) ^ k + c → Fools (G.gen n) C.eval ε) :
    ¬ HasPolyCircuits (prgRangeLang G) := by
  rintro ⟨c, k, hPoly⟩
  rcases hFoolsPoly c k with ⟨n, ε, hStretch, hEps, hFoolsCirc⟩
  exact allender87_prg_implies_not_in_circuit_size G
    (fun m => c * (m + 1) ^ k + c) (fun _ => ε) n hStretch hFoolsCirc hEps (hPoly n)

/-! ## Section 4: Flagship Theorem 3B — Concrete Kernel-Checked `decide` Witnesses -/

/-- Exact `1`-bit coordinate projection distinguisher `x ↦ x_i`. -/
def projTest {n : ℕ} (i : Fin n) : Fin (2 ^ n) → Bool :=
  fun x => bitAt x i

/-- Exact `2`-bit parity distinguisher `x ↦ x_i ⊕ x_j`. -/
def parity2Test {n : ℕ} (i j : Fin n) : Fin (2 ^ n) → Bool :=
  fun x => xor (bitAt x i) (bitAt x j)

/-- Computable `List.finRange` formula for `acceptCount`, enabling direct kernel `decide` evaluation
without `Quotient`/`Multiset` reduction overhead. -/
theorem acceptCount_eq_countP {k : ℕ} (D : Fin (2 ^ k) → Bool) :
    acceptCount D = (List.finRange (2 ^ k)).countP D := by
  unfold acceptCount
  rw [← Finset.length_toList]
  have hnodup : ((List.finRange (2 ^ k)).filter D).Nodup :=
    (List.nodup_finRange (2 ^ k)).filter D
  have hperm :
      (Finset.univ.filter (fun x : Fin (2 ^ k) => D x = true)).toList.Perm
        ((List.finRange (2 ^ k)).filter D) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnodup]
    intro x
    simp
  rw [hperm.length_eq, List.countP_eq_length_filter]

/-- Computable `List.finRange` formula for `G.image.card`. -/
theorem card_image_eq_dedup_length {s n : ℕ} (G : PRG s n) :
    G.image.card = ((List.finRange (2 ^ s)).map G.eval).dedup.length := by
  unfold PRG.image
  have hset : Finset.univ.image G.eval = ((List.finRange (2 ^ s)).map G.eval).toFinset := by
    ext x
    simp
  rw [hset, List.card_toFinset]

/-- Computable membership test for `G.image` via `List.finRange`. -/
theorem setTest_image_eq_elem {s n : ℕ} (G : PRG s n) (x : Fin (2 ^ n)) :
    setTest G.image x = ((List.finRange (2 ^ s)).map G.eval).elem x := by
  unfold setTest PRG.image
  apply Bool.eq_iff_iff.mpr
  simp

/-- Computable membership test for a singleton `{y}` via `BEq`. -/
theorem setTest_singleton_eq_beq {n : ℕ} (y x : Fin (2 ^ n)) :
    setTest ({y} : Finset (Fin (2 ^ n))) x = (x == y) := by
  unfold setTest
  apply Bool.eq_iff_iff.mpr
  simp

/-- Computable integer numerator for `distAdv`: `|(genCount * 2^n : ℤ) - (unifCount * 2^s : ℤ)|`. -/
def distAdvIntNum {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) : ℕ :=
  Int.natAbs
    (((List.finRange (2 ^ s)).countP (fun z => D (G.eval z)) * 2 ^ n : ℕ) -
      ((List.finRange (2 ^ n)).countP D * 2 ^ s : ℕ))

/-- Exact bridge from `distAdv G D` to the computable `distAdvIntNum G D / 2 ^ (s + n)`. -/
theorem distAdv_eq_natAbs_div {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) :
    distAdv G D = (distAdvIntNum G D : ℚ) / (2 ^ (s + n) : ℚ) := by
  rw [distAdv_eq_int_div]
  unfold distAdvIntNum genAcceptCount
  rw [acceptCount_eq_countP, acceptCount_eq_countP]
  congr 1
  have habs :
      ∀ a b : ℤ, (|(a : ℚ) - (b : ℚ)| : ℚ) = (((a - b).natAbs : ℕ) : ℚ) := fun a b => by
    rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact habs _ _

/-- Exact zero-bias characterization via computable `distAdvIntNum`. -/
theorem distAdv_eq_zero_iff_intNum {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) :
    distAdv G D = 0 ↔ distAdvIntNum G D = 0 := by
  rw [distAdv_eq_natAbs_div, div_eq_zero_iff]
  have hne : (2 ^ (s + n) : ℚ) ≠ 0 := ne_of_gt (two_pow_pos_rat (s + n))
  simp [hne]

/-- Concrete `2`-bit to `3`-bit parity-extension generator `G(b₀, b₁) = (b₀, b₁, b₀ ⊕ b₁)`. -/
def parityPRG2to3 : PRG 2 3 where
  eval z :=
    let b0 := bitAt z ⟨0, by omega⟩
    let b1 := bitAt z ⟨1, by omega⟩
    let b2 := xor b0 b1
    finOfBits [b0, b1, b2] rfl

/-- Kernel-checked witness for `parityPRG2to3 : PRG 2 3` (`Fin 4 → Fin 8`):
`|Range| = 4`, fools ALL `1`-bit projections AND ALL distinct `2`-bit parities with exact bias `0`,
while its own `Range` distinguishes it with exact advantage `1 / 2` and the singleton `{G(0)}`
distinguishes it with exact advantage `1 / 4 - 1 / 8 = 1 / 8`. -/
theorem parityPRG2to3_witness :
    parityPRG2to3.image.card = 4 ∧
    (∀ i : Fin 3, distAdv parityPRG2to3 (projTest i) = 0) ∧
    (∀ i j : Fin 3, i ≠ j → distAdv parityPRG2to3 (parity2Test i j) = 0) ∧
    distAdv parityPRG2to3 (setTest parityPRG2to3.image) = (1 : ℚ) / 2 ∧
    distAdv parityPRG2to3 (setTest {parityPRG2to3.eval ⟨0, by omega⟩}) = (1 : ℚ) / 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_image_eq_dedup_length]; decide
  · intro i
    rw [distAdv_eq_zero_iff_intNum]
    revert i; decide
  · intro i j hij
    rw [distAdv_eq_zero_iff_intNum]
    revert i j hij; decide
  · rw [distAdv_congr parityPRG2to3 (setTest_image_eq_elem parityPRG2to3), distAdv_eq_natAbs_div]
    have hnum : distAdvIntNum parityPRG2to3
        (fun x => ((List.finRange (2 ^ 2)).map parityPRG2to3.eval).elem x) = 16 := by decide
    rw [hnum]; norm_num
  · rw [distAdv_congr parityPRG2to3 (setTest_singleton_eq_beq _), distAdv_eq_natAbs_div]
    have hnum : distAdvIntNum parityPRG2to3
        (fun x => x == parityPRG2to3.eval ⟨0, by omega⟩) = 4 := by decide
    rw [hnum]; norm_num

/-- Concrete `2`-bit to `4`-bit linear generator `G(b₀, b₁) = (b₀, b₁, b₀ ⊕ b₁, !b₀)`
(`Fin 4 → Fin 16`, `|Range| = 4`, density `1 / 4`). -/
def linearPRG2to4 : PRG 2 4 where
  eval z :=
    let b0 := bitAt z ⟨0, by omega⟩
    let b1 := bitAt z ⟨1, by omega⟩
    let b2 := xor b0 b1
    let b3 := !b0
    finOfBits [b0, b1, b2, b3] rfl

/-- Kernel-checked witness for `linearPRG2to4 : PRG 2 4` (`Fin 4 → Fin 16`):
`|Range| = 4` (density `1 / 4`), fools all four `1`-bit projections and all distinct `2`-bit
parities on `{0, 1, 2}` with exact bias `0`, while `Range(G)` distinguishes it with exact advantage
`3 / 4` and the `1`-element sparse set `{G(0)}` distinguishes it with exact advantage
`1 / 4 - 1 / 16 = 3 / 16`! -/
theorem linearPRG2to4_witness :
    linearPRG2to4.image.card = 4 ∧
    probAccept (setTest linearPRG2to4.image) = (1 : ℚ) / 4 ∧
    (∀ i : Fin 4, distAdv linearPRG2to4 (projTest i) = 0) ∧
    (∀ i j : Fin 4, i ≠ j → i.val < 3 → j.val < 3 →
      distAdv linearPRG2to4 (parity2Test i j) = 0) ∧
    distAdv linearPRG2to4 (setTest linearPRG2to4.image) = (3 : ℚ) / 4 ∧
    distAdv linearPRG2to4 (setTest {linearPRG2to4.eval ⟨0, by omega⟩}) = (3 : ℚ) / 16 := by
  have hCard : linearPRG2to4.image.card = 4 := by
    rw [card_image_eq_dedup_length]; decide
  refine ⟨hCard, ?_, ?_, ?_, ?_, ?_⟩
  · rw [probAccept_setTest, hCard]; norm_num
  · intro i
    rw [distAdv_eq_zero_iff_intNum]
    revert i; decide
  · intro i j hij hi hj
    rw [distAdv_eq_zero_iff_intNum]
    revert i j hij hi hj; decide
  · rw [distAdv_congr linearPRG2to4 (setTest_image_eq_elem linearPRG2to4), distAdv_eq_natAbs_div]
    have hnum : distAdvIntNum linearPRG2to4
        (fun x => ((List.finRange (2 ^ 2)).map linearPRG2to4.eval).elem x) = 48 := by decide
    rw [hnum]; norm_num
  · rw [distAdv_congr linearPRG2to4 (setTest_singleton_eq_beq _), distAdv_eq_natAbs_div]
    have hnum : distAdvIntNum linearPRG2to4
        (fun x => x == linearPRG2to4.eval ⟨0, by omega⟩) = 12 := by decide
    rw [hnum]; norm_num

/-- Helper: every balanced Boolean function `f : Fin 4 → Bool` (`acceptCount f = 2`) belongs to one
of three complementary pairs, determined by whether `f 1 = f 0`, `f 2 = f 0`, or `f 3 = f 0`. -/
private def balancedClass (f : Fin (2 ^ 2) → Bool) : Fin 3 :=
  if f ⟨1, by omega⟩ == f ⟨0, by omega⟩ then ⟨0, by omega⟩
  else if f ⟨2, by omega⟩ == f ⟨0, by omega⟩ then ⟨1, by omega⟩
  else ⟨2, by omega⟩

private theorem bitAt_finOfBits_4 (b0 b1 b2 b3 : Bool) :
    let a : Fin (2 ^ 4) := finOfBits [b0, b1, b2, b3] rfl
    bitAt a ⟨0, by omega⟩ = b0 ∧
    bitAt a ⟨1, by omega⟩ = b1 ∧
    bitAt a ⟨2, by omega⟩ = b2 ∧
    bitAt a ⟨3, by omega⟩ = b3 := by
  revert b0 b1 b2 b3
  decide

private theorem balanced_same_class_xor_const (f g : Fin (2 ^ 2) → Bool)
    (hf : acceptCount f = 2) (hg : acceptCount g = 2)
    (hcls : balancedClass f = balancedClass g) :
    acceptCount (fun z => xor (f z) (g z)) = 0 ∨ acceptCount (fun z => xor (f z) (g z)) = 4 := by
  have hmain : ∀ a b : Fin (2 ^ 4),
      (List.finRange (2 ^ 2)).countP (fun z : Fin (2 ^ 2) => bitAt a z) = 2 →
      (List.finRange (2 ^ 2)).countP (fun z : Fin (2 ^ 2) => bitAt b z) = 2 →
      balancedClass (fun z : Fin (2 ^ 2) => bitAt a z) =
        balancedClass (fun z : Fin (2 ^ 2) => bitAt b z) →
      (List.finRange (2 ^ 2)).countP (fun z : Fin (2 ^ 2) => xor (bitAt a z) (bitAt b z)) = 0 ∨
      (List.finRange (2 ^ 2)).countP (fun z : Fin (2 ^ 2) => xor (bitAt a z) (bitAt b z)) = 4 := by
    decide
  let a : Fin (2 ^ 4) := finOfBits [f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, f ⟨3, by omega⟩] rfl
  let b : Fin (2 ^ 4) := finOfBits [g ⟨0, by omega⟩, g ⟨1, by omega⟩, g ⟨2, by omega⟩, g ⟨3, by omega⟩] rfl
  have ha4 := bitAt_finOfBits_4 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩)
  have hb4 := bitAt_finOfBits_4 (g ⟨0, by omega⟩) (g ⟨1, by omega⟩) (g ⟨2, by omega⟩) (g ⟨3, by omega⟩)
  have ha : (fun z : Fin (2 ^ 2) => bitAt a z) = f := by
    funext ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact ha4.1
    | 1, _ => exact ha4.2.1
    | 2, _ => exact ha4.2.2.1
    | 3, _ => exact ha4.2.2.2
  have hb : (fun z : Fin (2 ^ 2) => bitAt b z) = g := by
    funext ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact hb4.1
    | 1, _ => exact hb4.2.1
    | 2, _ => exact hb4.2.2.1
    | 3, _ => exact hb4.2.2.2
  rw [acceptCount_eq_countP] at hf hg ⊢
  rw [← ha] at hf hcls ⊢
  rw [← hb] at hg hcls ⊢
  exact hmain a b hf hg hcls

/-- **Rao / Orthogonal-Array Sharpness Obstruction (`no_fin4_to_fin16_zero_bias_all_pairs`):**
No generator `G : PRG 2 4` (`Fin 4 → Fin 16`) can simultaneously have exact bias `0` on all four
`1`-bit projections AND all six distinct `2`-bit parities (since `4` balanced vectors on `Fin 4`
must collide in the `3`-dimensional orthogonal complement of the constant vector). -/
theorem no_fin4_to_fin16_zero_bias_all_pairs (G : PRG 2 4)
    (hProj : ∀ i : Fin 4, distAdv G (projTest i) = 0)
    (hPar : ∀ i j : Fin 4, i ≠ j → distAdv G (parity2Test i j) = 0) :
    False := by
  have hProjCnt : ∀ i : Fin 4, (List.finRange (2 ^ 4)).countP (projTest i) = 8 := by decide
  have hParCnt : ∀ i j : Fin 4, i ≠ j → (List.finRange (2 ^ 4)).countP (parity2Test i j) = 8 := by
    decide
  have hProjUnif : ∀ i : Fin 4, probAccept (projTest i) = (1 : ℚ) / 2 := by
    intro i
    unfold probAccept
    rw [acceptCount_eq_countP, hProjCnt i]
    norm_num
  have hParUnif : ∀ i j : Fin 4, i ≠ j → probAccept (parity2Test i j) = (1 : ℚ) / 2 := by
    intro i j hij
    unfold probAccept
    rw [acceptCount_eq_countP, hParCnt i j hij]
    norm_num
  have hBal : ∀ i : Fin 4, acceptCount (fun z => bitAt (G.eval z) i) = 2 := by
    intro i
    have h0 := hProj i
    unfold distAdv at h0
    rw [abs_eq_zero, sub_eq_zero, hProjUnif i] at h0
    unfold genProb probAccept projTest at h0
    have hq : (acceptCount (fun z => bitAt (G.eval z) i) : ℚ) = 2 := by linarith
    exact_mod_cast hq
  let cls : Fin 4 → Fin 3 := fun i => balancedClass (fun z => bitAt (G.eval z) i)
  have hNotInj : ¬ Function.Injective cls := by
    intro hinj
    have hcard := Fintype.card_le_of_injective cls hinj
    simp at hcard
  rw [Function.Injective] at hNotInj
  push Not at hNotInj
  rcases hNotInj with ⟨i, j, hclsEq, hij⟩
  have hConst := balanced_same_class_xor_const
    (fun z => bitAt (G.eval z) i) (fun z => bitAt (G.eval z) j) (hBal i) (hBal j) hclsEq
  have hPar0 := hPar i j hij
  unfold distAdv at hPar0
  rw [abs_eq_zero, sub_eq_zero, hParUnif i j hij] at hPar0
  unfold genProb probAccept parity2Test at hPar0
  have hEq2 : acceptCount (fun z => xor (bitAt (G.eval z) i) (bitAt (G.eval z) j)) = 2 := by
    have hq : (acceptCount (fun z => xor (bitAt (G.eval z) i) (bitAt (G.eval z) j)) : ℚ) = 2 := by
      linarith
    exact_mod_cast hq
  omega

/-- Concrete `3`-bit to `5`-bit Walsh–Hadamard generator
`G(b₀, b₁, b₂) = (b₀, b₁, b₂, b₀ ⊕ b₁, b₀ ⊕ b₂)` (`Fin 8 → Fin 32`, `|Range| = 8`, density `1 / 4`). -/
def hadamardPRG3to5 : PRG 3 5 where
  eval z :=
    let b0 := bitAt z ⟨0, by omega⟩
    let b1 := bitAt z ⟨1, by omega⟩
    let b2 := bitAt z ⟨2, by omega⟩
    finOfBits [b0, b1, b2, xor b0 b1, xor b0 b2] rfl

/-- Kernel-checked witness for `hadamardPRG3to5 : PRG 3 5` (`Fin 8 → Fin 32`):
`|Range| = 8` (density `1 / 4`), fools ALL five `1`-bit projections AND ALL ten distinct `2`-bit
parities with exact bias `0`, while `Range(G)` distinguishes it with exact advantage `3 / 4` and
the `1`-element sparse set `{G(0)}` distinguishes it with exact advantage `1 / 8 - 1 / 32 = 3 / 32`. -/
theorem hadamardPRG3to5_witness :
    hadamardPRG3to5.image.card = 8 ∧
    probAccept (setTest hadamardPRG3to5.image) = (1 : ℚ) / 4 ∧
    (∀ i : Fin 5, distAdv hadamardPRG3to5 (projTest i) = 0) ∧
    (∀ i j : Fin 5, i ≠ j → distAdv hadamardPRG3to5 (parity2Test i j) = 0) ∧
    distAdv hadamardPRG3to5 (setTest hadamardPRG3to5.image) = (3 : ℚ) / 4 ∧
    distAdv hadamardPRG3to5 (setTest {hadamardPRG3to5.eval ⟨0, by omega⟩}) = (3 : ℚ) / 32 := by
  have hCard : hadamardPRG3to5.image.card = 8 := by
    rw [card_image_eq_dedup_length]; decide
  refine ⟨hCard, ?_, ?_, ?_, ?_, ?_⟩
  · rw [probAccept_setTest, hCard]; norm_num
  · intro i
    rw [distAdv_eq_zero_iff_intNum]
    revert i; decide
  · intro i j hij
    rw [distAdv_eq_zero_iff_intNum]
    revert i j hij; decide
  · rw [distAdv_congr hadamardPRG3to5 (setTest_image_eq_elem hadamardPRG3to5),
      distAdv_eq_natAbs_div]
    have hnum : distAdvIntNum hadamardPRG3to5
        (fun x => ((List.finRange (2 ^ 3)).map hadamardPRG3to5.eval).elem x) = 192 := by decide
    rw [hnum]; norm_num
  · rw [distAdv_congr hadamardPRG3to5 (setTest_singleton_eq_beq _), distAdv_eq_natAbs_div]
    have hnum : distAdvIntNum hadamardPRG3to5
        (fun x => x == hadamardPRG3to5.eval ⟨0, by omega⟩) = 24 := by decide
    rw [hnum]; norm_num

/-- Concrete `BPP` YES-margin predicate over `Fin (2 ^ 4)`: `bit 0 ∨ bit 1`
(`12 / 16 = 3 / 4 ≥ 2 / 3`). -/
def bppYesPred4 (x : Fin (2 ^ 4)) : Bool :=
  bitAt x ⟨0, by omega⟩ || bitAt x ⟨1, by omega⟩

/-- Concrete `BPP` NO-margin predicate over `Fin (2 ^ 4)`: `bit 0 ∧ bit 1`
(`4 / 16 = 1 / 4 ≤ 1 / 3`). -/
def bppNoPred4 (x : Fin (2 ^ 4)) : Bool :=
  bitAt x ⟨0, by omega⟩ && bitAt x ⟨1, by omega⟩

/-- Kernel-checked `decide` verification of `allender87_prg_hitting_set_derand`:
`linearPRG2to4` fools both `bppYesPred4` (`probAccept = 3 / 4 ≥ 2 / 3`) and `bppNoPred4`
(`probAccept = 1 / 4 ≤ 1 / 3`) with exact distinguishing advantage `0 < 1 / 6`, and deterministic
majority vote `prgMajority linearPRG2to4` recovers `true` and `false` exactly! -/
theorem bpp_majority_derand_decide_witness :
    probAccept bppYesPred4 = (3 : ℚ) / 4 ∧
    probAccept bppNoPred4 = (1 : ℚ) / 4 ∧
    distAdv linearPRG2to4 bppYesPred4 = 0 ∧
    distAdv linearPRG2to4 bppNoPred4 = 0 ∧
    prgMajority linearPRG2to4 bppYesPred4 = true ∧
    prgMajority linearPRG2to4 bppNoPred4 = false := by
  have hYesCnt : (List.finRange (2 ^ 4)).countP bppYesPred4 = 12 := by decide
  have hNoCnt : (List.finRange (2 ^ 4)).countP bppNoPred4 = 4 := by decide
  have hYesGen : (List.finRange (2 ^ 2)).countP (fun z => bppYesPred4 (linearPRG2to4.eval z)) = 3 := by
    decide
  have hNoGen : (List.finRange (2 ^ 2)).countP (fun z => bppNoPred4 (linearPRG2to4.eval z)) = 1 := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold probAccept; rw [acceptCount_eq_countP, hYesCnt]; norm_num
  · unfold probAccept; rw [acceptCount_eq_countP, hNoCnt]; norm_num
  · rw [distAdv_eq_zero_iff_intNum]; decide
  · rw [distAdv_eq_zero_iff_intNum]; decide
  · unfold prgMajority genAcceptCount; rw [acceptCount_eq_countP, hYesGen]; decide
  · unfold prgMajority genAcceptCount; rw [acceptCount_eq_countP, hNoGen]; decide

end PNP.Allender87PRGConsequencesAndSharpnessTheorem

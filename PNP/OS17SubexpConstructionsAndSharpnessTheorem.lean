/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.OS17PseudodeterministicModelCore
import PNP.OS17PSPACEWinWinAndNWGeneratorCore

/-!
# Oliveira–Santhanam Subexponential Pseudodeterministic Constructions, Prime Density, and Sharpness

This module is the third of four modules formalizing Igor C. Oliveira and Rahul Santhanam,
*Pseudodeterministic Constructions in Subexponential Time*, in *Proceedings of the 49th Annual ACM
SIGACT Symposium on Theory of Computing (STOC '17)*, pp. 619–631, ACM, 2017
(`doi:10.1145/3055399.3055500`).

It assembles the two flagship theorems and four executable sharpness witnesses:

1. **Flagship Theorem 1 — Unconditional Win-Win Dichotomy & `i.o.-SUBEXP` Zero-Error
   Pseudodeterministic Constructions (`os17_unconditional_hardness_vs_subexp_hsg_dichotomy`,
   `os17_win_win_dichotomy_with_bridge`, `os17_unconditional_io_subexp_zeroErrorPseudoDet`):**
   - *Unconditional hardness-vs-HSG dichotomy (zero extra hypotheses):* For every `k ≥ 1`, `c ≥ 1`,
     and any function family `F`, unconditionally either `F` admits `a.e.` small
     `(1/2 + 1/poly)`-approximating `B2Circuit`s along the Bertrand prime scale `os17PrimeScale k n`,
     or every `1 / (n + 1)^c`-dense `DTIME(O(n^c))` property `Q` admits an infinitely-often
     deterministic subexponential-time (`2^{n^{1/k}}`) canonical construction (`os17NWSearchProg`).
   - *Win-win corollary under `UniformPSPACECollapseBridge F k c`:* Combining the unconditional
     dichotomy with the Impagliazzo–Wigderson / Trevisan–Vadhan uniform `PSPACE` collapse bridge
     yields that either every dense `DTIME(O(n^c))` property admits an `a.e.` polynomial-time
     zero-error pseudodeterministic construction (returning `lexFirstWitness Q n`), or every such
     property admits an `i.o.` deterministic `2^{n^{1/k}}`-time canonical construction. In BOTH
     branches, every `1 / (n + 1)^c`-dense `DTIME(O(n^c))` property admits an infinitely-often
     subexponential-time (`IsSubexpTimeBound k`) zero-error pseudodeterministic construction.
2. **Flagship Application 2 — Elementary Chebyshev `n`-Bit Prime Density & Prime Construction
   Corollary (`chebyshev_nbit_prime_density`, `paddedNBitPrime_invPolyDense`,
   `os17_subexp_prime_construction_corollary`):**
   - Proves purely in `ℕ` (using `Nat.four_pow_lt_mul_centralBinom`, Legendre's prime-power
     factorization bounds in `Mathlib.Data.Nat.Choose.Factorization`, and `primorial_le_four_pow`,
     with zero `Real` logarithms) that for every `n ≥ 4`, the number of `n`-bit primes in
     `[2^(n-1), 2^n)` satisfies `2 ^ n ≤ 12 * n * countSatisfying isNBitPrime n`, establishing
     `1 / (n + 1)^3` inverse-polynomial density for `paddedNBitPrime`.
   - Instantiates the Oliveira–Santhanam subexponential zero-error pseudodeterministic prime
     construction corollary under an explicit deterministic polynomial-time primality testing
     hypothesis (`IsDTimeCheckable c paddedNBitPrime`, e.g., Agrawal–Kayal–Saxena 2004; AKS itself
     is not re-formalized in this module).
3. **Sharpness Contrasts & Executable `decide` Witnesses:**
   - Strict separation between non-canonical uniform randomized sampling (`Pr[A = y] ≤ 1/2`) and
     canonical pseudodeterminism (`Pr[A = y*] = 3/4 ≥ 2/3`).
   - Concrete majority-vote amplification (`t = 3` trials boosting `3/4 → 54/64 = 27/32`).
   - Explicit small `(3, 4, 2, 1)` combinatorial design overlap bound (`|S_i ∩ S_j| ≤ 1`) and NW
     hitting-set witness on a `1/2`-dense predicate.
   - Explicit `n = 4` (`{11, 13}`, card `2`) and `n = 5` (`{17, 19, 23, 29, 31}`, card `5`) prime
     density checks proved by `decide`.
-/

set_option autoImplicit false

namespace PNP.OS17SubexpConstructionsAndSharpnessTheorem

open scoped BigOperators
open PNP.OS17PseudodeterministicModelCore
open PNP.OS17PSPACEWinWinAndNWGeneratorCore
open PNP.Nisan91AC0DesignCore

/-! ## Section 1: Flagship Theorem 1 — Unconditional OS17 Win-Win Dichotomy -/

section WinWinDichotomy

/-- **Flagship Unconditional Dichotomy (`os17_unconditional_hardness_vs_subexp_hsg_dichotomy`):**
Without any unproven assumptions, for every `k ≥ 1`, `c ≥ 1`, constant `C_F`, and function family
`F`, at least one of the following holds:
1. *(Easy case)* `F` has `a.e.` `os17HardnessSize k c n`-size `(1/2 + 1/((n+1)^c * n))`-approximating
   `B2Circuit`s along the Bertrand prime scale `os17PrimeScale k n` (`∃ n₀, ∀ n ≥ n₀,
   ¬ IsOS17AvgCaseHardAt F k c n`); OR
2. *(Hard case)* For every `1 / (n + 1)^c`-dense `DTIME(O(n^c))`-checkable property `Q` and every
   polynomially bounded checker clock `checkTime`, the explicit deterministic Nisan–Wigderson
   first-seed scanner `os17NWSearchProg F k C_F Q checkTime` runs in strict subexponential time
   `IsSubexpTimeBound k` and solves `Q` deterministically infinitely often (`SolvesDetIO`, hence
   also `SolvesZeroErrorPseudoDetIO`). -/
theorem os17_unconditional_hardness_vs_subexp_hsg_dichotomy
    (F : (m : Nat) → (Fin m → Bool) → Bool) {k c : Nat} (hk : 1 ≤ k) (C_F : Nat) :
    (∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ¬ IsOS17AvgCaseHardAt F k c n) ∨
    (∀ (Q : StringProp) (checkTime : Nat → Nat),
      IsDTimeCheckable c Q → IsInvPolyDense Q c → IsPolyBound checkTime →
        let P := os17NWSearchProg F k C_F Q checkTime
        IsSubexpTimeBound k P.timeBound ∧
        SolvesDetIO P Q ∧
        SolvesZeroErrorPseudoDetIO (detToRandSearchProg P) Q) := by
  by_cases hHardIO : ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ IsOS17AvgCaseHardAt F k c n
  · right
    intro Q checkTime hQ hDense hCheck
    dsimp only
    have hTime := os17NWSearchProg_time_subexp F hk C_F Q hCheck
    obtain ⟨n₀, hHit⟩ := os17NWSearchProg_hits_of_avgCaseHard F hk C_F hQ hDense checkTime
    refine ⟨hTime, ?_, ?_⟩
    · intro N₀
      obtain ⟨n, hn, hHard⟩ := hHardIO (max N₀ n₀)
      have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
      have hnn0 : n₀ ≤ n := le_trans (le_max_right _ _) hn
      obtain ⟨y, hrun, hyQ, hylen, _⟩ := hHit n hnn0 hHard
      exact ⟨n, hnN, y, hrun, hyQ, hylen⟩
    · intro N₀
      obtain ⟨n, hn, hHard⟩ := hHardIO (max N₀ n₀)
      have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
      have hnn0 : n₀ ≤ n := le_trans (le_max_right _ _) hn
      obtain ⟨y, _, _, _, hzp⟩ := hHit n hnn0 hHard
      exact ⟨n, hnN, y, hzp⟩
  · left
    push Not at hHardIO
    exact hHardIO

/-- **OS17 Win-Win Dichotomy Under the Uniform `PSPACE` Collapse Bridge
(`os17_win_win_dichotomy_with_bridge`):**
Combining the unconditional hardness-vs-HSG dichotomy with `UniformPSPACECollapseBridge F k c`
yields a sharp win-win: EITHER
1. Every `1 / (n + 1)^c`-dense `DTIME(O(n^c))` property `Q` admits an `a.e.` polynomial-time
   zero-error pseudodeterministic algorithm outputting the canonical lexicographically first
   witness `lexFirstWitness Q n`; OR
2. Every `1 / (n + 1)^c`-dense `DTIME(O(n^c))` property `Q` admits an infinitely-often deterministic
   subexponential-time (`IsSubexpTimeBound k`) canonical construction (`SolvesDetIO`). -/
theorem os17_win_win_dichotomy_with_bridge
    (F : (m : Nat) → (Fin m → Bool) → Bool) {k c : Nat} (hk : 1 ≤ k) (C_F : Nat)
    (hBridge : UniformPSPACECollapseBridge F k c) :
    (∀ Q : StringProp, IsDTimeCheckable c Q → IsInvPolyDense Q c →
      ∃ A : RandSearchProg, IsPolyBound A.timeBound ∧
        ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
          ∃ y : List Bool, lexFirstWitness Q n = some y ∧ IsZeroErrorPseudoDetAt A Q n y) ∨
    (∀ Q : StringProp, IsDTimeCheckable c Q → IsInvPolyDense Q c →
      ∃ P : DetSearchProg, IsSubexpTimeBound k P.timeBound ∧ SolvesDetIO P Q) := by
  rcases os17_unconditional_hardness_vs_subexp_hsg_dichotomy F (c := c) hk C_F with hEasy | hHard
  · left
    intro Q hQ hDense
    obtain ⟨B, hBpoly⟩ := hBridge hEasy Q hQ hDense
    have hDenseFrom : IsDensePropertyFrom Q 0 (fun _ => 1) (fun n => (n + 1) ^ c) :=
      fun n _ => hDense n
    have hZPP := zppBitOracle_to_zeroErrorPseudoDet hDenseFrom (fun _ _ => Nat.one_pos) B
    exact ⟨assembleFromZeroError B, hZPP.1 hBpoly, max 0 B.threshold, hZPP.2⟩
  · right
    intro Q hQ hDense
    have hCheckPoly : IsPolyBound (fun n => (n + 1) ^ c) := ⟨1, c, fun n => by simp⟩
    obtain ⟨hTime, hDetIO, _⟩ := hHard Q (fun n => (n + 1) ^ c) hQ hDense hCheckPoly
    exact ⟨os17NWSearchProg F k C_F Q (fun n => (n + 1) ^ c), hTime, hDetIO⟩

/-- **Flagship Corollary — `i.o.-SUBEXP` Zero-Error Pseudodeterministic Constructions in Both
Branches (`os17_unconditional_io_subexp_zeroErrorPseudoDet`):**
Under `UniformPSPACECollapseBridge F k c`, in BOTH branches of the Oliveira–Santhanam win-win,
every `1 / (n + 1)^c`-dense `DTIME(O(n^c))`-checkable property `Q` admits a zero-error
pseudodeterministic algorithm running in strict subexponential time `IsSubexpTimeBound k` that
succeeds infinitely often (`SolvesZeroErrorPseudoDetIO`). -/
theorem os17_unconditional_io_subexp_zeroErrorPseudoDet
    (F : (m : Nat) → (Fin m → Bool) → Bool) {k c : Nat} (hk : 1 ≤ k) (C_F : Nat)
    (hBridge : UniformPSPACECollapseBridge F k c) :
    ∀ Q : StringProp, IsDTimeCheckable c Q → IsInvPolyDense Q c →
      ∃ A : RandSearchProg, IsSubexpTimeBound k A.timeBound ∧ SolvesZeroErrorPseudoDetIO A Q := by
  intro Q hQ hDense
  rcases os17_win_win_dichotomy_with_bridge F hk C_F hBridge with hCase1 | hCase2
  · obtain ⟨A, hApoly, n₀, hAae⟩ := hCase1 Q hQ hDense
    refine ⟨A, polyBound_implies_subexpTimeBound hApoly hk, fun N₀ => ?_⟩
    let n := max N₀ n₀
    obtain ⟨y, _, hzp⟩ := hAae n (le_max_right N₀ n₀)
    exact ⟨n, le_max_left N₀ n₀, y, hzp⟩
  · obtain ⟨P, hPsub, hPio⟩ := hCase2 Q hQ hDense
    refine ⟨detToRandSearchProg P, hPsub, fun N₀ => ?_⟩
    obtain ⟨n, hn, y, hrun, hyQ, hylen⟩ := hPio N₀
    exact ⟨n, hn, y, (det_to_zeroErrorPseudoDet P Q n y hrun hyQ hylen).2⟩

end WinWinDichotomy

/-! ## Section 2: Elementary Chebyshev `n`-Bit Prime Density and Prime Construction Corollary -/

section ChebyshevPrimeDensity

/-- Decidable `n`-bit prime property: holds on a binary string `x` iff its MSB-first value
`bitsToNat x` is prime and satisfies `2 ^ (x.length - 1) ≤ bitsToNat x` (i.e., `x` has exact
bit-length `n` with leading bit `1` for `n ≥ 2`). -/
def isNBitPrime (x : List Bool) : Bool :=
  decide (2 ^ (x.length - 1) ≤ bitsToNat x ∧ Nat.Prime (bitsToNat x))

/-- Padded version of `isNBitPrime` that agrees verbatim with `isNBitPrime` on all lengths `n ≥ 4`
and returns `true` on tiny lengths `n < 4`, ensuring uniform inverse-polynomial density
`IsInvPolyDense paddedNBitPrime 3` across all `n : Nat`. -/
def paddedNBitPrime (x : List Bool) : Bool :=
  if 4 ≤ x.length then isNBitPrime x else true

/-- On every string of length `n ≥ 4`, `paddedNBitPrime` agrees identically with `isNBitPrime`. -/
theorem paddedNBitPrime_eq_isNBitPrime {x : List Bool} (hx : 4 ≤ x.length) :
    paddedNBitPrime x = isNBitPrime x := by
  simp [paddedNBitPrime, hx]

/-- Set of primes strictly in the dyadic interval `(m, 2 * m]`. -/
def dyadicPrimes (m : Nat) : Finset Nat :=
  (Finset.range (2 * m + 1)).filter (fun p => Nat.Prime p ∧ m < p)

/-- **Elementary Chebyshev Factorization Upper Bound on `centralBinom m`
(`chebyshev_centralBinom_factorization_bound`):**
For every `m ≥ 4`, splitting prime factors of `C(2m, m)` at `√(2m)`, `2m/3`, and `m` yields
`centralBinom m ≤ (2 * m) ^ sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ (dyadicPrimes m).card`,
proved purely in `ℕ` using Legendre's prime-power exponent bounds and `primorial_le_four_pow`. -/
theorem chebyshev_centralBinom_factorization_bound (m : Nat) (hm : 4 ≤ m) :
    Nat.centralBinom m ≤
      (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ (dyadicPrimes m).card := by
  have h2m_pos : 0 < 2 * m := by omega
  let U : Finset Nat := (Finset.range (2 * m + 1)).filter Nat.Prime
  have hprod_eq : Nat.centralBinom m = ∏ p ∈ U, p ^ (Nat.centralBinom m).factorization p := by
    conv_lhs => rw [← Nat.prod_pow_factorization_centralBinom m]
    symm
    refine Finset.prod_subset (Finset.filter_subset Nat.Prime (Finset.range (2 * m + 1)))
      (fun p hp hnot => ?_)
    have hnp : ¬ Nat.Prime p := by
      intro hpr
      exact hnot (Finset.mem_filter.mpr ⟨hp, hpr⟩)
    rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
  let S1 : Finset Nat := U.filter (fun p => p ≤ Nat.sqrt (2 * m))
  let S2 : Finset Nat := U.filter (fun p => Nat.sqrt (2 * m) < p ∧ p ≤ 2 * m / 3)
  let S3 : Finset Nat := U.filter (fun p => 2 * m / 3 < p ∧ p ≤ m)
  let S4 : Finset Nat := U.filter (fun p => m < p)
  have hS4_eq : S4 = dyadicPrimes m := by
    ext p
    simp [S4, U, dyadicPrimes, and_assoc]
  have hU_split : U = S1 ∪ S2 ∪ S3 ∪ S4 := by
    ext p
    simp only [Finset.mem_union, S1, S2, S3, S4, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h1 : p ≤ Nat.sqrt (2 * m)
      · exact Or.inl (Or.inl (Or.inl ⟨hp, h1⟩))
      · by_cases h2 : p ≤ 2 * m / 3
        · exact Or.inl (Or.inl (Or.inr ⟨hp, by omega, h2⟩))
        · by_cases h3 : p ≤ m
          · exact Or.inl (Or.inr ⟨hp, by omega, h3⟩)
          · exact Or.inr ⟨hp, by omega⟩
    · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro p h12 h3
    simp only [Finset.mem_union, S1, S2, S3, Finset.mem_filter] at h12 h3
    have hsqrt_le : Nat.sqrt (2 * m) ≤ 2 * m / 3 := by
      have hsq : (Nat.sqrt (2 * m)) ^ 2 ≤ 2 * m := Nat.sqrt_le' (2 * m)
      have h1 : 2 * m / 3 + 1 ≤ 2 * m := by omega
      by_contra hgt
      push Not at hgt
      have h2 : 2 * m / 3 + 1 ≤ Nat.sqrt (2 * m) := hgt
      have h3 : (2 * m / 3 + 1) ^ 2 ≤ 2 * m := le_trans (Nat.pow_le_pow_left h2 2) hsq
      have h4 : 2 * m < 3 * (2 * m / 3 + 1) := by omega
      have h5 : 3 ≤ 2 * m / 3 + 1 := by omega
      nlinarith
    rcases h12 with ⟨_, hp1⟩ | ⟨_, _, hp2⟩ <;> omega
  have hd1234 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
    rw [Finset.disjoint_left]; intro p h123 h4
    simp only [Finset.mem_union, S1, S2, S3, S4, Finset.mem_filter] at h123 h4
    have hsqrt_le_m : Nat.sqrt (2 * m) ≤ m := by
      have hsq : (Nat.sqrt (2 * m)) ^ 2 ≤ 2 * m := Nat.sqrt_le' (2 * m)
      nlinarith
    rcases h123 with ((⟨_, hp1⟩ | ⟨_, _, hp2⟩) | ⟨_, _, hp3⟩) <;> omega
  have hprod_split :
      ∏ p ∈ U, p ^ (Nat.centralBinom m).factorization p =
        (∏ p ∈ S1, p ^ (Nat.centralBinom m).factorization p) *
        (∏ p ∈ S2, p ^ (Nat.centralBinom m).factorization p) *
        (∏ p ∈ S3, p ^ (Nat.centralBinom m).factorization p) *
        (∏ p ∈ S4, p ^ (Nat.centralBinom m).factorization p) := by
    rw [hU_split, Finset.prod_union hd1234, Finset.prod_union hd123, Finset.prod_union hd12]
  have hB1 : ∏ p ∈ S1, p ^ (Nat.centralBinom m).factorization p ≤ (2 * m) ^ Nat.sqrt (2 * m) := by
    have hterm : ∀ p ∈ S1, p ^ (Nat.centralBinom m).factorization p ≤ 2 * m := fun p _ =>
      Nat.pow_factorization_choose_le h2m_pos
    have hcard : S1.card ≤ Nat.sqrt (2 * m) := by
      have hsub : S1 ⊆ Finset.Icc 1 (Nat.sqrt (2 * m)) := by
        intro p hp
        simp only [S1, U, Finset.mem_filter] at hp
        exact Finset.mem_Icc.mpr ⟨hp.1.2.pos, hp.2⟩
      calc S1.card ≤ (Finset.Icc 1 (Nat.sqrt (2 * m))).card := Finset.card_le_card hsub
        _ = Nat.sqrt (2 * m) := by simp
    calc ∏ p ∈ S1, p ^ (Nat.centralBinom m).factorization p
        ≤ ∏ _p ∈ S1, (2 * m) := Finset.prod_le_prod hterm
      _ = (2 * m) ^ S1.card := Finset.prod_const _
      _ ≤ (2 * m) ^ Nat.sqrt (2 * m) := Nat.pow_le_pow_right (by omega) hcard
  have hB2 : ∏ p ∈ S2, p ^ (Nat.centralBinom m).factorization p ≤ 4 ^ (2 * m / 3) := by
    have hterm : ∀ p ∈ S2, p ^ (Nat.centralBinom m).factorization p ≤ p := by
      intro p hp
      simp only [S2, U, Finset.mem_filter] at hp
      have hsq : 2 * m < p ^ 2 := by
        have hlt : 2 * m < (Nat.sqrt (2 * m) + 1) ^ 2 := by
          have := Nat.lt_succ_sqrt (2 * m)
          rw [sq]
          simpa [Nat.succ_eq_add_one] using this
        have hle : Nat.sqrt (2 * m) + 1 ≤ p := hp.2.1
        have hpow : (Nat.sqrt (2 * m) + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hle 2
        omega
      have hexp : (Nat.centralBinom m).factorization p ≤ 1 := Nat.factorization_choose_le_one hsq
      calc p ^ (Nat.centralBinom m).factorization p ≤ p ^ 1 :=
            Nat.pow_le_pow_right hp.1.2.pos hexp
        _ = p := pow_one p
    have hsub : S2 ⊆ (Finset.range (2 * m / 3 + 1)).filter Nat.Prime := by
      intro p hp
      simp only [S2, U, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.1.2⟩
    have h1 : ∏ p ∈ S2, p ≤ primorial (2 * m / 3) := by
      unfold primorial
      exact Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ =>
        (Finset.mem_filter.mp hp).2.one_le)
    calc ∏ p ∈ S2, p ^ (Nat.centralBinom m).factorization p
        ≤ ∏ p ∈ S2, p := Finset.prod_le_prod hterm
      _ ≤ primorial (2 * m / 3) := h1
      _ ≤ 4 ^ (2 * m / 3) := primorial_le_four_pow (2 * m / 3)
  have hB3 : ∏ p ∈ S3, p ^ (Nat.centralBinom m).factorization p = 1 := by
    refine Finset.prod_eq_one (fun p hp => ?_)
    simp only [S3, U, Finset.mem_filter] at hp
    have hbig : 2 * m < 3 * p := by omega
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hp.2.2 hbig, pow_zero]
  have hB4 : ∏ p ∈ S4, p ^ (Nat.centralBinom m).factorization p ≤ (2 * m) ^ (dyadicPrimes m).card := by
    have hterm : ∀ p ∈ S4, p ^ (Nat.centralBinom m).factorization p ≤ 2 * m := fun p _ =>
      Nat.pow_factorization_choose_le h2m_pos
    calc ∏ p ∈ S4, p ^ (Nat.centralBinom m).factorization p
        ≤ ∏ _p ∈ S4, (2 * m) := Finset.prod_le_prod hterm
      _ = (2 * m) ^ S4.card := Finset.prod_const _
      _ = (2 * m) ^ (dyadicPrimes m).card := by rw [hS4_eq]
  rw [hprod_eq, hprod_split, hB3, mul_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul hB1 hB2) hB4

/-- Pure-`ℕ` dyadic Chebyshev inequality: for `n ≥ 4`, comparing exponents of powers of `2` in
`4 ^ (2^(n-1)) < 2^(n-1) * centralBinom (2^(n-1))` yields
`2 ^ n < 3 * (n - 1) + 3 * n * Nat.sqrt (2 ^ n) + 3 * n * (dyadicPrimes (2 ^ (n - 1))).card`. -/
theorem chebyshev_dyadic_exponent_ineq (n : Nat) (hn : 4 ≤ n) :
    2 ^ n < 3 * (n - 1) + 3 * n * Nat.sqrt (2 ^ n) +
      3 * n * (dyadicPrimes (2 ^ (n - 1))).card := by
  let m := 2 ^ (n - 1)
  have hm4 : 4 ≤ m := by
    have : 4 = 2 ^ 2 := by norm_num
    rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2m : 2 * m = 2 ^ n := by
    dsimp only [m]
    rw [mul_comm, ← pow_succ]
    congr 1; omega
  have hlow : 4 ^ m < m * Nat.centralBinom m := Nat.four_pow_lt_mul_centralBinom m hm4
  have hup := chebyshev_centralBinom_factorization_bound m hm4
  have hcomb : 4 ^ m < m * ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) *
      (2 * m) ^ (dyadicPrimes m).card) :=
    lt_of_lt_of_le hlow (Nat.mul_le_mul_left m hup)
  have hlhs : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul]
  have h4div : 4 ^ (2 ^ n / 3) = 2 ^ (2 * (2 ^ n / 3)) := by
    rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul]
  have hpow_rhs :
      m * ((2 ^ n) ^ Nat.sqrt (2 ^ n) * 4 ^ (2 ^ n / 3) * (2 ^ n) ^ (dyadicPrimes m).card) =
      2 ^ ((n - 1) + n * Nat.sqrt (2 ^ n) + 2 * (2 ^ n / 3) + n * (dyadicPrimes m).card) := by
    rw [h4div, ← pow_mul, ← pow_mul]
    dsimp only [m]
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1; ring
  rw [hlhs, h2m, hpow_rhs] at hcomb
  have hexp : 2 ^ n < (n - 1) + n * Nat.sqrt (2 ^ n) + 2 * (2 ^ n / 3) +
      n * (dyadicPrimes m).card :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hcomb
  have hdiv3 : 3 * (2 ^ n / 3) ≤ 2 ^ n := Nat.mul_div_le (2 ^ n) 3
  have ha1 : 3 * (n * Nat.sqrt (2 ^ n)) = 3 * n * Nat.sqrt (2 ^ n) := by ring
  have ha2 : 3 * (n * (dyadicPrimes m).card) = 3 * n * (dyadicPrimes m).card := by ring
  linarith

private theorem sqrt_two_pow_le (n : Nat) : Nat.sqrt (2 ^ n) ≤ 2 ^ (n / 2 + 1) := by
  by_contra hgt
  push Not at hgt
  have hsq : (Nat.sqrt (2 ^ n)) ^ 2 ≤ 2 ^ n := Nat.sqrt_le' (2 ^ n)
  have hle : 2 ^ (n / 2 + 1) + 1 ≤ Nat.sqrt (2 ^ n) := hgt
  have hpow : (2 ^ (n / 2 + 1) + 1) ^ 2 ≤ 2 ^ n :=
    le_trans (Nat.pow_le_pow_left hle 2) hsq
  have h1 : 2 ^ n ≤ (2 ^ (n / 2 + 1)) ^ 2 := by
    have hexp : n ≤ 2 * (n / 2 + 1) := by omega
    calc 2 ^ n ≤ 2 ^ (2 * (n / 2 + 1)) := Nat.pow_le_pow_right (by omega) hexp
      _ = (2 ^ (n / 2 + 1)) ^ 2 := by rw [pow_mul']
  have h2 : (2 ^ (n / 2 + 1)) ^ 2 < (2 ^ (n / 2 + 1) + 1) ^ 2 :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide : 2 ≠ 0)
  omega

private theorem chebyshev_error_dominated :
    ∀ n : Nat, 15 ≤ n → 3 * (n - 1) + 3 * n * 2 ^ (n / 2 + 1) ≤ 2 ^ (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases h15 : n = 15
      · subst h15; norm_num
      · by_cases h16 : n = 16
        · subst h16; norm_num
        · have hn17 : 17 ≤ n := by omega
          have hprev := ih (n - 2) (by omega) (by omega)
          have hdiv : n / 2 + 1 = ((n - 2) / 2 + 1) + 1 := by omega
          have hpow1 : 2 ^ (n / 2 + 1) = 2 * 2 ^ ((n - 2) / 2 + 1) := by
            rw [hdiv, pow_succ, mul_comm]
          have hpow2 : 2 ^ (n - 1) = 4 * 2 ^ (n - 2 - 1) := by
            have heq : n - 1 = (n - 2 - 1) + 2 := by omega
            rw [heq, pow_add]; ring
          have h4n : 3 * n * 2 ≤ 4 * (3 * (n - 2)) := by omega
          have hlin : 3 * (n - 1) ≤ 4 * (3 * (n - 2 - 1)) := by omega
          rw [hpow1, hpow2]
          have hmul : 3 * n * (2 * 2 ^ ((n - 2) / 2 + 1)) ≤
              4 * (3 * (n - 2) * 2 ^ ((n - 2) / 2 + 1)) := by
            have : 3 * n * (2 * 2 ^ ((n - 2) / 2 + 1)) =
                (3 * n * 2) * 2 ^ ((n - 2) / 2 + 1) := by ring
            have h2 : 4 * (3 * (n - 2) * 2 ^ ((n - 2) / 2 + 1)) =
                (4 * (3 * (n - 2))) * 2 ^ ((n - 2) / 2 + 1) := by ring
            rw [this, h2]
            exact Nat.mul_le_mul_right _ h4n
          linarith

private theorem dyadicPrimes_card_ge_of_list {m : Nat} (ps : List Nat) (hnodup : ps.Nodup)
    (hmem : ∀ p ∈ ps, p ∈ dyadicPrimes m) : ps.length ≤ (dyadicPrimes m).card := by
  have hsub : ps.toFinset ⊆ dyadicPrimes m := by
    intro p hp
    exact hmem p (List.mem_toFinset.mp hp)
  calc ps.length = ps.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (dyadicPrimes m).card := Finset.card_le_card hsub

/-- **Dyadic Prime Count Lower Bound (`chebyshev_dyadic_prime_bound`):**
For EVERY `n ≥ 4`, the number of primes in `(2^(n-1), 2^n]` satisfies
`2 ^ n ≤ 12 * n * (dyadicPrimes (2 ^ (n - 1))).card`. -/
theorem chebyshev_dyadic_prime_bound (n : Nat) (hn : 4 ≤ n) :
    2 ^ n ≤ 12 * n * (dyadicPrimes (2 ^ (n - 1))).card := by
  by_cases h15 : 15 ≤ n
  · have hexp := chebyshev_dyadic_exponent_ineq n hn
    have hsqrt := sqrt_two_pow_le n
    have hdom := chebyshev_error_dominated n h15
    have hmul : 3 * n * Nat.sqrt (2 ^ n) ≤ 3 * n * 2 ^ (n / 2 + 1) :=
      Nat.mul_le_mul_left _ hsqrt
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have h12 : 12 * n * (dyadicPrimes (2 ^ (n - 1))).card =
        4 * (3 * n * (dyadicPrimes (2 ^ (n - 1))).card) := by ring
    omega
  · interval_cases n
    · -- n = 4: 2^4 = 16 ≤ 48 * 1 (witness: 11)
      have hcard : 1 ≤ (dyadicPrimes (2 ^ (4 - 1))).card :=
        dyadicPrimes_card_ge_of_list [11] (by decide) (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp; simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_range]; norm_num)
      omega
    · -- n = 5: 2^5 = 32 ≤ 60 * 1 (witness: 17)
      have hcard : 1 ≤ (dyadicPrimes (2 ^ (5 - 1))).card :=
        dyadicPrimes_card_ge_of_list [17] (by decide) (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp; simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_range]; norm_num)
      omega
    · -- n = 6: 2^6 = 64 ≤ 72 * 1 (witness: 37)
      have hcard : 1 ≤ (dyadicPrimes (2 ^ (6 - 1))).card :=
        dyadicPrimes_card_ge_of_list [37] (by decide) (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp; simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_range]; norm_num)
      omega
    · -- n = 7: 2^7 = 128 ≤ 84 * 2 (witnesses: 67, 71)
      have hcard : 2 ≤ (dyadicPrimes (2 ^ (7 - 1))).card :=
        dyadicPrimes_card_ge_of_list [67, 71] (by decide) (by
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;>
            (simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_range]; norm_num))
      omega
    · -- n = 8: 2^8 = 256 ≤ 96 * 3 (witnesses: 131, 137, 139)
      have hcard : 3 ≤ (dyadicPrimes (2 ^ (8 - 1))).card :=
        dyadicPrimes_card_ge_of_list [131, 137, 139] (by decide) (by
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;>
            (simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_range]; norm_num))
      omega
    · -- n = 9: 2^9 = 512 ≤ 108 * 5 (witnesses: 257, 263, 269, 271, 277)
      have hcard : 5 ≤ (dyadicPrimes (2 ^ (9 - 1))).card :=
        dyadicPrimes_card_ge_of_list [257, 263, 269, 271, 277] (by decide) (by
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;>
            (simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_range]; norm_num))
      omega
    · -- n = 10: 2^10 = 1024 ≤ 120 * 9 (witnesses: 521, 523, 541, 547, 557, 563, 569, 571, 577)
      have hcard : 9 ≤ (dyadicPrimes (2 ^ (10 - 1))).card :=
        dyadicPrimes_card_ge_of_list [521, 523, 541, 547, 557, 563, 569, 571, 577] (by decide) (by
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_range]; norm_num))
      omega
    · -- n = 11: direct from Chebyshev exponent inequality (`Nat.sqrt 2048 ≤ 45`)
      have hexp := chebyshev_dyadic_exponent_ineq 11 (by omega)
      have hsq : Nat.sqrt (2 ^ 11) ≤ 45 := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by norm_num))
      norm_num at hexp hsq ⊢; omega
    · -- n = 12: direct from Chebyshev exponent inequality (`Nat.sqrt 4096 ≤ 64`)
      have hexp := chebyshev_dyadic_exponent_ineq 12 (by omega)
      have hsq : Nat.sqrt (2 ^ 12) ≤ 64 := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by norm_num))
      norm_num at hexp hsq ⊢; omega
    · -- n = 13: direct from Chebyshev exponent inequality (`Nat.sqrt 8192 ≤ 90`)
      have hexp := chebyshev_dyadic_exponent_ineq 13 (by omega)
      have hsq : Nat.sqrt (2 ^ 13) ≤ 90 := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by norm_num))
      norm_num at hexp hsq ⊢; omega
    · -- n = 14: direct from Chebyshev exponent inequality (`Nat.sqrt 16384 ≤ 128`)
      have hexp := chebyshev_dyadic_exponent_ineq 14 (by omega)
      have hsq : Nat.sqrt (2 ^ 14) ≤ 128 := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by norm_num))
      norm_num at hexp hsq ⊢; omega

/-- Exact bijection between `n`-bit prime strings and `dyadicPrimes (2 ^ (n - 1))` for `n ≥ 3`. -/
theorem countSatisfying_isNBitPrime_eq (n : Nat) (hn : 3 ≤ n) :
    countSatisfying isNBitPrime n = (dyadicPrimes (2 ^ (n - 1))).card := by
  unfold countSatisfying dyadicPrimes
  refine Finset.card_bij (fun idx _ => idx.val) ?_ ?_ ?_
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isNBitPrime, finToBits_length,
      bitsToNat_finToBits, decide_eq_true_eq] at hidx
    have h2m : 2 * 2 ^ (n - 1) = 2 ^ n := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    have hne_lo : idx.val ≠ 2 ^ (n - 1) := by
      intro heq
      have hpr := hidx.2
      rw [heq] at hpr
      have h2div : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
      have hge4 : 4 ≤ 2 ^ (n - 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rcases hpr.eq_one_or_self_of_dvd 2 h2div with h | h <;> omega
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hidx.2, by omega⟩
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have h2m : 2 * 2 ^ (n - 1) = 2 ^ n := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    have hne_hi : p ≠ 2 ^ n := by
      intro heq
      have hpr := hp.2.1
      rw [heq] at hpr
      have h2div : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have hge8 : 8 ≤ 2 ^ n := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      rcases hpr.eq_one_or_self_of_dvd 2 h2div with h | h <;> omega
    refine ⟨⟨p, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isNBitPrime, finToBits_length,
      bitsToNat_finToBits, decide_eq_true_eq]
    exact ⟨le_of_lt hp.2.2, hp.2.1⟩

/-- **Flagship Elementary Chebyshev `n`-Bit Prime Density Theorem (`chebyshev_nbit_prime_density`):**
For every `n ≥ 4`, `2 ^ n ≤ 12 * n * countSatisfying isNBitPrime n`, i.e., at least a
`1 / (12 * n)` fraction of all `n`-bit binary strings represent `n`-bit primes. -/
theorem chebyshev_nbit_prime_density (n : Nat) (hn : 4 ≤ n) :
    2 ^ n ≤ 12 * n * countSatisfying isNBitPrime n := by
  rw [countSatisfying_isNBitPrime_eq n (by omega)]
  exact chebyshev_dyadic_prime_bound n hn

/-- `isNBitPrime` is a `1 / (12 * n)`-dense property for all `n ≥ 4`. -/
theorem nBitPrimes_isDensePropertyFrom :
    IsDensePropertyFrom isNBitPrime 4 (fun _ => 1) (fun n => 12 * n) := by
  intro n hn
  refine ⟨by dsimp only; omega, ?_⟩
  simpa using chebyshev_nbit_prime_density n hn

/-- `paddedNBitPrime` is uniformly `1 / (n + 1)^3`-dense across ALL lengths `n : Nat`. -/
theorem paddedNBitPrime_invPolyDense : IsInvPolyDense paddedNBitPrime 3 := by
  intro n
  refine ⟨by positivity, ?_⟩
  by_cases h4 : 4 ≤ n
  · have hcnt_eq : countSatisfying paddedNBitPrime n = countSatisfying isNBitPrime n := by
      unfold countSatisfying
      congr 1; ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [paddedNBitPrime_eq_isNBitPrime (by rw [finToBits_length]; exact h4)]
    rw [hcnt_eq]
    have hcheb := chebyshev_nbit_prime_density n h4
    have h12 : 12 * n ≤ (n + 1) ^ 3 := by
      have hsq : 16 ≤ n * n := Nat.mul_le_mul h4 h4
      have hcube : 12 * n ≤ n * n * n := by nlinarith
      have hexp : (n + 1) ^ 3 = n * n * n + 3 * n * n + 3 * n + 1 := by ring
      omega
    calc 1 * 2 ^ n = 2 ^ n := one_mul _
      _ ≤ 12 * n * countSatisfying isNBitPrime n := hcheb
      _ ≤ (n + 1) ^ 3 * countSatisfying isNBitPrime n := Nat.mul_le_mul_right _ h12
  · have hcnt : countSatisfying paddedNBitPrime n = 2 ^ n := by
      unfold countSatisfying
      have hall : Finset.univ.filter (fun idx : Fin (2 ^ n) =>
          paddedNBitPrime (finToBits n idx) = true) = Finset.univ := by
        ext idx
        simp [paddedNBitPrime, h4]
      rw [hall, Finset.card_univ, Fintype.card_fin]
    rw [hcnt, one_mul]
    have h1 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n)
    exact Nat.le_mul_of_pos_left (2 ^ n) h1

/-- **Flagship Application 2 — Oliveira–Santhanam Subexponential Prime Construction Corollary
(`os17_subexp_prime_construction_corollary`):**
Under `UniformPSPACECollapseBridge F k c` (`1 ≤ k`, `3 ≤ c`) and an explicit deterministic
polynomial-time primality test `IsDTimeCheckable c paddedNBitPrime` (e.g., Agrawal–Kayal–Saxena
2004; AKS itself is not re-formalized here), there exists a zero-error pseudodeterministic
algorithm `A` running in strict subexponential time `IsSubexpTimeBound k` that for infinitely
many input lengths `n ≥ 4` outputs a unique canonical `n`-bit prime `y` (`2 ^ (n - 1) ≤ bitsToNat y`
and `Nat.Prime (bitsToNat y)`) with probability `≥ 2 / 3` and zero error. -/
theorem os17_subexp_prime_construction_corollary
    (F : (m : Nat) → (Fin m → Bool) → Bool) {k c : Nat} (hk : 1 ≤ k) (hc : 3 ≤ c) (C_F : Nat)
    (hBridge : UniformPSPACECollapseBridge F k c)
    (hAKS : IsDTimeCheckable c paddedNBitPrime) :
    ∃ A : RandSearchProg, IsSubexpTimeBound k A.timeBound ∧
      ∀ N₀ : Nat, ∃ n : Nat, max N₀ 4 ≤ n ∧ ∃ y : List Bool,
        IsZeroErrorPseudoDetAt A isNBitPrime n y ∧
        y.length = n ∧ 2 ^ (n - 1) ≤ bitsToNat y ∧ Nat.Prime (bitsToNat y) := by
  have hDenseC : IsInvPolyDense paddedNBitPrime c := by
    intro n
    obtain ⟨_, h3⟩ := paddedNBitPrime_invPolyDense n
    refine ⟨by positivity, ?_⟩
    have hpow : (n + 1) ^ 3 ≤ (n + 1) ^ c := Nat.pow_le_pow_right (Nat.succ_pos n) hc
    exact le_trans h3 (Nat.mul_le_mul_right _ hpow)
  obtain ⟨A, hAsub, hAio⟩ :=
    os17_unconditional_io_subexp_zeroErrorPseudoDet F hk C_F hBridge paddedNBitPrime hAKS hDenseC
  refine ⟨A, hAsub, fun N₀ => ?_⟩
  obtain ⟨n, hn, y, hzp⟩ := hAio (max N₀ 4)
  have h4 : 4 ≤ n := le_trans (le_max_right N₀ 4) hn
  have hylen : y.length = n := hzp.1.2.1
  have hyP : isNBitPrime y = true := by
    have hpad := hzp.1.1
    rwa [paddedNBitPrime_eq_isNBitPrime (by omega)] at hpad
  have hyPr : 2 ^ (n - 1) ≤ bitsToNat y ∧ Nat.Prime (bitsToNat y) := by
    have hdec := of_decide_eq_true hyP
    rwa [hylen] at hdec
  exact ⟨n, hn, y, ⟨⟨hyP, hylen, hzp.1.2.2⟩, hzp.2⟩, hylen, hyPr.1, hyPr.2⟩

end ChebyshevPrimeDensity

/-! ## Section 3: Sharpness Contrasts and Executable `decide` Witnesses -/

section SharpnessAndWitnesses

/-- Non-canonical 1-bit randomized sampler: flips 1 fair coin and outputs `[false]` on `0` and
`[true]` on `1`. It outputs a valid string with probability `1`, yet NO single canonical string
reaches probability `> 1 / 2`. -/
def uniformOneBitSampler : RandSearchProg where
  randBits _ := 1
  timeBound _ := 1
  run _ ρ := if ρ.val = 0 then some [false] else some [true]

/-- Canonical 1-bit pseudodeterministic algorithm using 2 random coins: outputs `[true]` on 3 of
the 4 seeds (`{0, 1, 2}`) and `[false]` on seed `3`, achieving exact canonical probability `3 / 4`. -/
def canonicalOneBitProg : RandSearchProg where
  randBits _ := 2
  timeBound _ := 1
  run _ ρ := if ρ.val < 3 then some [true] else some [false]

/-- **Sharpness Witness 1A (`decide`-checked counts):** `uniformOneBitSampler` assigns count `1 / 2`
to each 1-bit string whereas `canonicalOneBitProg` concentrates count `3 / 4` on `[true]`. -/
theorem witness1_sampling_vs_pseudodet_counts :
    outputCount uniformOneBitSampler 1 [false] = 1 ∧
    outputCount uniformOneBitSampler 1 [true] = 1 ∧
    outputCount canonicalOneBitProg 1 [true] = 3 ∧
    2 ^ canonicalOneBitProg.randBits 1 = 4 := by
  decide

/-- **Sharpness Witness 1B (Strict Separation of Sampling from Pseudodeterminism):**
On the trivial `1`-dense property `fun _ => true` at length `1`, `uniformOneBitSampler` ALWAYS
outputs a valid 1-bit string, yet fails `IsPseudoDetAt` for EVERY candidate `y`, whereas
`canonicalOneBitProg` satisfies `IsPseudoDetAt` with unique canonical output `[true]`. -/
theorem witness1_noncanonical_sampling_vs_canonical_pseudodet :
    (∀ ρ : Fin (2 ^ uniformOneBitSampler.randBits 1),
      ∃ y : List Bool, uniformOneBitSampler.run 1 ρ = some y ∧ y.length = 1) ∧
    (∀ y : List Bool, ¬ IsPseudoDetAt uniformOneBitSampler (fun _ => true) 1 y) ∧
    IsPseudoDetAt canonicalOneBitProg (fun _ => true) 1 [true] := by
  refine ⟨?_, ?_, ?_⟩
  · intro ρ
    rcases ρ with ⟨v, hv⟩
    have hv' : v < 2 := hv
    interval_cases v
    · exact ⟨[false], rfl, rfl⟩
    · exact ⟨[true], rfl, rfl⟩
  · intro y hy
    rcases hy with ⟨_, hylen, hprob⟩
    rcases y with _ | ⟨b, ys⟩
    · simp at hylen
    · have hys : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using hylen)
      subst hys
      cases b with
      | false =>
          have hcnt : outputCount uniformOneBitSampler 1 [false] = 1 := by decide
          unfold outputProb at hprob
          rw [hcnt] at hprob
          change (2 : ℚ) / 3 ≤ (1 : ℚ) / (2 ^ 1 : ℚ) at hprob
          norm_num at hprob
      | true =>
          have hcnt : outputCount uniformOneBitSampler 1 [true] = 1 := by decide
          unfold outputProb at hprob
          rw [hcnt] at hprob
          change (2 : ℚ) / 3 ≤ (1 : ℚ) / (2 ^ 1 : ℚ) at hprob
          norm_num at hprob
  · refine ⟨rfl, rfl, ?_⟩
    have hcnt : outputCount canonicalOneBitProg 1 [true] = 3 := by decide
    unfold outputProb
    rw [hcnt]
    change (2 : ℚ) / 3 ≤ (3 : ℚ) / (2 ^ 2 : ℚ)
    norm_num

/-- **Sharpness Witness 2 (`decide`-checked Majority Amplification `3/4 → 27/32`):**
Repeating `canonicalOneBitProg` for `t = 3` independent trials (`64` joint seeds) produces strict
majority `[true]` on exactly `54 / 64 = 27 / 32` seeds (`3^3 + 3 * 3^2 * 1 = 27 + 27 = 54`),
strictly boosting success probability above `3 / 4 = 48 / 64` while preserving uniqueness. -/
theorem witness2_majority_amplify_three_trials :
    outputCount (majorityAmplify canonicalOneBitProg 3) 1 [true] = 54 ∧
    2 ^ (majorityAmplify canonicalOneBitProg 3).randBits 1 = 64 := by
  decide

/-- Concrete 3-set combinatorial design in universe `Fin 4` with set size `2` and pairwise overlap
at most `1`: `S_0 = {0, 1}`, `S_1 = {1, 2}`, `S_2 = {2, 3}`. -/
def smallNWDesignSets : Fin 3 → Finset (Fin 4)
  | ⟨0, _⟩ => {⟨0, by decide⟩, ⟨1, by decide⟩}
  | ⟨1, _⟩ => {⟨1, by decide⟩, ⟨2, by decide⟩}
  | ⟨2, _⟩ => {⟨2, by decide⟩, ⟨3, by decide⟩}

/-- Concrete `NisanDesign 3 4 2 1` built from `smallNWDesignSets`. -/
def smallNWDesign : NisanDesign 3 4 2 1 where
  sets := smallNWDesignSets
  card_eq := by
    intro i
    fin_cases i <;> decide
  inter_le := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [smallNWDesignSets]

/-- Explicit 2-bit parity function used in the small NW generator witness. -/
def twoBitParity (v : Fin 2 → Bool) : Bool :=
  xor (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)

/-- **Sharpness Witness 3 (`decide`-checked NW Design Overlap & Hitting Set):**
In `smallNWDesign`:
1. Every distinct pair of sets has overlap `≤ 1` (`decide`);
2. The `1/2`-dense 3-bit property `fun xs => xs.getD 0 false` has exact count `4 = 2^3 / 2` (`decide`);
3. The NW generator `nwGen smallNWDesignSets twoBitParity` hits this property at seed `8 ∈ Fin 16`
   (`decide`). -/
theorem witness3_small_nw_design_and_hsg :
    (∀ i j : Fin 3, i ≠ j → (smallNWDesignSets i ∩ smallNWDesignSets j).card ≤ 1) ∧
    countSatisfying (fun xs => xs.getD 0 false) 3 = 4 ∧
    (vecToList (PNP.HardnessVsRandomnessNW.nwGen smallNWDesignSets twoBitParity
      (finPowToVec (r := 4) ⟨8, by decide⟩))).getD 0 false = true := by
  decide

/-- **Sharpness Witness 4 (`decide`-checked `n = 4` and `n = 5` Prime Density):**
Executable verification of exact `n`-bit prime counts at `n = 4` (`{11, 13}`, count `2`) and
`n = 5` (`{17, 19, 23, 29, 31}`, count `5`), confirming the Chebyshev lower bound
`2 ^ n ≤ 12 * n * countSatisfying isNBitPrime n`. -/
theorem witness4_small_nbit_prime_density :
    countSatisfying isNBitPrime 4 = 2 ∧
    2 ^ 4 ≤ 12 * 4 * countSatisfying isNBitPrime 4 ∧
    countSatisfying isNBitPrime 5 = 5 ∧
    2 ^ 5 ≤ 12 * 5 * countSatisfying isNBitPrime 5 := by
  decide

end SharpnessAndWitnesses

end PNP.OS17SubexpConstructionsAndSharpnessTheorem

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuadraticResiduesAndCipollaCore
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Rabin–Jeřábek Two-Way `ZPP` Equivalence Between Integer Factoring and Modular Square Roots

This module formalizes the two-way randomized zero-error (`ZPP`) reduction between integer
factoring (`FACT`) and modular square-root extraction (`MODSQRT`) modulo odd integers, following
Rabin (*Digitalized Signatures and Public-Key Functions as Intractable as Factorization*,
MIT/LCS/TR-212, 1979) and Jeřábek (*Integer Factoring and Modular Square Roots*,
*J. Comput. Syst. Sci.* 82(2):380–394, 2016):

1. **Zero-Error Randomized Search & `t`-Fold Amplification (`Section 1`):**
   - Defines `ZeroErrorAlg`, `successSeeds`, `failSeeds`, and `amplifySearch t alg`, proving
     zero-error preservation (`amplifySearch_sound`), exact failure-tuple counting
     (`amplifySearch_fail_card`), and exponential amplification from `≥ 1/2` density to failure
     fraction `≤ 2⁻ᵗ` (`amplifySearch_density_of_half`) and from `≥ 1/3` density to `(2/3)ᵗ`
     (`amplifySearch_density_of_third`).
2. **Direction 1 — `FACT → MODSQRT` via Cipolla + Hensel + CRT (`Section 2`):**
   - Packages verified odd prime-power factorizations (`OddFactorization n`), defines the
     multi-prime randomized Cipolla + Hensel + CRT root finder `modSqrtFromFactorizationAlg`
     using `m = 2 * (Nat.log2 (k + 1) + 2)` seeds per prime factor, and proves zero-error
     soundness, single-batch success density `≥ 1/2`, and `t`-fold amplified error `≤ 2⁻ᵗ`
     (`modSqrt_zpp_of_factoring`).
3. **Direction 2a — Rabin–Miller–Jeřábek Random Square Splitting (`Section 3`):**
   - Proves via CRT on `(ZMod n)ˣ` that for every odd composite `n = a · b` (`gcd(a, b) = 1`,
     `a, b > 1`), every unit square `x² (mod n)` has at least `4` distinct square roots in
     `(ZMod n)ˣ` (`card_unit_sqrts_ge_four`), and for ANY deterministic square-root oracle `f`,
     the splitting involution `x ↦ σ · x` maps bad seeds injectively into good splits, yielding
     exact finite counting density `≥ 1/2` (`rabin_split_density_ge_half`).
4. **Direction 2b — Deterministic Polynomial-Time Perfect-Power Detection (`Section 4`):**
   - Implements fuel-bounded binary-search integer `k`-th root extraction (`binSearchNthRoot`)
     in `Nat.log2 n + 1` steps and descending exponent search `detectPerfectPower` in
     `≤ Nat.log2 n * (Nat.log2 n + 1)` steps, proving `perfectPower_detect_poly`: for every
     prime power `n = p^e` (`p` prime, `e ≥ 2`), `detectPerfectPower n = some (p, e)`.
5. **Combined `ZPP` Equivalence (`Section 5`):**
   - Proves the dichotomy `oddComposite_primePow_or_coprime_split`, full `MODSQRT → FACT`
     (`factoring_zpp_of_modSqrt`), and the combined two-way `ZPP` equivalence
     `factoring_zpp_equiv_modSqrt`.
-/

namespace PNP.JerabekModSqrtToFactoringReduction

open PNP.QuadraticResiduesAndCipollaCore

/-! ## Section 1: Zero-Error Randomized Search and `t`-Fold Amplification -/

section ZeroErrorAmplification

variable {R α : Type*}

/-- Zero-error (Las Vegas / `ZPP`) correctness predicate: whenever `alg r` outputs `some a`,
the answer satisfies `Valid a`. -/
def ZeroErrorAlg (alg : R → Option α) (Valid : α → Prop) : Prop :=
  ∀ r a, alg r = some a → Valid a

/-- Finite set of random seeds on which `alg` succeeds (returns `some _`). -/
def successSeeds [Fintype R] (alg : R → Option α) : Finset R :=
  Finset.univ.filter fun r => (alg r).isSome

/-- Finite set of random seeds on which `alg` abstains (returns `none`). -/
def failSeeds [Fintype R] (alg : R → Option α) : Finset R :=
  Finset.univ.filter fun r => (alg r).isNone

/-- Membership in `successSeeds`. -/
@[simp] theorem mem_successSeeds [Fintype R] {alg : R → Option α} {r : R} :
    r ∈ successSeeds alg ↔ (alg r).isSome = true := by
  simp [successSeeds]

/-- Membership in `failSeeds`. -/
@[simp] theorem mem_failSeeds [Fintype R] {alg : R → Option α} {r : R} :
    r ∈ failSeeds alg ↔ alg r = none := by
  simp [failSeeds, Option.isNone_iff_eq_none]

/-- Exact partition of `R` into succeeding and failing seeds. -/
theorem card_successSeeds_add_failSeeds [Fintype R] [DecidableEq R] (alg : R → Option α) :
    (successSeeds alg).card + (failSeeds alg).card = Fintype.card R := by
  have hdisj : Disjoint (successSeeds alg) (failSeeds alg) := by
    rw [Finset.disjoint_left]
    intro r hs hf
    rw [mem_successSeeds] at hs
    rw [mem_failSeeds] at hf
    rw [hf] at hs
    simp at hs
  have hunion : successSeeds alg ∪ failSeeds alg = Finset.univ := by
    ext r
    simp only [Finset.mem_union, mem_successSeeds, mem_failSeeds, Finset.mem_univ, iff_true]
    cases alg r <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- `t`-fold independent repetition of a zero-error algorithm `alg`, returning the first
non-`none` output across `t` independent trials. -/
def amplifySearch (t : Nat) (alg : R → Option α) (rs : Fin t → R) : Option α :=
  (List.finRange t).findSome? fun i => alg (rs i)

/-- `amplifySearch` preserves zero-error soundness. -/
theorem amplifySearch_sound {alg : R → Option α} {Valid : α → Prop}
    (hZ : ZeroErrorAlg alg Valid) (t : Nat) :
    ZeroErrorAlg (amplifySearch t alg) Valid := by
  intro rs a ha
  unfold amplifySearch at ha
  rw [List.findSome?_eq_some_iff] at ha
  obtain ⟨_, _, _, _, hEq, _⟩ := ha
  exact hZ _ a hEq

/-- `amplifySearch t alg rs = none` iff every coordinate fails. -/
theorem amplifySearch_eq_none_iff (t : Nat) (alg : R → Option α) (rs : Fin t → R) :
    amplifySearch t alg rs = none ↔ ∀ i : Fin t, alg (rs i) = none := by
  unfold amplifySearch
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h i
    exact h i (List.mem_finRange i)
  · intro h i _
    exact h i

/-- `amplifySearch t alg` succeeds whenever at least one trial succeeds. -/
theorem amplifySearch_isSome_iff (t : Nat) (alg : R → Option α) (rs : Fin t → R) :
    (amplifySearch t alg rs).isSome = true ↔ ∃ i : Fin t, (alg (rs i)).isSome = true := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hall : ∀ i : Fin t, alg (rs i) = none := fun i => by
      cases hEq : alg (rs i)
      · rfl
      · exfalso; exact hnone i (by simp [hEq])
    rw [(amplifySearch_eq_none_iff t alg rs).mpr hall] at h
    simp at h
  · rintro ⟨i, hi⟩
    cases hEq : amplifySearch t alg rs
    · have hall := (amplifySearch_eq_none_iff t alg rs).mp hEq
      rw [hall i] at hi
      simp at hi
    · rfl

/-- Exact cardinality of failing `t`-tuples under `t`-fold repetition. -/
theorem amplifySearch_fail_card [Fintype R] (t : Nat) (alg : R → Option α) :
    (failSeeds (amplifySearch t alg)).card = (failSeeds alg).card ^ t := by
  have hset : failSeeds (amplifySearch t alg) =
      Fintype.piFinset fun (_ : Fin t) => failSeeds alg := by
    ext rs
    simp only [mem_failSeeds, Fintype.mem_piFinset, amplifySearch_eq_none_iff]
  rw [hset, Fintype.card_piFinset_const]

/-- **Exponential amplification from `≥ 1/2` density (`amplifySearch_density_of_half`):**
if at least half of all seeds succeed (`Fintype.card R ≤ 2 * (successSeeds alg).card`), then
`t`-fold repetition fails on at most a `2⁻ᵗ` fraction of all `t`-tuples. -/
theorem amplifySearch_density_of_half [Fintype R] [DecidableEq R] {alg : R → Option α}
    (hhalf : Fintype.card R ≤ 2 * (successSeeds alg).card) (t : Nat) :
    2 ^ t * (failSeeds (amplifySearch t alg)).card ≤ Fintype.card (Fin t → R) := by
  have hpart := card_successSeeds_add_failSeeds alg
  have hfail : 2 * (failSeeds alg).card ≤ Fintype.card R := by omega
  rw [amplifySearch_fail_card, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  exact Nat.pow_le_pow_left hfail t

/-- **Exponential amplification from `≥ 1/3` density (`amplifySearch_density_of_third`):**
if at least a third of all seeds succeed (`Fintype.card R ≤ 3 * (successSeeds alg).card`), then
`t`-fold repetition fails on at most a `(2/3)ᵗ` fraction of all `t`-tuples. -/
theorem amplifySearch_density_of_third [Fintype R] [DecidableEq R] {alg : R → Option α}
    (hthird : Fintype.card R ≤ 3 * (successSeeds alg).card) (t : Nat) :
    3 ^ t * (failSeeds (amplifySearch t alg)).card ≤ 2 ^ t * Fintype.card (Fin t → R) := by
  have hpart := card_successSeeds_add_failSeeds alg
  have hfail : 3 * (failSeeds alg).card ≤ 2 * Fintype.card R := by omega
  rw [amplifySearch_fail_card, Fintype.card_fun, Fintype.card_fin, ← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left hfail t

end ZeroErrorAmplification

/-! ## Section 2: Direction 1 (`FACT → MODSQRT` via Cipolla + Hensel + CRT) -/

/-- A verified odd prime-power factorization `n = ∏_{i < len} prime(i) ^ exp(i)` with distinct
odd primes and positive exponents. -/
structure OddFactorization (n : Nat) where
  -- Number of distinct odd prime factors.
  len : Nat
  -- Prime factor at index `i`.
  prime : Fin len → Nat
  -- Positive exponent at index `i`.
  exp : Fin len → Nat
  -- Every factor is an odd prime.
  prime_spec : ∀ i, (prime i).Prime ∧ prime i ≠ 2
  -- Every exponent is at least `1`.
  exp_pos : ∀ i, 1 ≤ exp i
  -- Prime factors are pairwise distinct.
  prime_inj : Function.Injective prime
  -- Product of the prime powers equals `n`.
  prod_eq : ((List.finRange len).map fun i => prime i ^ exp i).prod = n

/-- Any integer `n` admitting an `OddFactorization` is positive. -/
theorem OddFactorization.pos {n : Nat} (F : OddFactorization n) : 0 < n := by
  rw [← F.prod_eq]
  have hpos : ∀ x ∈ (List.finRange F.len).map fun i => F.prime i ^ F.exp i, 0 < x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact pow_pos (F.prime_spec i).1.pos (F.exp i)
  exact List.prod_pos hpos

/-- Every prime factor `F.prime i` divides `n`. -/
theorem OddFactorization.prime_dvd {n : Nat} (F : OddFactorization n) (i : Fin F.len) :
    F.prime i ∣ n := by
  have hdvd_pow : F.prime i ∣ F.prime i ^ F.exp i :=
    dvd_pow_self (F.prime i) (by have := F.exp_pos i; omega)
  have hmem : F.prime i ^ F.exp i ∈ (List.finRange F.len).map fun j => F.prime j ^ F.exp j :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hdiv : F.prime i ∣ ((List.finRange F.len).map fun j => F.prime j ^ F.exp j).prod :=
    dvd_trans hdvd_pow (List.dvd_prod hmem)
  rwa [F.prod_eq] at hdiv

/-- Single-prime zero-error Cipolla trial: computes `r = (cipollaSqrt p c t).val` and returns
`some r` iff `r² ≡ c [MOD p]`. -/
def cipollaSinglePrimeTry (p c : Nat) (t : ZMod p) : Option Nat :=
  let r := (cipollaSqrt p (c : ZMod p) t).val
  if r ^ 2 % p = c % p then some r else none

/-- `cipollaSinglePrimeTry` is zero-error: every returned `r` satisfies `r² ≡ c [MOD p]` and
`r < p`. -/
theorem cipollaSinglePrimeTry_sound {p c : Nat} (hp : p.Prime) :
    ZeroErrorAlg (cipollaSinglePrimeTry p c) (fun r => r ^ 2 ≡ c [MOD p] ∧ r < p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro t r hr
  unfold cipollaSinglePrimeTry at hr
  dsimp only at hr
  split_ifs at hr with hmod
  · cases hr
    exact ⟨hmod, ZMod.val_lt _⟩

/-- Every good Cipolla seed causes `cipollaSinglePrimeTry` to succeed. -/
theorem cipollaGoodSeeds_subset_success {p : Nat} [hp : Fact p.Prime] (hp2 : p ≠ 2) {c : Nat}
    (hqr : IsSquare (c : ZMod p)) :
    cipollaGoodSeeds p (c : ZMod p) ⊆ successSeeds (cipollaSinglePrimeTry p c) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  intro t ht
  rw [mem_successSeeds]
  simp only [cipollaGoodSeeds, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  have hcip := (cipolla_sqrt_correct hp2 hqr ht).2
  have hmod : (cipollaSqrt p (c : ZMod p) t).val ^ 2 % p = c % p := by
    change (cipollaSqrt p (c : ZMod p) t).val ^ 2 ≡ c [MOD p]
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hcip
  simp [cipollaSinglePrimeTry, hmod]

/-- Single-prime Cipolla trial succeeds on at least `1/3` of all seeds in `ZMod p`. -/
theorem cipollaSinglePrimeTry_density_ge_third {p : Nat} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {c : Nat} (hndvd : ¬ p ∣ c) (hqr : IsSquare (c : ZMod p)) :
    Fintype.card (ZMod p) ≤ 3 * (successSeeds (cipollaSinglePrimeTry p c)).card := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hc0 : (c : ZMod p) ≠ 0 := by
    intro h0; exact hndvd ((ZMod.natCast_eq_zero_iff c p).mp h0)
  have hsub := Finset.card_le_card (cipollaGoodSeeds_subset_success hp2 hqr)
  have hd := cipolla_single_seed_density_ge_third hp2 hc0 hqr
  rw [ZMod.card]
  omega

/-- Number of per-factor Cipolla trials chosen so that the union bound across all `k` distinct
odd prime factors has failure probability `≤ 1/2`. -/
def cipollaBatchTrials (k : Nat) : Nat :=
  2 * (Nat.log2 (k + 1) + 2)

/-- Key exponential inequality for the multi-prime union bound:
`2 * k * 2 ^ (cipollaBatchTrials k) ≤ 3 ^ (cipollaBatchTrials k)`. -/
theorem cipollaBatchTrials_union_bound (k : Nat) :
    2 * k * 2 ^ cipollaBatchTrials k ≤ 3 ^ cipollaBatchTrials k := by
  set s := Nat.log2 (k + 1) + 2
  have hlt : k + 1 < 2 ^ (Nat.log2 (k + 1) + 1) := Nat.lt_log2_self
  have h2k : 2 * k ≤ 2 ^ s := by
    have hpow : 2 ^ s = 2 * 2 ^ (Nat.log2 (k + 1) + 1) := by
      dsimp only [s]; rw [pow_succ, mul_comm]
    omega
  have h89 : 8 ^ s ≤ 9 ^ s := Nat.pow_le_pow_left (by decide) s
  have h2_2s : 2 ^ (2 * s) = 4 ^ s := by rw [pow_mul]; norm_num
  have h3_2s : 3 ^ (2 * s) = 9 ^ s := by rw [pow_mul]; norm_num
  have h8s : 2 ^ s * 4 ^ s = 8 ^ s := by rw [← mul_pow]; norm_num
  calc 2 * k * 2 ^ cipollaBatchTrials k
      = 2 * k * 4 ^ s := by rw [cipollaBatchTrials, h2_2s]
    _ ≤ 2 ^ s * 4 ^ s := Nat.mul_le_mul_right (4 ^ s) h2k
    _ = 8 ^ s := h8s
    _ ≤ 9 ^ s := h89
    _ = 3 ^ cipollaBatchTrials k := by rw [cipollaBatchTrials, h3_2s]

/-- Combined seed space for multi-prime Cipolla + Hensel + CRT root extraction:
for each factor `i : Fin F.len`, provides `cipollaBatchTrials F.len` random seeds in
`ZMod (F.prime i)`. -/
abbrev FactorSeedSpace {n : Nat} (F : OddFactorization n) : Type :=
  ∀ i : Fin F.len, Fin (cipollaBatchTrials F.len) → ZMod (F.prime i)

/-- Every prime factor in an `OddFactorization` is nonzero, furnishing `NeZero (F.prime i)`. -/
instance OddFactorization.instNeZeroPrime {n : Nat} (F : OddFactorization n) (i : Fin F.len) :
    NeZero (F.prime i) :=
  ⟨(F.prime_spec i).1.ne_zero⟩

/-- Collects optional values across all indices `i : Fin k` into a list, returning `none` if any
coordinate fails. -/
def collectOptions {α : Type*} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: rest => (collectOptions rest).map (a :: ·)

/-- `collectOptions` returns `some xs` iff every entry is `some`, preserving length and elements. -/
theorem collectOptions_eq_some_iff {α : Type*} :
    ∀ (os : List (Option α)) (xs : List α),
      collectOptions os = some xs ↔ os = xs.map some
  | [], xs => by
      cases xs <;> simp [collectOptions]
  | none :: os, xs => by
      simp [collectOptions]
      intro h; cases xs <;> simp at h
  | some a :: os, xs => by
      cases xs with
      | nil =>
          simp only [collectOptions, Option.map_eq_some_iff, List.map_nil, reduceCtorEq, iff_false]
          rintro ⟨_, _, h⟩; cases h
      | cons b bs =>
          simp only [collectOptions, Option.map_eq_some_iff, List.map_cons, List.cons.injEq,
            Option.some.injEq]
          constructor
          · rintro ⟨ys, hys, rfl, rfl⟩
            exact ⟨rfl, (collectOptions_eq_some_iff os ys).mp hys⟩
          · rintro ⟨rfl, hrest⟩
            exact ⟨bs, (collectOptions_eq_some_iff os bs).mpr hrest, rfl, rfl⟩

/-- `collectOptions os` is `some` iff no element of `os` is `none`. -/
theorem collectOptions_isSome_iff {α : Type*} :
    ∀ (os : List (Option α)), (collectOptions os).isSome = true ↔ ∀ x ∈ os, x.isSome = true
  | [] => by simp [collectOptions]
  | none :: os => by simp [collectOptions]
  | some a :: os => by
      simp only [collectOptions, Option.isSome_map, List.mem_cons, forall_eq_or_imp,
        Option.isSome_some, true_and]
      exact collectOptions_isSome_iff os

/-- Multi-prime zero-error `FACT → MODSQRT` algorithm: given an `OddFactorization F` of `n`,
a target `c`, and a batch of Cipolla seeds `rs : FactorSeedSpace F`, finds a root mod each prime
`p_i`, Hensel-lifts to `p_i^(e_i)`, assembles via CRT, reduces modulo `n`, and certifies
`r² ≡ c [MOD n]`. -/
def modSqrtFromFactorizationAlg {n : Nat} (F : OddFactorization n) (c : Nat)
    (rs : FactorSeedSpace F) : Option Nat :=
  let liftedOpts : List (Option (Nat × Nat)) :=
    (List.finRange F.len).map fun i =>
      (amplifySearch (cipollaBatchTrials F.len) (cipollaSinglePrimeTry (F.prime i) c) (rs i)).map
        fun r₀ => (F.prime i ^ F.exp i, henselLiftOdd (F.prime i) (F.exp i) c r₀)
  match collectOptions liftedOpts with
  | none => none
  | some pairs =>
      let r := crtAssemble pairs % n
      if r ^ 2 % n = c % n ∧ r < n then some r else none

/-- Zero-error soundness of `modSqrtFromFactorizationAlg`: whenever it outputs `some r`,
`r² ≡ c [MOD n]` and `r < n`. -/
theorem modSqrtFromFactorizationAlg_sound {n : Nat} (F : OddFactorization n) (c : Nat) :
    ZeroErrorAlg (modSqrtFromFactorizationAlg F c) (fun r => r ^ 2 ≡ c [MOD n] ∧ r < n) := by
  intro rs r hr
  unfold modSqrtFromFactorizationAlg at hr
  dsimp only at hr
  cases hcol : collectOptions _ with
  | none => rw [hcol] at hr; simp at hr
  | some pairs =>
      rw [hcol] at hr
      dsimp only at hr
      split_ifs at hr with hok
      · cases hr; exact hok

/-- Finite product union-bound lemma: for any family of subsets `S i ⊆ univ` inside finite
types `T i`, the complement of `piFinset S` satisfies
`D * |univ \ piFinset S| ≤ k * N * |∀ i, T i|` whenever each coordinate satisfies
`D * |univ \ S i| ≤ N * |T i|`. -/
theorem card_compl_piFinset_union_bound {k : Nat} {T : Fin k → Type*}
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (S : ∀ i : Fin k, Finset (T i)) {D N : Nat}
    (hcoord : ∀ i : Fin k, D * (Finset.univ \ S i).card ≤ N * Fintype.card (T i)) :
    D * (Finset.univ \ Fintype.piFinset S).card ≤ k * N * Fintype.card (∀ i : Fin k, T i) := by
  classical
  let badAt : Fin k → Finset (∀ i : Fin k, T i) := fun j =>
    Finset.univ.filter fun f => f j ∉ S j
  have hcov : Finset.univ \ Fintype.piFinset S ⊆ Finset.univ.biUnion badAt := by
    intro f hf
    simp only [Finset.mem_sdiff, Finset.mem_univ, Fintype.mem_piFinset, true_and, not_forall] at hf
    obtain ⟨j, hj⟩ := hf
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [badAt, hj]⟩
  have hcard_badAt : ∀ j : Fin k,
      (badAt j).card * Fintype.card (T j) =
        (Finset.univ \ S j).card * Fintype.card (∀ i : Fin k, T i) := by
    intro j
    -- Express `badAt j` directly as `Fintype.piFinset` with `Finset.univ \ S j` at coordinate `j`.
    let B : ∀ i : Fin k, Finset (T i) := fun i =>
      if h : i = j then h ▸ (Finset.univ \ S j) else Finset.univ
    have hbad_eq : badAt j = Fintype.piFinset B := by
      ext f
      simp only [badAt, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro hfj i
        by_cases hij : i = j
        · subst hij; simp [B, hfj]
        · simp [B, hij]
      · intro hall
        have hj' := hall j
        simpa [B] using hj'
    rw [hbad_eq, Fintype.card_piFinset, Fintype.card_pi]
    have hprod_split :
        (∏ i : Fin k, (B i).card) =
          (B j).card * ∏ i ∈ Finset.univ.erase j, (B i).card :=
      (Finset.mul_prod_erase Finset.univ (fun i => (B i).card) (Finset.mem_univ j)).symm
    have hprod_tot :
        (∏ i : Fin k, Fintype.card (T i)) =
          Fintype.card (T j) * ∏ i ∈ Finset.univ.erase j, Fintype.card (T i) :=
      (Finset.mul_prod_erase Finset.univ (fun i => Fintype.card (T i)) (Finset.mem_univ j)).symm
    have hrest :
        ∏ i ∈ Finset.univ.erase j, (B i).card =
          ∏ i ∈ Finset.univ.erase j, Fintype.card (T i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [B, hne]
    have hBj : (B j).card = (Finset.univ \ S j).card := by simp [B]
    rw [hprod_split, hprod_tot, hrest, hBj]
    ring
  have hD_badAt : ∀ j : Fin k,
      D * (badAt j).card ≤ N * Fintype.card (∀ i : Fin k, T i) := by
    intro j
    by_cases hTj : Fintype.card (T j) = 0
    · have h0 : Fintype.card (∀ i : Fin k, T i) = 0 := by
        rw [Fintype.card_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ j) hTj
      have hb0 : (badAt j).card = 0 := by
        have hle := Finset.card_le_univ (badAt j)
        omega
      rw [hb0, h0]; simp
    · have hpos : 0 < Fintype.card (T j) := Nat.pos_of_ne_zero hTj
      have hmul :
          (D * (badAt j).card) * Fintype.card (T j) ≤
            (N * Fintype.card (∀ i : Fin k, T i)) * Fintype.card (T j) := by
        calc (D * (badAt j).card) * Fintype.card (T j)
            = D * ((badAt j).card * Fintype.card (T j)) := by ring
          _ = D * ((Finset.univ \ S j).card * Fintype.card (∀ i : Fin k, T i)) := by
                rw [hcard_badAt j]
          _ = (D * (Finset.univ \ S j).card) * Fintype.card (∀ i : Fin k, T i) := by ring
          _ ≤ (N * Fintype.card (T j)) * Fintype.card (∀ i : Fin k, T i) :=
                Nat.mul_le_mul_right _ (hcoord j)
          _ = (N * Fintype.card (∀ i : Fin k, T i)) * Fintype.card (T j) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpos
  calc D * (Finset.univ \ Fintype.piFinset S).card
      ≤ D * (Finset.univ.biUnion badAt).card := Nat.mul_le_mul_left D (Finset.card_le_card hcov)
    _ ≤ D * ∑ j : Fin k, (badAt j).card := Nat.mul_le_mul_left D Finset.card_biUnion_le
    _ = ∑ j : Fin k, D * (badAt j).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _j : Fin k, N * Fintype.card (∀ i : Fin k, T i) :=
          Finset.sum_le_sum fun j _ => hD_badAt j
    _ = k * N * Fintype.card (∀ i : Fin k, T i) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- **Direction 1 (`modSqrt_zpp_of_factoring`):**
given an odd prime-power factorization `F` of `n` and any `c` coprime to `n` that is a quadratic
residue modulo `n`, `modSqrtFromFactorizationAlg F c` computes a modular square root of `c`
modulo `n` with:
1. zero error (`ZeroErrorAlg`),
2. single-batch success density `≥ 1/2` over `FactorSeedSpace F`, and
3. `t`-fold amplified failure fraction `≤ 2⁻ᵗ`. -/
theorem modSqrt_zpp_of_factoring {n c : Nat} (F : OddFactorization n)
    (hcop : Nat.Coprime c n) (hqr : ∃ s : Nat, s ^ 2 ≡ c [MOD n]) :
    ZeroErrorAlg (modSqrtFromFactorizationAlg F c) (fun r => r ^ 2 ≡ c [MOD n] ∧ r < n) ∧
    Fintype.card (FactorSeedSpace F) ≤
      2 * (successSeeds (modSqrtFromFactorizationAlg F c)).card ∧
    ∀ t : Nat,
      ZeroErrorAlg (amplifySearch t (modSqrtFromFactorizationAlg F c))
        (fun r => r ^ 2 ≡ c [MOD n] ∧ r < n) ∧
      2 ^ t * (failSeeds (amplifySearch t (modSqrtFromFactorizationAlg F c))).card ≤
        Fintype.card (Fin t → FactorSeedSpace F) := by
  have hsound := modSqrtFromFactorizationAlg_sound F c
  set m := cipollaBatchTrials F.len
  -- Define per-factor good seed sets inside `Fin m → ZMod (F.prime i)`.
  let goodCoord : ∀ i : Fin F.len, Finset (Fin m → ZMod (F.prime i)) := fun i =>
    successSeeds (amplifySearch m (cipollaSinglePrimeTry (F.prime i) c))
  have hsub_all : Fintype.piFinset goodCoord ⊆ successSeeds (modSqrtFromFactorizationAlg F c) := by
    intro rs hrs
    rw [Fintype.mem_piFinset] at hrs
    rw [mem_successSeeds]
    have hcoord_some : ∀ i : Fin F.len,
        ∃ r₀, amplifySearch m (cipollaSinglePrimeTry (F.prime i) c) (rs i) = some r₀ := by
      intro i
      have hi := hrs i
      rw [mem_successSeeds] at hi
      exact Option.isSome_iff_exists.mp hi
    let liftedOpts : List (Option (Nat × Nat)) :=
      (List.finRange F.len).map fun i =>
        (amplifySearch m (cipollaSinglePrimeTry (F.prime i) c) (rs i)).map
          fun r₀ => (F.prime i ^ F.exp i, henselLiftOdd (F.prime i) (F.exp i) c r₀)
    have hall_some : ∀ x ∈ liftedOpts, x.isSome = true := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      obtain ⟨r₀, hr₀⟩ := hcoord_some i
      simp [hr₀]
    obtain ⟨pairs, hpairs⟩ :=
      Option.isSome_iff_exists.mp ((collectOptions_isSome_iff liftedOpts).mpr hall_some)
    have hmap_eq : liftedOpts = pairs.map some :=
      (collectOptions_eq_some_iff liftedOpts pairs).mp hpairs
    -- Extract the exact prime-power moduli and verified local square roots from `pairs`.
    have hmods_eq : pairs.map Prod.fst = (List.finRange F.len).map fun i => F.prime i ^ F.exp i := by
      have h1 : liftedOpts.map (Option.map Prod.fst) = (pairs.map some).map (Option.map Prod.fst) :=
        congrArg (List.map (Option.map Prod.fst)) hmap_eq
      have hL : liftedOpts.map (Option.map Prod.fst) =
          ((List.finRange F.len).map fun i => F.prime i ^ F.exp i).map some := by
        simp only [liftedOpts, List.map_map, Function.comp_def]
        refine List.map_congr_left fun i _ => ?_
        obtain ⟨r₀, hr₀⟩ := hcoord_some i
        simp [hr₀]
      have hR : (pairs.map some).map (Option.map Prod.fst) = (pairs.map Prod.fst).map some := by
        simp [List.map_map, Function.comp_def]
      rw [hL, hR] at h1
      exact (List.map_injective_iff.mpr (Option.some_injective Nat)) h1.symm
    have hpw : PairwiseCoprimeMods pairs := by
      have hpe : PairwiseCoprimeMods
          (((List.finRange F.len).map fun i => (F.prime i, F.exp i)).map
            fun pe => (pe.1 ^ pe.2, 0)) := by
        refine pairwiseCoprime_primePowers _ ?_ ?_
        · intro pe hpe
          rcases List.mem_map.mp hpe with ⟨i, _, rfl⟩
          exact (F.prime_spec i).1
        · have hnod : ((List.finRange F.len).map F.prime).Nodup :=
            (List.nodup_finRange F.len).map F.prime_inj
          simpa [List.map_map, Function.comp_def] using hnod
      unfold PairwiseCoprimeMods
      rw [hmods_eq]
      simpa [PairwiseCoprimeMods, List.map_map, Function.comp_def] using hpe
    have hroots : ∀ q ∈ pairs, q.2 ^ 2 ≡ c [MOD q.1] := by
      intro q hq
      have hqsome : some q ∈ liftedOpts := by
        rw [hmap_eq]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
      rcases List.mem_map.mp hqsome with ⟨i, _, hi⟩
      obtain ⟨r₀, hr₀⟩ := hcoord_some i
      rw [hr₀] at hi
      simp only [Option.map_some, Option.some.injEq] at hi
      subst hi
      obtain ⟨hp, hp2⟩ := F.prime_spec i
      have hndvd : ¬ F.prime i ∣ c := by
        intro hdvd
        have h1 : F.prime i ∣ Nat.gcd c n := Nat.dvd_gcd hdvd (F.prime_dvd i)
        rw [hcop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      have hr0_spec := amplifySearch_sound (cipollaSinglePrimeTry_sound (c := c) hp) m (rs i) r₀ hr₀
      exact (hensel_lift_mod_prime_pow hp hp2 hndvd hr0_spec.1).1
    have hcrt := (crt_sqrt_from_factorization pairs hpw hroots).1
    have hprod_eq : crtModProd pairs = n := by
      unfold crtModProd; rw [hmods_eq, F.prod_eq]
    rw [hprod_eq] at hcrt
    have hmod_n : (crtAssemble pairs % n) ^ 2 ≡ c [MOD n] :=
      (Nat.ModEq.pow 2 (Nat.mod_modEq _ n)).trans hcrt
    have hlt_n : crtAssemble pairs % n < n := Nat.mod_lt _ F.pos
    unfold modSqrtFromFactorizationAlg
    change (match collectOptions liftedOpts with
      | none => none
      | some ps =>
          let r := crtAssemble ps % n
          if r ^ 2 % n = c % n ∧ r < n then some r else none).isSome = true
    rw [hpairs]
    have hcond : (crtAssemble pairs % n) ^ 2 % n = c % n ∧ crtAssemble pairs % n < n :=
      ⟨hmod_n, hlt_n⟩
    simp [hcond]
  have hcoord_bound : ∀ i : Fin F.len,
      3 ^ m * (Finset.univ \ goodCoord i).card ≤
        2 ^ m * Fintype.card (Fin m → ZMod (F.prime i)) := by
    intro i
    obtain ⟨hp, hp2⟩ := F.prime_spec i
    have : Fact (F.prime i).Prime := ⟨hp⟩
    have hndvd : ¬ F.prime i ∣ c := by
      intro hdvd
      have h1 : F.prime i ∣ Nat.gcd c n := Nat.dvd_gcd hdvd (F.prime_dvd i)
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    have hqr_i : IsSquare (c : ZMod (F.prime i)) := by
      obtain ⟨s, hs⟩ := hqr
      have hs_i : s ^ 2 ≡ c [MOD F.prime i] := hs.of_dvd (F.prime_dvd i)
      refine ⟨(s : ZMod (F.prime i)), ?_⟩
      have hcast : ((s ^ 2 : Nat) : ZMod (F.prime i)) = (c : ZMod (F.prime i)) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hs_i
      simpa [pow_two, Nat.cast_pow] using hcast.symm
    have hthird := cipollaSinglePrimeTry_density_ge_third hp2 hndvd hqr_i
    have hamp := amplifySearch_density_of_third hthird m
    have hsdiff : (Finset.univ \ goodCoord i).card =
        (failSeeds (amplifySearch m (cipollaSinglePrimeTry (F.prime i) c))).card := by
      have hpart := card_successSeeds_add_failSeeds
        (amplifySearch m (cipollaSinglePrimeTry (F.prime i) c))
      have hsd := Finset.card_sdiff (s := goodCoord i) (t := Finset.univ)
      rw [Finset.inter_univ, Finset.card_univ] at hsd
      dsimp only [goodCoord] at hsd ⊢
      omega
    rw [hsdiff]
    exact hamp
  have hunion := card_compl_piFinset_union_bound goodCoord hcoord_bound
  have h2fail :
      2 * (Finset.univ \ Fintype.piFinset goodCoord).card ≤ Fintype.card (FactorSeedSpace F) := by
    have h3pos : 0 < 3 ^ m := pow_pos (by decide) m
    have hmul :
        3 ^ m * (2 * (Finset.univ \ Fintype.piFinset goodCoord).card) ≤
          3 ^ m * Fintype.card (FactorSeedSpace F) := by
      calc 3 ^ m * (2 * (Finset.univ \ Fintype.piFinset goodCoord).card)
          = 2 * (3 ^ m * (Finset.univ \ Fintype.piFinset goodCoord).card) := by ring
        _ ≤ 2 * (F.len * 2 ^ m * Fintype.card (FactorSeedSpace F)) :=
              Nat.mul_le_mul_left 2 hunion
        _ = (2 * F.len * 2 ^ m) * Fintype.card (FactorSeedSpace F) := by ring
        _ ≤ 3 ^ m * Fintype.card (FactorSeedSpace F) :=
              Nat.mul_le_mul_right _ (cipollaBatchTrials_union_bound F.len)
    exact Nat.le_of_mul_le_mul_left hmul h3pos
  have hpi_half : Fintype.card (FactorSeedSpace F) ≤ 2 * (Fintype.piFinset goodCoord).card := by
    have hsd := Finset.card_sdiff (s := Fintype.piFinset goodCoord) (t := Finset.univ)
    rw [Finset.inter_univ, Finset.card_univ] at hsd
    have hle := Finset.card_le_univ (Fintype.piFinset goodCoord)
    have hcard_eq : Fintype.card (FactorSeedSpace F) =
        Fintype.card (∀ i : Fin F.len, Fin m → ZMod (F.prime i)) := rfl
    rw [hcard_eq] at h2fail ⊢
    omega
  have hhalf : Fintype.card (FactorSeedSpace F) ≤
      2 * (successSeeds (modSqrtFromFactorizationAlg F c)).card := by
    have hle := Finset.card_le_card hsub_all
    omega
  exact ⟨hsound, hhalf, fun t =>
    ⟨amplifySearch_sound hsound t, amplifySearch_density_of_half hhalf t⟩⟩

/-! ## Section 3: Direction 2a — Rabin–Miller–Jeřábek Random Square Splitting -/

/-- Pulls out all factors of a prime `p` from `a`: returns `(k, a_rest)` with
`p ^ k * a_rest = a` and `¬ p ∣ a_rest`. -/
theorem exists_primePow_mul_not_dvd {p a : Nat} (hp : p.Prime) (ha : 0 < a) :
    ∃ k r : Nat, p ^ k * r = a ∧ ¬ p ∣ r := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases hpdvd : p ∣ a
    · obtain ⟨q, rfl⟩ := hpdvd
      have hqpos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | h
        · simp at ha
        · exact h
      have hqlt : q < p * q := lt_mul_of_one_lt_left hqpos hp.one_lt
      obtain ⟨k, r, hkr, hnd⟩ := ih q hqlt hqpos
      refine ⟨k + 1, r, ?_, hnd⟩
      rw [pow_succ', mul_assoc, hkr]
    · exact ⟨0, a, by simp, hpdvd⟩

/-- Any odd integer `n = a * b` with `Nat.Coprime a b` and `1 < a`, `1 < b` admits a prime-power
coprime split `n = p ^ k * b'` with `p` an odd prime, `1 ≤ k`, `1 < b'`, and
`Nat.Coprime (p ^ k) b'`. -/
theorem exists_odd_primePow_coprime_split {n a b : Nat} (hodd : Odd n) (hab : n = a * b)
    (hcop : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b) :
    ∃ p k b' : Nat,
      p.Prime ∧ p ≠ 2 ∧ 1 ≤ k ∧ 1 < b' ∧ Nat.Coprime (p ^ k) b' ∧ p ^ k * b' = n := by
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpa : p ∣ a := Nat.minFac_dvd a
  have hp2 : p ≠ 2 := by
    intro h2
    have h2n : 2 ∣ n := by rw [hab]; exact dvd_mul_of_dvd_left (h2 ▸ hpa) b
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨t, ht⟩ := h2n
    omega
  obtain ⟨k, r, hkr, hnd⟩ := exists_primePow_mul_not_dvd hp (by omega : 0 < a)
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hkr; subst hkr; exact absurd hpa hnd
    · exact h
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp at hkr; omega
    · exact h
  have hpb : ¬ p ∣ b := by
    intro hpb'
    have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb'
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hcop_pr : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hnd
  have hcop_pb : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hpb
  have hcop_pk : Nat.Coprime (p ^ k) (r * b) := (hcop_pr.mul_right hcop_pb).pow_left k
  refine ⟨p, k, r * b, hp, hp2, hk1, ?_, hcop_pk, ?_⟩
  · exact lt_of_lt_of_le hb (Nat.le_mul_of_pos_left b hrpos)
  · rw [← mul_assoc, hkr, hab]

/-- In `ZMod (p^k)` for an odd prime `p` and `k ≥ 1`, any element `r` satisfying `r² = u²` for a
unit `u : (ZMod (p^k))ˣ` equals either `u` or `-u`. -/
theorem zmod_primePow_sq_eq_unit_sq {p k : Nat} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (u : (ZMod (p ^ k))ˣ) (r : ZMod (p ^ k)) (hsq : r ^ 2 = (u : ZMod (p ^ k)) ^ 2) :
    r = (u : ZMod (p ^ k)) ∨ r = -(u : ZMod (p ^ k)) := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  have hprod0 : (r - (u : ZMod (p ^ k))) * (r + (u : ZMod (p ^ k))) = 0 := by
    calc (r - (u : ZMod (p ^ k))) * (r + (u : ZMod (p ^ k)))
        = r ^ 2 - (u : ZMod (p ^ k)) ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  set x : Nat := (r - (u : ZMod (p ^ k))).val
  set y : Nat := (r + (u : ZMod (p ^ k))).val
  have hxy_dvd : p ^ k ∣ x * y := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact hprod0
  -- `p` cannot divide both `x` and `y`, else `p ∣ y - x ≡ 2u [MOD p]`, contradicting `p ∤ 2u`.
  have hnot_both : ¬ (p ∣ x ∧ p ∣ y) := by
    rintro ⟨hpx, hpy⟩
    have hpk_p : p ∣ p ^ k := dvd_pow_self p (by omega)
    let proj : ZMod (p ^ k) →+* ZMod p := ZMod.castHom hpk_p (ZMod p)
    have hx0 : proj (r - (u : ZMod (p ^ k))) = 0 := by
      have h1 : proj (x : ZMod (p ^ k)) = (x : ZMod p) := map_natCast proj x
      rw [ZMod.natCast_zmod_val] at h1
      rw [h1, ZMod.natCast_eq_zero_iff]
      exact hpx
    have hy0 : proj (r + (u : ZMod (p ^ k))) = 0 := by
      have h1 : proj (y : ZMod (p ^ k)) = (y : ZMod p) := map_natCast proj y
      rw [ZMod.natCast_zmod_val] at h1
      rw [h1, ZMod.natCast_eq_zero_iff]
      exact hpy
    have h2u : (2 : ZMod p) * proj (u : ZMod (p ^ k)) = 0 := by
      have hsub : proj (r + (u : ZMod (p ^ k))) - proj (r - (u : ZMod (p ^ k))) =
          (2 : ZMod p) * proj (u : ZMod (p ^ k)) := by
        rw [map_add, map_sub]; ring
      rw [hx0, hy0, sub_zero] at hsub
      exact hsub.symm
    have hunit : IsUnit (proj (u : ZMod (p ^ k))) := u.isUnit.map proj
    have h2z : (2 : ZMod p) = 0 := by
      have := congrArg (· * ((hunit.unit⁻¹ : (ZMod p)ˣ) : ZMod p)) h2u
      simpa [mul_assoc] using this
    have : Fact p.Prime := ⟨hp⟩
    exact two_ne_zero_zmod hp2 h2z
  by_cases hpx : p ∣ x
  · have hnpy : ¬ p ∣ y := fun hpy => hnot_both ⟨hpx, hpy⟩
    have hcop_y : Nat.Coprime (p ^ k) y := (hp.coprime_iff_not_dvd.mpr hnpy).pow_left k
    have hpk_x : p ^ k ∣ x := hcop_y.dvd_of_dvd_mul_right hxy_dvd
    have hx_zero : r - (u : ZMod (p ^ k)) = 0 := by
      rw [← ZMod.natCast_zmod_val (r - (u : ZMod (p ^ k)))]
      exact (ZMod.natCast_eq_zero_iff x (p ^ k)).mpr hpk_x
    exact Or.inl (sub_eq_zero.mp hx_zero)
  · have hcop_x : Nat.Coprime (p ^ k) x := (hp.coprime_iff_not_dvd.mpr hpx).pow_left k
    have hpk_y : p ^ k ∣ y := hcop_x.dvd_of_dvd_mul_left hxy_dvd
    have hy_zero : r + (u : ZMod (p ^ k)) = 0 := by
      rw [← ZMod.natCast_zmod_val (r + (u : ZMod (p ^ k)))]
      exact (ZMod.natCast_eq_zero_iff y (p ^ k)).mpr hpk_y
    exact Or.inr (eq_neg_of_add_eq_zero_left hy_zero)

/-- In `ZMod m` for an odd integer `m ≥ 3`, `(2 : ZMod m)` is nonzero and no unit equals its own
negation. -/
theorem zmod_odd_unit_neg_ne_self {m : Nat} (hodd : Odd m) (hm : 1 < m) (u : (ZMod m)ˣ) :
    -(u : ZMod m) ≠ (u : ZMod m) := by
  intro heq
  have h2u : (2 : ZMod m) * (u : ZMod m) = 0 := by
    calc (2 : ZMod m) * (u : ZMod m) = (u : ZMod m) + (u : ZMod m) := by ring
      _ = -(u : ZMod m) + (u : ZMod m) := by rw [heq]
      _ = 0 := by ring
  have h2z : (2 : ZMod m) = 0 := by
    have := congrArg (· * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) h2u
    simpa [mul_assoc] using this
  have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2z
  have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Canonical CRT ring isomorphism `ZMod n ≃+* ZMod a × ZMod b` for `n = a * b` with
`Nat.Coprime a b`. -/
def crtRingEquiv {n a b : Nat} (hab : n = a * b) (hcop : Nat.Coprime a b) :
    ZMod n ≃+* ZMod a × ZMod b :=
  (ZMod.ringEquivCongr hab).trans (ZMod.chineseRemainder hcop)

/-- Canonical CRT unit-group isomorphism `(ZMod n)ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ`. -/
def crtUnitEquiv {n a b : Nat} (hab : n = a * b) (hcop : Nat.Coprime a b) :
    (ZMod n)ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
  (Units.mapEquiv (crtRingEquiv hab hcop).toMulEquiv).trans MulEquiv.prodUnits

/-- Compatibility of `crtUnitEquiv` with the underlying ring isomorphism `crtRingEquiv`. -/
theorem crtUnitEquiv_val {n a b : Nat} (hab : n = a * b) (hcop : Nat.Coprime a b)
    (x : (ZMod n)ˣ) :
    crtRingEquiv hab hcop (x : ZMod n) =
      (((crtUnitEquiv hab hcop x).1 : ZMod a), ((crtUnitEquiv hab hcop x).2 : ZMod b)) := by
  rfl

/-- Compatibility of `crtUnitEquiv` with unit negation. -/
theorem crtUnitEquiv_neg {n a b : Nat} (hab : n = a * b) (hcop : Nat.Coprime a b)
    (x : (ZMod n)ˣ) :
    crtUnitEquiv hab hcop (-x) = (-(crtUnitEquiv hab hcop x).1, -(crtUnitEquiv hab hcop x).2) := by
  have hval : crtRingEquiv hab hcop ((-x : (ZMod n)ˣ) : ZMod n) =
      (-((crtUnitEquiv hab hcop x).1 : ZMod a), -((crtUnitEquiv hab hcop x).2 : ZMod b)) := by
    have hneg : ((-x : (ZMod n)ˣ) : ZMod n) = -(x : ZMod n) := Units.val_neg x
    rw [hneg, map_neg, crtUnitEquiv_val]
    rfl
  rw [crtUnitEquiv_val] at hval
  ext
  · exact congrArg Prod.fst hval
  · exact congrArg Prod.snd hval

/-- The Rabin sign-flip unit `σ ∈ (ZMod n)ˣ` mapping to `(-1, 1)` under `crtUnitEquiv`. -/
def rabinFlipUnit {n a b : Nat} (hab : n = a * b) (hcop : Nat.Coprime a b) : (ZMod n)ˣ :=
  (crtUnitEquiv hab hcop).symm (-1, 1)

/-- The Rabin sign-flip unit is an involution (`σ * σ = 1`). -/
theorem rabinFlipUnit_mul_self {n a b : Nat} (hab : n = a * b) (hcop : Nat.Coprime a b) :
    rabinFlipUnit hab hcop * rabinFlipUnit hab hcop = 1 := by
  apply (crtUnitEquiv hab hcop).injective
  simp [rabinFlipUnit]

/-- Multiplying by `rabinFlipUnit` preserves squares in `ZMod n`. -/
theorem rabinFlipUnit_mul_sq {n a b : Nat} (hab : n = a * b) (hcop : Nat.Coprime a b)
    (x : (ZMod n)ˣ) :
    (((rabinFlipUnit hab hcop * x : (ZMod n)ˣ) : ZMod n)) ^ 2 = ((x : ZMod n)) ^ 2 := by
  calc (((rabinFlipUnit hab hcop * x : (ZMod n)ˣ) : ZMod n)) ^ 2
      = ((rabinFlipUnit hab hcop : ZMod n) * (x : ZMod n)) ^ 2 := rfl
    _ = ((rabinFlipUnit hab hcop : ZMod n) * (rabinFlipUnit hab hcop : ZMod n)) *
          (x : ZMod n) ^ 2 := by ring
    _ = ((rabinFlipUnit hab hcop * rabinFlipUnit hab hcop : (ZMod n)ˣ) : ZMod n) *
          (x : ZMod n) ^ 2 := rfl
    _ = (x : ZMod n) ^ 2 := by rw [rabinFlipUnit_mul_self]; simp

/-- **At Least 4 Distinct Square Roots (`card_unit_sqrts_ge_four`):**
for any odd composite `n = a * b` with `Nat.Coprime a b` and `1 < a, 1 < b`, every unit square
`x²` (`x ∈ (ZMod n)ˣ`) has at least `4` distinct square roots in `(ZMod n)ˣ`. -/
theorem card_unit_sqrts_ge_four {n a b : Nat} [NeZero n] (hodd : Odd n) (hab : n = a * b)
    (hcop : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b) (x : (ZMod n)ˣ) :
    4 ≤ (Finset.univ.filter fun w : (ZMod n)ˣ =>
      (w : ZMod n) ^ 2 = (x : ZMod n) ^ 2).card := by
  have ha_odd : Odd a := by
    rw [hab] at hodd; exact (Nat.odd_mul.mp hodd).1
  have hb_odd : Odd b := by
    rw [hab] at hodd; exact (Nat.odd_mul.mp hodd).2
  set σ := rabinFlipUnit hab hcop
  set e := crtUnitEquiv hab hcop
  set u := (e x).1
  set v := (e x).2
  have hu_ne : -(u : ZMod a) ≠ (u : ZMod a) := zmod_odd_unit_neg_ne_self ha_odd ha u
  have hv_ne : -(v : ZMod b) ≠ (v : ZMod b) := zmod_odd_unit_neg_ne_self hb_odd hb v
  have he_x : e x = (u, v) := rfl
  have he_nx : e (-x) = (-u, -v) := crtUnitEquiv_neg hab hcop x
  have he_sx : e (σ * x) = (-u, v) := by
    rw [map_mul]
    ext <;> simp [e, σ, rabinFlipUnit, u, v]
  have he_nsx : e (-(σ * x)) = (u, -v) := by
    rw [crtUnitEquiv_neg hab hcop (σ * x), he_sx]
    simp
  have h12 : x ≠ -x := fun h => hu_ne (by
    have := congrArg (fun z => ((e z).1 : ZMod a)) h
    rw [he_x, he_nx] at this; exact this.symm)
  have h13 : x ≠ σ * x := fun h => hu_ne (by
    have := congrArg (fun z => ((e z).1 : ZMod a)) h
    rw [he_x, he_sx] at this; exact this.symm)
  have h14 : x ≠ -(σ * x) := fun h => hv_ne (by
    have := congrArg (fun z => ((e z).2 : ZMod b)) h
    rw [he_x, he_nsx] at this; exact this.symm)
  have h23 : -x ≠ σ * x := fun h => hv_ne (by
    have := congrArg (fun z => ((e z).2 : ZMod b)) h
    rw [he_nx, he_sx] at this; exact this)
  have h24 : -x ≠ -(σ * x) := fun h => hu_ne (by
    have := congrArg (fun z => ((e z).1 : ZMod a)) h
    rw [he_nx, he_nsx] at this; exact this)
  have h34 : σ * x ≠ -(σ * x) := fun h => hu_ne (by
    have := congrArg (fun z => ((e z).1 : ZMod a)) h
    rw [he_sx, he_nsx] at this; exact this)
  let roots4 : Finset (ZMod n)ˣ := {x, -x, σ * x, -(σ * x)}
  have hcard4 : roots4.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h34]
    · simp [h23, h24]
    · simp [h12, h13, h14]
  have hsub : roots4 ⊆ Finset.univ.filter fun w : (ZMod n)ˣ =>
      (w : ZMod n) ^ 2 = (x : ZMod n) ^ 2 := by
    intro w hw
    simp only [roots4, Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hw with rfl | rfl | rfl | rfl
    · rfl
    · change (-(x : ZMod n)) ^ 2 = (x : ZMod n) ^ 2; rw [neg_sq]
    · exact rabinFlipUnit_mul_sq hab hcop x
    · change (-(((σ * x : (ZMod n)ˣ) : ZMod n))) ^ 2 = (x : ZMod n) ^ 2
      rw [neg_sq]; exact rabinFlipUnit_mul_sq hab hcop x
  rw [← hcard4]
  exact Finset.card_le_card hsub

/-- Single-trial Rabin square-splitting step: given a candidate modular square-root oracle
`f : ZMod n → ZMod n` and a unit `x ∈ (ZMod n)ˣ`, computes `d = gcd((x - f(x²)).val, n)` and
returns `some d` iff `1 < d < n`. -/
def rabinSplitStep (n : Nat) (f : ZMod n → ZMod n) (x : (ZMod n)ˣ) : Option Nat :=
  let d := Nat.gcd (((x : ZMod n) - f ((x : ZMod n) ^ 2)).val) n
  if 1 < d ∧ d < n then some d else none

/-- Zero-error soundness of `rabinSplitStep`: any returned value is unconditionally a nontrivial
divisor of `n` (`1 < d < n ∧ d ∣ n`). -/
theorem rabinSplitStep_sound (n : Nat) (f : ZMod n → ZMod n) :
    ZeroErrorAlg (rabinSplitStep n f) (fun d => 1 < d ∧ d < n ∧ d ∣ n) := by
  intro x d hd
  unfold rabinSplitStep at hd
  dsimp only at hd
  split_ifs at hd with hok
  · cases hd
    exact ⟨hok.1, hok.2, Nat.gcd_dvd_right _ n⟩

/-- Projection compatibility: the first coordinate of `crtRingEquiv hab hcop z` equals `0` iff
`a ∣ z.val`, and the second coordinate equals `0` iff `b ∣ z.val`. -/
theorem crtRingEquiv_fst_eq_zero_iff {n a b : Nat} [NeZero n] (hab : n = a * b)
    (hcop : Nat.Coprime a b) (z : ZMod n) :
    (crtRingEquiv hab hcop z).1 = 0 ↔ a ∣ z.val := by
  have hcast : (crtRingEquiv hab hcop (z.val : ZMod n)).1 = (z.val : ZMod a) := by
    have h1 : crtRingEquiv hab hcop (z.val : ZMod n) = ((z.val : ZMod a), (z.val : ZMod b)) := by
      exact map_natCast (crtRingEquiv hab hcop) z.val
    exact congrArg Prod.fst h1
  rw [ZMod.natCast_zmod_val] at hcast
  rw [hcast, ZMod.natCast_eq_zero_iff]

/-- Second-coordinate divisibility characterization of `crtRingEquiv`. -/
theorem crtRingEquiv_snd_eq_zero_iff {n a b : Nat} [NeZero n] (hab : n = a * b)
    (hcop : Nat.Coprime a b) (z : ZMod n) :
    (crtRingEquiv hab hcop z).2 = 0 ↔ b ∣ z.val := by
  have hcast : (crtRingEquiv hab hcop (z.val : ZMod n)).2 = (z.val : ZMod b) := by
    have h1 : crtRingEquiv hab hcop (z.val : ZMod n) = ((z.val : ZMod a), (z.val : ZMod b)) := by
      exact map_natCast (crtRingEquiv hab hcop) z.val
    exact congrArg Prod.snd h1
  rw [ZMod.natCast_zmod_val] at hcast
  rw [hcast, ZMod.natCast_eq_zero_iff]

/-- Divisibility criterion for nontrivial `gcd`: if `m₁ ∣ n`, `m₂ ∣ n`, `1 < m₁`, `0 < n`,
`m₁ ∣ d`, and `¬ m₂ ∣ d`, then `1 < Nat.gcd d n ∧ Nat.gcd d n < n`. -/
theorem nontrivial_gcd_of_dvd_and_not_dvd {n d m₁ m₂ : Nat} (hn : 0 < n)
    (hm1 : 1 < m₁) (hm1n : m₁ ∣ n) (hm2n : m₂ ∣ n) (hm1d : m₁ ∣ d) (hm2d : ¬ m₂ ∣ d) :
    1 < Nat.gcd d n ∧ Nat.gcd d n < n := by
  have hg_pos : 0 < Nat.gcd d n := Nat.gcd_pos_of_pos_right d hn
  have hm1g : m₁ ∣ Nat.gcd d n := Nat.dvd_gcd hm1d hm1n
  have hgt1 : 1 < Nat.gcd d n := lt_of_lt_of_le hm1 (Nat.le_of_dvd hg_pos hm1g)
  have hle : Nat.gcd d n ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_right d n)
  have hne : Nat.gcd d n ≠ n := by
    intro heq
    have hnd : n ∣ d := heq ▸ Nat.gcd_dvd_left d n
    exact hm2d (dvd_trans hm2n hnd)
  exact ⟨hgt1, lt_of_le_of_ne hle hne⟩

/-- **Rabin's `≥ 1/2` Splitting Density (`rabin_split_density_ge_half`):**
for ANY odd composite `n = a * b` (`Nat.Coprime a b`, `1 < a`, `1 < b`) and ANY deterministic
modular square-root oracle `f : ZMod n → ZMod n` satisfying `(f (x²))² = x²` for every
`x ∈ (ZMod n)ˣ`, at least half of all units `x ∈ (ZMod n)ˣ` yield a nontrivial factor
`1 < gcd((x - f(x²)).val, n) < n`. -/
theorem rabin_split_density_ge_half {n a b : Nat} [NeZero n] (hodd : Odd n)
    (hab : n = a * b) (hcop : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b)
    (f : ZMod n → ZMod n)
    (hf : ∀ x : (ZMod n)ˣ, (f ((x : ZMod n) ^ 2)) ^ 2 = (x : ZMod n) ^ 2) :
    Fintype.card (ZMod n)ˣ ≤ 2 * (successSeeds (rabinSplitStep n f)).card := by
  obtain ⟨p, k, b', hp, hp2, hk1, hb'1, hcop', hpkb'⟩ :=
    exists_odd_primePow_coprime_split hodd hab hcop ha hb
  have hn_pos : 0 < n := NeZero.pos n
  have hpk_gt1 : 1 < p ^ k := by
    have hle : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
    rw [pow_one] at hle
    have := hp.two_le
    omega
  have hpk_odd : Odd (p ^ k) := by
    rw [← hpkb'] at hodd; exact (Nat.odd_mul.mp hodd).1
  have hab' : n = p ^ k * b' := hpkb'.symm
  set σ := rabinFlipUnit hab' hcop'
  set eR := crtRingEquiv hab' hcop'
  set eU := crtUnitEquiv hab' hcop'
  -- Key pairing claim: for every `x ∈ (ZMod n)ˣ`, if `x` fails then `σ * x` succeeds!
  have hpair : ∀ x ∈ failSeeds (rabinSplitStep n f),
      σ * x ∈ successSeeds (rabinSplitStep n f) := by
    intro x hx
    rw [mem_failSeeds] at hx
    rw [mem_successSeeds]
    have hx_not_good : ¬ (1 < Nat.gcd (((x : ZMod n) - f ((x : ZMod n) ^ 2)).val) n ∧
        Nat.gcd (((x : ZMod n) - f ((x : ZMod n) ^ 2)).val) n < n) := by
      intro hgood
      unfold rabinSplitStep at hx
      simp only [hgood, and_self, ↓reduceIte] at hx
      cases hx
    set r : ZMod n := f ((x : ZMod n) ^ 2)
    have hsq_sx : (((σ * x : (ZMod n)ˣ) : ZMod n)) ^ 2 = (x : ZMod n) ^ 2 :=
      rabinFlipUnit_mul_sq hab' hcop' x
    have hf_sx : f ((((σ * x : (ZMod n)ˣ) : ZMod n)) ^ 2) = r := by rw [hsq_sx]
    set u : (ZMod (p ^ k))ˣ := (eU x).1
    set v : (ZMod b')ˣ := (eU x).2
    have hrx : eR (x : ZMod n) = ((u : ZMod (p ^ k)), (v : ZMod b')) :=
      crtUnitEquiv_val hab' hcop' x
    have hrsx : eR ((σ * x : (ZMod n)ˣ) : ZMod n) = (-(u : ZMod (p ^ k)), (v : ZMod b')) := by
      rw [crtUnitEquiv_val hab' hcop' (σ * x)]
      have he_sx : eU (σ * x) = (-u, v) := by
        rw [map_mul]
        ext <;> simp [eU, σ, rabinFlipUnit, u, v]
      rw [he_sx]; simp
    have hra_sq : (eR r).1 ^ 2 = (u : ZMod (p ^ k)) ^ 2 := by
      have h1 := congrArg (fun z => (eR z).1) (hf x)
      simp only [map_pow] at h1
      rw [hrx] at h1
      exact h1
    have h2u_ne : (2 : ZMod (p ^ k)) * (u : ZMod (p ^ k)) ≠ 0 := by
      intro h0
      have hne := zmod_odd_unit_neg_ne_self hpk_odd hpk_gt1 u
      apply hne
      have : (u : ZMod (p ^ k)) + (u : ZMod (p ^ k)) = 0 := by
        calc (u : ZMod (p ^ k)) + (u : ZMod (p ^ k)) = (2 : ZMod (p ^ k)) * (u : ZMod (p ^ k)) := by
              ring
          _ = 0 := h0
      exact eq_neg_of_add_eq_zero_left this |>.symm
    have hpk_dvd_n : p ^ k ∣ n := ⟨b', hab'⟩
    have hb'_dvd_n : b' ∣ n := ⟨p ^ k, by rw [hab', mul_comm]⟩
    have hsx_good :
        1 < Nat.gcd ((((σ * x : (ZMod n)ˣ) : ZMod n) - r).val) n ∧
        Nat.gcd ((((σ * x : (ZMod n)ˣ) : ZMod n) - r).val) n < n := by
      rcases zmod_primePow_sq_eq_unit_sq hp hp2 hk1 u (eR r).1 hra_sq with hra | hra
      · -- Subcase A: `(eR r).1 = u`
        by_cases hvb : (v : ZMod b') - (eR r).2 = 0
        · -- Then `σ * x - r = (-2u, 0)`: `b' ∣ d` and `¬ p^k ∣ d`
          have hdvd_b' : b' ∣ (((σ * x : (ZMod n)ˣ) : ZMod n) - r).val := by
            rw [← crtRingEquiv_snd_eq_zero_iff hab' hcop']
            change (eR (((σ * x : (ZMod n)ˣ) : ZMod n) - r)).2 = 0
            rw [map_sub, Prod.snd_sub, hrsx]
            exact hvb
          have hndvd_pk : ¬ p ^ k ∣ (((σ * x : (ZMod n)ˣ) : ZMod n) - r).val := by
            rw [← crtRingEquiv_fst_eq_zero_iff hab' hcop']
            change (eR (((σ * x : (ZMod n)ˣ) : ZMod n) - r)).1 ≠ 0
            rw [map_sub, Prod.fst_sub, hrsx, hra]
            intro h0
            apply h2u_ne
            calc (2 : ZMod (p ^ k)) * (u : ZMod (p ^ k))
                = -(-(u : ZMod (p ^ k)) - (u : ZMod (p ^ k))) := by ring
              _ = -0 := by rw [h0]
              _ = 0 := by ring
          exact nontrivial_gcd_of_dvd_and_not_dvd hn_pos hb'1 hb'_dvd_n hpk_dvd_n hdvd_b' hndvd_pk
        · -- Otherwise `x - r = (0, v - r_b)` was already a good split, contradicting `hx_not_good`!
          exfalso
          apply hx_not_good
          have hdvd_pk : p ^ k ∣ ((x : ZMod n) - r).val := by
            rw [← crtRingEquiv_fst_eq_zero_iff hab' hcop']
            change (eR ((x : ZMod n) - r)).1 = 0
            rw [map_sub, Prod.fst_sub, hrx, hra, sub_self]
          have hndvd_b' : ¬ b' ∣ ((x : ZMod n) - r).val := by
            rw [← crtRingEquiv_snd_eq_zero_iff hab' hcop']
            change (eR ((x : ZMod n) - r)).2 ≠ 0
            rw [map_sub, Prod.snd_sub, hrx]
            exact hvb
          exact nontrivial_gcd_of_dvd_and_not_dvd hn_pos hpk_gt1 hpk_dvd_n hb'_dvd_n hdvd_pk hndvd_b'
      · -- Subcase B: `(eR r).1 = -u`
        by_cases hvb : (v : ZMod b') - (eR r).2 = 0
        · -- Then `x - r = (2u, 0)` was already a good split, contradicting `hx_not_good`!
          exfalso
          apply hx_not_good
          have hdvd_b' : b' ∣ ((x : ZMod n) - r).val := by
            rw [← crtRingEquiv_snd_eq_zero_iff hab' hcop']
            change (eR ((x : ZMod n) - r)).2 = 0
            rw [map_sub, Prod.snd_sub, hrx]
            exact hvb
          have hndvd_pk : ¬ p ^ k ∣ ((x : ZMod n) - r).val := by
            rw [← crtRingEquiv_fst_eq_zero_iff hab' hcop']
            change (eR ((x : ZMod n) - r)).1 ≠ 0
            rw [map_sub, Prod.fst_sub, hrx, hra]
            intro h0
            apply h2u_ne
            calc (2 : ZMod (p ^ k)) * (u : ZMod (p ^ k))
                = (u : ZMod (p ^ k)) - -(u : ZMod (p ^ k)) := by ring
              _ = 0 := h0
          exact nontrivial_gcd_of_dvd_and_not_dvd hn_pos hb'1 hb'_dvd_n hpk_dvd_n hdvd_b' hndvd_pk
        · -- Then `σ * x - r = (0, v - r_b)`: `p^k ∣ d` and `¬ b' ∣ d`
          have hdvd_pk : p ^ k ∣ (((σ * x : (ZMod n)ˣ) : ZMod n) - r).val := by
            rw [← crtRingEquiv_fst_eq_zero_iff hab' hcop']
            change (eR (((σ * x : (ZMod n)ˣ) : ZMod n) - r)).1 = 0
            rw [map_sub, Prod.fst_sub, hrsx, hra, sub_self]
          have hndvd_b' : ¬ b' ∣ (((σ * x : (ZMod n)ˣ) : ZMod n) - r).val := by
            rw [← crtRingEquiv_snd_eq_zero_iff hab' hcop']
            change (eR (((σ * x : (ZMod n)ˣ) : ZMod n) - r)).2 ≠ 0
            rw [map_sub, Prod.snd_sub, hrsx]
            exact hvb
          exact nontrivial_gcd_of_dvd_and_not_dvd hn_pos hpk_gt1 hpk_dvd_n hb'_dvd_n hdvd_pk hndvd_b'
    unfold rabinSplitStep
    rw [hf_sx]
    simp only [hsx_good, and_self, ↓reduceIte, Option.isSome_some]
  -- Left multiplication by `σ` is injective, so `|failSeeds| ≤ |successSeeds|`.
  have hle : (failSeeds (rabinSplitStep n f)).card ≤ (successSeeds (rabinSplitStep n f)).card := by
    have hinj : Set.InjOn (fun x : (ZMod n)ˣ => σ * x) (failSeeds (rabinSplitStep n f)) :=
      fun x₁ _ x₂ _ h => mul_left_cancel h
    have hsub : (failSeeds (rabinSplitStep n f)).image (fun x => σ * x) ⊆
        successSeeds (rabinSplitStep n f) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hpair x hx
    calc (failSeeds (rabinSplitStep n f)).card
        = ((failSeeds (rabinSplitStep n f)).image (fun x => σ * x)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (successSeeds (rabinSplitStep n f)).card := Finset.card_le_card hsub
  have hpart := card_successSeeds_add_failSeeds (rabinSplitStep n f)
  omega

/-! ## Section 4: Deterministic Polynomial-Time Perfect-Power Detection -/

/-- Fuel-bounded binary search for the integer floor `⌊n^(1/k)⌋` on `[lo, hi)`. -/
def binSearchNthRoot (n k : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if lo + 1 ≥ hi then lo
      else
        let mid := (lo + hi) / 2
        if mid ^ k ≤ n then binSearchNthRoot n k fuel mid hi
        else binSearchNthRoot n k fuel lo mid

/-- Binary-search invariant: if `lo^k ≤ n < hi^k` and `hi - lo ≤ 2 ^ fuel`, then
`binSearchNthRoot n k fuel lo hi` returns the exact floor `r` satisfying `r^k ≤ n < (r + 1)^k`. -/
theorem binSearchNthRoot_spec (n k : Nat) :
    ∀ (fuel lo hi : Nat),
      lo ^ k ≤ n → n < hi ^ k → lo < hi → hi - lo ≤ 2 ^ fuel →
      (binSearchNthRoot n k fuel lo hi) ^ k ≤ n ∧ n < (binSearchNthRoot n k fuel lo hi + 1) ^ k
  | 0, lo, hi, hlo, hhi, hlt, hw => by
      have heq : lo + 1 = hi := by simp at hw; omega
      simp only [binSearchNthRoot, heq]
      exact ⟨hlo, hhi⟩
  | fuel + 1, lo, hi, hlo, hhi, hlt, hw => by
      rw [binSearchNthRoot]
      split_ifs with hdone
      · have heq : lo + 1 = hi := by omega
        rw [heq]; exact ⟨hlo, hhi⟩
      · dsimp only
        split_ifs with hmid
        · have hmid_lt : (lo + hi) / 2 < hi := by omega
          have hw' : hi - (lo + hi) / 2 ≤ 2 ^ fuel := by
            have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
            omega
          exact binSearchNthRoot_spec n k fuel ((lo + hi) / 2) hi hmid hhi hmid_lt hw'
        · have hlo_lt : lo < (lo + hi) / 2 := by omega
          have hmid_gt : n < ((lo + hi) / 2) ^ k := Nat.lt_of_not_ge hmid
          have hw' : (lo + hi) / 2 - lo ≤ 2 ^ fuel := by
            have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
            omega
          exact binSearchNthRoot_spec n k fuel lo ((lo + hi) / 2) hlo hmid_gt hlo_lt hw'

/-- Exact integer `k`-th root `⌊n^(1/k)⌋` computed in `Nat.log2 n + 1` binary-search steps. -/
def intNthRoot (n k : Nat) : Nat :=
  binSearchNthRoot n k (Nat.log2 n + 1) 1 (n + 1)

/-- `intNthRoot n k` returns `⌊n^(1/k)⌋` for every `n ≥ 1` and `k ≥ 1`. -/
theorem intNthRoot_spec {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (intNthRoot n k) ^ k ≤ n ∧ n < (intNthRoot n k + 1) ^ k := by
  refine binSearchNthRoot_spec n k (Nat.log2 n + 1) 1 (n + 1) ?_ ?_ (by omega) ?_
  · simpa using hn
  · calc n < n + 1 := Nat.lt_succ_self n
      _ = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ k := Nat.pow_le_pow_right (by omega) hk
  · have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    omega

/-- Uniqueness of exact `k`-th roots: if `a ^ k = n` (`k ≥ 1`, `n ≥ 1`), then
`intNthRoot n k = a`. -/
theorem intNthRoot_eq_of_pow_eq {n a k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (h : a ^ k = n) :
    intNthRoot n k = a := by
  have hspec := intNthRoot_spec hn hk
  set r := intNthRoot n k
  have hle1 : r ≤ a := by
    by_contra hgt
    have hlt : a < r := Nat.lt_of_not_ge hgt
    have hpow : a ^ k < r ^ k := Nat.pow_lt_pow_left hlt (by omega)
    omega
  have hle2 : a < r + 1 := by
    by_contra hge
    have hle : r + 1 ≤ a := Nat.le_of_not_gt hge
    have hpow : (r + 1) ^ k ≤ a ^ k := Nat.pow_le_pow_left hle k
    omega
  omega

/-- Descending search over exponents `k, k - 1, ..., 2` for a perfect-power representation
`a ^ e = n`, returning the pair `(a, e)` with maximal exponent `e`. -/
def detectPerfectPowerAux (n : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | 1 => none
  | k + 2 =>
      let r := intNthRoot n (k + 2)
      if 2 ≤ r ∧ r ^ (k + 2) = n then some (r, k + 2)
      else detectPerfectPowerAux n (k + 1)

/-- Deterministic polynomial-time perfect-power detector: searches `k = Nat.log2 n` down to `2`,
performing at most `Nat.log2 n` binary searches of `Nat.log2 n + 1` steps each. -/
def detectPerfectPower (n : Nat) : Option (Nat × Nat) :=
  detectPerfectPowerAux n (Nat.log2 n)

/-- Step-count budget of `detectPerfectPower n`: number of binary-search probes performed. -/
def detectPerfectPowerProbes (n : Nat) : Nat :=
  Nat.log2 n * (Nat.log2 n + 1)

/-- Soundness of `detectPerfectPowerAux`: any returned `(a, e)` satisfies `2 ≤ a`, `2 ≤ e`,
and `a ^ e = n`. -/
theorem detectPerfectPowerAux_sound (n : Nat) :
    ∀ k a e, detectPerfectPowerAux n k = some (a, e) →
      2 ≤ a ∧ 2 ≤ e ∧ a ^ e = n
  | 0, _, _, h => by simp [detectPerfectPowerAux] at h
  | 1, _, _, h => by simp [detectPerfectPowerAux] at h
  | k + 2, a, e, h => by
      rw [detectPerfectPowerAux] at h
      split_ifs at h with hok
      · cases h; exact ⟨hok.1, by omega, hok.2⟩
      · exact detectPerfectPowerAux_sound n (k + 1) a e h

/-- Completeness of `detectPerfectPowerAux`: if `a ^ e = n` with `2 ≤ a` and `2 ≤ e ≤ k`, then
`detectPerfectPowerAux n k` succeeds with some `(b, e')` where `e ≤ e'`. -/
theorem detectPerfectPowerAux_complete {n a e : Nat} (ha : 2 ≤ a) (he : 2 ≤ e) (hpow : a ^ e = n) :
    ∀ k, e ≤ k → ∃ b e', detectPerfectPowerAux n k = some (b, e') ∧
      2 ≤ b ∧ e ≤ e' ∧ b ^ e' = n := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ j =>
      rw [detectPerfectPowerAux]
      split_ifs with hok
      · exact ⟨intNthRoot n (j + 2), j + 2, rfl, hok.1, hk, hok.2⟩
      · have hne : e ≠ j + 2 := by
          intro heq
          subst heq
          have hn1 : 1 ≤ n := by
            rw [← hpow]; exact Nat.one_le_pow _ _ (by omega)
          have hr : intNthRoot n (j + 2) = a := intNthRoot_eq_of_pow_eq hn1 (by omega) hpow
          exact hok ⟨by omega, by rw [hr]; exact hpow⟩
        exact ih (by omega)

/-- **Deterministic Polynomial-Time Perfect-Power Detection (`perfectPower_detect_poly`):**
1. Soundness: whenever `detectPerfectPower n = some (a, e)`, we have `1 < a < n`, `a ∣ n`,
   `2 ≤ e`, and `a ^ e = n`.
2. Prime-power exact recovery: whenever `n = p ^ e` for a prime `p` and `e ≥ 2`,
   `detectPerfectPower n = some (p, e)` recovers `p` directly!
3. Quadratic-logarithmic probe budget: `detectPerfectPowerProbes n = Nat.log2 n * (Nat.log2 n + 1)`. -/
theorem perfectPower_detect_poly :
    (∀ n a e, detectPerfectPower n = some (a, e) →
      1 < a ∧ a < n ∧ a ∣ n ∧ 2 ≤ e ∧ a ^ e = n) ∧
    (∀ p e, p.Prime → 2 ≤ e → detectPerfectPower (p ^ e) = some (p, e)) ∧
    (∀ n, detectPerfectPowerProbes n ≤ (Nat.log2 n + 1) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n a e h
    obtain ⟨ha, he, hpow⟩ := detectPerfectPowerAux_sound n (Nat.log2 n) a e h
    have hlt : a < n := by
      rw [← hpow]
      have h1 : a = a ^ 1 := (pow_one a).symm
      calc a = a ^ 1 := h1
        _ < a ^ e := Nat.pow_lt_pow_right (by omega) (by omega)
    have hdvd : a ∣ n := by
      rw [← hpow]; exact dvd_pow_self a (by omega)
    exact ⟨by omega, hlt, hdvd, he, hpow⟩
  · intro p e hp he
    have he_le : e ≤ Nat.log2 (p ^ e) := by
      have h2e : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      exact (Nat.le_log2 (pow_pos hp.pos e).ne').mpr h2e
    obtain ⟨b, e', hdet, hb2, hee', hbpow⟩ :=
      detectPerfectPowerAux_complete hp.two_le he rfl (Nat.log2 (p ^ e)) he_le
    -- Since `b ^ e' = p ^ e` with `p` prime, `2 ≤ b`, and `e ≤ e'`, we must have `b = p` and `e' = e`.
    have hb_dvd : b ∣ p ^ e := by
      rw [← hbpow]; exact dvd_pow_self b (by omega)
    obtain ⟨m, _, hbm⟩ := (Nat.dvd_prime_pow hp).mp hb_dvd
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hbm; omega
      · exact h
    have hexp_eq : m * e' = e := by
      have h1 : p ^ (m * e') = p ^ e := by rw [pow_mul, ← hbm, hbpow]
      exact Nat.pow_right_injective hp.two_le h1
    have he'_eq : e' = e := by nlinarith
    have hm_eq : m = 1 := by nlinarith
    have hb_eq : b = p := by rw [hbm, hm_eq, pow_one]
    rw [detectPerfectPower, hdet, hb_eq, he'_eq]
  · intro n
    unfold detectPerfectPowerProbes
    nlinarith

/-! ## Section 5: Combined Two-Way `ZPP` Equivalence (`FACT ↔ MODSQRT`) -/

/-- Structural dichotomy for odd composites: every odd composite `n` (`n ≥ 2`, `¬ n.Prime`) is
either a prime power `n = p ^ e` (`p` odd prime, `e ≥ 2`) or admits a nontrivial coprime split
`n = a * b` (`Nat.Coprime a b`, `1 < a`, `1 < b`). -/
theorem oddComposite_primePow_or_coprime_split {n : Nat} (hn : 2 ≤ n) (hodd : Odd n)
    (hcomp : ¬ n.Prime) :
    (∃ p e : Nat, p.Prime ∧ p ≠ 2 ∧ 2 ≤ e ∧ n = p ^ e) ∨
    (∃ a b : Nat, n = a * b ∧ Nat.Coprime a b ∧ 1 < a ∧ 1 < b) := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hp2 : p ≠ 2 := by
    intro h2
    have h2n : 2 ∣ n := h2 ▸ hpn
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨t, ht⟩ := h2n
    omega
  obtain ⟨k, r, hkr, hnd⟩ := exists_primePow_mul_not_dvd hp (by omega : 0 < n)
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hkr; subst hkr; exact absurd hpn hnd
    · exact h
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp at hkr; omega
    · exact h
  by_cases hr1 : r = 1
  · left
    have hnpk : n = p ^ k := by rw [← hkr, hr1, mul_one]
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk_eq : k = 1 := by omega
      rw [hk_eq, pow_one] at hnpk
      exact hcomp (hnpk ▸ hp)
    exact ⟨p, k, hp, hp2, hk2, hnpk⟩
  · right
    have hcop : Nat.Coprime (p ^ k) r := (hp.coprime_iff_not_dvd.mpr hnd).pow_left k
    have hpk1 : 1 < p ^ k := by
      calc 1 < p := hp.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
    exact ⟨p ^ k, r, hkr.symm, hcop, hpk1, by omega⟩

/-- Complete zero-error factoring algorithm from a modular square-root oracle `f : ZMod n → ZMod n`:
first checks `detectPerfectPower n` deterministically (covering all prime powers `p^e`), and
otherwise runs `rabinSplitStep n f` on the random unit `x ∈ (ZMod n)ˣ`. -/
def factoringAlgOfModSqrt (n : Nat) (f : ZMod n → ZMod n) (x : (ZMod n)ˣ) : Option Nat :=
  match detectPerfectPower n with
  | some (p, _) => some p
  | none => rabinSplitStep n f x

/-- Zero-error soundness of `factoringAlgOfModSqrt`: any output is unconditionally a nontrivial
divisor `1 < d < n ∧ d ∣ n`. -/
theorem factoringAlgOfModSqrt_sound (n : Nat) (f : ZMod n → ZMod n) :
    ZeroErrorAlg (factoringAlgOfModSqrt n f) (fun d => 1 < d ∧ d < n ∧ d ∣ n) := by
  intro x d hd
  unfold factoringAlgOfModSqrt at hd
  cases hdet : detectPerfectPower n with
  | some pe =>
      rw [hdet] at hd
      cases hd
      have hspec := perfectPower_detect_poly.1 n pe.1 pe.2 hdet
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
  | none =>
      rw [hdet] at hd
      exact rabinSplitStep_sound n f x d hd

/-- **Direction 2 (`factoring_zpp_of_modSqrt`):**
for EVERY odd composite `n` (`2 ≤ n`, `Odd n`, `¬ n.Prime`) and EVERY deterministic modular
square-root oracle `f : ZMod n → ZMod n` valid on unit squares, `factoringAlgOfModSqrt n f`
recovers a nontrivial divisor of `n` with:
1. zero error (`ZeroErrorAlg`),
2. exact finite success density `≥ 1/2` over `(ZMod n)ˣ`, and
3. `t`-fold amplified failure fraction `≤ 2⁻ᵗ`. -/
theorem factoring_zpp_of_modSqrt {n : Nat} [NeZero n] (hn : 2 ≤ n) (hodd : Odd n)
    (hcomp : ¬ n.Prime) (f : ZMod n → ZMod n)
    (hf : ∀ x : (ZMod n)ˣ, (f ((x : ZMod n) ^ 2)) ^ 2 = (x : ZMod n) ^ 2) :
    ZeroErrorAlg (factoringAlgOfModSqrt n f) (fun d => 1 < d ∧ d < n ∧ d ∣ n) ∧
    Fintype.card (ZMod n)ˣ ≤ 2 * (successSeeds (factoringAlgOfModSqrt n f)).card ∧
    ∀ t : Nat,
      ZeroErrorAlg (amplifySearch t (factoringAlgOfModSqrt n f))
        (fun d => 1 < d ∧ d < n ∧ d ∣ n) ∧
      2 ^ t * (failSeeds (amplifySearch t (factoringAlgOfModSqrt n f))).card ≤
        Fintype.card (Fin t → (ZMod n)ˣ) := by
  have hsound := factoringAlgOfModSqrt_sound n f
  have hhalf : Fintype.card (ZMod n)ˣ ≤ 2 * (successSeeds (factoringAlgOfModSqrt n f)).card := by
    cases hdet : detectPerfectPower n with
    | some pe =>
        have hall : successSeeds (factoringAlgOfModSqrt n f) = Finset.univ := by
          ext x
          simp [factoringAlgOfModSqrt, hdet]
        rw [hall, Finset.card_univ]
        omega
    | none =>
        rcases oddComposite_primePow_or_coprime_split hn hodd hcomp with
          ⟨p, e, hp, _, he2, hnp⟩ | ⟨a, b, hab, hcop, ha, hb⟩
        · exfalso
          have hpp := perfectPower_detect_poly.2.1 p e hp he2
          rw [← hnp, hdet] at hpp
          cases hpp
        · have heq : factoringAlgOfModSqrt n f = rabinSplitStep n f := by
            funext x; simp [factoringAlgOfModSqrt, hdet]
          rw [heq]
          exact rabin_split_density_ge_half hodd hab hcop ha hb f hf
  exact ⟨hsound, hhalf, fun t =>
    ⟨amplifySearch_sound hsound t, amplifySearch_density_of_half hhalf t⟩⟩

/-- **Combined Rabin–Jeřábek Two-Way `ZPP` Equivalence (`factoring_zpp_equiv_modSqrt`):**
unites both directions of the mutual `ZPP` reduction between integer factoring and modular
square roots modulo odd integers with exact `≥ 1/2` per-round success densities and `≤ 2⁻ᵗ`
`t`-fold amplified failure fractions, together with the `≥ 4` distinct square roots theorem and
deterministic polynomial-time perfect-power detection. -/
theorem factoring_zpp_equiv_modSqrt :
    -- (1) Direction `FACT → MODSQRT` (Cipolla + Hensel + CRT, density `≥ 1/2`, error `≤ 2⁻ᵗ`)
    (∀ {n c : Nat} (F : OddFactorization n),
      Nat.Coprime c n → (∃ s : Nat, s ^ 2 ≡ c [MOD n]) →
      ZeroErrorAlg (modSqrtFromFactorizationAlg F c) (fun r => r ^ 2 ≡ c [MOD n] ∧ r < n) ∧
      Fintype.card (FactorSeedSpace F) ≤
        2 * (successSeeds (modSqrtFromFactorizationAlg F c)).card ∧
      ∀ t : Nat,
        ZeroErrorAlg (amplifySearch t (modSqrtFromFactorizationAlg F c))
          (fun r => r ^ 2 ≡ c [MOD n] ∧ r < n) ∧
        2 ^ t * (failSeeds (amplifySearch t (modSqrtFromFactorizationAlg F c))).card ≤
          Fintype.card (Fin t → FactorSeedSpace F)) ∧
    -- (2) Direction `MODSQRT → FACT` (Perfect-power + Rabin splitting, density `≥ 1/2`, error `≤ 2⁻ᵗ`)
    (∀ {n : Nat} [NeZero n], 2 ≤ n → Odd n → ¬ n.Prime →
      ∀ (f : ZMod n → ZMod n),
      (∀ x : (ZMod n)ˣ, (f ((x : ZMod n) ^ 2)) ^ 2 = (x : ZMod n) ^ 2) →
      ZeroErrorAlg (factoringAlgOfModSqrt n f) (fun d => 1 < d ∧ d < n ∧ d ∣ n) ∧
      Fintype.card (ZMod n)ˣ ≤ 2 * (successSeeds (factoringAlgOfModSqrt n f)).card ∧
      ∀ t : Nat,
        ZeroErrorAlg (amplifySearch t (factoringAlgOfModSqrt n f))
          (fun d => 1 < d ∧ d < n ∧ d ∣ n) ∧
        2 ^ t * (failSeeds (amplifySearch t (factoringAlgOfModSqrt n f))).card ≤
          Fintype.card (Fin t → (ZMod n)ˣ)) ∧
    -- (3) At least 4 distinct unit square roots for every non-prime-power odd composite
    (∀ {n a b : Nat} [NeZero n], Odd n → n = a * b → Nat.Coprime a b → 1 < a → 1 < b →
      ∀ x : (ZMod n)ˣ,
        4 ≤ (Finset.univ.filter fun w : (ZMod n)ˣ =>
          (w : ZMod n) ^ 2 = (x : ZMod n) ^ 2).card) ∧
    -- (4) Deterministic polynomial-time perfect-power detection
    ((∀ n a e, detectPerfectPower n = some (a, e) →
        1 < a ∧ a < n ∧ a ∣ n ∧ 2 ≤ e ∧ a ^ e = n) ∧
      (∀ p e, p.Prime → 2 ≤ e → detectPerfectPower (p ^ e) = some (p, e)) ∧
      (∀ n, detectPerfectPowerProbes n ≤ (Nat.log2 n + 1) ^ 2)) :=
  ⟨fun F hcop hqr => modSqrt_zpp_of_factoring F hcop hqr,
   fun hn hodd hcomp f hf => factoring_zpp_of_modSqrt hn hodd hcomp f hf,
   fun hodd hab hcop ha hb x => card_unit_sqrts_ge_four hodd hab hcop ha hb x,
   perfectPower_detect_poly⟩

end PNP.JerabekModSqrtToFactoringReduction

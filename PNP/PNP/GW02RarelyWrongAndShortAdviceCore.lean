/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore

/-!
# Goldreich–Wigderson (2002): Rarely-Wrong Derandomization from Typically-Good Short Advice

This module formalizes the core models, majority-vote amplification, Adleman averaging, and
Flagship Theorem 1 of Oded Goldreich and Avi Wigderson, *"Derandomization That Is Rarely Wrong
from Short Advice That Is Typically Good"*, *RANDOM 2002*, LNCS 2483, pp. 209–223, Springer,
2002 (`doi:10.1007/3-540-45726-7_17`):

1. **Concrete Pure-`ℚ`/`ℕ` Randomized & Advice Models (`Section 1`):**
   - `RandAlg n r`, per-input error probability `RandAlg.errProb`, bounded-error classes
     `InBPPOnSlice` / `InBPPWithError` / `InBPP`.
   - Deterministic uniform-input error fraction `ErrorFracOnUniform D L n` over `{0, 1}^n` and
     rarely-wrong deterministic simulation `HasRarelyWrongDetSimOnSlice` / `HasRarelyWrongDetSim`.
   - Deterministic short-advice algorithms `AdviceAlg n m`, universally-good advice predicate
     `isGoodAdvice`, bad-advice fraction `badAdviceFrac`, and typically-good short advice
     `HasTypicalGoodAdviceOnSlice` / `HasTypicalGoodAdvice`.
2. **Exact Majority-Vote Amplification & Adleman Averaging (`Section 2`):**
   - Exact finite-combinatorial majority vote `majorityBool`, `t`-fold repetition `majRepeatAlg`,
     and the pure-`ℚ` exponential decay bound `errProb_majRepeatAlg_le` (`p * (4 * p * (1 - p))^m`
     for `2 * m + 1` repetitions, yielding `≤ 2^{-s}` from `BPP` error `≤ 1/3` in `12 * s + 1`
     repetitions in `bpp_majority_amplification`).
   - Adleman's union-bound averaging (`adleman_bad_tape_frac_le`,
     `adleman_exists_universal_random_tape`, and `bpp_to_typical_good_advice_of_amplified`),
     exhibiting how amplified `BPP` yields typically-good advice of length `O(n · r)` in contrast
     to Goldreich–Wigderson's short (`m < n`) advice regime.
3. **Seeded Extractors & Flagship Theorem 1 (`Section 3`):**
   - Seeded extractor output distribution `extOutput`, dyadic `(k, ε)`-extractor predicate
     `IsSeededExtractor`, flat-set uniform distribution `unifOnSet`, and `hasMinEntropy_unifOnSet`.
   - Deterministic GW02 majority-extractor simulator `gw02DetAlg A Ext x :=
     majorityBool (fun s => A x (Ext x s))` using the input `x` itself as the weak random source.
   - **Flagship Theorem 1 (`gw02_extractor_bad_inputs_lt_two_pow_k`):** If `A` has bad-advice
     fraction `≤ δ`, `Ext` is a `(k, ε)`-extractor, and `δ + ε < 1/2`, then the bad-input set
     `badInputSet (gw02DetAlg A Ext) L` has cardinality strictly less than `2 ^ k`.
   - **Rarely-Wrong Exponentially-Small Error Corollaries (`gw02_short_advice_to_rarely_wrong_derand`,
     `gw02_rarely_wrong_exp_small_error`):** `ErrorFracOnUniform < 2^k / 2^n` (and `< 2^{-(n - k)}`
     when `k ≤ n`), lifting immediately to full language families.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GW02RarelyWrongAndShortAdviceCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore

/-! ## Section 1: Concrete Randomized Algorithms, Uniform Error, & Typically-Good Advice -/

section CoreModels

/-- Concrete randomized algorithm on `n`-bit inputs using `r` uniform random bits. -/
structure RandAlg (n r : Nat) where
  -- Deterministic evaluation function `eval x ω` on input `x : Fin n → Bool` and tape `ω`.
  eval : (Fin n → Bool) → (Fin r → Bool) → Bool

/-- Exact `ℚ`-valued per-input error probability of `R : RandAlg n r` against `L` on input `x`. -/
def RandAlg.errProb {n r : Nat} (R : RandAlg n r) (L : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : ℚ :=
  probEvent (unifDist (Fin r → Bool)) (fun ω => R.eval x ω != L x)

/-- `RandAlg.errProb` is nonnegative. -/
theorem RandAlg.errProb_nonneg {n r : Nat} (R : RandAlg n r) (L : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : 0 ≤ R.errProb L x :=
  probEvent_nonneg _ _

/-- `RandAlg.errProb` is at most `1`. -/
theorem RandAlg.errProb_le_one {n r : Nat} (R : RandAlg n r) (L : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : R.errProb L x ≤ 1 :=
  probEvent_le_one _ _

/-- Slice-level bounded-error randomized decidability: `L` on `{0, 1}^n` has a randomized
algorithm using `r` random bits with per-input error probability `≤ η`. -/
def InBPPOnSlice {n : Nat} (L : (Fin n → Bool) → Bool) (r : Nat) (η : ℚ) : Prop :=
  ∃ R : RandAlg n r, ∀ x : Fin n → Bool, R.errProb L x ≤ η

/-- Family-level bounded-error randomized decidability with random-tape budget `r n` and error
bound `η n` on each input length `n`. -/
def InBPPWithError (L : ∀ n, (Fin n → Bool) → Bool) (r : Nat → Nat) (η : Nat → ℚ) : Prop :=
  ∀ n : Nat, InBPPOnSlice (L n) (r n) (η n)

/-- Standard `1/3`-error `BPP` family predicate over `{0, 1}^n` with random-tape budget `r n`. -/
def InBPP (L : ∀ n, (Fin n → Bool) → Bool) (r : Nat → Nat) : Prop :=
  InBPPWithError L r (fun _ => (1 : ℚ) / 3)

/-- Set of `n`-bit inputs on which a deterministic algorithm `D` disagrees with `L`. -/
def badInputSet {n : Nat} (D L : (Fin n → Bool) → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => D x ≠ L x)

/-- Membership characterization of `badInputSet D L`. -/
@[simp] theorem mem_badInputSet {n : Nat} (D L : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    x ∈ badInputSet D L ↔ D x ≠ L x := by
  simp [badInputSet]

/-- Exact uniform-input error fraction `Pr_{x ∼ U_n}[D(x) ≠ L(x)] = |Bad(D, L)| / 2^n`. -/
def ErrorFracOnUniform {n : Nat} (D L : (Fin n → Bool) → Bool) (_n : Nat) : ℚ :=
  ((badInputSet D L).card : ℚ) / (2 : ℚ) ^ n

/-- `ErrorFracOnUniform D L n` equals `probEvent (unifDist (Fin n → Bool)) (fun x => D x != L x)`. -/
theorem errorFracOnUniform_eq_probEvent {n : Nat} (D L : (Fin n → Bool) → Bool) :
    ErrorFracOnUniform D L n =
      probEvent (unifDist (Fin n → Bool)) (fun x => D x != L x) := by
  unfold ErrorFracOnUniform probEvent badInputSet
  simp_rw [unifDist_apply]
  have hcard : (Fintype.card (Fin n → Bool) : ℚ) = (2 : ℚ) ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [hcard]
  have hiff : ∀ x : Fin n → Bool, ((D x != L x) = true) ↔ (D x ≠ L x) := by
    intro x; simp [bne_iff_ne]
  simp_rw [hiff]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- `ErrorFracOnUniform D L n` is nonnegative. -/
theorem errorFracOnUniform_nonneg {n : Nat} (D L : (Fin n → Bool) → Bool) :
    0 ≤ ErrorFracOnUniform D L n := by
  unfold ErrorFracOnUniform
  positivity

/-- `ErrorFracOnUniform D L n` is at most `1`. -/
theorem errorFracOnUniform_le_one {n : Nat} (D L : (Fin n → Bool) → Bool) :
    ErrorFracOnUniform D L n ≤ 1 := by
  rw [errorFracOnUniform_eq_probEvent]
  exact probEvent_le_one _ _

/-- `ErrorFracOnUniform D L n = 0` iff `D` agrees with `L` on every `x : Fin n → Bool`. -/
theorem errorFracOnUniform_eq_zero_iff {n : Nat} (D L : (Fin n → Bool) → Bool) :
    ErrorFracOnUniform D L n = 0 ↔ ∀ x : Fin n → Bool, D x = L x := by
  unfold ErrorFracOnUniform
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [div_eq_zero_iff]
  constructor
  · rintro (hc | h2)
    · have hc0 : (badInputSet D L).card = 0 := by exact_mod_cast hc
      intro x
      by_contra hne
      have hmem : x ∈ badInputSet D L := (mem_badInputSet D L x).mpr hne
      exact Finset.card_ne_zero_of_mem hmem hc0
    · linarith
  · intro hall
    left
    have hemp : badInputSet D L = ∅ := by
      ext x
      simp [badInputSet, hall x]
    simp [hemp]

/-- Slice-level rarely-wrong deterministic simulation: there exists a deterministic `D` with
uniform-input error fraction at most `ε`. -/
def HasRarelyWrongDetSimOnSlice {n : Nat} (L : (Fin n → Bool) → Bool) (ε : ℚ) : Prop :=
  ∃ D : (Fin n → Bool) → Bool, ErrorFracOnUniform D L n ≤ ε

/-- Family-level rarely-wrong deterministic simulation with error bound `ε n` at input length `n`. -/
def HasRarelyWrongDetSim (L : ∀ n, (Fin n → Bool) → Bool) (ε : Nat → ℚ) : Prop :=
  ∀ n : Nat, HasRarelyWrongDetSimOnSlice (L n) (ε n)

/-- Deterministic algorithm `A(x, a)` taking an `n`-bit input `x` and `m`-bit advice string `a`. -/
abbrev AdviceAlg (n m : Nat) : Type :=
  (Fin n → Bool) → (Fin m → Bool) → Bool

/-- Decidable predicate asserting that advice string `a` is universally good for `A` and `L` on
every `x ∈ {0, 1}^n`. -/
def isGoodAdvice {n m : Nat} (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
    (a : Fin m → Bool) : Bool :=
  decide (∀ x : Fin n → Bool, A x a = L x)

/-- Specification of `isGoodAdvice`: true iff `A x a = L x` for every `n`-bit input `x`. -/
theorem isGoodAdvice_eq_true_iff {n m : Nat} (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
    (a : Fin m → Bool) :
    isGoodAdvice A L a = true ↔ ∀ x : Fin n → Bool, A x a = L x := by
  simp [isGoodAdvice]

/-- Fraction of `m`-bit advice strings that are NOT universally good for `(A, L)`. -/
def badAdviceFrac {n m : Nat} (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool) : ℚ :=
  probEvent (unifDist (Fin m → Bool)) (fun a => !isGoodAdvice A L a)

/-- `badAdviceFrac` is nonnegative. -/
theorem badAdviceFrac_nonneg {n m : Nat} (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool) :
    0 ≤ badAdviceFrac A L :=
  probEvent_nonneg _ _

/-- `badAdviceFrac` is at most `1`. -/
theorem badAdviceFrac_le_one {n m : Nat} (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool) :
    badAdviceFrac A L ≤ 1 :=
  probEvent_le_one _ _

/-- Slice-level typically-good short advice: there exists a deterministic `m`-bit advice algorithm
whose bad-advice fraction is at most `δ` (so at least a `1 - δ` fraction of `m`-bit advice strings
decide `L` on every `x ∈ {0, 1}^n`). -/
def HasTypicalGoodAdviceOnSlice {n : Nat} (L : (Fin n → Bool) → Bool) (m : Nat) (δ : ℚ) : Prop :=
  ∃ A : AdviceAlg n m, badAdviceFrac A L ≤ δ

/-- Family-level typically-good short advice with advice length `α n` and bad-advice fraction
bound `δ n`. -/
def HasTypicalGoodAdvice (L : ∀ n, (Fin n → Bool) → Bool) (α : Nat → Nat) (δ : Nat → ℚ) : Prop :=
  ∀ n : Nat, HasTypicalGoodAdviceOnSlice (L n) (α n) (δ n)

/-- Almost-everywhere good advice predicate: advice `a` achieves uniform-input error fraction
`≤ γ` on `{0, 1}^n`. -/
def isAlmostGoodAdvice {n m : Nat} (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
    (γ : ℚ) (a : Fin m → Bool) : Bool :=
  decide (ErrorFracOnUniform (fun x => A x a) L n ≤ γ)

/-- Every universally-good advice string is `γ`-almost-good for every `γ ≥ 0`. -/
theorem isGoodAdvice_implies_isAlmostGoodAdvice {n m : Nat} (A : AdviceAlg n m)
    (L : (Fin n → Bool) → Bool) {γ : ℚ} (hγ : 0 ≤ γ) {a : Fin m → Bool}
    (hg : isGoodAdvice A L a = true) :
    isAlmostGoodAdvice A L γ a = true := by
  have hall := (isGoodAdvice_eq_true_iff A L a).mp hg
  have hzero : ErrorFracOnUniform (fun x => A x a) L n = 0 :=
    (errorFracOnUniform_eq_zero_iff (fun x => A x a) L).mpr hall
  simp [isAlmostGoodAdvice, hzero, hγ]

end CoreModels

/-! ## Section 2: Exact Majority-Vote Amplification & Adleman Averaging -/

section MajorityAndAdleman

/-- Strict Boolean majority vote over a finite index type `σ`: outputs `true` iff strictly more
than half of indices `s : σ` satisfy `f s = true`. -/
def majorityBool {σ : Type} [Fintype σ] (f : σ → Bool) : Bool :=
  decide (Fintype.card σ < 2 * (Finset.univ.filter (fun s : σ => f s = true)).card)

/-- If `majorityBool f ≠ b`, then at least half of all indices `s : σ` disagree with `b`:
`Fintype.card σ ≤ 2 * |{s : σ | f s ≠ b}|`. -/
theorem card_le_two_mul_disagree_of_majorityBool_ne {σ : Type} [Fintype σ]
    (f : σ → Bool) (b : Bool) (hne : majorityBool f ≠ b) :
    Fintype.card σ ≤ 2 * (Finset.univ.filter (fun s : σ => f s ≠ b)).card := by
  unfold majorityBool at hne
  have hpart :
      (Finset.univ.filter (fun s : σ => f s = true)).card +
        (Finset.univ.filter (fun s : σ => f s = false)).card = Fintype.card σ := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ s : σ, (if f s = true then 1 else 0) + (if f s = false then 1 else 0) = 1 := by
      intro s; cases f s <;> rfl
    simp_rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  cases b with
  | true =>
      have hfalse : decide (Fintype.card σ <
          2 * (Finset.univ.filter (fun s : σ => f s = true)).card) = false :=
        Bool.eq_false_iff.mpr hne
      have hle : 2 * (Finset.univ.filter (fun s : σ => f s = true)).card ≤ Fintype.card σ :=
        Nat.le_of_not_lt (of_decide_eq_false hfalse)
      have hfilt : Finset.univ.filter (fun s : σ => f s ≠ true) =
          Finset.univ.filter (fun s : σ => f s = false) := by
        ext s; cases f s <;> simp
      rw [hfilt]
      omega
  | false =>
      have htrue : decide (Fintype.card σ <
          2 * (Finset.univ.filter (fun s : σ => f s = true)).card) = true := by
        cases h : decide (Fintype.card σ <
            2 * (Finset.univ.filter (fun s : σ => f s = true)).card) with
        | true => rfl
        | false => exact absurd h hne
      have hlt : Fintype.card σ <
          2 * (Finset.univ.filter (fun s : σ => f s = true)).card := of_decide_eq_true htrue
      have hfilt : Finset.univ.filter (fun s : σ => f s ≠ false) =
          Finset.univ.filter (fun s : σ => f s = true) := by
        ext s; cases f s <;> simp
      rw [hfilt]
      omega

/-- Fractional form of `card_le_two_mul_disagree_of_majorityBool_ne`: whenever `majorityBool f ≠ b`
on a nonempty finite index type `σ`, `Pr_{s ∼ U_σ}[f s ≠ b] ≥ 1 / 2`. -/
theorem half_le_probEvent_disagree_of_majorityBool_ne {σ : Type} [Fintype σ] [Nonempty σ]
    (f : σ → Bool) (b : Bool) (hne : majorityBool f ≠ b) :
    (1 : ℚ) / 2 ≤ probEvent (unifDist σ) (fun s => f s != b) := by
  have hcard := card_le_two_mul_disagree_of_majorityBool_ne f b hne
  unfold probEvent unifDist
  have hiff : ∀ s : σ, ((f s != b) = true) ↔ f s ≠ b := fun s => by simp [bne_iff_ne]
  simp_rw [hiff]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hSpos : (0 : ℚ) < (Fintype.card σ : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_q : (Fintype.card σ : ℚ) ≤
      2 * ((Finset.univ.filter (fun s : σ => f s ≠ b)).card : ℚ) := by
    exact_mod_cast hcard
  rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]
  have hneS : (Fintype.card σ : ℚ) ≠ 0 := ne_of_gt hSpos
  have hmul : (Fintype.card σ : ℚ) * (1 : ℚ) ≤
      (Fintype.card σ : ℚ) *
        (((Finset.univ.filter (fun s : σ => f s ≠ b)).card : ℚ) *
          (Fintype.card σ : ℚ)⁻¹ * 2) := by
    have hrhs : (Fintype.card σ : ℚ) *
        (((Finset.univ.filter (fun s : σ => f s ≠ b)).card : ℚ) *
          (Fintype.card σ : ℚ)⁻¹ * 2) =
        2 * ((Finset.univ.filter (fun s : σ => f s ≠ b)).card : ℚ) := by
      field_simp [hneS]
    rw [hrhs, mul_one]
    exact hcard_q
  exact le_of_mul_le_mul_left hmul hSpos

/-- Coordinate bijection `Fin (t * r) ≃ Fin t × Fin r` via Euclidean division and remainder. -/
def finMulEquiv (t r : Nat) : Fin (t * r) ≃ Fin t × Fin r where
  toFun k :=
    have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 => by
      subst hr0; exact Nat.not_lt_zero k.val (by simpa using k.isLt)
    have hk : k.val < r * t := Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm t r)
    (⟨k.val / r, Nat.div_lt_of_lt_mul hk⟩,
     ⟨k.val % r, Nat.mod_lt k.val hr⟩)
  invFun p :=
    ⟨p.1.val * r + p.2.val, by
      have h1 : (p.1.val + 1) * r ≤ t * r := Nat.mul_le_mul_right r p.1.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      have h2 : p.1.val * r + p.2.val < p.1.val * r + r := Nat.add_lt_add_left p.2.isLt _
      omega⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]
  right_inv p := by
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [Nat.mul_comm p.1.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · apply Fin.ext
      dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]

/-- Splitting a `(t * r)`-bit random tape into `t` independent `r`-bit tapes. -/
def splitTapeEquiv (t r : Nat) : (Fin (t * r) → Bool) ≃ (Fin t → (Fin r → Bool)) where
  toFun ω i j := ω ((finMulEquiv t r).symm (i, j))
  invFun g k := let p := finMulEquiv t r k; g p.1 p.2
  left_inv ω := by
    funext k
    dsimp only
    rw [Equiv.symm_apply_apply]
  right_inv g := by
    funext i j
    dsimp only
    rw [Equiv.apply_symm_apply]

/-- `t`-fold independent majority-vote repetition of a randomized algorithm `R : RandAlg n r`. -/
def majRepeatAlg {n r : Nat} (R : RandAlg n r) (t : Nat) : RandAlg n (t * r) where
  eval x ω := majorityBool (fun i : Fin t => R.eval x (splitTapeEquiv t r ω i))

/-- Exact fiber cardinality for independent trials: for any Boolean event `E : α → Bool` and
target failure subset `S : Finset (Fin t)`, the number of tuples `g : Fin t → α` whose failure
indices equal `S` is `|B|^|S| * |G|^(t - |S|)`. -/
private theorem card_tuples_with_failSet {α : Type} [Fintype α] [DecidableEq α]
    (E : α → Bool) (t : Nat) (S : Finset (Fin t)) :
    (Finset.univ.filter (fun g : Fin t → α =>
        Finset.univ.filter (fun i : Fin t => E (g i) = true) = S)).card =
      (Finset.univ.filter (fun y : α => E y = true)).card ^ S.card *
        (Finset.univ.filter (fun y : α => E y = false)).card ^ (t - S.card) := by
  let B : Finset α := Finset.univ.filter (fun y : α => E y = true)
  let G : Finset α := Finset.univ.filter (fun y : α => E y = false)
  let T : Fin t → Finset α := fun i => if i ∈ S then B else G
  have hfilt_eq :
      Finset.univ.filter (fun g : Fin t → α =>
        Finset.univ.filter (fun i : Fin t => E (g i) = true) = S) =
      Fintype.piFinset T := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
    constructor
    · intro h i
      have hi := h i
      dsimp only [T, B, G]
      by_cases hmem : i ∈ S
      · simp only [hmem, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi.mpr hmem
      · simp only [hmem, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Bool.eq_false_iff.mpr fun ht => hmem (hi.mp ht)
    · intro h i
      have hi := h i
      dsimp only [T, B, G] at hi
      by_cases hmem : i ∈ S
      · simp only [hmem, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨fun _ => hmem, fun _ => hi⟩
      · simp only [hmem, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨fun ht => by { rw [ht] at hi; cases hi }, fun hm => absurd hm hmem⟩
  rw [hfilt_eq, Fintype.card_piFinset]
  have hprod : (∏ i : Fin t, (T i).card) =
      (∏ _i ∈ S, B.card) * (∏ _i ∈ Sᶜ, G.card) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin t => i ∈ S)]
    congr 1
    · have hS : Finset.univ.filter (fun i : Fin t => i ∈ S) = S := by ext i; simp
      rw [hS]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [T, hi]
    · have hSc : Finset.univ.filter (fun i : Fin t => i ∉ S) = Sᶜ := by ext i; simp
      rw [hSc]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hni : i ∉ S := Finset.mem_compl.mp hi
      simp [T, hni]
  rw [hprod, Finset.prod_const, Finset.prod_const]
  have hScard : Sᶜ.card = t - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [hScard]

/-- Half-power-set count for odd size `2 * m + 1`: exactly `2 ^ (2 * m)` subsets of
`Fin (2 * m + 1)` have cardinality at least `m + 1`. -/
private theorem card_subsets_ge_half_odd (m : Nat) :
    (Finset.univ.filter (fun S : Finset (Fin (2 * m + 1)) => m + 1 ≤ S.card)).card =
      2 ^ (2 * m) := by
  let Hi := Finset.univ.filter (fun S : Finset (Fin (2 * m + 1)) => m + 1 ≤ S.card)
  let Lo := Finset.univ.filter (fun S : Finset (Fin (2 * m + 1)) => S.card ≤ m)
  have hdisj : Disjoint Hi Lo := by
    rw [Finset.disjoint_filter]
    intro S _ h1 h2
    omega
  have hunion : Hi ∪ Lo = Finset.univ := by
    ext S
    simp only [Hi, Lo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hbij : Hi.card = Lo.card := by
    refine Finset.card_bij (fun S _ => Sᶜ) ?_ ?_ ?_
    · intro S hS
      have hge : m + 1 ≤ S.card := (Finset.mem_filter.mp hS).2
      have hle : S.card ≤ 2 * m + 1 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      simp only [Lo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_compl,
        Fintype.card_fin]
      omega
    · intro S₁ _ S₂ _ h
      exact compl_injective h
    · intro S hS
      have hle : S.card ≤ m := (Finset.mem_filter.mp hS).2
      refine ⟨Sᶜ, ?_, compl_compl S⟩
      simp only [Hi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_compl,
        Fintype.card_fin]
      omega
  have htot : Hi.card + Lo.card = 2 ^ (2 * m + 1) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hpow : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by
    rw [pow_succ, mul_comm]
  rw [← hbij, hpow] at htot
  change Hi.card = 2 ^ (2 * m)
  omega

/-- Pure-`ℚ` majority-vote error bound for `2 * m + 1` independent repetitions:
if `R.errProb L x ≤ η` with `0 ≤ η ≤ 1 / 2`, then
`(majRepeatAlg R (2 * m + 1)).errProb L x ≤ η * (4 * η * (1 - η)) ^ m`. -/
theorem errProb_majRepeatAlg_le {n r : Nat} (R : RandAlg n r) (L : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (m : Nat) {η : ℚ} (hη_le : R.errProb L x ≤ η) (hη_half : η ≤ 1 / 2) :
    (majRepeatAlg R (2 * m + 1)).errProb L x ≤ η * (4 * η * (1 - η)) ^ m := by
  let t : Nat := 2 * m + 1
  let α := Fin r → Bool
  let E : α → Bool := fun y => R.eval x y != L x
  let p : ℚ := R.errProb L x
  have hp0 : 0 ≤ p := R.errProb_nonneg L x
  have hp_half : p ≤ 1 / 2 := le_trans hη_le hη_half
  have hp_le_1mp : p ≤ 1 - p := by linarith
  have h1mp_nonneg : 0 ≤ 1 - p := by linarith
  have hmap : mapDist (splitTapeEquiv t r) (unifDist (Fin (t * r) → Bool)) =
      unifDist (Fin t → α) :=
    mapDist_unif_of_bijective (splitTapeEquiv t r) (splitTapeEquiv t r).bijective
  have herr_eq : (majRepeatAlg R t).errProb L x =
      probEvent (unifDist (Fin t → α))
        (fun g => majorityBool (fun i : Fin t => R.eval x (g i)) != L x) := by
    unfold RandAlg.errProb majRepeatAlg
    rw [← hmap, probEvent_mapDist]
  rw [herr_eq]
  let failSet : (Fin t → α) → Finset (Fin t) :=
    fun g => Finset.univ.filter (fun i : Fin t => E (g i) = true)
  let Hi : Finset (Finset (Fin t)) :=
    Finset.univ.filter (fun S : Finset (Fin t) => m + 1 ≤ S.card)
  let BadTuples : Finset (Fin t → α) :=
    Finset.univ.filter (fun g => majorityBool (fun i : Fin t => R.eval x (g i)) != L x)
  let HiTuples : Finset (Fin t → α) :=
    Finset.univ.filter (fun g => m + 1 ≤ (failSet g).card)
  have hsub : BadTuples ⊆ HiTuples := by
    intro g hg
    have hne : majorityBool (fun i : Fin t => R.eval x (g i)) ≠ L x := by
      have h1 := (Finset.mem_filter.mp hg).2
      simpa [bne_iff_ne] using h1
    have hcard := card_le_two_mul_disagree_of_majorityBool_ne
      (fun i : Fin t => R.eval x (g i)) (L x) hne
    rw [Fintype.card_fin] at hcard
    have hfeq : failSet g =
        Finset.univ.filter (fun i : Fin t => R.eval x (g i) ≠ L x) := by
      ext i; simp [failSet, E, bne_iff_ne]
    simp only [HiTuples, Finset.mem_filter, Finset.mem_univ, true_and, hfeq]
    omega
  have hprob_le : probEvent (unifDist (Fin t → α))
      (fun g => majorityBool (fun i : Fin t => R.eval x (g i)) != L x) ≤
      (HiTuples.card : ℚ) / ((Fintype.card α : ℚ) ^ t) := by
    unfold probEvent unifDist
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hcard_fn : (Fintype.card (Fin t → α) : ℚ) = (Fintype.card α : ℚ) ^ t := by
      rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    rw [hcard_fn]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
  have hfib : HiTuples.card =
      ∑ S ∈ Hi, (Finset.univ.filter (fun g : Fin t → α => failSet g = S)).card := by
    have hf := Finset.card_eq_sum_card_fiberwise
      (s := HiTuples) (t := Hi) (f := failSet) (fun g hg => by
        simp only [Finset.mem_coe, Hi, HiTuples, Finset.mem_filter, Finset.mem_univ,
          true_and] at hg ⊢
        exact hg)
    rw [hf]
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1
    ext g
    have hSge : m + 1 ≤ S.card := (Finset.mem_filter.mp hS).2
    simp only [HiTuples, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hSge, h⟩
  let B : Finset α := Finset.univ.filter (fun y : α => E y = true)
  let G : Finset α := Finset.univ.filter (fun y : α => E y = false)
  have hApos : (0 : ℚ) < (Fintype.card α : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hAne : (Fintype.card α : ℚ) ≠ 0 := ne_of_gt hApos
  have hp_eq : p = (B.card : ℚ) / (Fintype.card α : ℚ) := by
    unfold p RandAlg.errProb probEvent unifDist
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have h1mp_eq : 1 - p = (G.card : ℚ) / (Fintype.card α : ℚ) := by
    have hBG : B.card + G.card = Fintype.card α := by
      have hdisj : Disjoint B G := by
        rw [Finset.disjoint_filter]; intro y _ h1 h2; rw [h1] at h2; cases h2
      have hunion : B ∪ G = Finset.univ := by
        ext y; simp only [B, G, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; cases E y <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hBG_q : (B.card : ℚ) + (G.card : ℚ) = (Fintype.card α : ℚ) := by exact_mod_cast hBG
    rw [hp_eq]
    field_simp [hAne]
    linarith
  have hsum_q : (HiTuples.card : ℚ) / ((Fintype.card α : ℚ) ^ t) =
      ∑ S ∈ Hi, p ^ S.card * (1 - p) ^ (t - S.card) := by
    rw [hfib, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hcf := card_tuples_with_failSet E t S
    have hcf_q :
        ((Finset.univ.filter (fun g : Fin t → α => failSet g = S)).card : ℚ) =
          (B.card : ℚ) ^ S.card * (G.card : ℚ) ^ (t - S.card) := by
      exact_mod_cast hcf
    rw [hcf_q, h1mp_eq, hp_eq, div_pow, div_pow, div_mul_div_comm]
    have hSle : S.card ≤ t := by simpa [Fintype.card_fin] using Finset.card_le_univ S
    rw [← pow_add, Nat.add_sub_of_le hSle]
  have hterm_le : ∀ S ∈ Hi, p ^ S.card * (1 - p) ^ (t - S.card) ≤ p ^ (m + 1) * (1 - p) ^ m := by
    intro S hS
    have hge : m + 1 ≤ S.card := (Finset.mem_filter.mp hS).2
    have hle : S.card ≤ t := by simpa [Fintype.card_fin] using Finset.card_le_univ S
    let d := S.card - (m + 1)
    have hSc : S.card = (m + 1) + d := by omega
    have hrem : t - S.card + d = m := by omega
    have hpd : p ^ d ≤ (1 - p) ^ d := pow_le_pow_left₀ hp0 hp_le_1mp d
    calc
      p ^ S.card * (1 - p) ^ (t - S.card)
          = p ^ (m + 1) * (p ^ d * (1 - p) ^ (t - S.card)) := by rw [hSc, pow_add]; ring
      _ ≤ p ^ (m + 1) * ((1 - p) ^ d * (1 - p) ^ (t - S.card)) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
            exact mul_le_mul_of_nonneg_right hpd (pow_nonneg h1mp_nonneg _)
      _ = p ^ (m + 1) * (1 - p) ^ m := by
            rw [← pow_add, Nat.add_comm d (t - S.card), hrem]
  have hbound_p : (HiTuples.card : ℚ) / ((Fintype.card α : ℚ) ^ t) ≤
      p * (4 * p * (1 - p)) ^ m := by
    rw [hsum_q]
    calc
      ∑ S ∈ Hi, p ^ S.card * (1 - p) ^ (t - S.card)
          ≤ ∑ _S ∈ Hi, (p ^ (m + 1) * (1 - p) ^ m) := Finset.sum_le_sum hterm_le
      _ = (Hi.card : ℚ) * (p ^ (m + 1) * (1 - p) ^ m) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 ^ (2 * m) : Nat) : ℚ) * (p ^ (m + 1) * (1 - p) ^ m) := by
            rw [card_subsets_ge_half_odd m]
      _ = p * (4 * p * (1 - p)) ^ m := by
            push_cast
            have h4 : (2 : ℚ) ^ (2 * m) = (4 : ℚ) ^ m := by
              rw [pow_mul]; norm_num
            rw [h4, pow_succ, mul_pow, mul_pow]
            ring
  have hmono : p * (4 * p * (1 - p)) ^ m ≤ η * (4 * η * (1 - η)) ^ m := by
    have h4p_nn : 0 ≤ 4 * p * (1 - p) := by positivity
    have h4p_le : 4 * p * (1 - p) ≤ 4 * η * (1 - η) := by
      have hdiff : 4 * η * (1 - η) - 4 * p * (1 - p) = 4 * (η - p) * (1 - η - p) := by ring
      have h1 : 0 ≤ η - p := by linarith
      have h2 : 0 ≤ 1 - η - p := by linarith
      nlinarith
    have hpow_le : (4 * p * (1 - p)) ^ m ≤ (4 * η * (1 - η)) ^ m :=
      pow_le_pow_left₀ h4p_nn h4p_le m
    exact mul_le_mul hη_le hpow_le (pow_nonneg h4p_nn m) (le_trans hp0 hη_le)
  exact le_trans hprob_le (le_trans hbound_p hmono)

/-- **Exact `BPP` Exponential Majority-Vote Amplification (`bpp_majority_amplification`):**
Any `1/3`-error randomized algorithm `R : RandAlg n r` amplified by `12 * s + 1` independent
repetitions achieves per-input error probability `≤ 1 / 2 ^ s` on every `x ∈ {0, 1}^n`. -/
theorem bpp_majority_amplification {n r : Nat} {L : (Fin n → Bool) → Bool}
    (R : RandAlg n r) (hR : ∀ x : Fin n → Bool, R.errProb L x ≤ 1 / 3) (s : Nat) :
    ∀ x : Fin n → Bool, (majRepeatAlg R (2 * (6 * s) + 1)).errProb L x ≤ (1 : ℚ) / (2 : ℚ) ^ s := by
  intro x
  have hstep := errProb_majRepeatAlg_le R L x (6 * s) (hR x) (by norm_num : (1 : ℚ) / 3 ≤ 1 / 2)
  have hpow : (4 * ((1 : ℚ) / 3) * (1 - (1 : ℚ) / 3)) ^ (6 * s) ≤ ((1 : ℚ) / 2) ^ s := by
    rw [pow_mul]
    have hbase : (4 * ((1 : ℚ) / 3) * (1 - (1 : ℚ) / 3)) ^ 6 ≤ (1 : ℚ) / 2 := by norm_num
    have hnn : 0 ≤ (4 * ((1 : ℚ) / 3) * (1 - (1 : ℚ) / 3)) ^ 6 := by positivity
    exact pow_le_pow_left₀ hnn hbase s
  have hfinal : (1 : ℚ) / 3 * ((1 : ℚ) / 2) ^ s ≤ (1 : ℚ) / (2 : ℚ) ^ s := by
    rw [one_div_pow]
    have hnn : 0 ≤ (1 : ℚ) / (2 : ℚ) ^ s := by positivity
    linarith
  exact le_trans hstep (le_trans (mul_le_mul_of_nonneg_left hpow (by norm_num)) hfinal)

/-- **Adleman Union Bound on Universally-Good Random Tapes:**
Viewing a randomized algorithm `R : RandAlg n r` as an `r`-bit advice algorithm `R.eval`, the
fraction of tapes that fail on *at least one* input `x ∈ {0, 1}^n` is at most
`∑ x, R.errProb L x ≤ 2 ^ n * η`. -/
theorem adleman_bad_tape_frac_le {n r : Nat} (R : RandAlg n r) (L : (Fin n → Bool) → Bool)
    {η : ℚ} (hR : ∀ x : Fin n → Bool, R.errProb L x ≤ η) :
    badAdviceFrac R.eval L ≤ (2 : ℚ) ^ n * η := by
  unfold badAdviceFrac probEvent
  have hpoint : ∀ ω : Fin r → Bool,
      (if (!isGoodAdvice R.eval L ω) = true then (unifDist (Fin r → Bool)).p ω else 0) ≤
        ∑ x : Fin n → Bool,
          (if (R.eval x ω != L x) = true then (unifDist (Fin r → Bool)).p ω else 0) := by
    intro ω
    let c : ℚ := (unifDist (Fin r → Bool)).p ω
    have hc0 : 0 ≤ c := (unifDist (Fin r → Bool)).nonneg ω
    change (if (!isGoodAdvice R.eval L ω) = true then c else 0) ≤
      ∑ x : Fin n → Bool, (if (R.eval x ω != L x) = true then c else 0)
    by_cases hg : isGoodAdvice R.eval L ω = true
    · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_nonneg fun x _ => ?_
      split_ifs
      · exact hc0
      · exact le_rfl
    · have hnot : ¬ ∀ x : Fin n → Bool, R.eval x ω = L x := by
        intro hall
        exact hg ((isGoodAdvice_eq_true_iff R.eval L ω).mpr hall)
      push Not at hnot
      obtain ⟨x₀, hx₀⟩ := hnot
      have hgb : (!isGoodAdvice R.eval L ω) = true := by
        cases h : isGoodAdvice R.eval L ω with
        | false => rfl
        | true => exact absurd h hg
      simp only [hgb, ↓reduceIte]
      have hbne : (R.eval x₀ ω != L x₀) = true := by simp [bne_iff_ne, hx₀]
      calc
        c = (if (R.eval x₀ ω != L x₀) = true then c else 0) := by simp [hbne]
        _ ≤ ∑ x : Fin n → Bool, (if (R.eval x ω != L x) = true then c else 0) :=
              Finset.single_le_sum (f := fun x : Fin n → Bool =>
                if (R.eval x ω != L x) = true then c else 0)
                (fun x _ => by split_ifs <;> linarith) (Finset.mem_univ x₀)
  calc
    ∑ ω : Fin r → Bool,
        (if (!isGoodAdvice R.eval L ω) = true then (unifDist (Fin r → Bool)).p ω else 0)
        ≤ ∑ ω : Fin r → Bool, ∑ x : Fin n → Bool,
            (if (R.eval x ω != L x) = true then (unifDist (Fin r → Bool)).p ω else 0) :=
          Finset.sum_le_sum fun ω _ => hpoint ω
    _ = ∑ x : Fin n → Bool, R.errProb L x := by
          rw [Finset.sum_comm]; rfl
    _ ≤ ∑ _x : Fin n → Bool, η := Finset.sum_le_sum fun x _ => hR x
    _ = (2 : ℚ) ^ n * η := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
          simp [Fintype.card_bool, nsmul_eq_mul]

/-- **Adleman's Existence of a Universally-Good Random Tape (`BPP ⊆ P/poly` slice form):**
If `R : RandAlg n r` has per-input error `≤ η` with `2 ^ n * η < 1`, there exists a single tape
`rStar : Fin r → Bool` such that `R.eval x rStar = L x` for ALL `x ∈ {0, 1}^n`. -/
theorem adleman_exists_universal_random_tape {n r : Nat} (R : RandAlg n r)
    (L : (Fin n → Bool) → Bool) {η : ℚ}
    (hR : ∀ x : Fin n → Bool, R.errProb L x ≤ η) (hsmall : (2 : ℚ) ^ n * η < 1) :
    ∃ rStar : Fin r → Bool, ∀ x : Fin n → Bool, R.eval x rStar = L x := by
  have hbad : badAdviceFrac R.eval L < 1 := lt_of_le_of_lt (adleman_bad_tape_frac_le R L hR) hsmall
  by_contra hnone
  push Not at hnone
  have hall_bad : ∀ ω : Fin r → Bool, (!isGoodAdvice R.eval L ω) = true := by
    intro ω
    cases h : isGoodAdvice R.eval L ω with
    | false => rfl
    | true =>
        obtain ⟨x, hx⟩ := hnone ω
        exact absurd ((isGoodAdvice_eq_true_iff R.eval L ω).mp h x) hx
  have h1 : badAdviceFrac R.eval L = 1 := by
    unfold badAdviceFrac probEvent
    simp only [hall_bad, ↓reduceIte]
    exact (unifDist (Fin r → Bool)).sum_one
  linarith

/-- **Amplified `BPP` Yields Typically-Good Advice (of Length `(12 * (n + s) + 1) * r`):**
Every `1/3`-error `BPP` algorithm using `r` random bits yields an explicit deterministic algorithm
with `(12 * (n + s) + 1) * r`-bit advice that is universally good on at least a `1 - 2^{-s}`
fraction of advice strings. Goldreich–Wigderson (2002) exploits the *short* advice regime
(`m < n`), where the input `x` itself has more entropy than the advice length `m`. -/
theorem bpp_to_typical_good_advice_of_amplified {n r : Nat} {L : (Fin n → Bool) → Bool}
    (hBPP : InBPPOnSlice L r (1 / 3)) (s : Nat) :
    HasTypicalGoodAdviceOnSlice L ((2 * (6 * (n + s)) + 1) * r) ((1 : ℚ) / (2 : ℚ) ^ s) := by
  obtain ⟨R, hR⟩ := hBPP
  refine ⟨(majRepeatAlg R (2 * (6 * (n + s)) + 1)).eval, ?_⟩
  have hamp := bpp_majority_amplification R hR (n + s)
  have hadl := adleman_bad_tape_frac_le (majRepeatAlg R (2 * (6 * (n + s)) + 1)) L hamp
  have hsimp : (2 : ℚ) ^ n * ((1 : ℚ) / (2 : ℚ) ^ (n + s)) = (1 : ℚ) / (2 : ℚ) ^ s := by
    rw [pow_add]
    have h2n : (2 : ℚ) ^ n ≠ 0 := by positivity
    have h2s : (2 : ℚ) ^ s ≠ 0 := by positivity
    field_simp [h2n, h2s]
  rwa [hsimp] at hadl

end MajorityAndAdleman

/-! ## Section 3: Seeded Extractors & Goldreich–Wigderson (2002) Flagship Theorem 1 -/

section GW02FlagshipTheorem1

/-- Uniform probability distribution supported on a nonempty finite subset `S : Finset α`. -/
def unifOnSet {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    Dist α where
  p x := if x ∈ S then (S.card : ℚ)⁻¹ else 0
  nonneg x := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_one := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
    exact mul_inv_cancel₀ hpos

/-- Point-mass evaluation formula for `unifOnSet S hS`. -/
@[simp] theorem unifOnSet_apply {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (x : α) :
    (unifOnSet S hS).p x = if x ∈ S then (S.card : ℚ)⁻¹ else 0 := rfl

/-- Flat-source min-entropy lemma: if `2 ^ k ≤ S.card`, then `unifOnSet S hS` has min-entropy
at least `k` (`HasMinEntropy (unifOnSet S hS) k`). -/
theorem hasMinEntropy_unifOnSet {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) {k : Nat} (hk : 2 ^ k ≤ S.card) :
    HasMinEntropy (unifOnSet S hS) k := by
  intro x
  rw [unifOnSet_apply]
  split_ifs
  · rw [one_div]
    have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    have hle : (2 : ℚ) ^ k ≤ (S.card : ℚ) := by exact_mod_cast hk
    exact inv_anti₀ h2k_pos hle
  · positivity

/-- Output distribution `Ext(X, U_σ)` of a seeded randomness extractor `Ext : α → σ → γ` applied
to a source `X : Dist α` and independent uniform seed `U_σ`. -/
def extOutput {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [DecidableEq γ] (Ext : α → σ → γ) (X : Dist α) : Dist γ :=
  mapDist (fun p : α × σ => Ext p.1 p.2) (prodDist X (unifDist σ))

/-- Exact probability of an event `E : γ → Bool` under `extOutput Ext X` expressed as the
`X`-expectation of the per-input seed-averaged event probability. -/
theorem probEvent_extOutput {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [DecidableEq γ] (Ext : α → σ → γ) (X : Dist α) (E : γ → Bool) :
    probEvent (extOutput Ext X) E =
      ∑ x : α, X.p x * probEvent (unifDist σ) (fun s => E (Ext x s)) := by
  unfold extOutput
  rw [probEvent_mapDist]
  unfold probEvent prodDist unifDist
  dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

/-- Dyadic `(k, ε)`-seeded randomness extractor: for every source `X : Dist α` of min-entropy
`≥ k` (`HasMinEntropy X k`), `Ext(X, U_σ)` is within total-variation distance `≤ ε` of
`unifDist γ`. -/
def IsSeededExtractor {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq γ]
    (Ext : α → σ → γ) (k : Nat) (ε : ℚ) : Prop :=
  ∀ X : Dist α, HasMinEntropy X k → tvDist (extOutput Ext X) (unifDist γ) ≤ ε

/-- Monotonicity of `IsSeededExtractor` in the error parameter `ε`. -/
theorem IsSeededExtractor.mono_eps {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq γ]
    {Ext : α → σ → γ} {k : Nat} {ε₁ ε₂ : ℚ}
    (h : IsSeededExtractor Ext k ε₁) (hle : ε₁ ≤ ε₂) :
    IsSeededExtractor Ext k ε₂ :=
  fun X hX => le_trans (h X hX) hle

/-- Monotonicity of `IsSeededExtractor` in the min-entropy threshold `k` (higher min-entropy
makes extraction strictly easier). -/
theorem IsSeededExtractor.mono_k {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq γ]
    {Ext : α → σ → γ} {k₁ k₂ : Nat} {ε : ℚ}
    (h : IsSeededExtractor Ext k₁ ε) (hle : k₁ ≤ k₂) :
    IsSeededExtractor Ext k₂ ε := by
  intro X hX
  refine h X fun x => le_trans (hX x) ?_
  rw [one_div, one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hle)

/-- **Goldreich–Wigderson (2002) Deterministic Simulator (`gw02DetAlg`):**
Given a deterministic `m`-bit advice algorithm `A` and a seeded extractor
`Ext : {0, 1}^n × σ → {0, 1}^m`, evaluate `D(x) := majority_{s ∈ σ} A(x, Ext(x, s))`, using
the input `x` itself as the weak random source to extract pseudo-independent advice strings. -/
def gw02DetAlg {n m : Nat} {σ : Type} [Fintype σ]
    (A : AdviceAlg n m) (Ext : (Fin n → Bool) → σ → (Fin m → Bool))
    (x : Fin n → Bool) : Bool :=
  majorityBool (fun s : σ => A x (Ext x s))

/-- On every bad input `x ∈ badInputSet (gw02DetAlg A Ext) L`, at least half of all seeds
`s : σ` map `x` to a bad advice string `Ext x s`. -/
theorem half_le_badAdvice_seed_prob_of_bad_input {n m : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ]
    (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
    (Ext : (Fin n → Bool) → σ → (Fin m → Bool))
    {x : Fin n → Bool} (hx : x ∈ badInputSet (gw02DetAlg A Ext) L) :
    (1 : ℚ) / 2 ≤ probEvent (unifDist σ) (fun s => !isGoodAdvice A L (Ext x s)) := by
  have hne : majorityBool (fun s : σ => A x (Ext x s)) ≠ L x := (mem_badInputSet _ _ _).mp hx
  have hhalf := half_le_probEvent_disagree_of_majorityBool_ne
    (fun s : σ => A x (Ext x s)) (L x) hne
  refine le_trans hhalf ?_
  unfold probEvent
  refine Finset.sum_le_sum fun s _ => ?_
  dsimp only
  by_cases hdis : (A x (Ext x s) != L x) = true
  · have hneq : A x (Ext x s) ≠ L x := by simpa [bne_iff_ne] using hdis
    have hbad : (!isGoodAdvice A L (Ext x s)) = true := by
      cases hg : isGoodAdvice A L (Ext x s) with
      | false => rfl
      | true => exact absurd ((isGoodAdvice_eq_true_iff A L (Ext x s)).mp hg x) hneq
    simp [hdis, hbad]
  · by_cases hbad : (!isGoodAdvice A L (Ext x s)) = true
    · simp only [hdis, hbad, ↓reduceIte]
      exact (unifDist σ).nonneg s
    · simp only [hdis, hbad, ↓reduceIte]
      exact le_rfl

/-- **Flagship Theorem 1 (Goldreich–Wigderson 2002 — Exact Bad-Input Counting Bound):**
Suppose `A : AdviceAlg n m` is a deterministic `m`-bit advice algorithm whose bad-advice fraction
for `L` is at most `δ`, `Ext : (Fin n → Bool) → σ → (Fin m → Bool)` is a `(k, ε)`-seeded
extractor, and `δ + ε < 1 / 2`. Then the fully deterministic algorithm `gw02DetAlg A Ext` errs
on strictly fewer than `2 ^ k` inputs in `{0, 1}^n`:
`(badInputSet (gw02DetAlg A Ext) L).card < 2 ^ k`. -/
theorem gw02_extractor_bad_inputs_lt_two_pow_k {n m k : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ]
    (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
    (Ext : (Fin n → Bool) → σ → (Fin m → Bool))
    {δ ε : ℚ} (hA : badAdviceFrac A L ≤ δ)
    (hExt : IsSeededExtractor Ext k ε) (hthresh : δ + ε < 1 / 2) :
    (badInputSet (gw02DetAlg A Ext) L).card < 2 ^ k := by
  by_contra hge
  push Not at hge
  let Bad := badInputSet (gw02DetAlg A Ext) L
  have h2k_pos : 0 < 2 ^ k := by positivity
  have hBad_ne : Bad.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le h2k_pos hge)
  let UBad := unifOnSet Bad hBad_ne
  have hmin : HasMinEntropy UBad k := hasMinEntropy_unifOnSet Bad hBad_ne hge
  have htv : tvDist (extOutput Ext UBad) (unifDist (Fin m → Bool)) ≤ ε := hExt UBad hmin
  let Ebad : (Fin m → Bool) → Bool := fun a => !isGoodAdvice A L a
  have hdiff := (abs_le.mp (abs_probEvent_sub_le_tvDist
    (extOutput Ext UBad) (unifDist (Fin m → Bool)) Ebad)).2
  have hupper : probEvent (extOutput Ext UBad) Ebad ≤ δ + ε := by
    have hu : probEvent (unifDist (Fin m → Bool)) Ebad = badAdviceFrac A L := rfl
    linarith
  have hlower : (1 : ℚ) / 2 ≤ probEvent (extOutput Ext UBad) Ebad := by
    rw [probEvent_extOutput]
    have hrewrite :
        (∑ x : Fin n → Bool, UBad.p x * probEvent (unifDist σ) (fun s => Ebad (Ext x s))) =
          (Bad.card : ℚ)⁻¹ *
            ∑ x ∈ Bad, probEvent (unifDist σ) (fun s => Ebad (Ext x s)) := by
      rw [Finset.mul_sum]
      have hite : ∀ x : Fin n → Bool,
          UBad.p x * probEvent (unifDist σ) (fun s => Ebad (Ext x s)) =
            if x ∈ Bad then
              (Bad.card : ℚ)⁻¹ * probEvent (unifDist σ) (fun s => Ebad (Ext x s))
            else 0 := fun x => by
        dsimp only [UBad]
        rw [unifOnSet_apply]
        split_ifs <;> ring
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hrewrite]
    have hsum_ge : (Bad.card : ℚ) * ((1 : ℚ) / 2) ≤
        ∑ x ∈ Bad, probEvent (unifDist σ) (fun s => Ebad (Ext x s)) := by
      calc
        (Bad.card : ℚ) * ((1 : ℚ) / 2) = ∑ _x ∈ Bad, ((1 : ℚ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Bad, probEvent (unifDist σ) (fun s => Ebad (Ext x s)) :=
          Finset.sum_le_sum fun x hx => half_le_badAdvice_seed_prob_of_bad_input A L Ext hx
    have hBne : (Bad.card : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hBad_ne)
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ (Bad.card : ℚ)⁻¹)
    have hsimp : (Bad.card : ℚ)⁻¹ * ((Bad.card : ℚ) * ((1 : ℚ) / 2)) = (1 : ℚ) / 2 := by
      field_simp [hBne]
    rwa [hsimp] at hmul
  linarith

/-- **Goldreich–Wigderson (2002) Flagship Theorem 1 (Uniform Error-Rate Form):**
Under the hypotheses of `gw02_extractor_bad_inputs_lt_two_pow_k`, the deterministic simulator
`gw02DetAlg A Ext` achieves uniform-input error fraction strictly below `2 ^ k / 2 ^ n`. -/
theorem gw02_short_advice_to_rarely_wrong_derand {n m k : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ]
    (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
    (Ext : (Fin n → Bool) → σ → (Fin m → Bool))
    {δ ε : ℚ} (hA : badAdviceFrac A L ≤ δ)
    (hExt : IsSeededExtractor Ext k ε) (hthresh : δ + ε < 1 / 2) :
    ErrorFracOnUniform (gw02DetAlg A Ext) L n < (2 : ℚ) ^ k / (2 : ℚ) ^ n := by
  unfold ErrorFracOnUniform
  have hlt := gw02_extractor_bad_inputs_lt_two_pow_k A L Ext hA hExt hthresh
  have hlt_q : ((badInputSet (gw02DetAlg A Ext) L).card : ℚ) < (2 : ℚ) ^ k := by
    exact_mod_cast hlt
  exact div_lt_div_of_pos_right hlt_q (by positivity)

/-- **Unconditional Exponentially-Small Error Corollary (`gw02_rarely_wrong_exp_small_error`):**
When `k ≤ n`, `gw02DetAlg A Ext` errs on a strictly smaller fraction than `2 ^ (-(n - k))` of
all `n`-bit inputs, giving `HasRarelyWrongDetSimOnSlice L (1 / 2 ^ (n - k))`. -/
theorem gw02_rarely_wrong_exp_small_error {n m k : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ]
    (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
    (Ext : (Fin n → Bool) → σ → (Fin m → Bool))
    {δ ε : ℚ} (hkn : k ≤ n) (hA : badAdviceFrac A L ≤ δ)
    (hExt : IsSeededExtractor Ext k ε) (hthresh : δ + ε < 1 / 2) :
    ErrorFracOnUniform (gw02DetAlg A Ext) L n < (1 : ℚ) / (2 : ℚ) ^ (n - k) ∧
      HasRarelyWrongDetSimOnSlice L ((1 : ℚ) / (2 : ℚ) ^ (n - k)) := by
  have hlt := gw02_short_advice_to_rarely_wrong_derand A L Ext hA hExt hthresh
  have heq : (2 : ℚ) ^ k / (2 : ℚ) ^ n = (1 : ℚ) / (2 : ℚ) ^ (n - k) := by
    have hsplit : n = k + (n - k) := by omega
    conv_lhs => rw [hsplit, pow_add]
    have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
    have h2nk : (2 : ℚ) ^ (n - k) ≠ 0 := by positivity
    field_simp [h2k, h2nk]
  rw [heq] at hlt
  exact ⟨hlt, ⟨gw02DetAlg A Ext, le_of_lt hlt⟩⟩

/-- Family-level lift of Goldreich–Wigderson Theorem 1: if `L` admits `α(n)`-bit typically-good
advice with bad-advice fraction `≤ δ(n)` and an explicit `(k(n), ε(n))`-extractor family with
`δ(n) + ε(n) < 1 / 2`, then `L` admits a rarely-wrong deterministic simulation with error at most
`2 ^ (k n) / 2 ^ n` (and `≤ 2 ^ (-(n - k n))` whenever `k n ≤ n`). -/
theorem gw02_family_short_advice_to_rarely_wrong
    (L : ∀ n, (Fin n → Bool) → Bool) (α k : Nat → Nat) (δ ε : Nat → ℚ)
    (σ : Nat → Type) [∀ n, Fintype (σ n)] [∀ n, Nonempty (σ n)]
    (Ext : ∀ n, (Fin n → Bool) → σ n → (Fin (α n) → Bool))
    (hAdv : HasTypicalGoodAdvice L α δ)
    (hExt : ∀ n, IsSeededExtractor (Ext n) (k n) (ε n))
    (hthresh : ∀ n, δ n + ε n < 1 / 2) :
    HasRarelyWrongDetSim L (fun n => (2 : ℚ) ^ (k n) / (2 : ℚ) ^ n) := by
  intro n
  obtain ⟨A, hA⟩ := hAdv n
  exact ⟨gw02DetAlg A (Ext n),
    le_of_lt (gw02_short_advice_to_rarely_wrong_derand A (L n) (Ext n) hA (hExt n) (hthresh n))⟩

end GW02FlagshipTheorem1

end PNP.GW02RarelyWrongAndShortAdviceCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Allender (1987) Pseudorandom Generators, Statistical Distinguishers, and Time-Bounded Complexity

This module builds the concrete finite-domain foundations for Eric W. Allender, *Some consequences
of the existence of pseudorandom generators* (STOC 1987, pp. 151–159, `doi:10.1145/28395.28412`;
*J. Comput. System Sci.* 39(1):101–124, 1989).

## Contents

1. **Exact uniform counting and rational probability (`acceptCount`, `probAccept`):**
   - Exact acceptance counts and rational acceptance probabilities over `Fin (2 ^ k)` together with
     bit-extraction utilities (`bitAt`, `bitsOfFin`, `finOfBits`).
2. **Concrete finite-domain PRGs and distinguishing advantage (`PRG`, `PRGFamily`, `distAdv`):**
   - Finite generators `G : Fin (2 ^ s) → Fin (2 ^ n)`, generator families with explicit evaluation
     time bounds, `ε`-fooling (`Fools G D ε`), distinguishing (`Distinguishes G D ε`), and the exact
     integer cross-multiplied discrepancy identity (`distAdv_eq_int_div`).
3. **Allender's sparse-set statistical distinguisher lemma (`sparse_test_hits_prg_image`,
   `fools_sparse_test_implies_disjoint`):**
   - Any sparse set `S ⊆ Fin (2 ^ n)` has exponentially small uniform mass `|S| / 2 ^ n`.
   - If a generator `G : PRG s n` hits `S` on at least one seed, the indicator test `setTest S`
     achieves distinguishing advantage at least `1 / 2 ^ s - |S| / 2 ^ n` (and at least
     `k / 2 ^ s - |S| / 2 ^ n` for `k` hitting seeds).
   - Consequently, if `G` fools `setTest S` to error `ε` with `ε + |S| / 2 ^ n < 1 / 2 ^ s`, then
     `G.image` and `S` are strictly disjoint (`G.image ∩ S = ∅`).
4. **Concrete time-bounded description complexity (`Decompressor`, `IsKtCompressible`,
   `ktCompressibleSet`):**
   - Finite-domain decompressors with explicit step bounds, the exact counting ceiling
     `|ktCompressibleSet U k t| < 2 ^ (k + 1)` (`card_ktCompressibleSet_lt`), the unconditional
     existence of incompressible strings (`exists_kt_incompressible`), and the canonical PRG
     decompressor showing every output `x ∈ PRGImageSet G n` has seed complexity at most
     `G.seedLen n` in time `G.timeBound n` (`prg_image_is_kt_compressible`).
-/

set_option autoImplicit false

namespace PNP.Allender87PRGAndKolmDistCore

open scoped BigOperators

/-! ## Section 1: Bit Extraction and Exact Uniform Counting over `Fin (2 ^ k)` -/

/-- Extracts the `i`-th bit (least-significant bit at index `0`) of an `n`-bit string `x`. -/
def bitAt {n : ℕ} (x : Fin (2 ^ n)) (i : Fin n) : Bool :=
  (x.val / 2 ^ i.val) % 2 == 1

/-- Converts a bit-string `x : Fin (2 ^ n)` to its length-`n` LSB-first `List Bool`. -/
def bitsOfFin : ∀ (n : ℕ), Fin (2 ^ n) → List Bool
  | 0, _ => []
  | n + 1, x =>
      (x.val % 2 == 1) ::
        bitsOfFin n ⟨x.val / 2, by
          have hx : x.val < 2 * 2 ^ n := by simpa [pow_succ'] using x.isLt
          omega⟩

/-- Length of `bitsOfFin n x` is always `n`. -/
@[simp] theorem bitsOfFin_length : ∀ (n : ℕ) (x : Fin (2 ^ n)), (bitsOfFin n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [bitsOfFin, bitsOfFin_length n]

/-- Evaluates an LSB-first bit list into a natural number. -/
def natOfBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- `natOfBits` of a length-`n` bit list is strictly less than `2 ^ n`. -/
theorem natOfBits_lt_two_pow : ∀ (l : List Bool), natOfBits l < 2 ^ l.length
  | [] => by simp [natOfBits]
  | b :: bs => by
      have ih := natOfBits_lt_two_pow bs
      simp only [natOfBits, List.length_cons, pow_succ']
      cases b <;> simp <;> omega

/-- Converts a length-`n` bit list (given as a subtype) back into `Fin (2 ^ n)`. -/
def finOfBits {n : ℕ} (l : List Bool) (hl : l.length = n) : Fin (2 ^ n) :=
  ⟨natOfBits l, by rw [← hl]; exact natOfBits_lt_two_pow l⟩

/-- `natOfBits` is a left inverse to `bitsOfFin`. -/
theorem natOfBits_bitsOfFin : ∀ (n : ℕ) (x : Fin (2 ^ n)), natOfBits (bitsOfFin n x) = x.val
  | 0, x => by
      simp [bitsOfFin, natOfBits]
  | n + 1, x => by
      simp only [bitsOfFin, natOfBits]
      rw [natOfBits_bitsOfFin n]
      rcases Nat.mod_two_eq_zero_or_one x.val with h | h <;> simp [h] <;> omega

/-- `bitsOfFin n` is injective on `Fin (2 ^ n)`. -/
theorem bitsOfFin_injective (n : ℕ) : Function.Injective (bitsOfFin n) := by
  intro x y h
  apply Fin.ext
  have hx := natOfBits_bitsOfFin n x
  have hy := natOfBits_bitsOfFin n y
  rw [h] at hx
  exact hx.symm.trans hy

/-- `bitsOfFin` is a right inverse to `finOfBits` on length-`n` lists. -/
theorem bitsOfFin_finOfBits :
    ∀ (l : List Bool), bitsOfFin l.length (finOfBits l rfl) = l
  | [] => rfl
  | b :: bs => by
      show ((natOfBits (b :: bs)) % 2 == 1) ::
          bitsOfFin bs.length ⟨(natOfBits (b :: bs)) / 2, _⟩ = b :: bs
      have hsub : (⟨(natOfBits (b :: bs)) / 2, by
          have hlt := natOfBits_lt_two_pow (b :: bs)
          simp only [List.length_cons, pow_succ'] at hlt
          omega⟩ : Fin (2 ^ bs.length)) = finOfBits bs rfl := by
        apply Fin.ext
        cases b
        · simp [natOfBits, finOfBits]
        · simp only [natOfBits, finOfBits, ↓reduceIte]; omega
      have hhead : ((natOfBits (b :: bs)) % 2 == 1) = b := by
        cases b <;> simp [natOfBits]
      rw [hhead, hsub, bitsOfFin_finOfBits bs]

/-- Exact count of inputs `x : Fin (2 ^ k)` accepted by Boolean predicate `D`. -/
def acceptCount {k : ℕ} (D : Fin (2 ^ k) → Bool) : ℕ :=
  (Finset.univ.filter (fun x => D x = true)).card

/-- Exact uniform acceptance probability `Pr_{x ← U_k}[D(x) = 1]` as a rational number. -/
def probAccept {k : ℕ} (D : Fin (2 ^ k) → Bool) : ℚ :=
  (acceptCount D : ℚ) / (2 ^ k : ℚ)

/-- Exact indicator predicate for membership in a finite subset `S ⊆ Fin (2 ^ n)`. -/
def setTest {n : ℕ} (S : Finset (Fin (2 ^ n))) : Fin (2 ^ n) → Bool :=
  fun x => decide (x ∈ S)

/-- `2 ^ k` as a rational number is strictly positive for all `k`. -/
theorem two_pow_pos_rat (k : ℕ) : (0 : ℚ) < (2 ^ k : ℚ) := by positivity

/-- `acceptCount D` is bounded above by `2 ^ k`. -/
theorem acceptCount_le {k : ℕ} (D : Fin (2 ^ k) → Bool) : acceptCount D ≤ 2 ^ k := by
  unfold acceptCount
  calc (Finset.univ.filter (fun x => D x = true)).card
      ≤ (Finset.univ : Finset (Fin (2 ^ k))).card := Finset.card_filter_le _ _
    _ = 2 ^ k := by simp

/-- Acceptance counts of `D` and `!D` sum to `2 ^ k`. -/
theorem acceptCount_add_not {k : ℕ} (D : Fin (2 ^ k) → Bool) :
    acceptCount D + acceptCount (fun x => !D x) = 2 ^ k := by
  unfold acceptCount
  have hdisj : Disjoint
      (Finset.univ.filter (fun x : Fin (2 ^ k) => D x = true))
      (Finset.univ.filter (fun x : Fin (2 ^ k) => (!D x) = true)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    simp [h1] at h2
  have hunion :
      (Finset.univ.filter (fun x : Fin (2 ^ k) => D x = true)) ∪
      (Finset.univ.filter (fun x : Fin (2 ^ k) => (!D x) = true)) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases D x <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  simp

/-- `probAccept D` is non-negative. -/
theorem probAccept_nonneg {k : ℕ} (D : Fin (2 ^ k) → Bool) : 0 ≤ probAccept D := by
  unfold probAccept
  positivity

/-- `probAccept D` is at most `1`. -/
theorem probAccept_le_one {k : ℕ} (D : Fin (2 ^ k) → Bool) : probAccept D ≤ 1 := by
  unfold probAccept
  rw [div_le_one (two_pow_pos_rat k)]
  exact_mod_cast acceptCount_le D

/-- `probAccept (fun x => !D x) = 1 - probAccept D`. -/
theorem probAccept_not {k : ℕ} (D : Fin (2 ^ k) → Bool) :
    probAccept (fun x => !D x) = 1 - probAccept D := by
  unfold probAccept
  have hsum := acceptCount_add_not D
  have hq : (acceptCount D : ℚ) + (acceptCount (fun x => !D x) : ℚ) = (2 ^ k : ℚ) := by
    exact_mod_cast hsum
  have hpos : (2 ^ k : ℚ) ≠ 0 := ne_of_gt (two_pow_pos_rat k)
  field_simp [hpos]
  linarith

/-- Pointwise equal predicates have identical `acceptCount`. -/
theorem acceptCount_congr {k : ℕ} {D₁ D₂ : Fin (2 ^ k) → Bool}
    (h : ∀ x, D₁ x = D₂ x) : acceptCount D₁ = acceptCount D₂ := by
  unfold acceptCount
  congr 1
  ext x
  simp [h x]

/-- Pointwise equal predicates have identical `probAccept`. -/
theorem probAccept_congr {k : ℕ} {D₁ D₂ : Fin (2 ^ k) → Bool}
    (h : ∀ x, D₁ x = D₂ x) : probAccept D₁ = probAccept D₂ := by
  unfold probAccept
  rw [acceptCount_congr h]

/-- Exact acceptance count of a finite-set indicator equals `S.card`. -/
theorem acceptCount_setTest {n : ℕ} (S : Finset (Fin (2 ^ n))) :
    acceptCount (setTest S) = S.card := by
  unfold acceptCount setTest
  have h : Finset.univ.filter (fun x : Fin (2 ^ n) => decide (x ∈ S) = true) = S := by
    ext x
    simp
  rw [h]

/-- Exact uniform probability of hitting `S` equals `|S| / 2 ^ n`. -/
theorem probAccept_setTest {n : ℕ} (S : Finset (Fin (2 ^ n))) :
    probAccept (setTest S) = (S.card : ℚ) / (2 ^ n : ℚ) := by
  unfold probAccept
  rw [acceptCount_setTest]

/-- A `p`-sparse subset `S ⊆ Fin (2 ^ n)` has uniform density at most `p / 2 ^ n`. -/
theorem sparse_probAccept_le {n p : ℕ} (S : Finset (Fin (2 ^ n))) (hS : S.card ≤ p) :
    probAccept (setTest S) ≤ (p : ℚ) / (2 ^ n : ℚ) := by
  rw [probAccept_setTest]
  apply div_le_div_of_nonneg_right _ (le_of_lt (two_pow_pos_rat n))
  exact_mod_cast hS

/-- If `D` accepts at least one input in `Fin (2 ^ k)`, its acceptance count is at least `1`. -/
theorem one_le_acceptCount_of_exists {k : ℕ} {D : Fin (2 ^ k) → Bool}
    (h : ∃ x, D x = true) : 1 ≤ acceptCount D := by
  rcases h with ⟨x, hx⟩
  unfold acceptCount
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩

/-- If `D` accepts at least one input in `Fin (2 ^ k)`, `probAccept D ≥ 1 / 2 ^ k`. -/
theorem inv_two_pow_le_probAccept_of_exists {k : ℕ} {D : Fin (2 ^ k) → Bool}
    (h : ∃ x, D x = true) : (1 : ℚ) / (2 ^ k : ℚ) ≤ probAccept D := by
  unfold probAccept
  apply div_le_div_of_nonneg_right _ (le_of_lt (two_pow_pos_rat k))
  exact_mod_cast one_le_acceptCount_of_exists h

/-- `acceptCount D = 0` iff `D` rejects every input. -/
theorem acceptCount_eq_zero_iff {k : ℕ} (D : Fin (2 ^ k) → Bool) :
    acceptCount D = 0 ↔ ∀ x, D x = false := by
  unfold acceptCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h x
    have hx := h (Finset.mem_univ x)
    cases hDx : D x with
    | false => rfl
    | true => exact False.elim (hx hDx)
  · intro h x _
    simp [h x]

/-- Constant-`true` predicate has acceptance probability `1`. -/
theorem probAccept_const_true (k : ℕ) : probAccept (fun _ : Fin (2 ^ k) => true) = 1 := by
  unfold probAccept acceptCount
  have hpos : (2 ^ k : ℚ) ≠ 0 := ne_of_gt (two_pow_pos_rat k)
  simp [hpos]

/-- Constant-`false` predicate has acceptance probability `0`. -/
theorem probAccept_const_false (k : ℕ) : probAccept (fun _ : Fin (2 ^ k) => false) = 0 := by
  unfold probAccept acceptCount
  simp

/-! ## Section 2: Concrete Finite-Domain PRGs, Families, and Distinguishing Advantage -/

/-- A concrete finite-domain pseudorandom generator stretching `s`-bit seeds to `n`-bit outputs. -/
structure PRG (s n : ℕ) where
  -- Deterministic evaluation function mapping `s`-bit seeds to `n`-bit strings.
  eval : Fin (2 ^ s) → Fin (2 ^ n)

/-- Strictly stretching predicate: the seed length `s` is strictly smaller than output length `n`. -/
def PRG.IsStretching {s n : ℕ} (_G : PRG s n) : Prop := s < n

/-- The exact image (range) of a finite-domain PRG `G : PRG s n` as a `Finset (Fin (2 ^ n))`. -/
def PRG.image {s n : ℕ} (G : PRG s n) : Finset (Fin (2 ^ n)) :=
  Finset.univ.image G.eval

/-- Every `G.eval z` belongs to `G.image`. -/
theorem PRG.eval_mem_image {s n : ℕ} (G : PRG s n) (z : Fin (2 ^ s)) :
    G.eval z ∈ G.image :=
  Finset.mem_image_of_mem G.eval (Finset.mem_univ z)

/-- The image cardinality of `G : PRG s n` is at most `2 ^ s`. -/
theorem PRG.card_image_le {s n : ℕ} (G : PRG s n) : G.image.card ≤ 2 ^ s := by
  unfold PRG.image
  calc (Finset.univ.image G.eval).card
      ≤ (Finset.univ : Finset (Fin (2 ^ s))).card := Finset.card_image_le
    _ = 2 ^ s := by simp

/-- A family of finite-domain PRGs indexed by output length `n`, with explicit seed length and
deterministic evaluation time bound. -/
structure PRGFamily where
  -- Seed length `s(n)` as a function of output length `n`.
  seedLen : ℕ → ℕ
  -- The concrete generator `G_n : Fin (2 ^ s(n)) → Fin (2 ^ n)` at output length `n`.
  gen : ∀ n, PRG (seedLen n) n
  -- Explicit deterministic step bound for evaluating `gen n` on a single seed.
  timeBound : ℕ → ℕ

/-- The PRG family stretches strictly at all output lengths `n ≥ n₀`. -/
def PRGFamily.HasStretch (G : PRGFamily) (n₀ : ℕ) : Prop :=
  ∀ n ≥ n₀, G.seedLen n < n

/-- The PRG family has logarithmic seed length `s(n) ≤ c * log₂ n + c` for all `n ≥ 2`. -/
def PRGFamily.HasLogSeed (G : PRGFamily) (c : ℕ) : Prop :=
  ∀ n ≥ 2, G.seedLen n ≤ c * Nat.log 2 n + c

/-- The PRG family has sub-polynomial seed length `(s(n)) ^ d ≤ n` for all `n ≥ n₀`. -/
def PRGFamily.HasSubpolySeed (G : PRGFamily) (d n₀ : ℕ) : Prop :=
  ∀ n ≥ n₀, (G.seedLen n) ^ d ≤ n

/-- The image set `Range(G_n) ⊆ Fin (2 ^ n)` of a PRG family at output length `n`. -/
def PRGImageSet (G : PRGFamily) (n : ℕ) : Finset (Fin (2 ^ n)) :=
  (G.gen n).image

/-- The cardinality of `PRGImageSet G n` is at most `2 ^ (G.seedLen n)`. -/
theorem card_prgImageSet_le (G : PRGFamily) (n : ℕ) :
    (PRGImageSet G n).card ≤ 2 ^ G.seedLen n :=
  (G.gen n).card_image_le

/-- Exact number of seeds `z : Fin (2 ^ s)` on which distinguisher `D` accepts `G.eval z`. -/
def genAcceptCount {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) : ℕ :=
  acceptCount (fun z => D (G.eval z))

/-- Exact probability `Pr_{z ← U_s}[D(G(z)) = 1]` as a rational number. -/
def genProb {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) : ℚ :=
  probAccept (fun z => D (G.eval z))

/-- Exact rational distinguishing advantage `|Pr_z[D(G(z)) = 1] - Pr_x[D(x) = 1]|`. -/
def distAdv {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) : ℚ :=
  |genProb G D - probAccept D|

/-- Generator `G` `ε`-fools distinguisher `D` when `distAdv G D ≤ ε`. -/
def Fools {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) (ε : ℚ) : Prop :=
  distAdv G D ≤ ε

/-- Distinguisher `D` breaks `G` with advantage strictly exceeding `ε`. -/
def Distinguishes {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) (ε : ℚ) : Prop :=
  ε < distAdv G D

/-- Exact integer cross-multiplied formula for `distAdv G D`:
`distAdv G D = |(genAcceptCount G D * 2^n : ℤ) - (acceptCount D * 2^s : ℤ)| / 2^(s + n)`. -/
theorem distAdv_eq_int_div {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) :
    distAdv G D =
      (|((genAcceptCount G D * 2 ^ n : ℕ) : ℤ) - ((acceptCount D * 2 ^ s : ℕ) : ℤ)| : ℚ) /
        (2 ^ (s + n) : ℚ) := by
  unfold distAdv genProb probAccept genAcceptCount
  have hs : (2 ^ s : ℚ) ≠ 0 := ne_of_gt (two_pow_pos_rat s)
  have hn : (2 ^ n : ℚ) ≠ 0 := ne_of_gt (two_pow_pos_rat n)
  have hsn : (0 : ℚ) < (2 ^ (s + n) : ℚ) := two_pow_pos_rat (s + n)
  have hdiff :
      (acceptCount (fun z => D (G.eval z)) : ℚ) / (2 ^ s : ℚ) -
        (acceptCount D : ℚ) / (2 ^ n : ℚ) =
      (((acceptCount (fun z => D (G.eval z)) * 2 ^ n : ℕ) : ℤ) -
          ((acceptCount D * 2 ^ s : ℕ) : ℤ) : ℚ) / (2 ^ (s + n) : ℚ) := by
    push_cast
    rw [pow_add]
    field_simp [hs, hn]
  rw [hdiff, abs_div, abs_of_pos hsn]

/-- Distinguishing advantage is non-negative. -/
theorem distAdv_nonneg {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) :
    0 ≤ distAdv G D :=
  abs_nonneg _

/-- Distinguishing advantage is invariant under pointwise equivalence of distinguishers. -/
theorem distAdv_congr {s n : ℕ} (G : PRG s n) {D₁ D₂ : Fin (2 ^ n) → Bool}
    (h : ∀ x, D₁ x = D₂ x) : distAdv G D₁ = distAdv G D₂ := by
  unfold distAdv genProb
  rw [probAccept_congr (fun z => h (G.eval z)), probAccept_congr h]

/-- Complementing a distinguisher preserves its exact distinguishing advantage. -/
theorem distAdv_not {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) :
    distAdv G (fun x => !D x) = distAdv G D := by
  unfold distAdv genProb
  rw [probAccept_not (fun z => D (G.eval z)), probAccept_not D]
  have h : (1 - probAccept (fun z => D (G.eval z))) - (1 - probAccept D) =
      -(probAccept (fun z => D (G.eval z)) - probAccept D) := by ring
  rw [h, abs_neg]

/-- `Fools` is preserved under complementation of the distinguisher. -/
theorem fools_not_iff {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) (ε : ℚ) :
    Fools G (fun x => !D x) ε ↔ Fools G D ε := by
  unfold Fools
  rw [distAdv_not]

/-- `Fools` is monotone in the error tolerance `ε`. -/
theorem fools_mono {s n : ℕ} {G : PRG s n} {D : Fin (2 ^ n) → Bool} {ε₁ ε₂ : ℚ}
    (hle : ε₁ ≤ ε₂) (h : Fools G D ε₁) : Fools G D ε₂ :=
  le_trans h hle

/-- `Distinguishes` is the exact negation of `Fools`. -/
theorem distinguishes_iff_not_fools {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) (ε : ℚ) :
    Distinguishes G D ε ↔ ¬ Fools G D ε := by
  unfold Distinguishes Fools
  exact lt_iff_not_ge

/-! ## Section 3: Allender's Key Insight — Sparse Sets as Statistical Distinguishers -/

/-- Exact signed discrepancy lower bound when `k` seeds of `G` land inside `S`. -/
theorem sparse_test_multi_hits_prg_image {s n : ℕ} (G : PRG s n)
    (S : Finset (Fin (2 ^ n))) :
    ((genAcceptCount G (setTest S) : ℚ) / (2 ^ s : ℚ)) - ((S.card : ℚ) / (2 ^ n : ℚ)) ≤
      distAdv G (setTest S) := by
  unfold distAdv genProb genAcceptCount
  rw [← probAccept_setTest S]
  unfold probAccept
  exact le_abs_self _

/-- **Allender's Exact Sparse-Test Discrepancy Lemma:**
If a subset `S ⊆ Fin (2 ^ n)` contains at least one output `G.eval z` of a PRG `G : PRG s n`, then
the indicator test `setTest S` achieves signed bias and distinguishing advantage at least
`1 / 2 ^ s - |S| / 2 ^ n`. -/
theorem sparse_test_hits_prg_image {s n : ℕ} (G : PRG s n)
    (S : Finset (Fin (2 ^ n))) (hHit : ∃ z : Fin (2 ^ s), G.eval z ∈ S) :
    (1 : ℚ) / (2 ^ s : ℚ) ≤ genProb G (setTest S) ∧
    (1 : ℚ) / (2 ^ s : ℚ) - (S.card : ℚ) / (2 ^ n : ℚ) ≤
      genProb G (setTest S) - probAccept (setTest S) ∧
    (1 : ℚ) / (2 ^ s : ℚ) - (S.card : ℚ) / (2 ^ n : ℚ) ≤ distAdv G (setTest S) := by
  rcases hHit with ⟨z, hz⟩
  have h1 : (1 : ℚ) / (2 ^ s : ℚ) ≤ genProb G (setTest S) := by
    apply inv_two_pow_le_probAccept_of_exists
    exact ⟨z, decide_eq_true hz⟩
  have h2 : (1 : ℚ) / (2 ^ s : ℚ) - (S.card : ℚ) / (2 ^ n : ℚ) ≤
      genProb G (setTest S) - probAccept (setTest S) := by
    rw [probAccept_setTest]
    linarith
  have h3 : (1 : ℚ) / (2 ^ s : ℚ) - (S.card : ℚ) / (2 ^ n : ℚ) ≤ distAdv G (setTest S) :=
    le_trans h2 (le_abs_self _)
  exact ⟨h1, h2, h3⟩

/-- **Allender's Sparse-Set Avoidance Lemma (`fools_sparse_test_implies_disjoint`):**
If `G : PRG s n` fools the indicator test `setTest S` to error `ε` satisfying
`ε + |S| / 2 ^ n < 1 / 2 ^ s`, then `G.image` and `S` are strictly disjoint (`G.image ∩ S = ∅`). -/
theorem fools_sparse_test_implies_disjoint {s n : ℕ} (G : PRG s n)
    (S : Finset (Fin (2 ^ n))) (ε : ℚ)
    (hFool : Fools G (setTest S) ε)
    (hGap : ε + (S.card : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ s : ℚ)) :
    Disjoint G.image S := by
  rw [Finset.disjoint_left]
  intro x hxImg hxS
  rcases Finset.mem_image.mp hxImg with ⟨z, _, rfl⟩
  have hAdv := (sparse_test_hits_prg_image G S ⟨z, hxS⟩).2.2
  unfold Fools at hFool
  linarith

/-- Explicit intersection-empty form of `fools_sparse_test_implies_disjoint`. -/
theorem fools_sparse_test_implies_inter_empty {s n : ℕ} (G : PRG s n)
    (S : Finset (Fin (2 ^ n))) (ε : ℚ)
    (hFool : Fools G (setTest S) ε)
    (hGap : ε + (S.card : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ s : ℚ)) :
    G.image ∩ S = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp (fools_sparse_test_implies_disjoint G S ε hFool hGap)

/-- Cardinality-bounded form of Allender's Sparse-Set Avoidance Lemma: any `p`-sparse set `S`
fooled to error `ε` with `ε + p / 2 ^ n < 1 / 2 ^ s` misses every output of `G`. -/
theorem fools_card_bounded_sparse_implies_disjoint {s n p : ℕ} (G : PRG s n)
    (S : Finset (Fin (2 ^ n))) (ε : ℚ)
    (hCard : S.card ≤ p)
    (hFool : Fools G (setTest S) ε)
    (hGap : ε + (p : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ s : ℚ)) :
    Disjoint G.image S := by
  apply fools_sparse_test_implies_disjoint G S ε hFool
  have hle : (S.card : ℚ) / (2 ^ n : ℚ) ≤ (p : ℚ) / (2 ^ n : ℚ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt (two_pow_pos_rat n))
    exact_mod_cast hCard
  linarith

/-- Converse of Allender's avoidance lemma: if `G.image ∩ S` is nonempty and
`ε + |S| / 2 ^ n < 1 / 2 ^ s`, then `setTest S` strictly distinguishes `G` with error `> ε`. -/
theorem nonempty_inter_distinguishes {s n : ℕ} (G : PRG s n)
    (S : Finset (Fin (2 ^ n))) (ε : ℚ)
    (hNonempty : (G.image ∩ S).Nonempty)
    (hGap : ε + (S.card : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ s : ℚ)) :
    Distinguishes G (setTest S) ε := by
  rcases hNonempty with ⟨x, hx⟩
  rw [Finset.mem_inter] at hx
  rcases Finset.mem_image.mp hx.1 with ⟨z, _, rfl⟩
  have hAdv := (sparse_test_hits_prg_image G S ⟨z, hx.2⟩).2.2
  unfold Distinguishes
  linarith

/-! ## Section 4: Concrete Time-Bounded Description Complexity (`K^t`) and PRG Image Compression -/

/-- A concrete finite-domain decompressor family mapping `m`-bit descriptions to optional `n`-bit
outputs with an explicit step-time bound `time n m`. -/
structure Decompressor where
  -- Decompression map from `m`-bit programs to `n`-bit outputs (or `none` on halt/failure).
  decomp : ∀ (n m : ℕ), Fin (2 ^ m) → Option (Fin (2 ^ n))
  -- Explicit worst-case decompression time bound for length-`m` inputs targeting length `n`.
  time : ℕ → ℕ → ℕ

/-- A string `x : Fin (2 ^ n)` is `(k, t)`-compressible under decompressor `U` (`K_U^t(x) ≤ k`) if
some description `p` of bit-length `m ≤ k` decompresses to `x` within time `t`. -/
def IsKtCompressible (U : Decompressor) (k t : ℕ) {n : ℕ} (x : Fin (2 ^ n)) : Prop :=
  ∃ (m : ℕ) (p : Fin (2 ^ m)), m ≤ k ∧ U.time n m ≤ t ∧ U.decomp n m p = some x

/-- Exact finite set of all `n`-bit strings produced by descriptions of exact length `m` within time
`t`. -/
def ktCompressibleAtLen (U : Decompressor) (n m t : ℕ) : Finset (Fin (2 ^ n)) :=
  if U.time n m ≤ t then
    Finset.univ.biUnion (fun p : Fin (2 ^ m) => (U.decomp n m p).toFinset)
  else
    ∅

/-- Exact finite set of all `n`-bit strings with time-bounded description complexity `K_U^t(x) ≤ k`. -/
def ktCompressibleSet (U : Decompressor) (n k t : ℕ) : Finset (Fin (2 ^ n)) :=
  (Finset.range (k + 1)).biUnion (fun m => ktCompressibleAtLen U n m t)

/-- Membership in `ktCompressibleSet U n k t` coincides exactly with `IsKtCompressible U k t x`. -/
theorem mem_ktCompressibleSet_iff (U : Decompressor) (n k t : ℕ) (x : Fin (2 ^ n)) :
    x ∈ ktCompressibleSet U n k t ↔ IsKtCompressible U k t x := by
  unfold ktCompressibleSet ktCompressibleAtLen IsKtCompressible
  simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨m, hm, hx⟩
    by_cases ht : U.time n m ≤ t
    · simp only [ht, ↓reduceIte, Finset.mem_biUnion, Finset.mem_univ, Option.mem_toFinset,
        true_and] at hx
      rcases hx with ⟨p, hp⟩
      exact ⟨m, p, hm, ht, hp⟩
    · simp [ht] at hx
  · rintro ⟨m, p, hm, ht, hp⟩
    refine ⟨m, hm, ?_⟩
    simp only [ht, ↓reduceIte, Finset.mem_biUnion, Finset.mem_univ, Option.mem_toFinset, true_and]
    exact ⟨p, hp⟩

/-- At any fixed description length `m`, at most `2 ^ m` outputs can be produced. -/
theorem card_ktCompressibleAtLen_le (U : Decompressor) (n m t : ℕ) :
    (ktCompressibleAtLen U n m t).card ≤ 2 ^ m := by
  unfold ktCompressibleAtLen
  split_ifs with ht
  · calc (Finset.univ.biUnion (fun p : Fin (2 ^ m) => (U.decomp n m p).toFinset)).card
        ≤ ∑ p : Fin (2 ^ m), ((U.decomp n m p).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin (2 ^ m), 1 := by
          apply Finset.sum_le_sum
          intro p _
          cases U.decomp n m p <;> simp
      _ = 2 ^ m := by simp
  · simp

/-- Geometric sum identity: `∑ m ∈ range (k + 1), 2 ^ m = 2 ^ (k + 1) - 1`. -/
theorem sum_two_pow_range (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), 2 ^ m = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega

/-- Exact counting bound on time-bounded Kolmogorov complexity:
`|ktCompressibleSet U n k t| ≤ 2 ^ (k + 1) - 1 < 2 ^ (k + 1)`. -/
theorem card_ktCompressibleSet_le (U : Decompressor) (n k t : ℕ) :
    (ktCompressibleSet U n k t).card ≤ 2 ^ (k + 1) - 1 := by
  unfold ktCompressibleSet
  calc ((Finset.range (k + 1)).biUnion (fun m => ktCompressibleAtLen U n m t)).card
      ≤ ∑ m ∈ Finset.range (k + 1), (ktCompressibleAtLen U n m t).card := Finset.card_biUnion_le
    _ ≤ ∑ m ∈ Finset.range (k + 1), 2 ^ m := by
        apply Finset.sum_le_sum
        intro m _
        exact card_ktCompressibleAtLen_le U n m t
    _ = 2 ^ (k + 1) - 1 := sum_two_pow_range k

/-- Strict counting bound: `|ktCompressibleSet U n k t| < 2 ^ (k + 1)`. -/
theorem card_ktCompressibleSet_lt (U : Decompressor) (n k t : ℕ) :
    (ktCompressibleSet U n k t).card < 2 ^ (k + 1) := by
  have hle := card_ktCompressibleSet_le U n k t
  have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  omega

/-- Unconditional existence of `(k, t)`-incompressible strings whenever `k + 1 ≤ n`. -/
theorem exists_kt_incompressible (U : Decompressor) (n k t : ℕ) (hkn : k + 1 ≤ n) :
    ∃ x : Fin (2 ^ n), ¬ IsKtCompressible U k t x := by
  have hcard : (ktCompressibleSet U n k t).card < (Finset.univ : Finset (Fin (2 ^ n))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    have hlt := card_ktCompressibleSet_lt U n k t
    have hpow : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hkn
    omega
  have hne : (Finset.univ \ ktCompressibleSet U n k t).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin (2 ^ n))) ⊆ ktCompressibleSet U n k t :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  rcases hne with ⟨x, hx⟩
  rw [Finset.mem_sdiff] at hx
  exact ⟨x, fun hcomp => hx.2 ((mem_ktCompressibleSet_iff U n k t x).mpr hcomp)⟩

/-- Canonical decompressor induced by a `PRGFamily`: accepts seeds of exact length `G.seedLen n`
and evaluates `G.gen n` within time `G.timeBound n`. -/
def prgDecompressor (G : PRGFamily) : Decompressor where
  decomp n m p :=
    if h : m = G.seedLen n then
      some ((G.gen n).eval (h ▸ p))
    else
      none
  time n _ := G.timeBound n

/-- Every output in `PRGImageSet G n` has `(G.seedLen n, G.timeBound n)`-bounded description
complexity under `prgDecompressor G`. -/
theorem prg_image_is_kt_compressible (G : PRGFamily) (n : ℕ) (x : Fin (2 ^ n))
    (hx : x ∈ PRGImageSet G n) :
    IsKtCompressible (prgDecompressor G) (G.seedLen n) (G.timeBound n) x := by
  rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
  refine ⟨G.seedLen n, z, le_refl _, le_refl _, ?_⟩
  simp [prgDecompressor]

/-- Exact characterization: `PRGImageSet G n` coincides with `ktCompressibleSet (prgDecompressor G)
n (G.seedLen n) (G.timeBound n)`. -/
theorem prgImageSet_eq_ktCompressibleSet (G : PRGFamily) (n : ℕ) :
    PRGImageSet G n = ktCompressibleSet (prgDecompressor G) n (G.seedLen n) (G.timeBound n) := by
  ext x
  rw [mem_ktCompressibleSet_iff]
  constructor
  · exact prg_image_is_kt_compressible G n x
  · rintro ⟨m, p, _, _, hp⟩
    unfold prgDecompressor at hp
    dsimp only at hp
    split_ifs at hp with hm
    · subst hm
      simp only [Option.some.injEq] at hp
      rw [← hp]
      exact (G.gen n).eval_mem_image p

end PNP.Allender87PRGAndKolmDistCore

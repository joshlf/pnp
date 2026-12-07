/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.McM56UniqueDecodabilityCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Infix
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# McMillan's Inequality and the Sardinas–Patterson Decision Procedure

This module proves Brockway McMillan's landmark 1956 theorem (*Two inequalities implied by unique
decipherability*, IRE Trans. Inform. Theory 2(4):115–116, `doi:10.1109/tit.1956.1056818`) together
with the Sardinas–Patterson (1953) exact unique-decodability criterion and computable decider.

## Main Results

1. **McMillan's Inequality (`mcm56_mcmillan_inequality`):**
   For every uniquely decodable `D`-ary codebook `c : CodeBook S Γ` (`D = |Γ| > 0`) with maximum
   codeword length `L`:
   - `mcmillan_pow_bound`: expanding `(kraftSum c) ^ k` over `k`-tuples `Fin k → S` and grouping by
     total encoded length `ℓ ∈ {1, ..., k * L}` gives `(kraftSum c) ^ k ≤ k * L` for every `k ≥ 1`,
     since injectivity of `encodeWord c` bounds the fiber count `N_k(ℓ) ≤ D ^ ℓ`.
   - `pow_gt_linear_of_one_lt`: an elementary quadratic-binomial lower bound on `(1 + δ) ^ k` over
     `ℚ` shows that no rational `x > 1` satisfies `x ^ k ≤ k * L` for all `k ≥ 1`.
   - Hence unconditionally `∑ a, (1 / D : ℚ) ^ (c.encode a).length ≤ 1` for every uniquely
     decodable code.
2. **McMillan–Kraft Length Equivalence (`mcm56_ud_length_iff_prefix_length`):**
   A length profile `ℓ : S → ℕ` is realized by some uniquely decodable `D`-ary code iff it is
   realized by a prefix-free `D`-ary code (iff `∀ a, 1 ≤ ℓ a` and `kraftSumLen D ℓ ≤ 1`).
3. **Sardinas–Patterson Algorithm & Verified Decider (`sardinasPatterson`,
   `mcm56_sardinas_patterson_iff`, `decideUniquelyDecodable`, `decideUniquelyDecodable_iff`):**
   - Dangling-suffix sets `spSet C k` evolve inside the finite universe `properSuffixes C` of size
     `≤ ∑ w ∈ C, w.length`.
   - Monotone BFS reachability `spReachable C n = ⋃_{k=1}^{n+1} spSet C k` stabilizes in at most
     `(properSuffixes C).card` steps (`spSet_subset_spReachable_card`).
   - Exact characterization: a codebook `c` is uniquely decodable iff every codeword is nonempty,
     `c` is non-singular, and `Disjoint (codewordSet c) (spSet (codewordSet c) k)` for all `k ≥ 1`.
   - Computable kernel-evaluable decider `decideUniquelyDecodable c = true ↔ IsUniquelyDecodable c`.
-/

namespace PNP
namespace McM56McMillanAndSardinasCore

open McM56UniqueDecodabilityCore

/-! ## Section 1: McMillan's Polynomial-Power Bound and Inequality -/

/-- Total encoded length of a `k`-tuple of source symbols `xs : Fin k → S`. -/
def tupleEncodedLen {S Γ : Type} (c : CodeBook S Γ) {k : ℕ} (xs : Fin k → S) : ℕ :=
  ∑ i : Fin k, (c.encode (xs i)).length

/-- The sum of a list built by `List.ofFn` equals the `Finset.univ` sum over `Fin k`. -/
private theorem list_sum_ofFn {k : ℕ} (f : Fin k → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

/-- The encoded length of `List.ofFn xs` equals `tupleEncodedLen c xs`. -/
theorem encodeWord_ofFn_length {S Γ : Type} (c : CodeBook S Γ) {k : ℕ} (xs : Fin k → S) :
    (encodeWord c (List.ofFn xs)).length = tupleEncodedLen c xs := by
  rw [encodeWord_length, List.map_ofFn, list_sum_ofFn]
  rfl

/-- Number of `k`-symbol messages whose encoding has exact length `ℓ`. -/
def countMessagesOfLen {S Γ : Type} [Fintype S] (c : CodeBook S Γ) (k ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun xs : Fin k → S => tupleEncodedLen c xs = ℓ).card

/-- **Injectivity Fiber Bound (`countMessagesOfLen_le_pow`):**
For any uniquely decodable codebook `c`, at most `|Γ| ^ ℓ` `k`-symbol messages encode to channel
strings of exact length `ℓ`. -/
theorem countMessagesOfLen_le_pow {S Γ : Type} [Fintype S] [Fintype Γ]
    (c : CodeBook S Γ) (hud : IsUniquelyDecodable c) (k ℓ : ℕ) :
    countMessagesOfLen c k ℓ ≤ (Fintype.card Γ) ^ ℓ := by
  classical
  let fiber := Finset.univ.filter fun xs : Fin k → S => tupleEncodedLen c xs = ℓ
  let φ : {xs : Fin k → S // xs ∈ fiber} → (Fin ℓ → Γ) := fun ⟨xs, hxs⟩ j =>
    have hlen : (encodeWord c (List.ofFn xs)).length = ℓ := by
      rw [encodeWord_ofFn_length]
      exact (Finset.mem_filter.mp hxs).2
    (encodeWord c (List.ofFn xs))[j.1]'(by omega)
  have hφ_inj : Function.Injective φ := by
    intro ⟨xs, hxs⟩ ⟨ys, hys⟩ hEq
    apply Subtype.ext
    have hxlen : (encodeWord c (List.ofFn xs)).length = ℓ := by
      rw [encodeWord_ofFn_length]; exact (Finset.mem_filter.mp hxs).2
    have hylen : (encodeWord c (List.ofFn ys)).length = ℓ := by
      rw [encodeWord_ofFn_length]; exact (Finset.mem_filter.mp hys).2
    have hword : encodeWord c (List.ofFn xs) = encodeWord c (List.ofFn ys) := by
      apply List.ext_getElem (by omega)
      intro i h₁ _
      exact congrFun hEq ⟨i, by omega⟩
    exact List.ofFn_injective (hud hword)
  calc
    countMessagesOfLen c k ℓ = Fintype.card {xs : Fin k → S // xs ∈ fiber} :=
      (Fintype.card_coe fiber).symm
    _ ≤ Fintype.card (Fin ℓ → Γ) := Fintype.card_le_of_injective φ hφ_inj
    _ = (Fintype.card Γ) ^ ℓ := by rw [Fintype.card_fun, Fintype.card_fin]

/-- **McMillan's Polynomial-Power Inequality (`mcmillan_pow_bound`):**
For every uniquely decodable `D`-ary codebook `c` with maximum codeword length bounded by `L` and
every `k ≥ 1`, `(kraftSum c) ^ k ≤ k * L`. -/
theorem mcmillan_pow_bound {S Γ : Type} [Fintype S] [Fintype Γ]
    (hΓ : 0 < Fintype.card Γ) (c : CodeBook S Γ) (hud : IsUniquelyDecodable c)
    (L : ℕ) (hL : ∀ a : S, (c.encode a).length ≤ L) (k : ℕ) (hk : 1 ≤ k) :
    (kraftSum c) ^ k ≤ ((k * L : ℕ) : ℚ) := by
  classical
  let D : ℕ := Fintype.card Γ
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hΓ)
  -- Step 1: Expand `(kraftSum c) ^ k` over `Fin k → S`.
  have hexpand : (kraftSum c) ^ k =
      ∑ xs : Fin k → S, (1 / (D : ℚ)) ^ (tupleEncodedLen c xs) := by
    have hprod : (kraftSum c) ^ k = ∏ _i : Fin k, ∑ a : S, (1 / (D : ℚ)) ^ (c.encode a).length := by
      simp [D, kraftSum, kraftSumLen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [tupleEncodedLen, Finset.prod_pow_eq_pow_sum]
  -- Step 2: Every `k`-tuple has total encoded length in `Finset.Icc 1 (k * L)`.
  have hmaps : ∀ xs ∈ (Finset.univ : Finset (Fin k → S)),
      tupleEncodedLen c xs ∈ Finset.Icc 1 (k * L) := by
    intro xs _
    rw [Finset.mem_Icc]
    constructor
    · have h0 : 1 ≤ (c.encode (xs ⟨0, by omega⟩)).length := by
        have hne := hud.nonempty_codeword (xs ⟨0, by omega⟩)
        exact List.length_pos_of_ne_nil hne
      calc
        1 ≤ (c.encode (xs ⟨0, by omega⟩)).length := h0
        _ ≤ ∑ i : Fin k, (c.encode (xs i)).length :=
            Finset.single_le_sum (f := fun i : Fin k => (c.encode (xs i)).length)
              (fun i _ => Nat.zero_le _)
              (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
    · calc
        tupleEncodedLen c xs = ∑ i : Fin k, (c.encode (xs i)).length := rfl
        _ ≤ ∑ _i : Fin k, L := Finset.sum_le_sum fun i _ => hL (xs i)
        _ = k * L := by simp [Finset.sum_const, Fintype.card_fin]
  -- Step 3: Group by fiber `ℓ ∈ Icc 1 (k * L)` and bound each fiber term by `1`.
  calc
    (kraftSum c) ^ k
      = ∑ xs : Fin k → S, (1 / (D : ℚ)) ^ (tupleEncodedLen c xs) := hexpand
    _ = ∑ ℓ ∈ Finset.Icc 1 (k * L),
          ∑ xs ∈ Finset.univ.filter (fun xs : Fin k → S => tupleEncodedLen c xs = ℓ),
            (1 / (D : ℚ)) ^ (tupleEncodedLen c xs) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ ℓ ∈ Finset.Icc 1 (k * L), (countMessagesOfLen c k ℓ : ℚ) * (1 / (D : ℚ)) ^ ℓ := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          have hcongr :
              ∑ xs ∈ Finset.univ.filter (fun xs : Fin k → S => tupleEncodedLen c xs = ℓ),
                (1 / (D : ℚ)) ^ (tupleEncodedLen c xs) =
              ∑ _xs ∈ Finset.univ.filter (fun xs : Fin k → S => tupleEncodedLen c xs = ℓ),
                (1 / (D : ℚ)) ^ ℓ :=
            Finset.sum_congr rfl fun xs hxs => by rw [(Finset.mem_filter.mp hxs).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          rfl
    _ ≤ ∑ _ℓ ∈ Finset.Icc 1 (k * L), (1 : ℚ) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          have hcard : (countMessagesOfLen c k ℓ : ℚ) ≤ (D : ℚ) ^ ℓ := by
            exact_mod_cast countMessagesOfLen_le_pow c hud k ℓ
          have hpow_nonneg : (0 : ℚ) ≤ (1 / (D : ℚ)) ^ ℓ := by positivity
          calc
            (countMessagesOfLen c k ℓ : ℚ) * (1 / (D : ℚ)) ^ ℓ
              ≤ (D : ℚ) ^ ℓ * (1 / (D : ℚ)) ^ ℓ := mul_le_mul_of_nonneg_right hcard hpow_nonneg
            _ = 1 := by rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero ℓ hDq)]
    _ = ((k * L : ℕ) : ℚ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          simp

/-- Elementary quadratic-binomial lower bound over `ℚ`: for `0 ≤ δ` and every `k : ℕ`,
`1 + k * δ + (k * (k - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ k`. -/
private theorem one_add_pow_ge_quad {δ : ℚ} (hδ : 0 ≤ δ) (k : ℕ) :
    1 + (k : ℚ) * δ + ((k : ℚ) * ((k : ℚ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1δ : 0 ≤ 1 + δ := by linarith
    have hmul := mul_le_mul_of_nonneg_right ih h1δ
    have hkk : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) := by
      cases k with
      | zero => simp
      | succ n =>
        have : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
        push_cast
        nlinarith
    have hcub : (0 : ℚ) ≤ ((k : ℚ) * ((k : ℚ) - 1) / 2) * δ ^ 3 := by
      have hδ3 : 0 ≤ δ ^ 3 := by positivity
      nlinarith
    have hrhs : (1 + (k : ℚ) * δ + ((k : ℚ) * ((k : ℚ) - 1) / 2) * δ ^ 2) * (1 + δ) =
        1 + ((k + 1 : ℕ) : ℚ) * δ +
          (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) - 1) / 2) * δ ^ 2 +
          ((k : ℚ) * ((k : ℚ) - 1) / 2) * δ ^ 3 := by
      push_cast
      ring
    rw [pow_succ (1 + δ) k]
    linarith

/-- Elementary rational exponential dominance: for any rational `x > 1` and any `L : ℕ`, there
exists `k ≥ 1` such that `k * L < x ^ k`. -/
theorem pow_gt_linear_of_one_lt {x : ℚ} (hx : 1 < x) (L : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ ((k * L : ℕ) : ℚ) < x ^ k := by
  let δ : ℚ := x - 1
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hδ2 : 0 < δ ^ 2 := by positivity
  let k : ℕ := Nat.ceil (2 * (L : ℚ) / δ ^ 2) + 2
  have hk1 : 1 ≤ k := by omega
  refine ⟨k, hk1, ?_⟩
  have hceil : 2 * (L : ℚ) / δ ^ 2 ≤ (Nat.ceil (2 * (L : ℚ) / δ ^ 2) : ℚ) := Nat.le_ceil _
  have hk_sub : 2 * (L : ℚ) / δ ^ 2 + 1 ≤ (k : ℚ) - 1 := by
    have hk_eq : (k : ℚ) = (Nat.ceil (2 * (L : ℚ) / δ ^ 2) : ℚ) + 2 := by
      dsimp only [k]; push_cast; ring
    linarith
  have hhalf : (L : ℚ) < ((k : ℚ) - 1) / 2 * δ ^ 2 := by
    have hmul : (2 * (L : ℚ) / δ ^ 2 + 1) * δ ^ 2 ≤ ((k : ℚ) - 1) * δ ^ 2 :=
      mul_le_mul_of_nonneg_right hk_sub hδ2.le
    have hsimp : (2 * (L : ℚ) / δ ^ 2 + 1) * δ ^ 2 = 2 * (L : ℚ) + δ ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ hδ2.ne', one_mul]
    rw [hsimp] at hmul
    linarith
  have hkpos : (0 : ℚ) < (k : ℚ) := by positivity
  have hquad := one_add_pow_ge_quad hδ.le k
  have hx_eq : 1 + δ = x := by dsimp only [δ]; ring
  rw [hx_eq] at hquad
  have hprod : (k : ℚ) * (L : ℚ) < ((k : ℚ) * ((k : ℚ) - 1) / 2) * δ ^ 2 := by
    have := mul_lt_mul_of_pos_left hhalf hkpos
    linarith
  have hcast : ((k * L : ℕ) : ℚ) = (k : ℚ) * (L : ℚ) := by push_cast; ring
  have hkδ : 0 ≤ (k : ℚ) * δ := by positivity
  rw [hcast]
  linarith

/-- **Flagship Theorem 1 — McMillan's Inequality (`mcm56_mcmillan_inequality`):**
Every uniquely decodable `D`-ary codebook `c : CodeBook S Γ` (`0 < |Γ|`) satisfies
`∑ a, (1 / |Γ| : ℚ) ^ (c.encode a).length ≤ 1` (McMillan 1956, Theorem 1). -/
theorem mcm56_mcmillan_inequality {S Γ : Type} [Fintype S] [Fintype Γ]
    (hΓ : 0 < Fintype.card Γ) (c : CodeBook S Γ) (hud : IsUniquelyDecodable c) :
    kraftSum c ≤ 1 := by
  by_contra hgt
  have hgt' : 1 < kraftSum c := lt_of_not_ge hgt
  let L : ℕ := Finset.univ.sup fun a : S => (c.encode a).length
  have hL : ∀ a : S, (c.encode a).length ≤ L := fun a =>
    Finset.le_sup (f := fun a : S => (c.encode a).length) (Finset.mem_univ a)
  obtain ⟨k, hk1, hk_gt⟩ := pow_gt_linear_of_one_lt hgt' L
  have hk_le := mcmillan_pow_bound hΓ c hud L hL k hk1
  linarith

/-- **McMillan–Kraft Length Equivalence (`mcm56_ud_length_iff_prefix_length`):**
For any finite source alphabet `S`, nonempty channel alphabet `Γ`, and length function `ℓ : S → ℕ`,
there exists a uniquely decodable codebook with lengths `ℓ` iff there exists a prefix-free codebook
with the exact same lengths `ℓ` (iff `∀ a, 1 ≤ ℓ a` and `kraftSumLen |Γ| ℓ ≤ 1`). -/
theorem mcm56_ud_length_iff_prefix_length {S Γ : Type} [Fintype S] [Fintype Γ]
    (hΓ : 0 < Fintype.card Γ) (ℓ : S → ℕ) :
    (∃ c : CodeBook S Γ, IsUniquelyDecodable c ∧ ∀ a : S, (c.encode a).length = ℓ a) ↔
    (∃ c : CodeBook S Γ, IsPrefixFree c ∧ ∀ a : S, (c.encode a).length = ℓ a) := by
  constructor
  · rintro ⟨c, hud, hlen⟩
    have hpos : ∀ a : S, 1 ≤ ℓ a := fun a => by
      rw [← hlen a]
      exact List.length_pos_of_ne_nil (hud.nonempty_codeword a)
    have hkraft : kraftSumLen (Fintype.card Γ) ℓ ≤ 1 := by
      have hsum : kraftSumLen (Fintype.card Γ) ℓ = kraftSum c := by
        unfold kraftSum kraftSumLen
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only
        rw [hlen a]
      rw [hsum]
      exact mcm56_mcmillan_inequality hΓ c hud
    exact kraft_prefix_code_exists hΓ ℓ hpos hkraft
  · rintro ⟨c, hpf, hlen⟩
    exact ⟨c, hpf.isUniquelyDecodable, hlen⟩

/-- Three-way characterization of realizable codeword-length profiles: unique decodability,
prefix-freeness, and positivity plus Kraft–McMillan sum `≤ 1` are all equivalent. -/
theorem mcm56_ud_length_iff_kraft {S Γ : Type} [Fintype S] [Fintype Γ]
    (hΓ : 0 < Fintype.card Γ) (ℓ : S → ℕ) :
    (∃ c : CodeBook S Γ, IsUniquelyDecodable c ∧ ∀ a : S, (c.encode a).length = ℓ a) ↔
    ((∀ a : S, 1 ≤ ℓ a) ∧ kraftSumLen (Fintype.card Γ) ℓ ≤ 1) := by
  rw [mcm56_ud_length_iff_prefix_length hΓ ℓ]
  constructor
  · rintro ⟨c, hpf, hlen⟩
    have hpos : ∀ a : S, 1 ≤ ℓ a := fun a => by
      rw [← hlen a]
      exact List.length_pos_of_ne_nil (hpf.1 a)
    exact ⟨hpos, (kraft_iff_prefix_code_exists hΓ ℓ hpos).mp ⟨c, hpf, hlen⟩⟩
  · rintro ⟨hpos, hkraft⟩
    exact kraft_prefix_code_exists hΓ ℓ hpos hkraft

/-! ## Section 2: Proper Suffix Universe and the Sardinas–Patterson Graph -/

/-- Computable list of all nonempty proper suffixes of a single word `w`. -/
def properSuffixesOf {Γ : Type} : List Γ → List (List Γ)
  | [] => []
  | _ :: t => t.tails.filter fun s => !s.isEmpty

/-- `s` belongs to `properSuffixesOf w` iff `s` is nonempty and `u ++ s = w` for some nonempty
prefix `u`. -/
theorem mem_properSuffixesOf {Γ : Type} {w s : List Γ} :
    s ∈ properSuffixesOf w ↔ s ≠ [] ∧ ∃ u : List Γ, u ≠ [] ∧ u ++ s = w := by
  cases w with
  | nil =>
    simp only [properSuffixesOf, List.not_mem_nil, false_iff, not_and, not_exists]
    intro _ u hu h
    exact hu (List.append_eq_nil_iff.mp h).1
  | cons a t =>
    simp only [properSuffixesOf, List.mem_filter, List.mem_tails, Bool.not_eq_true',
      List.isEmpty_eq_false_iff]
    constructor
    · rintro ⟨hsuf, hne⟩
      refine ⟨hne, ?_⟩
      rcases hsuf with ⟨u', hu'⟩
      exact ⟨a :: u', List.cons_ne_nil a u', by simp [hu']⟩
    · rintro ⟨hne, u, hu, hEq⟩
      refine ⟨?_, hne⟩
      cases u with
      | nil => exact absurd rfl hu
      | cons b u' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        exact ⟨u', hEq.2⟩

/-- The list `properSuffixesOf w` has length at most `w.length`. -/
theorem length_properSuffixesOf_le {Γ : Type} (w : List Γ) :
    (properSuffixesOf w).length ≤ w.length := by
  cases w with
  | nil => simp [properSuffixesOf]
  | cons a t =>
    calc
      (properSuffixesOf (a :: t)).length
        = (t.tails.filter fun s => !s.isEmpty).length := rfl
      _ ≤ t.tails.length := List.length_filter_le _ _
      _ = t.length + 1 := List.length_tails t
      _ = (a :: t).length := rfl

/-- Finite universe of all nonempty proper suffixes of words in `C`. -/
def properSuffixes {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ)) : Finset (List Γ) :=
  C.biUnion fun w => (properSuffixesOf w).toFinset

/-- Membership characterization for `properSuffixes C`. -/
theorem mem_properSuffixes {Γ : Type} [DecidableEq Γ] {C : Finset (List Γ)} {s : List Γ} :
    s ∈ properSuffixes C ↔ s ≠ [] ∧ ∃ u : List Γ, u ≠ [] ∧ u ++ s ∈ C := by
  simp only [properSuffixes, Finset.mem_biUnion, List.mem_toFinset, mem_properSuffixesOf]
  constructor
  · rintro ⟨w, hwC, hne, u, hu, rfl⟩
    exact ⟨hne, u, hu, hwC⟩
  · rintro ⟨hne, u, hu, huC⟩
    exact ⟨u ++ s, huC, hne, u, hu, rfl⟩

/-- Size bound: `properSuffixes C` has at most `∑ w ∈ C, w.length` elements. -/
theorem card_properSuffixes_le {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ)) :
    (properSuffixes C).card ≤ ∑ w ∈ C, w.length := by
  calc
    (properSuffixes C).card
      ≤ ∑ w ∈ C, ((properSuffixesOf w).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ w ∈ C, (properSuffixesOf w).length :=
        Finset.sum_le_sum fun w _ => List.toFinset_card_le _
    _ ≤ ∑ w ∈ C, w.length :=
        Finset.sum_le_sum fun w _ => length_properSuffixesOf_le w

/-- Directed edge relation of the Sardinas–Patterson dangling-suffix graph on `properSuffixes C`:
from suffix `u` to suffix `v` when either `c ++ v = u` or `u ++ v = c` for some `c ∈ C`. -/
def spEdge {Γ : Type} (C : Finset (List Γ)) (u v : List Γ) : Prop :=
  (∃ c ∈ C, c ++ v = u) ∨ (∃ c ∈ C, u ++ v = c)

instance instDecidableSpEdge {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ)) (u v : List Γ) :
    Decidable (spEdge C u v) := by
  unfold spEdge
  infer_instance

/-- One Sardinas–Patterson dangling-suffix step: all nonempty suffixes `w` arising from `C` and `S`
by canceling a prefix in one against a word in the other. -/
def spStep {Γ : Type} [DecidableEq Γ] (C S : Finset (List Γ)) : Finset (List Γ) :=
  (properSuffixes C).filter fun w =>
    (∃ u ∈ C, u ++ w ∈ S) ∨ (∃ s ∈ S, s ++ w ∈ C)

/-- Exact membership characterization of `spStep C S` whenever every word in `C` is nonempty and
every word in `S` is either in `C` or in `properSuffixes C`. -/
theorem mem_spStep_iff {Γ : Type} [DecidableEq Γ] {C S : Finset (List Γ)}
    (hCne : ∀ u ∈ C, u ≠ [])
    (hSsub : ∀ s ∈ S, s ∈ C ∨ s ∈ properSuffixes C) {w : List Γ} :
    w ∈ spStep C S ↔
      w ≠ [] ∧ ((∃ u ∈ C, u ++ w ∈ S) ∨ (∃ s ∈ S, s ++ w ∈ C)) := by
  simp only [spStep, Finset.mem_filter]
  constructor
  · rintro ⟨hwP, hdisj⟩
    exact ⟨(mem_properSuffixes.mp hwP).1, hdisj⟩
  · rintro ⟨hwne, hdisj⟩
    refine ⟨?_, hdisj⟩
    rw [mem_properSuffixes]
    refine ⟨hwne, ?_⟩
    rcases hdisj with ⟨u, huC, huwS⟩ | ⟨s, hsS, hswC⟩
    · rcases hSsub (u ++ w) huwS with huwC | huwP
      · exact ⟨u, hCne u huC, huwC⟩
      · rcases (mem_properSuffixes.mp huwP).2 with ⟨p, hpne, hpuwC⟩
        refine ⟨p ++ u, ?_, by simpa [List.append_assoc] using hpuwC⟩
        intro hnil
        exact hpne (List.append_eq_nil_iff.mp hnil).1
    · rcases hSsub s hsS with hsC | hsP
      · exact ⟨s, hCne s hsC, hswC⟩
      · exact ⟨s, (mem_properSuffixes.mp hsP).1, hswC⟩

/-- The Sardinas–Patterson dangling-suffix sequence `S_0 = C`, `S_{k+1} = spStep C S_k`. -/
def spSet {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ)) : ℕ → Finset (List Γ)
  | 0 => C
  | k + 1 => spStep C (spSet C k)

/-- Every `spSet C k` for `k ≥ 1` is contained in `properSuffixes C`. -/
theorem spSet_subset_properSuffixes {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ))
    {k : ℕ} (hk : 1 ≤ k) : spSet C k ⊆ properSuffixes C := by
  cases k with
  | zero => omega
  | succ k => exact Finset.filter_subset _ _

/-- Exact membership in `spSet C (k + 1)` for nonempty codeword sets `C`. -/
theorem mem_spSet_succ {Γ : Type} [DecidableEq Γ] {C : Finset (List Γ)}
    (hCne : ∀ u ∈ C, u ≠ []) (k : ℕ) {w : List Γ} :
    w ∈ spSet C (k + 1) ↔
      w ≠ [] ∧ ((∃ u ∈ C, u ++ w ∈ spSet C k) ∨ (∃ s ∈ spSet C k, s ++ w ∈ C)) := by
  apply mem_spStep_iff hCne
  intro s hs
  cases k with
  | zero => exact Or.inl hs
  | succ k => exact Or.inr (spSet_subset_properSuffixes C (Nat.succ_le_succ (Nat.zero_le k)) hs)

/-- `spStep C` is monotone in its second argument. -/
theorem spStep_mono {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ)) {A B : Finset (List Γ)}
    (hAB : A ⊆ B) : spStep C A ⊆ spStep C B := by
  intro w hw
  simp only [spStep, Finset.mem_filter] at hw ⊢
  refine ⟨hw.1, ?_⟩
  rcases hw.2 with ⟨u, huC, huwA⟩ | ⟨s, hsA, hswC⟩
  · exact Or.inl ⟨u, huC, hAB huwA⟩
  · exact Or.inr ⟨s, hAB hsA, hswC⟩

/-- `spStep C` distributes over finite unions. -/
theorem spStep_union {Γ : Type} [DecidableEq Γ] (C A B : Finset (List Γ)) :
    spStep C (A ∪ B) = spStep C A ∪ spStep C B := by
  ext w
  simp only [spStep, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hwP, ⟨u, huC, huwA | huwB⟩ | ⟨s, hsA | hsB, hswC⟩⟩
    · exact Or.inl ⟨hwP, Or.inl ⟨u, huC, huwA⟩⟩
    · exact Or.inr ⟨hwP, Or.inl ⟨u, huC, huwB⟩⟩
    · exact Or.inl ⟨hwP, Or.inr ⟨s, hsA, hswC⟩⟩
    · exact Or.inr ⟨hwP, Or.inr ⟨s, hsB, hswC⟩⟩
  · rintro (⟨hwP, ⟨u, huC, huwA⟩ | ⟨s, hsA, hswC⟩⟩ | ⟨hwP, ⟨u, huC, huwB⟩ | ⟨s, hsB, hswC⟩⟩)
    · exact ⟨hwP, Or.inl ⟨u, huC, Or.inl huwA⟩⟩
    · exact ⟨hwP, Or.inr ⟨s, Or.inl hsA, hswC⟩⟩
    · exact ⟨hwP, Or.inl ⟨u, huC, Or.inr huwB⟩⟩
    · exact ⟨hwP, Or.inr ⟨s, Or.inr hsB, hswC⟩⟩

/-- Monotone BFS closure of `spSet C 1` under `spStep C`: `spReachable C n = ⋃_{k=1}^{n+1} S_k`. -/
def spReachable {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ)) : ℕ → Finset (List Γ)
  | 0 => spSet C 1
  | n + 1 => spReachable C n ∪ spStep C (spReachable C n)

/-- `spReachable C n` is always contained in `properSuffixes C`. -/
theorem spReachable_subset_properSuffixes {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ))
    (n : ℕ) : spReachable C n ⊆ properSuffixes C := by
  induction n with
  | zero => exact spSet_subset_properSuffixes C le_rfl
  | succ n ih => exact Finset.union_subset ih (Finset.filter_subset _ _)

/-- `spReachable C n` equals the exact union `⋃_{k=1}^{n+1} spSet C k`. -/
theorem spReachable_eq_biUnion {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ)) (n : ℕ) :
    spReachable C n = (Finset.Icc 1 (n + 1)).biUnion (spSet C) := by
  induction n with
  | zero =>
    simp [spReachable]
  | succ n ih =>
    have hstep_biUnion :
        spStep C ((Finset.Icc 1 (n + 1)).biUnion (spSet C)) =
        (Finset.Icc 2 (n + 2)).biUnion (spSet C) := by
      ext w
      simp only [spStep, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨hwP, ⟨u, huC, k, hk, huwk⟩ | ⟨s, ⟨k, hk, hsk⟩, hswC⟩⟩
        · refine ⟨k + 1, ⟨by omega, by omega⟩, ?_⟩
          simp only [spSet, spStep, Finset.mem_filter]
          exact ⟨hwP, Or.inl ⟨u, huC, huwk⟩⟩
        · refine ⟨k + 1, ⟨by omega, by omega⟩, ?_⟩
          simp only [spSet, spStep, Finset.mem_filter]
          exact ⟨hwP, Or.inr ⟨s, hsk, hswC⟩⟩
      · rintro ⟨k, hk, hwk⟩
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [spSet, spStep, Finset.mem_filter] at hwk
        refine ⟨hwk.1, ?_⟩
        rcases hwk.2 with ⟨u, huC, huwj⟩ | ⟨s, hsj, hswC⟩
        · exact Or.inl ⟨u, huC, j, ⟨by omega, by omega⟩, huwj⟩
        · exact Or.inr ⟨s, ⟨j, ⟨by omega, by omega⟩, hsj⟩, hswC⟩
    rw [spReachable, ih, hstep_biUnion]
    ext w
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro (⟨k, hk, hw⟩ | ⟨k, hk, hw⟩)
      · exact ⟨k, ⟨by omega, by omega⟩, hw⟩
      · exact ⟨k, ⟨by omega, by omega⟩, hw⟩
    · rintro ⟨k, hk, hw⟩
      by_cases h1 : k = 1
      · exact Or.inl ⟨k, ⟨by omega, by omega⟩, hw⟩
      · exact Or.inr ⟨k, ⟨by omega, by omega⟩, hw⟩

/-- Once `spReachable C` stabilizes at step `n`, it remains constant for all later steps. -/
private theorem spReachable_stable {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ)) {n : ℕ}
    (hstab : spReachable C (n + 1) = spReachable C n) (m : ℕ) :
    spReachable C (n + m) = spReachable C n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : spReachable C (n + m + 1) =
        spReachable C (n + m) ∪ spStep C (spReachable C (n + m)) := rfl
    rw [← Nat.add_assoc, hstep, ih]
    exact hstab

/-- **BFS Termination Bound (`spSet_subset_spReachable_card`):**
Every dangling suffix reachable at any depth `k ≥ 1` already appears in
`spReachable C (properSuffixes C).card` (at most `|properSuffixes C|` BFS steps). -/
theorem spSet_subset_spReachable_card {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ))
    {k : ℕ} (hk : 1 ≤ k) :
    spSet C k ⊆ spReachable C (properSuffixes C).card := by
  let N := (properSuffixes C).card
  -- Either `spReachable C` stabilizes at some `i ≤ N`, or cardinalities would exceed `N`.
  have hex : ∃ i ≤ N, spReachable C (i + 1) = spReachable C i := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ i ≤ N, (spReachable C i).card < (spReachable C (i + 1)).card := by
      intro i hi
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.subset_union_left, (hno i hi).symm⟩
    have hgrow : ∀ i ≤ N + 1, i ≤ (spReachable C i).card := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hstrict i (by omega)
        omega
    have hcard_le : (spReachable C (N + 1)).card ≤ N :=
      Finset.card_le_card (spReachable_subset_properSuffixes C (N + 1))
    have hcard_ge : N + 1 ≤ (spReachable C (N + 1)).card := hgrow (N + 1) le_rfl
    omega
  obtain ⟨i, hiN, hstab⟩ := hex
  have hconst : ∀ m, i ≤ m → spReachable C m = spReachable C i := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact spReachable_stable C hstab d
  have hmem_k : spSet C k ⊆ spReachable C (max i (k - 1)) := by
    rw [spReachable_eq_biUnion]
    intro w hw
    rw [Finset.mem_biUnion]
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk, by omega⟩, hw⟩
  have hEq1 : spReachable C (max i (k - 1)) = spReachable C i := hconst _ (le_max_left _ _)
  have hEq2 : spReachable C N = spReachable C i := hconst N hiN
  rw [hEq1, ← hEq2] at hmem_k
  exact hmem_k

/-! ## Section 3: Sardinas–Patterson Soundness, Completeness, and Computable Decider -/

/-- Set-level unique decodability of a finite set of codewords `C`: no two distinct lists of
codewords in `C` flatten to the same channel string. -/
def IsUDSet {Γ : Type} (C : Finset (List Γ)) : Prop :=
  ∀ xs ys : List (List Γ), (∀ x ∈ xs, x ∈ C) → (∀ y ∈ ys, y ∈ C) →
    xs.flatten = ys.flatten → xs = ys

/-- **Sardinas–Patterson Invariant (Soundness):**
Every dangling suffix `w ∈ spSet C k` (`k ≥ 1`) is realized as `xs.flatten ++ w = ys.flatten`
for two nonempty codeword sequences `xs, ys` over `C` with distinct first codewords. -/
theorem spSet_sound_invariant {Γ : Type} [DecidableEq Γ] {C : Finset (List Γ)}
    (hCne : ∀ u ∈ C, u ≠ []) :
    ∀ k : ℕ, 1 ≤ k → ∀ w ∈ spSet C k,
      ∃ xs ys : List (List Γ),
        (∀ x ∈ xs, x ∈ C) ∧ (∀ y ∈ ys, y ∈ C) ∧
        xs ≠ [] ∧ ys ≠ [] ∧ xs.head? ≠ ys.head? ∧
        xs.flatten ++ w = ys.flatten := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ w hw
    rw [mem_spSet_succ hCne k] at hw
    obtain ⟨hwne, hstep⟩ := hw
    cases k with
    | zero =>
      -- Base case `k = 1`: `w ∈ spSet C 1` means `∃ u ∈ C, u ++ w ∈ C`.
      have hex : ∃ u ∈ C, u ++ w ∈ C := by
        rcases hstep with ⟨u, huC, huwC⟩ | ⟨u, huC, huwC⟩
        · exact ⟨u, huC, huwC⟩
        · exact ⟨u, huC, huwC⟩
      obtain ⟨u, huC, huwC⟩ := hex
      refine ⟨[u], [u ++ w], ?_, ?_, List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_, ?_⟩
      · intro x hx; rw [List.mem_singleton.mp hx]; exact huC
      · intro y hy; rw [List.mem_singleton.mp hy]; exact huwC
      · intro hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead
        have hlen := congrArg List.length hhead
        simp only [List.length_append] at hlen
        exact hwne (List.eq_nil_of_length_eq_zero (by omega))
      · simp
    | succ k' =>
      rcases hstep with ⟨u, huC, huwS⟩ | ⟨s, hsS, hswC⟩
      · obtain ⟨xs, ys, hxsC, hysC, hxsNe, hysNe, hheads, hflat⟩ :=
          ih (Nat.succ_le_succ (Nat.zero_le k')) (u ++ w) huwS
        refine ⟨xs ++ [u], ys, ?_, hysC, ?_, hysNe, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hxsC x h1
          · rw [List.mem_singleton.mp h2]; exact huC
        · intro hnil; exact hxsNe (List.append_eq_nil_iff.mp hnil).1
        · rwa [List.head?_append_of_ne_nil _ hxsNe]
        · simpa [List.flatten_append, List.append_assoc] using hflat
      · obtain ⟨xs, ys, hxsC, hysC, hxsNe, hysNe, hheads, hflat⟩ :=
          ih (Nat.succ_le_succ (Nat.zero_le k')) s hsS
        refine ⟨ys, xs ++ [s ++ w], hysC, ?_, hysNe, ?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_append.mp hy with h1 | h2
          · exact hxsC y h1
          · rw [List.mem_singleton.mp h2]; exact hswC
        · intro hnil; exact hxsNe (List.append_eq_nil_iff.mp hnil).1
        · rw [List.head?_append_of_ne_nil _ hxsNe]
          exact Ne.symm hheads
        · rw [← hflat]
          simp [List.flatten_append, List.append_assoc]

/-- **Sardinas–Patterson Completeness Helper:**
Given any dangling suffix `w ∈ spSet C k` (`k ≥ 1`) that reconciles two codeword sequences
`w ++ as.flatten = bs.flatten`, some `spSet C m` (`m ≥ k`) intersects `C`. -/
private theorem sp_complete_of_dangling {Γ : Type} [DecidableEq Γ] {C : Finset (List Γ)}
    (hCne : ∀ u ∈ C, u ≠ []) :
    ∀ n : ℕ, ∀ (k : ℕ), 1 ≤ k → ∀ (w : List Γ) (as bs : List (List Γ)),
      as.length + bs.length = n →
      w ∈ spSet C k →
      (∀ x ∈ as, x ∈ C) → (∀ y ∈ bs, y ∈ C) →
      w ++ as.flatten = bs.flatten →
      ∃ m : ℕ, 1 ≤ m ∧ ¬ Disjoint C (spSet C m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hk w as bs hlen hwS hasC hbsC hEq
    have hwne : w ≠ [] := (mem_properSuffixes.mp (spSet_subset_properSuffixes C hk hwS)).1
    cases bs with
    | nil =>
      simp only [List.flatten_nil, List.append_eq_nil_iff] at hEq
      exact absurd hEq.1 hwne
    | cons b bs' =>
      have hbC : b ∈ C := hbsC b List.mem_cons_self
      have hbs'C : ∀ y ∈ bs', y ∈ C := fun y hy => hbsC y (List.mem_cons_of_mem b hy)
      simp only [List.flatten_cons] at hEq
      rcases List.append_eq_append_iff.mp hEq with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
      · -- `b = w ++ r` and `as.flatten = r ++ bs'.flatten`
        by_cases hr : r = []
        · subst hr
          simp only [List.append_nil] at hr1
          refine ⟨k, hk, ?_⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨w, hr1 ▸ hbC, hwS⟩
        · have hrS : r ∈ spSet C (k + 1) := by
            rw [mem_spSet_succ hCne k]
            exact ⟨hr, Or.inr ⟨w, hwS, hr1 ▸ hbC⟩⟩
          exact ih (bs'.length + as.length) (by simp only [List.length_cons] at hlen; omega)
            (k + 1) (by omega) r bs' as rfl hrS hbs'C hasC hr2.symm
      · -- `w = b ++ r` and `r ++ as.flatten = bs'.flatten`
        by_cases hr : r = []
        · subst hr
          simp only [List.append_nil] at hr1
          refine ⟨k, hk, ?_⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨w, hr1 ▸ hbC, hwS⟩
        · have hrS : r ∈ spSet C (k + 1) := by
            rw [mem_spSet_succ hCne k]
            exact ⟨hr, Or.inl ⟨b, hbC, hr1 ▸ hwS⟩⟩
          exact ih (as.length + bs'.length) (by simp only [List.length_cons] at hlen; omega)
            (k + 1) (by omega) r as bs' rfl hrS hasC hbs'C hr2.symm

/-- Stripping equal leading codewords from two distinct lists with identical flattenings yields
two lists with distinct heads and identical flattenings. -/
private theorem exists_diff_head_of_ne_flatten {Γ : Type} {C : Finset (List Γ)}
    {xs ys : List (List Γ)} (hxs : ∀ x ∈ xs, x ∈ C) (hys : ∀ y ∈ ys, y ∈ C)
    (hflat : xs.flatten = ys.flatten) (hne : xs ≠ ys) :
    ∃ xs' ys' : List (List Γ),
      (∀ x ∈ xs', x ∈ C) ∧ (∀ y ∈ ys', y ∈ C) ∧
      xs'.flatten = ys'.flatten ∧ xs'.head? ≠ ys'.head? := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact absurd rfl hne
    | cons y ys' =>
      exact ⟨[], y :: ys', hxs, hys, hflat, by simp⟩
  | cons x xs' ih =>
    cases ys with
    | nil => exact ⟨x :: xs', [], hxs, hys, hflat, by simp⟩
    | cons y ys' =>
      by_cases hxy : x = y
      · subst hxy
        have hflat' : xs'.flatten = ys'.flatten := by
          simp only [List.flatten_cons] at hflat
          exact List.append_cancel_left hflat
        have hne' : xs' ≠ ys' := fun h => hne (by rw [h])
        exact ih (fun a ha => hxs a (List.mem_cons_of_mem x ha))
          (fun b hb => hys b (List.mem_cons_of_mem x hb)) hflat' hne'
      · exact ⟨x :: xs', y :: ys', hxs, hys, hflat, by simp [hxy]⟩

/-- **Sardinas–Patterson Theorem on Codeword Sets (`sardinas_patterson_set_iff`):**
A finite set `C` of nonempty codewords is uniquely decodable iff `C` is disjoint from every
dangling-suffix set `spSet C k` (`k ≥ 1`). -/
theorem sardinas_patterson_set_iff {Γ : Type} [DecidableEq Γ] {C : Finset (List Γ)}
    (hCne : ∀ u ∈ C, u ≠ []) :
    IsUDSet C ↔ ∀ k : ℕ, 1 ≤ k → Disjoint C (spSet C k) := by
  constructor
  · intro hud k hk
    rw [Finset.disjoint_left]
    intro w hwC hwS
    obtain ⟨xs, ys, hxsC, hysC, hxsNe, _, hheads, hflat⟩ :=
      spSet_sound_invariant hCne k hk w hwS
    have hxs'C : ∀ x ∈ xs ++ [w], x ∈ C := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hxsC x h1
      · rw [List.mem_singleton.mp h2]; exact hwC
    have hflat' : (xs ++ [w]).flatten = ys.flatten := by
      simpa [List.flatten_append] using hflat
    have hEq : xs ++ [w] = ys := hud (xs ++ [w]) ys hxs'C hysC hflat'
    have hheadEq : (xs ++ [w]).head? = ys.head? := congrArg List.head? hEq
    rw [List.head?_append_of_ne_nil _ hxsNe] at hheadEq
    exact hheads hheadEq
  · intro hdisj xs ys hxsC hysC hflat
    by_contra hne
    obtain ⟨as, bs, hasC, hbsC, habFlat, habHead⟩ :=
      exists_diff_head_of_ne_flatten hxsC hysC hflat hne
    cases as with
    | nil =>
      cases bs with
      | nil => exact habHead rfl
      | cons b bs' =>
        simp only [List.flatten_nil, List.flatten_cons, List.nil_eq,
          List.append_eq_nil_iff] at habFlat
        exact hCne b (hbsC b List.mem_cons_self) habFlat.1
    | cons a as' =>
      cases bs with
      | nil =>
        simp only [List.flatten_cons, List.flatten_nil, List.append_eq_nil_iff] at habFlat
        exact hCne a (hasC a List.mem_cons_self) habFlat.1
      | cons b bs' =>
        have hab : a ≠ b := by
          intro h; apply habHead; simp [h]
        have haC : a ∈ C := hasC a List.mem_cons_self
        have hbC : b ∈ C := hbsC b List.mem_cons_self
        have has'C : ∀ x ∈ as', x ∈ C := fun x hx => hasC x (List.mem_cons_of_mem a hx)
        have hbs'C : ∀ y ∈ bs', y ∈ C := fun y hy => hbsC y (List.mem_cons_of_mem b hy)
        simp only [List.flatten_cons] at habFlat
        rcases List.append_eq_append_iff.mp habFlat with ⟨w, hw1, hw2⟩ | ⟨w, hw1, hw2⟩
        · have hwne : w ≠ [] := by
            intro hnil; subst hnil; simp only [List.append_nil] at hw1; exact hab hw1.symm
          have hwS1 : w ∈ spSet C 1 := by
            rw [mem_spSet_succ hCne 0]
            exact ⟨hwne, Or.inl ⟨a, haC, hw1 ▸ hbC⟩⟩
          obtain ⟨m, hm1, hndisj⟩ :=
            sp_complete_of_dangling hCne (bs'.length + as'.length) 1 le_rfl w bs' as' rfl
              hwS1 hbs'C has'C hw2.symm
          exact hndisj (hdisj m hm1)
        · have hwne : w ≠ [] := by
            intro hnil; subst hnil; simp only [List.append_nil] at hw1; exact hab hw1
          have hwS1 : w ∈ spSet C 1 := by
            rw [mem_spSet_succ hCne 0]
            exact ⟨hwne, Or.inl ⟨b, hbC, hw1 ▸ haC⟩⟩
          obtain ⟨m, hm1, hndisj⟩ :=
            sp_complete_of_dangling hCne (as'.length + bs'.length) 1 le_rfl w as' bs' rfl
              hwS1 has'C hbs'C hw2.symm
          exact hndisj (hdisj m hm1)

/-- The finite set of codewords produced by a codebook `c`. -/
def codewordSet {S Γ : Type} [Fintype S] [DecidableEq Γ] (c : CodeBook S Γ) : Finset (List Γ) :=
  Finset.univ.image c.encode

/-- The proper-suffix universe of `codewordSet c` has cardinality at most `∑ a, (c.encode a).length`. -/
theorem card_properSuffixes_codewordSet_le {S Γ : Type} [Fintype S] [DecidableEq Γ]
    (c : CodeBook S Γ) :
    (properSuffixes (codewordSet c)).card ≤ ∑ a : S, (c.encode a).length := by
  calc
    (properSuffixes (codewordSet c)).card
      ≤ ∑ w ∈ codewordSet c, w.length := card_properSuffixes_le (codewordSet c)
    _ ≤ ∑ a : S, (c.encode a).length := Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)

/-- `encodeWord c xs` equals `(xs.map c.encode).flatten`. -/
private theorem encodeWord_eq_flatten_map {S Γ : Type} (c : CodeBook S Γ) (xs : List S) :
    encodeWord c xs = (xs.map c.encode).flatten := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [encodeWord_cons, ih]

/-- Equivalence between `IsUniquelyDecodable c` and non-singularity plus `IsUDSet (codewordSet c)`. -/
theorem isUniquelyDecodable_iff_nonSingular_and_udSet {S Γ : Type} [Fintype S] [DecidableEq Γ]
    (c : CodeBook S Γ) :
    IsUniquelyDecodable c ↔ IsNonSingular c ∧ IsUDSet (codewordSet c) := by
  constructor
  · intro hud
    refine ⟨hud.isNonSingular, fun xs ys hxs hys hflat => ?_⟩
    have lift : ∀ l : List (List Γ), (∀ w ∈ l, w ∈ codewordSet c) →
        ∃ m : List S, m.map c.encode = l := by
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons w l' ih =>
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (hl w List.mem_cons_self)
        obtain ⟨m', hm'⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
        exact ⟨a :: m', by simp [hm']⟩
    obtain ⟨ms, rfl⟩ := lift xs hxs
    obtain ⟨ns, rfl⟩ := lift ys hys
    have hEnc : encodeWord c ms = encodeWord c ns := by
      rw [encodeWord_eq_flatten_map, encodeWord_eq_flatten_map]
      exact hflat
    rw [hud hEnc]
  · rintro ⟨hns, hudSet⟩ xs ys hxy
    have hxs : ∀ w ∈ xs.map c.encode, w ∈ codewordSet c := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨a, _, rfl⟩
      exact Finset.mem_image_of_mem c.encode (Finset.mem_univ a)
    have hys : ∀ w ∈ ys.map c.encode, w ∈ codewordSet c := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨b, _, rfl⟩
      exact Finset.mem_image_of_mem c.encode (Finset.mem_univ b)
    have hflat : (xs.map c.encode).flatten = (ys.map c.encode).flatten := by
      rw [← encodeWord_eq_flatten_map, ← encodeWord_eq_flatten_map]
      exact hxy
    have hmapEq : xs.map c.encode = ys.map c.encode := hudSet _ _ hxs hys hflat
    exact List.map_injective_iff.mpr hns hmapEq

/-- **Sardinas–Patterson Characterization for Codebooks (`mcm56_sardinas_patterson_iff`):**
A finite codebook `c : CodeBook S Γ` is uniquely decodable iff every codeword is nonempty, `c` is
non-singular, and `codewordSet c` is disjoint from `spSet (codewordSet c) k` for every `k ≥ 1`
(equivalently, disjoint from the bounded BFS closure `spReachable (codewordSet c) N` where
`N = (properSuffixes (codewordSet c)).card`). -/
theorem mcm56_sardinas_patterson_iff {S Γ : Type} [Fintype S] [DecidableEq Γ]
    (c : CodeBook S Γ) :
    IsUniquelyDecodable c ↔
      (∀ a : S, c.encode a ≠ []) ∧
      IsNonSingular c ∧
      (∀ k : ℕ, 1 ≤ k → Disjoint (codewordSet c) (spSet (codewordSet c) k)) := by
  constructor
  · intro hud
    have hne : ∀ a : S, c.encode a ≠ [] := hud.nonempty_codeword
    have hCne : ∀ w ∈ codewordSet c, w ≠ [] := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
      exact hne a
    have ⟨hns, hudSet⟩ := (isUniquelyDecodable_iff_nonSingular_and_udSet c).mp hud
    exact ⟨hne, hns, (sardinas_patterson_set_iff hCne).mp hudSet⟩
  · rintro ⟨hne, hns, hdisj⟩
    have hCne : ∀ w ∈ codewordSet c, w ≠ [] := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
      exact hne a
    exact (isUniquelyDecodable_iff_nonSingular_and_udSet c).mpr
      ⟨hns, (sardinas_patterson_set_iff hCne).mpr hdisj⟩

/-- Bounded Sardinas–Patterson characterization using at most `(properSuffixes (codewordSet c)).card`
BFS steps. -/
theorem sardinas_patterson_bounded_iff {S Γ : Type} [Fintype S] [DecidableEq Γ]
    (c : CodeBook S Γ) :
    IsUniquelyDecodable c ↔
      (∀ a : S, c.encode a ≠ []) ∧
      IsNonSingular c ∧
      Disjoint (codewordSet c)
        (spReachable (codewordSet c) (properSuffixes (codewordSet c)).card) := by
  rw [mcm56_sardinas_patterson_iff c]
  constructor
  · rintro ⟨hne, hns, hdisj⟩
    refine ⟨hne, hns, ?_⟩
    rw [spReachable_eq_biUnion, Finset.disjoint_biUnion_right]
    intro k hk
    exact hdisj k (Finset.mem_Icc.mp hk).1
  · rintro ⟨hne, hns, hdisj⟩
    refine ⟨hne, hns, fun k hk => ?_⟩
    exact Finset.disjoint_of_subset_right (spSet_subset_spReachable_card (codewordSet c) hk) hdisj

/-- **Computable Sardinas–Patterson Decider (`decideUniquelyDecodable`):**
Computably decides unique decodability of any finite codebook `c : CodeBook S Γ` by checking
nonemptiness, non-singularity, and disjointness from the bounded Sardinas–Patterson BFS closure. -/
def decideUniquelyDecodable {S Γ : Type} [Fintype S] [DecidableEq S] [DecidableEq Γ]
    (c : CodeBook S Γ) : Bool :=
  decide (∀ a : S, c.encode a ≠ []) &&
  decide (∀ a b : S, c.encode a = c.encode b → a = b) &&
  decide (Disjoint (codewordSet c)
    (spReachable (codewordSet c) (properSuffixes (codewordSet c)).card))

/-- **Verified Correctness of `decideUniquelyDecodable` (`decideUniquelyDecodable_iff`):**
`decideUniquelyDecodable c = true ↔ IsUniquelyDecodable c`. -/
theorem decideUniquelyDecodable_iff {S Γ : Type} [Fintype S] [DecidableEq S] [DecidableEq Γ]
    (c : CodeBook S Γ) :
    decideUniquelyDecodable c = true ↔ IsUniquelyDecodable c := by
  rw [sardinas_patterson_bounded_iff c]
  simp only [decideUniquelyDecodable, Bool.and_eq_true, decide_eq_true_eq, IsNonSingular,
    Function.Injective]
  tauto

end McM56McMillanAndSardinasCore
end PNP

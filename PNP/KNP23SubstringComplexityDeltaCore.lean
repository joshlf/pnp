/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import PNP.FW65ThueMorseAndAvoidabilityTheorem
import PNP.GJ78ThreePartitionReductionCore

/-!
# Substring Complexity `δ(T)`, String Attractors `γ(T)`, and `γ / δ = Ω(log n)` Separation

This module formalizes the substring-complexity compressibility measure
`δ(T) = max_{1 ≤ k ≤ |T|} |Sub_k(T)| / k` of Kociumaka, Navarro, and Prezza
(*IEEE Trans. Inform. Theory* 69(5):2796–2813, 2023, `doi:10.1109/TIT.2022.3224382`) alongside
0-based string attractors `γ(T)` of Kempa and Prezza (*STOC 2018*, pp. 827–840,
`doi:10.1145/3188745.3188814`) and Navarro's repetitiveness survey framework
(*ACM Comput. Surv.* 54(2):Article 25, 2021, `doi:10.1145/3434399`; Part II, *ACM Comput. Surv.*
54(2):Article 26, 2021, `doi:10.1145/3432999`).

## Main Definitions and Results

1. **Length-`k` Substring Families & Substring Complexity `δ(T)` (`Section 1`):**
   - `subslice T i k`, `substringInclusive T i j` (`0`-based inclusive slice `T[i..j]`),
     `subwordsOfLen T k` (`Sub_k(T)`), `subwordCount T k` (`|Sub_k(T)|`), pure-`ℕ` rational
     certificate checker `checkDeltaEqBool`, and rational substring complexity `deltaRat T : ℚ`.
   - Proves nonnegativity, `δ([]) = 0`, `1 ≤ δ(T)` for nonempty `T`, alphabet-size lower bound
     `|Σ(T)| ≤ δ(T)`, exact unary evaluation `δ(a^n) = 1` (`n ≥ 1`), and substring monotonicity
     (`S <:+: T → δ(S) ≤ δ(T)`).
2. **0-Based String Attractors & Universal `δ(T) ≤ γ(T)` Lower Bound (`Section 2`):**
   - `IsStringAttractor T Γ`, `IsKStringAttractor T k Γ`, executable Boolean verifier
     `checkStringAttractorBool T Γ` (`checkStringAttractorBool_eq_true_iff`, providing constructive
     `Decidable`), computable optimal attractor size `minAttractorSize T` (`γ(T)`), and the
     pairwise-disjoint unique-factor lower bound `card_le_attractor_of_disjoint_unique`.
   - Proves `subwordCount_le_card_mul` (`|Sub_k(T)| ≤ k · |Γ|` for every `k ≥ 1` and string
     attractor `Γ`), `knp23_delta_le_gamma` (`δ(T) ≤ γ(T)`), and
     `alphabetCard_le_minAttractorSize` (`|Σ(T)| ≤ γ(T)`).
3. **Explicit Binary `γ(W_m) / δ(W_m) = Ω(log n)` Separation Family (`Section 3`):**
   - Defines `wmBlock j := false :: List.replicate (2 ^ j) true ++ [false]` (`b a^{2^j} b`) and
     `wmWord m := ∏_{j=0}^{m-1} (b a^{2^j} b)` of exact length `|W_m| = 2^m - 1 + 2m`.
   - Proves `wmWord_gamma_ge` (`m ≤ γ(W_m)` for every `m`) via `m` pairwise-disjoint uniquely
     occurring dyadic blocks `b a^{2^j} b`.
   - Proves `wmWord_delta_le_five` (`δ(W_m) ≤ 5` for every `m`) via template reduction of every
     tail window `i ≥ |W_{r₀}|` (`2^{r₀} ≥ k`) into `a^k b b a^k`, plus exact `13 / 6` evaluations
     `δ(W_4) = δ(W_5) = 13 / 6` (and `(13 : ℚ) / 6 ≤ δ(W_m) ≤ 5` for all `m ≥ 4`), establishing
     `knp23_wm_gamma_over_delta_log_separation`.
4. **Thue–Morse Constant-Attractor Guard (`Section 4`):**
   - Proves `γ(T_4) = 4` and `γ(T_5) = 4` on the live Thue–Morse words `tmWord 4` (length `16`)
     and `tmWord 5` (length `32`) from `PNP.FW65ThueMorseAndAvoidabilityTheorem`, documenting why
     Thue–Morse has bounded `O(1)` attractor size and cannot witness `γ / δ = Ω(log n)`.

## Prior-Art Credit

- Credits `https://github.com/google-deepmind/formal-papers`
  (`PaperLib/Combinatorics/Words/StringAttractor.lean` and `CircularAttractor.lean`, which
  formalize 1-based minimal unique substrings, minimal coverages, and circular attractors without
  substring complexity `δ(T)`, the `W_m` `γ / δ = Ω(log n)` separation, or `NP`-completeness) and
  `https://github.com/facebookresearch/atlas-lean`
  (`WantedExt/Complexity/NPComplete/MinimumStringAttractorWanted.lean`, matching its 0-based
  `substring` and `IsStringAttractor` specification).
-/

set_option autoImplicit false

namespace PNP.KNP23SubstringComplexityDeltaCore

open PNP.FW65WordPeriodicityCore
open PNP.FW65ThueMorseAndAvoidabilityTheorem

/-! ## Section 1: Length-`k` Substring Families and Substring Complexity `δ(T)` -/

/-- `0`-based contiguous slice of `T` starting at index `i` of length `k` (`(T.drop i).take k`). -/
def subslice {α : Type*} (T : List α) (i k : ℕ) : List α :=
  (T.drop i).take k

/-- `0`-based inclusive substring `T[i..j]` (`(T.drop i).take (j + 1 - i)`), matching the exact
0-based specification of `MinimumStringAttractorWanted.substring`. -/
def substringInclusive {α : Type*} (T : List α) (i j : ℕ) : List α :=
  (T.drop i).take (j + 1 - i)

/-- Relation between `substringInclusive T i j` and `subslice T i (j + 1 - i)`. -/
theorem substringInclusive_eq_subslice {α : Type*} (T : List α) (i j : ℕ) :
    substringInclusive T i j = subslice T i (j + 1 - i) :=
  rfl

/-- `subslice T 0 T.length = T` for every list `T`. -/
@[simp]
theorem subslice_zero_length {α : Type*} (T : List α) :
    subslice T 0 T.length = T := by
  simp [subslice]

/-- Exact length of `subslice T i k` when `i + k ≤ T.length`. -/
theorem length_subslice_of_add_le {α : Type*} {T : List α} {i k : ℕ}
    (h : i + k ≤ T.length) :
    (subslice T i k).length = k := by
  simp only [subslice, List.length_take, List.length_drop]
  omega

/-- Exact length of `substringInclusive T i j` when `i ≤ j` and `j < T.length`. -/
theorem length_substringInclusive {α : Type*} {T : List α} {i j : ℕ}
    (hij : i ≤ j) (hj : j < T.length) :
    (substringInclusive T i j).length = j + 1 - i := by
  rw [substringInclusive_eq_subslice, length_subslice_of_add_le (by omega)]

/-- Every `subslice T i k` is an infix of `T`. -/
theorem subslice_isInfix {α : Type*} (T : List α) (i k : ℕ) :
    subslice T i k <:+: T := by
  unfold subslice
  exact (List.take_prefix k (T.drop i)).isInfix.trans (List.drop_suffix i T).isInfix

/-- Character-by-character lookup inside `subslice T i k` for `t < k`. -/
theorem getElem?_subslice {α : Type*} (T : List α) (i k : ℕ) {t : ℕ} (ht : t < k) :
    (subslice T i k)[t]? = T[i + t]? := by
  unfold subslice
  rw [List.getElem?_take_of_lt ht, List.getElem?_drop]

/-- Equality of two valid length-`k` slices via pointwise `getElem?` agreement. -/
theorem subslice_eq_of_forall_getElem? {α : Type*} {S T : List α} {i j k : ℕ}
    (hi : i + k ≤ S.length) (hj : j + k ≤ T.length)
    (h : ∀ t < k, S[i + t]? = T[j + t]?) :
    subslice S i k = subslice T j k := by
  apply List.ext_getElem
  · rw [length_subslice_of_add_le hi, length_subslice_of_add_le hj]
  · intro t ht1 ht2
    have htk : t < k := by rw [length_subslice_of_add_le hi] at ht1; exact ht1
    have hopt : (subslice S i k)[t]? = (subslice T j k)[t]? := by
      rw [getElem?_subslice S i k htk, getElem?_subslice T j k htk, h t htk]
    rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2] at hopt
    exact Option.some.inj hopt

/-- Pointwise agreement extracted from slice equality `subslice S i k = subslice T j k`. -/
theorem getElem?_eq_of_subslice_eq {α : Type*} {S T : List α} {i j k t : ℕ}
    (heq : subslice S i k = subslice T j k) (ht : t < k) :
    S[i + t]? = T[j + t]? := by
  rw [← getElem?_subslice S i k ht, ← getElem?_subslice T j k ht, heq]

/-- Finite set `Sub_k(T)` of all distinct length-`k` contiguous substrings of `T`
(`∅` when `k = 0` or `T.length < k`). -/
def subwordsOfLen {α : Type*} [DecidableEq α] (T : List α) (k : ℕ) : Finset (List α) :=
  if k = 0 ∨ T.length < k then ∅
  else (Finset.range (T.length + 1 - k)).image (fun i => subslice T i k)

/-- Number `|Sub_k(T)|` of distinct length-`k` substrings of `T`. -/
def subwordCount {α : Type*} [DecidableEq α] (T : List α) (k : ℕ) : ℕ :=
  (subwordsOfLen T k).card

/-- Quotient-free list-dedup evaluator for `|Sub_k(T)|`, enabling fast kernel `decide` checks. -/
def subwordCountFast {α : Type*} [DecidableEq α] (T : List α) (k : ℕ) : ℕ :=
  if k = 0 ∨ T.length < k then 0
  else (((List.range (T.length + 1 - k)).map (fun i => subslice T i k)).dedup).length

/-- Exact equivalence `subwordCount T k = subwordCountFast T k`. -/
theorem subwordCount_eq_subwordCountFast {α : Type*} [DecidableEq α] (T : List α) (k : ℕ) :
    subwordCount T k = subwordCountFast T k := by
  unfold subwordCount subwordsOfLen subwordCountFast
  by_cases h : k = 0 ∨ T.length < k
  · simp [h]
  · simp only [h, ↓reduceIte]
    let L := (List.range (T.length + 1 - k)).map (fun i => subslice T i k)
    have hfin : (Finset.range (T.length + 1 - k)).image (fun i => subslice T i k) = L.toFinset := by
      ext u
      simp [L]
    rw [hfin, List.card_toFinset]

/-- Membership characterization for `subwordsOfLen T k` when `1 ≤ k` and `k ≤ T.length`. -/
theorem mem_subwordsOfLen_iff {α : Type*} [DecidableEq α] {T : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ T.length) (u : List α) :
    u ∈ subwordsOfLen T k ↔ ∃ i, i + k ≤ T.length ∧ subslice T i k = u := by
  unfold subwordsOfLen
  have hcond : ¬ (k = 0 ∨ T.length < k) := by omega
  simp only [hcond, ↓reduceIte, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩

/-- `subwordsOfLen T k` is nonempty whenever `1 ≤ k` and `k ≤ T.length`. -/
theorem subwordCount_pos {α : Type*} [DecidableEq α] {T : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ T.length) :
    1 ≤ subwordCount T k := by
  unfold subwordCount
  have hmem : subslice T 0 k ∈ subwordsOfLen T k :=
    (mem_subwordsOfLen_iff hk1 hk2 _).mpr ⟨0, by omega, rfl⟩
  exact Finset.card_pos.mpr ⟨subslice T 0 k, hmem⟩

/-- Length-`k` substring monotonicity: if `S <:+: T`, then `Sub_k(S) ⊆ Sub_k(T)`. -/
theorem subwordsOfLen_mono_of_isInfix {α : Type*} [DecidableEq α] {S T : List α}
    (hinf : S <:+: T) (k : ℕ) :
    subwordsOfLen S k ⊆ subwordsOfLen T k := by
  rcases hinf with ⟨pre, suf, rfl⟩
  by_cases hk : k = 0 ∨ S.length < k
  · unfold subwordsOfLen
    simp only [hk, ↓reduceIte, Finset.empty_subset]
  · have hk1 : 1 ≤ k := by omega
    have hkS : k ≤ S.length := by omega
    have hkT : k ≤ (pre ++ S ++ suf).length := by simp; omega
    intro u hu
    rcases (mem_subwordsOfLen_iff hk1 hkS u).mp hu with ⟨i, hi, rfl⟩
    rw [mem_subwordsOfLen_iff hk1 hkT]
    refine ⟨pre.length + i, by simp; omega, ?_⟩
    apply subslice_eq_of_forall_getElem? (by simp; omega) hi
    intro t ht
    have h1 : (pre ++ S ++ suf)[pre.length + i + t]? = (S ++ suf)[i + t]? := by
      rw [List.append_assoc, Nat.add_assoc,
        List.getElem?_append_right (Nat.le_add_right pre.length (i + t))]
      simp
    rw [h1, List.getElem?_append_left (by omega)]

/-- Cardinality monotonicity `|Sub_k(S)| ≤ |Sub_k(T)|` under `S <:+: T`. -/
theorem subwordCount_mono_of_isInfix {α : Type*} [DecidableEq α] {S T : List α}
    (hinf : S <:+: T) (k : ℕ) :
    subwordCount S k ≤ subwordCount T k :=
  Finset.card_le_card (subwordsOfLen_mono_of_isInfix hinf k)

/-- Computable rational substring complexity `δ(T) = max_{1 ≤ k ≤ |T|} |Sub_k(T)| / k`
(with `δ([]) = 0`, Kociumaka–Navarro–Prezza 2023, Definition II.1). -/
def deltaRat {α : Type*} [DecidableEq α] (T : List α) : ℚ :=
  (Finset.range T.length).fold max (0 : ℚ)
    (fun j => (subwordCount T (j + 1) : ℚ) / ((j + 1 : ℕ) : ℚ))

/-- Substring complexity of the empty word is `0`. -/
@[simp]
theorem deltaRat_nil (α : Type*) [DecidableEq α] : deltaRat ([] : List α) = 0 := by
  simp [deltaRat]

/-- `deltaRat T` is always nonnegative. -/
theorem deltaRat_nonneg {α : Type*} [DecidableEq α] (T : List α) :
    0 ≤ deltaRat T := by
  unfold deltaRat
  rw [Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Every normalized substring density `|Sub_k(T)| / k` for `1 ≤ k ≤ |T|` is bounded by `δ(T)`. -/
theorem div_le_deltaRat {α : Type*} [DecidableEq α] (T : List α) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ T.length) :
    (subwordCount T k : ℚ) / (k : ℚ) ≤ deltaRat T := by
  unfold deltaRat
  rw [Finset.le_fold_max]
  right
  refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq]

/-- Upper-bound equivalence for `deltaRat T`: for `0 ≤ B`, `deltaRat T ≤ B` iff
`|Sub_k(T)| / k ≤ B` for every `1 ≤ k ≤ |T|`. -/
theorem deltaRat_le_iff {α : Type*} [DecidableEq α] (T : List α) {B : ℚ} (hB : 0 ≤ B) :
    deltaRat T ≤ B ↔
      ∀ k, 1 ≤ k → k ≤ T.length → (subwordCount T k : ℚ) / (k : ℚ) ≤ B := by
  unfold deltaRat
  rw [Finset.fold_max_le]
  simp only [hB, true_and, Finset.mem_range]
  constructor
  · intro h k hk1 hk2
    have hstep := h (k - 1) (by omega)
    have hk_eq : k - 1 + 1 = k := by omega
    rwa [hk_eq] at hstep
  · intro h j hj
    exact h (j + 1) (by omega) (by omega)

/-- Pure-`ℕ` cross-multiplied certificate checker for `deltaRat T = (p : ℚ) / (q : ℚ)` witnessed
at substring length `k₀`, avoiding `ℚ` field division inside kernel `decide`. -/
def checkDeltaEqBool {α : Type*} [DecidableEq α] (T : List α) (p q k₀ : ℕ) : Bool :=
  decide (0 < q ∧ 1 ≤ k₀ ∧ k₀ ≤ T.length) &&
    decide (p * k₀ ≤ subwordCountFast T k₀ * q) &&
    (List.range T.length).all (fun j => decide (subwordCountFast T (j + 1) * q ≤ p * (j + 1)))

/-- Soundness of `checkDeltaEqBool`: if `checkDeltaEqBool T p q k₀ = true`, then
`deltaRat T = (p : ℚ) / (q : ℚ)`. -/
theorem deltaRat_eq_of_checkDeltaEqBool {α : Type*} [DecidableEq α]
    {T : List α} {p q k₀ : ℕ} (h : checkDeltaEqBool T p q k₀ = true) :
    deltaRat T = (p : ℚ) / (q : ℚ) := by
  unfold checkDeltaEqBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨hq_pos, hk₀1, hk₀2⟩, hlow_nat⟩, hup_nat⟩
  have hq_q : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos
  apply le_antisymm
  · rw [deltaRat_le_iff T (div_nonneg (Nat.cast_nonneg p) hq_q.le)]
    intro k hk1 hk2
    have hk_q : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk1
    rw [div_le_div_iff₀ hk_q hq_q]
    have hstep := hup_nat (k - 1) (by omega)
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq, ← subwordCount_eq_subwordCountFast] at hstep
    exact_mod_cast hstep
  · have hk₀_q : (0 : ℚ) < (k₀ : ℚ) := by exact_mod_cast hk₀1
    have hle1 : (p : ℚ) / (q : ℚ) ≤ (subwordCount T k₀ : ℚ) / (k₀ : ℚ) := by
      rw [div_le_div_iff₀ hq_q hk₀_q, subwordCount_eq_subwordCountFast]
      exact_mod_cast hlow_nat
    exact hle1.trans (div_le_deltaRat T hk₀1 hk₀2)

/-- Every nonempty string `T` has `1 ≤ δ(T)`. -/
theorem one_le_deltaRat_of_ne_nil {α : Type*} [DecidableEq α] {T : List α} (hT : T ≠ []) :
    (1 : ℚ) ≤ deltaRat T := by
  have hlen : 1 ≤ T.length := List.length_pos_iff.mpr hT
  have hc1 : 1 ≤ subwordCount T 1 := subwordCount_pos le_rfl hlen
  have hq : (1 : ℚ) ≤ (subwordCount T 1 : ℚ) / ((1 : ℕ) : ℚ) := by
    norm_num
    exact_mod_cast hc1
  exact hq.trans (div_le_deltaRat T le_rfl hlen)

/-- Alphabet-size lower bound: the number of distinct characters `T.toFinset.card` occurring in `T`
satisfies `(T.toFinset.card : ℚ) ≤ deltaRat T`. -/
theorem alphabetCard_le_deltaRat {α : Type*} [DecidableEq α] (T : List α) :
    (T.toFinset.card : ℚ) ≤ deltaRat T := by
  by_cases hT : T = []
  · subst hT; simp
  · have hlen : 1 ≤ T.length := List.length_pos_iff.mpr hT
    have hinj : ∀ a ∈ T.toFinset, ∀ b ∈ T.toFinset, ([a] : List α) = [b] → a = b := by
      intro a _ b _ h; exact List.singleton_inj.mp h
    have hsub : T.toFinset.image (fun a => ([a] : List α)) ⊆ subwordsOfLen T 1 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
      have haT : a ∈ T := List.mem_toFinset.mp ha
      rcases List.getElem_of_mem haT with ⟨i, hi, rfl⟩
      rw [mem_subwordsOfLen_iff le_rfl hlen]
      refine ⟨i, by omega, ?_⟩
      apply List.ext_getElem
      · rw [length_subslice_of_add_le (by omega), List.length_singleton]
      · intro t ht1 ht2
        have ht0 : t = 0 := by simp at ht2; omega
        subst ht0
        have hopt := getElem?_subslice T i 1 (t := 0) (by omega)
        rw [List.getElem?_eq_getElem ht1, Nat.add_zero, List.getElem?_eq_getElem hi] at hopt
        simpa using Option.some.inj hopt
    have hcard : T.toFinset.card ≤ subwordCount T 1 := by
      calc T.toFinset.card
          = (T.toFinset.image (fun a => ([a] : List α))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (subwordsOfLen T 1).card := Finset.card_le_card hsub
    have hq : (T.toFinset.card : ℚ) ≤ (subwordCount T 1 : ℚ) / ((1 : ℕ) : ℚ) := by
      norm_num; exact_mod_cast hcard
    exact hq.trans (div_le_deltaRat T le_rfl hlen)

/-- Infix monotonicity of substring complexity: `S <:+: T → δ(S) ≤ δ(T)`. -/
theorem deltaRat_mono_of_isInfix {α : Type*} [DecidableEq α] {S T : List α}
    (hinf : S <:+: T) :
    deltaRat S ≤ deltaRat T := by
  rw [deltaRat_le_iff S (deltaRat_nonneg T)]
  intro k hk1 hkS
  have hlen : S.length ≤ T.length := hinf.length_le
  have hcnt : (subwordCount S k : ℚ) ≤ (subwordCount T k : ℚ) := by
    exact_mod_cast subwordCount_mono_of_isInfix hinf k
  have hkpos : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  exact (div_le_div_of_nonneg_right hcnt hkpos).trans (div_le_deltaRat T hk1 (hkS.trans hlen))

/-- Exact evaluation of `subwordCount` on unary strings `List.replicate n a`: `|Sub_k(a^n)| = 1`
for every `1 ≤ k ≤ n`. -/
theorem subwordCount_replicate {α : Type*} [DecidableEq α] (a : α) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    subwordCount (List.replicate n a) k = 1 := by
  have heq : subwordsOfLen (List.replicate n a) k = {List.replicate k a} := by
    ext u
    rw [mem_subwordsOfLen_iff hk1 (by simp [hkn]), Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [List.length_replicate] at hi
      simp only [subslice, List.drop_replicate, List.take_replicate]
      have hmin : min k (n - i) = k := by omega
      rw [hmin]
    · rintro rfl
      refine ⟨0, by simp [hkn], ?_⟩
      simp [subslice, Nat.min_eq_left hkn]
  unfold subwordCount
  rw [heq, Finset.card_singleton]

/-- Exact substring complexity of any nonempty unary string `a^n` (`n ≥ 1`): `δ(a^n) = 1`. -/
theorem deltaRat_replicate {α : Type*} [DecidableEq α] (a : α) {n : ℕ} (hn : 1 ≤ n) :
    deltaRat (List.replicate n a) = 1 := by
  apply le_antisymm
  · rw [deltaRat_le_iff _ (by norm_num : (0 : ℚ) ≤ 1)]
    intro k hk1 hkn
    simp only [List.length_replicate] at hkn
    rw [subwordCount_replicate a hk1 hkn, Nat.cast_one]
    have hk_ge : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
    have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
    rw [div_le_iff₀ hk_pos, one_mul]
    exact hk_ge
  · exact one_le_deltaRat_of_ne_nil (by simp; omega)

/-! ## Section 2: 0-Based String Attractors and `δ(T) ≤ γ(T)` -/

/-- `Γ : Finset ℕ` is a `0`-based string attractor of `T` (Kempa & Prezza 2018, Definition 3.1):
every `x ∈ Γ` satisfies `x < T.length`, and every nonempty substring `T[i..j]` (`i ≤ j < T.length`)
has an equal occurrence `T[i'..j'] = T[i..j]` containing some position `x ∈ Γ` (`i' ≤ x ≤ j'`). -/
def IsStringAttractor {α : Type*} (T : List α) (Γ : Finset ℕ) : Prop :=
  (∀ x ∈ Γ, x < T.length) ∧
    ∀ i j, i ≤ j → j < T.length →
      ∃ i' j', i' ≤ j' ∧ j' < T.length ∧
        substringInclusive T i' j' = substringInclusive T i j ∧
        ∃ x ∈ Γ, i' ≤ x ∧ x ≤ j'

/-- Bounded `k`-attractor predicate (`k`-ATTRACTOR, Kempa & Prezza 2018, Section 4): `Γ` covers all
nonempty substrings of `T` of length at most `k`. -/
def IsKStringAttractor {α : Type*} (T : List α) (k : ℕ) (Γ : Finset ℕ) : Prop :=
  (∀ x ∈ Γ, x < T.length) ∧
    ∀ i j, i ≤ j → j < T.length → j + 1 - i ≤ k →
      ∃ i' j', i' ≤ j' ∧ j' < T.length ∧
        substringInclusive T i' j' = substringInclusive T i j ∧
        ∃ x ∈ Γ, i' ≤ x ∧ x ≤ j'

/-- Every full string attractor is a `k`-attractor for every `k`, and at `k ≥ T.length` the two
notions coincide. -/
theorem isKStringAttractor_iff_of_length_le {α : Type*} (T : List α) {k : ℕ}
    (hk : T.length ≤ k) (Γ : Finset ℕ) :
    IsKStringAttractor T k Γ ↔ IsStringAttractor T Γ := by
  constructor
  · rintro ⟨hb, hcov⟩
    exact ⟨hb, fun i j hij hj => hcov i j hij hj (by omega)⟩
  · rintro ⟨hb, hcov⟩
    exact ⟨hb, fun i j hij hj _ => hcov i j hij hj⟩

/-- Executable polynomial-time Boolean verifier for `IsStringAttractor T Γ`. -/
def checkStringAttractorBool {α : Type*} [DecidableEq α] (T : List α) (Γ : Finset ℕ) : Bool :=
  let n := T.length
  decide (∀ x ∈ Γ, x < n) &&
    (List.range n).all fun i =>
      (List.range n).all fun j =>
        if i ≤ j then
          let L := j + 1 - i
          let target := substringInclusive T i j
          (List.range (n + 1 - L)).any fun i' =>
            let j' := i' + L - 1
            decide (substringInclusive T i' j' = target) &&
              decide (∃ x ∈ Γ, i' ≤ x ∧ x ≤ j')
        else true

/-- Exact soundness and completeness of `checkStringAttractorBool T Γ`. -/
theorem checkStringAttractorBool_eq_true_iff {α : Type*} [DecidableEq α]
    (T : List α) (Γ : Finset ℕ) :
    checkStringAttractorBool T Γ = true ↔ IsStringAttractor T Γ := by
  unfold checkStringAttractorBool IsStringAttractor
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hb, hcov⟩
    refine ⟨hb, fun i j hij hj => ?_⟩
    have hi : i < T.length := Nat.lt_of_le_of_lt hij hj
    have hstep := hcov i hi j hj
    simp only [hij, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.mem_range] at hstep
    rcases hstep with ⟨i', hi', hmatch, hhit⟩
    exact ⟨i', i' + (j + 1 - i) - 1, by omega, by omega, hmatch, hhit⟩
  · rintro ⟨hb, hcov⟩
    refine ⟨hb, fun i _ j hj => ?_⟩
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.mem_range]
      rcases hcov i j hij hj with ⟨i', j', hij', hj', hmatch, hhit⟩
      have hlen_eq : j' + 1 - i' = j + 1 - i := by
        rw [← length_substringInclusive hij' hj', hmatch, length_substringInclusive hij hj]
      have hj'_eq : j' = i' + (j + 1 - i) - 1 := by omega
      subst hj'_eq
      exact ⟨i', by omega, hmatch, hhit⟩
    · simp only [hij, ↓reduceIte]

/-- Constructive `Decidable` instance for `IsStringAttractor T Γ`. -/
instance instDecidableIsStringAttractor {α : Type*} [DecidableEq α]
    (T : List α) (Γ : Finset ℕ) : Decidable (IsStringAttractor T Γ) :=
  decidable_of_iff (checkStringAttractorBool T Γ = true) (checkStringAttractorBool_eq_true_iff T Γ)

/-- The full index range `Finset.range T.length` is always a valid string attractor of `T`. -/
theorem isStringAttractor_range {α : Type*} (T : List α) :
    IsStringAttractor T (Finset.range T.length) := by
  refine ⟨fun x hx => Finset.mem_range.mp hx, fun i j hij hj => ?_⟩
  exact ⟨i, j, hij, hj, rfl, i, Finset.mem_range.mpr (Nat.lt_of_le_of_lt hij hj), le_rfl, hij⟩

/-- Computable minimum string attractor size `γ(T)` (`minAttractorSize T`), minimizing `Γ.card`
over all valid string attractors `Γ ⊆ Finset.range T.length`. -/
def minAttractorSize {α : Type*} [DecidableEq α] (T : List α) : ℕ :=
  (((Finset.range T.length).powerset.filter (fun Γ => checkStringAttractorBool T Γ)).fold
    min T.length Finset.card)

/-- Every valid string attractor `Γ` of `T` satisfies `minAttractorSize T ≤ Γ.card`. -/
theorem minAttractorSize_le_of_isStringAttractor {α : Type*} [DecidableEq α]
    {T : List α} {Γ : Finset ℕ} (hΓ : IsStringAttractor T Γ) :
    minAttractorSize T ≤ Γ.card := by
  unfold minAttractorSize
  rw [Finset.fold_min_le]
  right
  refine ⟨Γ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, le_rfl⟩
  · intro x hx; exact Finset.mem_range.mpr (hΓ.1 x hx)
  · exact (checkStringAttractorBool_eq_true_iff T Γ).mpr hΓ

/-- `minAttractorSize T ≤ T.length` for every string `T`. -/
theorem minAttractorSize_le_length {α : Type*} [DecidableEq α] (T : List α) :
    minAttractorSize T ≤ T.length := by
  simpa using minAttractorSize_le_of_isStringAttractor (isStringAttractor_range T)

/-- `minAttractorSize [] = 0`. -/
@[simp]
theorem minAttractorSize_nil (α : Type*) [DecidableEq α] :
    minAttractorSize ([] : List α) = 0 :=
  Nat.eq_zero_of_le_zero (minAttractorSize_le_length [])

/-- Attainment of `minAttractorSize T`: there exists a valid string attractor `Γ` of `T` with
`Γ.card = minAttractorSize T`. -/
theorem exists_isStringAttractor_card_eq_minAttractorSize {α : Type*} [DecidableEq α]
    (T : List α) :
    ∃ Γ : Finset ℕ, IsStringAttractor T Γ ∧ Γ.card = minAttractorSize T := by
  let S := (Finset.range T.length).powerset.filter (fun Γ => checkStringAttractorBool T Γ)
  have hmem_range : Finset.range T.length ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun _ h => h, ?_⟩
    exact (checkStringAttractorBool_eq_true_iff T _).mpr (isStringAttractor_range T)
  obtain ⟨Γ₀, hΓ₀S, hmin⟩ :=
    Finset.exists_min_image S Finset.card ⟨Finset.range T.length, hmem_range⟩
  have hΓ₀_attr : IsStringAttractor T Γ₀ :=
    (checkStringAttractorBool_eq_true_iff T Γ₀).mp (Finset.mem_filter.mp hΓ₀S).2
  refine ⟨Γ₀, hΓ₀_attr, le_antisymm ?_ (minAttractorSize_le_of_isStringAttractor hΓ₀_attr)⟩
  have hΓ₀_le_T : Γ₀.card ≤ T.length := by
    simpa using hmin (Finset.range T.length) hmem_range
  unfold minAttractorSize
  rw [Finset.le_fold_min]
  exact ⟨hΓ₀_le_T, fun Γ hΓ => hmin Γ hΓ⟩

/-- Exact pin helper: an explicit attractor `Γ` of size `k` paired with a lower bound
`k ≤ minAttractorSize T` pins `minAttractorSize T = k` without `2^n` powerset search. -/
theorem minAttractorSize_eq_of_attractor_and_ge {α : Type*} [DecidableEq α]
    {T : List α} {Γ : Finset ℕ} {k : ℕ}
    (hΓ : IsStringAttractor T Γ) (hcard : Γ.card = k) (hge : k ≤ minAttractorSize T) :
    minAttractorSize T = k :=
  le_antisymm (hcard ▸ minAttractorSize_le_of_isStringAttractor hΓ) hge

/-- Every nonempty string `T` has `1 ≤ minAttractorSize T`. -/
theorem one_le_minAttractorSize_of_ne_nil {α : Type*} [DecidableEq α] {T : List α} (hT : T ≠ []) :
    1 ≤ minAttractorSize T := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_isStringAttractor_card_eq_minAttractorSize T
  rw [← hcard]
  have h0 : 0 < T.length := List.length_pos_iff.mpr hT
  rcases hΓ.2 0 0 le_rfl h0 with ⟨_, _, _, _, _, x, hx, _, _⟩
  exact Finset.card_pos.mpr ⟨x, hx⟩

/-- **Kociumaka–Navarro–Prezza / Kempa–Prezza Substring-Cover Counting Lemma
(`subwordCount_le_card_mul`):**
For every string attractor `Γ` of `T` and every length `k ≥ 1`,
`subwordCount T k ≤ Γ.card * k` (`|Sub_k(T)| ≤ k · |Γ|`). -/
theorem subwordCount_le_card_mul {α : Type*} [DecidableEq α] {T : List α} {Γ : Finset ℕ}
    (hΓ : IsStringAttractor T Γ) (k : ℕ) :
    subwordCount T k ≤ Γ.card * k := by
  by_cases hk : k = 0 ∨ T.length < k
  · unfold subwordCount subwordsOfLen
    simp only [hk, ↓reduceIte, Finset.card_empty, Nat.zero_le]
  · have hk1 : 1 ≤ k := by omega
    have hkT : k ≤ T.length := by omega
    let f : ℕ × ℕ → List α := fun p => subslice T (p.1 - p.2) k
    have hsub : subwordsOfLen T k ⊆ (Γ ×ˢ Finset.range k).image f := by
      intro u hu
      rcases (mem_subwordsOfLen_iff hk1 hkT u).mp hu with ⟨i, hi, rfl⟩
      have hij : i ≤ i + k - 1 := by omega
      have hj : i + k - 1 < T.length := by omega
      rcases hΓ.2 i (i + k - 1) hij hj with ⟨i', j', hij', hj', hmatch, x, hx, hix, hxj⟩
      have hlen_eq : j' + 1 - i' = k := by
        have hl := congrArg List.length hmatch
        rw [length_substringInclusive hij' hj', length_substringInclusive hij hj] at hl
        omega
      refine Finset.mem_image.mpr
        ⟨(x, x - i'), Finset.mem_product.mpr ⟨hx, Finset.mem_range.mpr (by omega)⟩, ?_⟩
      dsimp only [f]
      have hsub_x : x - (x - i') = i' := by omega
      have hk_eq : i + k - 1 + 1 - i = k := by omega
      rw [hsub_x]
      rw [substringInclusive_eq_subslice, substringInclusive_eq_subslice, hlen_eq, hk_eq] at hmatch
      exact hmatch
    calc subwordCount T k
        ≤ ((Γ ×ˢ Finset.range k).image f).card := Finset.card_le_card hsub
      _ ≤ (Γ ×ˢ Finset.range k).card := Finset.card_image_le
      _ = Γ.card * k := by simp [Finset.card_product]

/-- **Universal Lower Bound `δ(T) ≤ γ(T)` (`knp23_delta_le_gamma`):**
For every finite string `T : List α`, rational substring complexity is bounded above by the
minimum string attractor size (`deltaRat T ≤ (minAttractorSize T : ℚ)`). -/
theorem knp23_delta_le_gamma {α : Type*} [DecidableEq α] (T : List α) :
    deltaRat T ≤ (minAttractorSize T : ℚ) := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_isStringAttractor_card_eq_minAttractorSize T
  rw [← hcard, deltaRat_le_iff T (Nat.cast_nonneg Γ.card)]
  intro k hk1 _
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk1
  rw [div_le_iff₀ hk_pos]
  exact_mod_cast subwordCount_le_card_mul hΓ k

/-- Alphabet lower bound on `γ(T)`: `T.toFinset.card ≤ minAttractorSize T`. -/
theorem alphabetCard_le_minAttractorSize {α : Type*} [DecidableEq α] (T : List α) :
    T.toFinset.card ≤ minAttractorSize T := by
  have hq : (T.toFinset.card : ℚ) ≤ (minAttractorSize T : ℚ) :=
    (alphabetCard_le_deltaRat T).trans (knp23_delta_le_gamma T)
  exact_mod_cast hq

/-- Pairwise-disjoint unique-occurrence lower bound for string attractors: if `m` intervals
`[L_r .. R_r]` (`r : Fin m`) inside `T` are pairwise disjoint and each `T[L_r .. R_r]` occurs
uniquely in `T`, then `m ≤ Γ.card` for every string attractor `Γ` of `T`. -/
theorem card_le_attractor_of_disjoint_unique {α : Type*} {T : List α} {Γ : Finset ℕ}
    (hΓ : IsStringAttractor T Γ) {m : ℕ} (L R : Fin m → ℕ)
    (hLR : ∀ r, L r ≤ R r ∧ R r < T.length)
    (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → R r₁ < L r₂ ∨ R r₂ < L r₁)
    (huniq : ∀ r i' j', i' ≤ j' → j' < T.length →
      substringInclusive T i' j' = substringInclusive T (L r) (R r) →
      i' = L r ∧ j' = R r) :
    m ≤ Γ.card := by
  have hex : ∀ r : Fin m, ∃ x ∈ Γ, L r ≤ x ∧ x ≤ R r := by
    intro r
    rcases hΓ.2 (L r) (R r) (hLR r).1 (hLR r).2 with ⟨i', j', hij', hj', hmatch, x, hx, hix, hxj⟩
    rcases huniq r i' j' hij' hj' hmatch with ⟨rfl, rfl⟩
    exact ⟨x, hx, hix, hxj⟩
  let pick : Fin m → ℕ := fun r =>
    (Γ.filter (fun x => L r ≤ x ∧ x ≤ R r)).min'
      (by rcases hex r with ⟨x, hx, hl, hr⟩; exact ⟨x, Finset.mem_filter.mpr ⟨hx, hl, hr⟩⟩)
  have hmem : ∀ r : Fin m, pick r ∈ Γ := by
    intro r
    have h := Finset.min'_mem (Γ.filter (fun x => L r ≤ x ∧ x ≤ R r))
      (by rcases hex r with ⟨x, hx, hl, hr⟩; exact ⟨x, Finset.mem_filter.mpr ⟨hx, hl, hr⟩⟩)
    exact (Finset.mem_filter.mp h).1
  have hbounds : ∀ r : Fin m, L r ≤ pick r ∧ pick r ≤ R r := by
    intro r
    have h := Finset.min'_mem (Γ.filter (fun x => L r ≤ x ∧ x ≤ R r))
      (by rcases hex r with ⟨x, hx, hl, hr⟩; exact ⟨x, Finset.mem_filter.mpr ⟨hx, hl, hr⟩⟩)
    exact (Finset.mem_filter.mp h).2
  have hinj : Function.Injective pick := by
    intro r₁ r₂ heq
    by_contra hne
    have b₁ := hbounds r₁
    have b₂ := hbounds r₂
    rcases hdisj r₁ r₂ hne with hlt | hlt <;> omega
  calc m = (Finset.univ.image pick).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ Γ.card := Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        exact hmem r)

/-! ## Section 3: Explicit Binary Family `W_m = ∏_{j=0}^{m-1} (b a^{2^j} b)` (`γ / δ = Ω(log n)`) -/

/-- Single dyadic block `B_j = b a^{2^j} b` over `Bool` (`false` represents `b`, `true` represents
`a`), of length `2 ^ j + 2`. -/
def wmBlock (j : ℕ) : List Bool :=
  false :: (List.replicate (2 ^ j) true ++ [false])

/-- Exact length of `wmBlock j`: `(wmBlock j).length = 2 ^ j + 2`. -/
@[simp]
theorem length_wmBlock (j : ℕ) : (wmBlock j).length = 2 ^ j + 2 := by
  simp [wmBlock]

/-- Explicit binary separation word `W_m = ∏_{j=0}^{m-1} (b a^{2^j} b)` (`wmWord 0 = []`,
`wmWord (m + 1) = wmWord m ++ wmBlock m`). -/
def wmWord : ℕ → List Bool
  | 0 => []
  | m + 1 => wmWord m ++ wmBlock m

/-- Prefix chain property: `wmWord r <+: wmWord m` whenever `r ≤ m`. -/
theorem wmWord_isPrefix {r m : ℕ} (hrm : r ≤ m) : wmWord r <+: wmWord m := by
  induction hrm with
  | refl => exact List.prefix_rfl
  | @step m' _ ih => exact ih.trans (List.prefix_append (wmWord m') (wmBlock m'))

/-- Exact closed-form length of `wmWord m`: `(wmWord m).length + 1 = 2 ^ m + 2 * m`. -/
theorem length_wmWord_add_one (m : ℕ) : (wmWord m).length + 1 = 2 ^ m + 2 * m := by
  induction m with
  | zero => simp [wmWord]
  | succ m ih =>
    simp only [wmWord, List.length_append, length_wmBlock]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

/-- Start offset `(wmWord j).length` of block `j` inside `wmWord m` (`j < m`). -/
def wmBlockStart (j : ℕ) : ℕ :=
  (wmWord j).length

/-- Inclusive end offset `wmBlockStart j + 2 ^ j + 1` of block `j` inside `wmWord m`. -/
def wmBlockEnd (j : ℕ) : ℕ :=
  wmBlockStart j + 2 ^ j + 1

/-- Tail concatenation `B_r ++ B_{r+1} ++ ... ++ B_{m-1}` of `wmWord m` starting from block `r`. -/
def wmTail (r m : ℕ) : List Bool :=
  (List.range (m - r)).flatMap (fun d => wmBlock (r + d))

/-- `wmWord m = wmWord r ++ wmTail r m` for every `r ≤ m`. -/
theorem wmWord_eq_append_wmTail {r m : ℕ} (hrm : r ≤ m) :
    wmWord m = wmWord r ++ wmTail r m := by
  induction hrm with
  | refl => simp [wmTail]
  | @step m' hle ih =>
    have hle' : r ≤ m' := hle
    have hsub : m' + 1 - r = (m' - r) + 1 := by omega
    have hadd : r + (m' - r) = m' := by omega
    simp only [wmWord, ih, wmTail, hsub, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, hadd, List.append_assoc]

/-- Exact extraction of `wmBlock j` inside `wmWord m` (`j < m`). -/
theorem substringInclusive_wmBlock {m j : ℕ} (hj : j < m) :
    substringInclusive (wmWord m) (wmBlockStart j) (wmBlockEnd j) = wmBlock j := by
  have hj1 : j + 1 ≤ m := hj
  have hsplit := wmWord_eq_append_wmTail hj1
  simp only [wmWord] at hsplit
  have hpj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  dsimp only [substringInclusive, wmBlockStart, wmBlockEnd]
  have hlen_eq : (wmWord j).length + 2 ^ j + 1 + 1 - (wmWord j).length = (wmBlock j).length := by
    rw [length_wmBlock]
    omega
  rw [hlen_eq, hsplit, List.append_assoc, List.drop_left, List.take_left]

/-- Character characterization of `wmBlock j`: index `0` and index `2^j + 1` are `false`, and all
interior indices `1 ≤ t ≤ 2^j` are `true`. -/
theorem getElem?_wmBlock (j t : ℕ) (ht : t < 2 ^ j + 2) :
    (wmBlock j)[t]? = some (decide (1 ≤ t ∧ t ≤ 2 ^ j)) := by
  unfold wmBlock
  cases t with
  | zero => simp
  | succ t' =>
    simp only [List.getElem?_cons_succ]
    by_cases hlt : t' < 2 ^ j
    · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate_of_lt hlt]
      have hcond : 1 ≤ t' + 1 ∧ t' + 1 ≤ 2 ^ j := by omega
      simp [hcond]
    · have heq : t' = 2 ^ j := by omega
      subst heq
      rw [List.getElem?_append_right (by simp)]
      simp

/-- Every occurrence of `wmBlock j` (`b a^{2^j} b`) inside `wmWord m` aligns uniquely with block
`j` (`j < m` and `i = wmBlockStart j`). -/
theorem wmBlock_unique_in_wmWord :
    ∀ (m j i : ℕ), i + (2 ^ j + 2) ≤ (wmWord m).length →
      subslice (wmWord m) i (2 ^ j + 2) = wmBlock j →
      j < m ∧ i = wmBlockStart j := by
  intro m
  induction m with
  | zero =>
    intro j i hi
    simp [wmWord] at hi
  | succ m ih =>
    intro j i hi hmatch
    have hpj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hpm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hwm_len : (wmWord (m + 1)).length = (wmWord m).length + (2 ^ m + 2) := by
      simp [wmWord]
    have hwb : subslice (wmBlock j) 0 (2 ^ j + 2) = wmBlock j := by
      rw [← length_wmBlock j, subslice_zero_length]
    have hmatch_sub : subslice (wmWord (m + 1)) i (2 ^ j + 2) =
        subslice (wmBlock j) 0 (2 ^ j + 2) :=
      hmatch.trans hwb.symm
    by_cases hleft : i + (2 ^ j + 2) ≤ (wmWord m).length
    · have hsub : subslice (wmWord m) i (2 ^ j + 2) = wmBlock j := by
        rw [← hmatch]
        apply subslice_eq_of_forall_getElem? hleft hi
        intro t ht
        simp only [wmWord]
        rw [List.getElem?_append_left (by omega)]
      rcases ih j i hleft hsub with ⟨hjm, rfl⟩
      exact ⟨Nat.lt_succ_of_lt hjm, rfl⟩
    · by_cases hright : (wmWord m).length ≤ i
      · have h0 := getElem?_eq_of_subslice_eq hmatch_sub (t := 0) (by omega)
        have hend := getElem?_eq_of_subslice_eq hmatch_sub (t := 2 ^ j + 1) (by omega)
        simp only [wmWord, Nat.add_zero, Nat.zero_add] at h0 hend
        rw [List.getElem?_append_right hright,
          getElem?_wmBlock m (i - (wmWord m).length) (by omega),
          getElem?_wmBlock j 0 (by omega)] at h0
        rw [List.getElem?_append_right (by omega),
          getElem?_wmBlock m (i + (2 ^ j + 1) - (wmWord m).length) (by omega),
          getElem?_wmBlock j (2 ^ j + 1) (by omega)] at hend
        have hf0 : ¬ (1 ≤ i - (wmWord m).length ∧ i - (wmWord m).length ≤ 2 ^ m) := by
          simpa using h0
        have hfend : ¬ (1 ≤ i + (2 ^ j + 1) - (wmWord m).length ∧
            i + (2 ^ j + 1) - (wmWord m).length ≤ 2 ^ m) := by
          simpa using hend
        have hi_eq : i = (wmWord m).length := by omega
        have hpow_eq : 2 ^ j = 2 ^ m := by omega
        have hjm_eq : j = m := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow_eq
        refine ⟨by omega, ?_⟩
        rw [hjm_eq, wmBlockStart]
        exact hi_eq
      · -- Window straddles `(wmWord m).length`: either `(wmWord m).length` or
        -- `(wmWord m).length - 1` lands inside the interior `true`-run `1 .. 2 ^ j`.
        by_cases hcase : (wmWord m).length - i ≤ 2 ^ j
        · have hpos_lt : (wmWord m).length - i < 2 ^ j + 2 := by omega
          have hmid := getElem?_eq_of_subslice_eq hmatch_sub
            (t := (wmWord m).length - i) hpos_lt
          have hsum_mid : i + ((wmWord m).length - i) = (wmWord m).length := by omega
          rw [hsum_mid, Nat.zero_add] at hmid
          have hmid_val : (wmWord (m + 1))[(wmWord m).length]? = some false := by
            simp only [wmWord]
            rw [List.getElem?_append_right le_rfl, Nat.sub_self,
              getElem?_wmBlock m 0 (by omega)]
            simp
          rw [hmid_val, getElem?_wmBlock j ((wmWord m).length - i) hpos_lt] at hmid
          have hnot : ¬ (1 ≤ (wmWord m).length - i ∧ (wmWord m).length - i ≤ 2 ^ j) := by
            simpa using hmid.symm
          exact False.elim (hnot ⟨by omega, hcase⟩)
        · cases m with
          | zero =>
            simp [wmWord] at hright
          | succ m' =>
            have hwm'_len : (wmWord (m' + 1)).length =
                (wmWord m').length + (2 ^ m' + 2) := by
              simp [wmWord]
            have hpm' : 1 ≤ 2 ^ m' := Nat.one_le_two_pow
            have hidx_eq : i + 2 ^ j = (wmWord m').length + (2 ^ m' + 1) := by omega
            have hprev := getElem?_eq_of_subslice_eq hmatch_sub (t := 2 ^ j) (by omega)
            rw [Nat.zero_add, getElem?_wmBlock j (2 ^ j) (by omega)] at hprev
            have hprev_val : (wmWord (m' + 1 + 1))[i + 2 ^ j]? = some false := by
              change (wmWord (m' + 1) ++ wmBlock (m' + 1))[i + 2 ^ j]? = some false
              rw [List.getElem?_append_left (by omega : i + 2 ^ j < (wmWord (m' + 1)).length)]
              change (wmWord m' ++ wmBlock m')[i + 2 ^ j]? = some false
              rw [hidx_eq, List.getElem?_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left, getElem?_wmBlock m' (2 ^ m' + 1) (by omega)]
              simp
            rw [hprev_val] at hprev
            have hnotj : ¬ (1 ≤ 2 ^ j ∧ 2 ^ j ≤ 2 ^ j) := by
              simpa using hprev.symm
            exact False.elim (hnotj ⟨hpj, le_rfl⟩)

/-- **Lower Bound `m ≤ γ(W_m)` (`wmWord_gamma_ge`):**
Every string attractor of `wmWord m` has size at least `m`, so `m ≤ minAttractorSize (wmWord m)`. -/
theorem wmWord_gamma_ge (m : ℕ) : m ≤ minAttractorSize (wmWord m) := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_isStringAttractor_card_eq_minAttractorSize (wmWord m)
  rw [← hcard]
  apply card_le_attractor_of_disjoint_unique hΓ
    (L := fun r : Fin m => wmBlockStart r.1)
    (R := fun r : Fin m => wmBlockEnd r.1)
  · intro r
    have hr1 : r.1 + 1 ≤ m := r.2
    have hpre := (wmWord_isPrefix hr1).length_le
    simp only [wmWord, List.length_append, length_wmBlock] at hpre
    have hpr : 1 ≤ 2 ^ r.1 := Nat.one_le_two_pow
    dsimp only [wmBlockStart, wmBlockEnd]
    omega
  · intro r₁ r₂ hne
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
    · left
      have hr12 : r₁.1 + 1 ≤ r₂.1 := hlt
      have hpre := (wmWord_isPrefix hr12).length_le
      simp only [wmWord, List.length_append, length_wmBlock] at hpre
      dsimp only [wmBlockEnd, wmBlockStart]
      omega
    · exfalso; exact hne (Fin.ext heq)
    · right
      have hr21 : r₂.1 + 1 ≤ r₁.1 := hgt
      have hpre := (wmWord_isPrefix hr21).length_le
      simp only [wmWord, List.length_append, length_wmBlock] at hpre
      dsimp only [wmBlockEnd, wmBlockStart]
      omega
  · intro r i' j' hij' hj' hmatch
    rw [substringInclusive_wmBlock r.2, substringInclusive_eq_subslice] at hmatch
    have hlen : j' + 1 - i' = 2 ^ r.1 + 2 := by
      have hl := congrArg List.length hmatch
      rw [length_subslice_of_add_le (by omega), length_wmBlock] at hl
      exact hl
    rw [hlen] at hmatch
    rcases wmBlock_unique_in_wmWord m r.1 i' (by omega) hmatch with ⟨_, hi_eq⟩
    refine ⟨hi_eq, ?_⟩
    dsimp only [wmBlockEnd, wmBlockStart] at hi_eq ⊢
    omega

/-- Template word `a^k b b a^k` (`List.replicate k true ++ [false, false] ++ List.replicate k true`)
of length `2 * k + 2`, capturing every length-`k` window of `W_m` once run lengths are `≥ k`. -/
def wmTemplate (k : ℕ) : List Bool :=
  List.replicate k true ++ [false, false] ++ List.replicate k true

/-- Exact character formula for `wmTemplate k` (`0 ≤ t < 2 * k + 2`). -/
theorem getElem?_wmTemplate {k t : ℕ} (ht : t < 2 * k + 2) :
    (wmTemplate k)[t]? = some (decide (t < k ∨ k + 2 ≤ t)) := by
  unfold wmTemplate
  rw [List.append_assoc]
  by_cases h1 : t < k
  · rw [List.getElem?_append_left (by simp [h1]), List.getElem?_replicate_of_lt h1]
    simp [h1]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    by_cases h2 : t - k < 2
    · rw [List.getElem?_append_left (by simp [h2])]
      have hcases : t - k = 0 ∨ t - k = 1 := by omega
      rcases hcases with h0 | h1'
      · rw [h0]
        have hc : ¬ (t < k ∨ k + 2 ≤ t) := by omega
        simp only [hc, decide_false]
        rfl
      · rw [h1']
        have hc : ¬ (t < k ∨ k + 2 ≤ t) := by omega
        simp only [hc, decide_false]
        rfl
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
      rw [List.getElem?_replicate_of_lt (by omega)]
      have hc : t < k ∨ k + 2 ≤ t := Or.inr (by omega)
      simp [hc]

/-- Concatenation of blocks `(b a^n b)` for a list of run lengths `ns : List ℕ`. -/
def blockConcat : List ℕ → List Bool
  | [] => []
  | n :: ns => (false :: (List.replicate n true ++ [false])) ++ blockConcat ns

/-- `wmTail r m` equals `blockConcat` of `(List.range (m - r)).map (fun d => 2 ^ (r + d))`. -/
theorem wmTail_eq_blockConcat (r m : ℕ) :
    wmTail r m = blockConcat ((List.range (m - r)).map (fun d => 2 ^ (r + d))) := by
  unfold wmTail
  generalize List.range (m - r) = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.map_cons, blockConcat]
    rw [ih]
    rfl

/-- Whenever every run length `n ∈ ns` satisfies `k ≤ n` (`k ≥ 1`), every length-`k` slice of
`blockConcat ns` is equal to some length-`k` slice of `wmTemplate k`. -/
theorem subslice_blockConcat_mem_wmTemplate {k : ℕ} (hk1 : 1 ≤ k) :
    ∀ (ns : List ℕ), (∀ n ∈ ns, k ≤ n) →
      ∀ i, i + k ≤ (blockConcat ns).length →
        ∃ s, s + k ≤ 2 * k + 2 ∧ subslice (blockConcat ns) i k = subslice (wmTemplate k) s k
  | [], _, i, hi => by
      simp [blockConcat] at hi; omega
  | [n], hns, i, hi => by
      have hkn : k ≤ n := hns n (List.mem_singleton.mpr rfl)
      simp only [blockConcat, List.append_nil] at hi ⊢
      have hi_len : i + k ≤ n + 2 := by simpa using hi
      by_cases hi0 : i = 0
      · subst hi0
        refine ⟨k + 1, by omega, ?_⟩
        apply subslice_eq_of_forall_getElem? hi (by simp [wmTemplate]; omega)
        intro t ht
        rw [Nat.zero_add, getElem?_wmTemplate (by omega)]
        cases t with
        | zero => simp
        | succ t' =>
          simp only [List.getElem?_cons_succ]
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate_of_lt (by omega)]
          have hc : k + 1 + (t' + 1) < k ∨ k + 2 ≤ k + 1 + (t' + 1) := Or.inr (by omega)
          simp [hc]
      · by_cases hiend : i + k = n + 2
        · refine ⟨1, by omega, ?_⟩
          apply subslice_eq_of_forall_getElem? hi (by simp [wmTemplate]; omega)
          intro t ht
          rw [getElem?_wmTemplate (by omega)]
          have hipos : i + t = (i + t - 1) + 1 := by omega
          rw [hipos, List.getElem?_cons_succ]
          by_cases hlast : t + 1 = k
          · have hidx : i + t - 1 = n := by omega
            rw [hidx, List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
            have hc : ¬ (1 + t < k ∨ k + 2 ≤ 1 + t) := by omega
            simp [hc]
          · rw [List.getElem?_append_left (by simp; omega),
              List.getElem?_replicate_of_lt (by omega)]
            have hc : 1 + t < k ∨ k + 2 ≤ 1 + t := Or.inl (by omega)
            simp [hc]
        · refine ⟨0, by omega, ?_⟩
          apply subslice_eq_of_forall_getElem? hi (by simp [wmTemplate])
          intro t ht
          rw [Nat.zero_add, getElem?_wmTemplate (by omega)]
          have hipos : i + t = (i + t - 1) + 1 := by omega
          rw [hipos, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate_of_lt (by omega)]
          simp [ht]
  | n :: n' :: ns', hns, i, hi => by
      have hkn : k ≤ n := hns n (List.mem_cons_self ..)
      have hkn' : k ≤ n' := hns n' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      let B1 : List Bool := false :: (List.replicate n true ++ [false])
      have hB1_len : B1.length = n + 2 := by dsimp only [B1]; simp
      have htot_len : (blockConcat (n :: n' :: ns')).length =
          (n + 2) + (blockConcat (n' :: ns')).length := by
        change (B1 ++ blockConcat (n' :: ns')).length = _
        rw [List.length_append, hB1_len]
      by_cases hleft : i + k ≤ n + 2
      · have h1_len : i + k ≤ (blockConcat [n]).length := by
          simp only [blockConcat, List.append_nil]; rw [hB1_len]; exact hleft
        rcases subslice_blockConcat_mem_wmTemplate hk1 [n]
            (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hkn) i h1_len with
          ⟨s, hs, hseq⟩
        refine ⟨s, hs, ?_⟩
        rw [← hseq]
        apply subslice_eq_of_forall_getElem? hi h1_len
        intro t ht
        change (B1 ++ blockConcat (n' :: ns'))[i + t]? = (B1 ++ [])[i + t]?
        rw [List.append_nil, List.getElem?_append_left (by rw [hB1_len]; omega)]
      · by_cases hright : n + 2 ≤ i
        · have h2_len : i - (n + 2) + k ≤ (blockConcat (n' :: ns')).length := by omega
          rcases subslice_blockConcat_mem_wmTemplate hk1 (n' :: ns')
              (fun x hx => hns x (List.mem_cons_of_mem _ hx)) (i - (n + 2)) h2_len with
            ⟨s, hs, hseq⟩
          refine ⟨s, hs, ?_⟩
          rw [← hseq]
          apply subslice_eq_of_forall_getElem? hi h2_len
          intro t ht
          change (B1 ++ blockConcat (n' :: ns'))[i + t]? = _
          rw [List.getElem?_append_right (by rw [hB1_len]; omega), hB1_len]
          have hidx : i + t - (n + 2) = i - (n + 2) + t := by omega
          rw [hidx]
        · let s := k + i - (n + 1)
          refine ⟨s, by dsimp only [s]; omega, ?_⟩
          apply subslice_eq_of_forall_getElem? hi (by simp [wmTemplate]; dsimp only [s]; omega)
          intro t ht
          rw [getElem?_wmTemplate (by dsimp only [s]; omega)]
          change (B1 ++ blockConcat (n' :: ns'))[i + t]? = _
          by_cases hlt1 : i + t < n + 1
          · rw [List.getElem?_append_left (by rw [hB1_len]; omega)]
            have hipos : i + t = (i + t - 1) + 1 := by omega
            dsimp only [B1]
            rw [hipos, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega),
              List.getElem?_replicate_of_lt (by omega)]
            have hc : s + t < k ∨ k + 2 ≤ s + t := Or.inl (by dsimp only [s]; omega)
            simp [hc]
          · by_cases heq1 : i + t = n + 1
            · rw [heq1, List.getElem?_append_left (by rw [hB1_len]; omega)]
              dsimp only [B1]
              rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp),
                List.length_replicate, Nat.sub_self]
              have hc : ¬ (s + t < k ∨ k + 2 ≤ s + t) := by dsimp only [s]; omega
              simp [hc]
            · rw [List.getElem?_append_right (by rw [hB1_len]; omega), hB1_len]
              by_cases heq2 : i + t = n + 2
              · have h0 : i + t - (n + 2) = 0 := by omega
                rw [h0]
                simp only [blockConcat, List.cons_append, List.getElem?_cons_zero]
                have hc : ¬ (s + t < k ∨ k + 2 ≤ s + t) := by dsimp only [s]; omega
                simp [hc]
              · have hrest_len : n' + 2 ≤ (blockConcat (n' :: ns')).length := by
                  simp [blockConcat]
                have hpos2 : i + t - (n + 2) = (i + t - (n + 3)) + 1 := by omega
                rw [hpos2]
                simp only [blockConcat, List.cons_append, List.getElem?_cons_succ]
                rw [List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_left (by simp; omega),
                  List.getElem?_replicate_of_lt (by omega)]
                have hc : s + t < k ∨ k + 2 ≤ s + t := Or.inr (by dsimp only [s]; omega)
                simp [hc]

/-- Elementary exponential growth bound `r + 1 ≤ 2 ^ r` for every `r : ℕ`. -/
private theorem add_one_le_two_pow (r : ℕ) : r + 1 ≤ 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    omega

/-- Smallest exponent `r₀` such that `k ≤ 2 ^ r₀` (`0` for `k ≤ 1`, bounded above by `k - 1`). -/
def dyadicCeilLog (k : ℕ) : ℕ :=
  if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1

/-- Key two-sided bounds on `r₀ = dyadicCeilLog k` for `k ≥ 2`:
`k ≤ 2 ^ r₀`, `2 ^ r₀ ≤ 2 * k - 2`, and `r₀ ≤ k - 1`. -/
theorem dyadicCeilLog_spec {k : ℕ} (hk : 2 ≤ k) :
    let r₀ := dyadicCeilLog k
    k ≤ 2 ^ r₀ ∧ 2 ^ r₀ ≤ 2 * k - 2 ∧ r₀ ≤ k - 1 := by
  dsimp only [dyadicCeilLog]
  have hnot : ¬ k ≤ 1 := by omega
  simp only [hnot, ↓reduceIte]
  set L := Nat.log 2 (k - 1)
  have hlt : k - 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k - 1)
  have hle : 2 ^ L ≤ k - 1 := Nat.pow_log_le_self 2 (by omega)
  have hL_le : L + 1 ≤ 2 ^ L := add_one_le_two_pow L
  have hpow2 : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
  exact ⟨by omega, by omega, by omega⟩

/-- **Universal Linear Substring Count `|Sub_k(W_m)| ≤ 5 * k` (`wmWord_subwordCount_le_five_mul`):**
For every `m : ℕ` and every `k ≥ 1`, `subwordCount (wmWord m) k ≤ 5 * k`. -/
theorem wmWord_subwordCount_le_five_mul (m k : ℕ) :
    subwordCount (wmWord m) k ≤ 5 * k := by
  by_cases hk0 : k = 0 ∨ (wmWord m).length < k
  · unfold subwordCount subwordsOfLen
    simp only [hk0, ↓reduceIte, Finset.card_empty, Nat.zero_le]
  · have hk1 : 1 ≤ k := by omega
    have hkT : k ≤ (wmWord m).length := by omega
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      have hbool : subwordsOfLen (wmWord m) 1 ⊆ {[false], [true]} := by
        intro u hu
        rcases (mem_subwordsOfLen_iff le_rfl hkT u).mp hu with ⟨i, hi, rfl⟩
        have hlen1 : (subslice (wmWord m) i 1).length = 1 := length_subslice_of_add_le hi
        rcases List.length_eq_one_iff.mp hlen1 with ⟨b, hb⟩
        rw [hb]
        cases b <;> simp
      calc subwordCount (wmWord m) 1
          ≤ ({[false], [true]} : Finset (List Bool)).card := Finset.card_le_card hbool
        _ ≤ 5 * 1 := by decide
    · have hk2 : 2 ≤ k := by omega
      set r₀ := dyadicCeilLog k
      obtain ⟨hk_le_pow, hpow_le, hr₀_le⟩ := dyadicCeilLog_spec hk2
      have hlen_r₀ : (wmWord r₀).length ≤ 4 * k - 5 := by
        have hl := length_wmWord_add_one r₀
        change (wmWord r₀).length + 1 = 2 ^ r₀ + 2 * r₀ at hl
        change k ≤ 2 ^ r₀ at hk_le_pow
        change 2 ^ r₀ ≤ 2 * k - 2 at hpow_le
        change r₀ ≤ k - 1 at hr₀_le
        omega
      by_cases hmr : m ≤ r₀
      · unfold subwordCount subwordsOfLen
        simp only [hk0, ↓reduceIte]
        have hmlen : (wmWord m).length ≤ (wmWord r₀).length := (wmWord_isPrefix hmr).length_le
        calc ((Finset.range ((wmWord m).length + 1 - k)).image _).card
            ≤ (Finset.range ((wmWord m).length + 1 - k)).card := Finset.card_image_le
          _ = (wmWord m).length + 1 - k := Finset.card_range _
          _ ≤ 5 * k := by omega
      · have hr₀_le_m : r₀ ≤ m := by omega
        let earlySet := (Finset.range (wmWord r₀).length).image (fun i => subslice (wmWord m) i k)
        let templSet := (Finset.range (k + 3)).image (fun s => subslice (wmTemplate k) s k)
        have hsub : subwordsOfLen (wmWord m) k ⊆ earlySet ∪ templSet := by
          intro u hu
          rcases (mem_subwordsOfLen_iff hk1 hkT u).mp hu with ⟨i, hi, rfl⟩
          by_cases hearly : i < (wmWord r₀).length
          · exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hearly, rfl⟩)
          · apply Finset.mem_union_right
            have hsplit := wmWord_eq_append_wmTail hr₀_le_m
            have htail_slice : subslice (wmWord m) i k =
                subslice (wmTail r₀ m) (i - (wmWord r₀).length) k := by
              have hlen_tail : i - (wmWord r₀).length + k ≤ (wmTail r₀ m).length := by
                have hl := congrArg List.length hsplit
                rw [List.length_append] at hl; omega
              apply subslice_eq_of_forall_getElem? hi hlen_tail
              intro t ht
              conv_lhs => rw [hsplit]
              rw [List.getElem?_append_right (by omega)]
              have hidx : i + t - (wmWord r₀).length = i - (wmWord r₀).length + t := by omega
              rw [hidx]
            rw [htail_slice, wmTail_eq_blockConcat]
            have hns : ∀ n ∈ (List.range (m - r₀)).map (fun d => 2 ^ (r₀ + d)), k ≤ n := by
              intro n hn
              rcases List.mem_map.mp hn with ⟨d, _, rfl⟩
              exact hk_le_pow.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right r₀ d))
            have htail_len : i - (wmWord r₀).length + k ≤
                (blockConcat ((List.range (m - r₀)).map (fun d => 2 ^ (r₀ + d)))).length := by
              rw [← wmTail_eq_blockConcat]
              have hl := congrArg List.length hsplit
              rw [List.length_append] at hl; omega
            rcases subslice_blockConcat_mem_wmTemplate hk1 _ hns _ htail_len with
              ⟨s, hs, hseq⟩
            rw [hseq]
            exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by omega), rfl⟩
        calc subwordCount (wmWord m) k
            ≤ (earlySet ∪ templSet).card := Finset.card_le_card hsub
          _ ≤ earlySet.card + templSet.card := Finset.card_union_le _ _
          _ ≤ (wmWord r₀).length + (k + 3) := by
              have h1 : earlySet.card ≤ (Finset.range (wmWord r₀).length).card :=
                Finset.card_image_le
              have h2 : templSet.card ≤ (Finset.range (k + 3)).card := Finset.card_image_le
              rw [Finset.card_range] at h1 h2
              omega
          _ ≤ 5 * k := by omega

/-- **Uniform Constant Upper Bound `δ(W_m) ≤ 5` (`wmWord_delta_le_five`):**
For every `m : ℕ`, `deltaRat (wmWord m) ≤ 5`. -/
theorem wmWord_delta_le_five (m : ℕ) : deltaRat (wmWord m) ≤ 5 := by
  rw [deltaRat_le_iff _ (by norm_num : (0 : ℚ) ≤ 5)]
  intro k hk1 _
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk1
  rw [div_le_iff₀ hk_pos]
  exact_mod_cast wmWord_subwordCount_le_five_mul m k

/-- Concrete `decide` verification of exact `δ(W_m)` and `γ(W_m)` on `W_1, W_2, W_3, W_4, W_5`,
highlighting the exact `13 / 6` rational plateau attained at `k = 6` (`|Sub_6(W_4)| = 13`) for
`m ≥ 4`. -/
theorem wmWord_concrete_witnesses :
    deltaRat (wmWord 1) = 2 ∧ minAttractorSize (wmWord 1) = 2 ∧
    deltaRat (wmWord 2) = 2 ∧ minAttractorSize (wmWord 2) = 2 ∧
    deltaRat (wmWord 3) = 2 ∧ minAttractorSize (wmWord 3) = 3 ∧
    subwordCount (wmWord 4) 6 = 13 ∧
    deltaRat (wmWord 4) = 13 / 6 ∧
    deltaRat (wmWord 5) = 13 / 6 := by
  have hg1 : minAttractorSize (wmWord 1) = 2 := by
    apply minAttractorSize_eq_of_attractor_and_ge (Γ := {0, 1})
    · rw [← checkStringAttractorBool_eq_true_iff]; decide
    · decide
    · have hcard : (wmWord 1).toFinset.card = 2 := by decide
      rw [← hcard]; exact alphabetCard_le_minAttractorSize (wmWord 1)
  have hg2 : minAttractorSize (wmWord 2) = 2 := by
    apply minAttractorSize_eq_of_attractor_and_ge (Γ := {2, 4})
    · rw [← checkStringAttractorBool_eq_true_iff]; decide
    · decide
    · have hcard : (wmWord 2).toFinset.card = 2 := by decide
      rw [← hcard]; exact alphabetCard_le_minAttractorSize (wmWord 2)
  have hg3 : minAttractorSize (wmWord 3) = 3 := by
    apply minAttractorSize_eq_of_attractor_and_ge (Γ := {0, 6, 9})
    · rw [← checkStringAttractorBool_eq_true_iff]; decide
    · decide
    · exact wmWord_gamma_ge 3
  have hd1 : deltaRat (wmWord 1) = 2 := by
    simpa using deltaRat_eq_of_checkDeltaEqBool (T := wmWord 1) (p := 2) (q := 1) (k₀ := 1)
      (by decide)
  have hd2 : deltaRat (wmWord 2) = 2 := by
    simpa using deltaRat_eq_of_checkDeltaEqBool (T := wmWord 2) (p := 2) (q := 1) (k₀ := 1)
      (by decide)
  have hd3 : deltaRat (wmWord 3) = 2 := by
    simpa using deltaRat_eq_of_checkDeltaEqBool (T := wmWord 3) (p := 2) (q := 1) (k₀ := 1)
      (by decide)
  exact ⟨hd1, hg1, hd2, hg2, hd3, hg3,
    by rw [subwordCount_eq_subwordCountFast]; decide,
    deltaRat_eq_of_checkDeltaEqBool (T := wmWord 4) (p := 13) (q := 6) (k₀ := 6) (by decide),
    deltaRat_eq_of_checkDeltaEqBool (T := wmWord 5) (p := 13) (q := 6) (k₀ := 6) (by decide)⟩

/-- For every `m ≥ 4`, `(13 : ℚ) / 6 ≤ deltaRat (wmWord m) ≤ 5`. -/
theorem wmWord_delta_between_thirteen_sixths_and_five {m : ℕ} (hm : 4 ≤ m) :
    (13 : ℚ) / 6 ≤ deltaRat (wmWord m) ∧ deltaRat (wmWord m) ≤ 5 := by
  refine ⟨?_, wmWord_delta_le_five m⟩
  calc (13 : ℚ) / 6 = deltaRat (wmWord 4) := wmWord_concrete_witnesses.2.2.2.2.2.2.2.1.symm
    _ ≤ deltaRat (wmWord m) := deltaRat_mono_of_isInfix (wmWord_isPrefix hm).isInfix

/-- **Flagship Separation Theorem — `γ(W_m) / δ(W_m) = Ω(log |W_m|)`
(`knp23_wm_gamma_over_delta_log_separation`):**
For every `m ≥ 1`, the binary word `W_m = wmWord m` is nonempty, satisfies
`1 ≤ δ(W_m) ≤ 5`, `m ≤ γ(W_m)`, `(wmWord m).length < 2 ^ (m + 2)`, and
`(m : ℚ) / 5 ≤ (minAttractorSize (wmWord m) : ℚ) / deltaRat (wmWord m)`. -/
theorem knp23_wm_gamma_over_delta_log_separation {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ deltaRat (wmWord m) ∧
    deltaRat (wmWord m) ≤ 5 ∧
    m ≤ minAttractorSize (wmWord m) ∧
    (wmWord m).length < 2 ^ (m + 2) ∧
    (m : ℚ) / 5 ≤ (minAttractorSize (wmWord m) : ℚ) / deltaRat (wmWord m) := by
  have hlen_pos : 0 < (wmWord m).length := by
    have hl := length_wmWord_add_one m
    have hp : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  have hd1 : (1 : ℚ) ≤ deltaRat (wmWord m) :=
    one_le_deltaRat_of_ne_nil (List.length_pos_iff.mp hlen_pos)
  have hd5 : deltaRat (wmWord m) ≤ 5 := wmWord_delta_le_five m
  have hgam : m ≤ minAttractorSize (wmWord m) := wmWord_gamma_ge m
  have hlen_lt : (wmWord m).length < 2 ^ (m + 2) := by
    have hl := length_wmWord_add_one m
    have hm_pow : m + 1 ≤ 2 ^ m := add_one_le_two_pow m
    have hp4 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
    omega
  have hd_pos : 0 < deltaRat (wmWord m) := by linarith
  have hratio : (m : ℚ) / 5 ≤ (minAttractorSize (wmWord m) : ℚ) / deltaRat (wmWord m) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 5) hd_pos]
    have hm_nonneg : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    have hgam_q : (m : ℚ) ≤ (minAttractorSize (wmWord m) : ℚ) := by exact_mod_cast hgam
    nlinarith
  exact ⟨hd1, hd5, hgam, hlen_lt, hratio⟩

/-! ## Section 4: Thue–Morse Constant-Attractor Guard (`γ(T_4) = γ(T_5) = 4`) -/

/-- Explicit 4-element string attractor `{1, 5, 7, 11}` for `T_4 = tmWord 4` (length `16`). -/
theorem tmWord4_has_attractor_four :
    IsStringAttractor (tmWord 4) ({1, 5, 7, 11} : Finset ℕ) := by
  rw [← checkStringAttractorBool_eq_true_iff]
  decide

/-- Explicit 4-element string attractor `{7, 11, 15, 23}` for `T_5 = tmWord 5` (length `32`). -/
theorem tmWord5_has_attractor_four :
    IsStringAttractor (tmWord 5) ({7, 11, 15, 23} : Finset ℕ) := by
  rw [← checkStringAttractorBool_eq_true_iff]
  decide

/-- Helper: if every occurrence of `substringInclusive T i j` lies inside a position set `S`, then
every string attractor `Γ` of `T` intersects `S`. -/
private theorem attractor_hits_occurrence_union {α : Type*} [DecidableEq α]
    {T : List α} {Γ : Finset ℕ} (hΓ : IsStringAttractor T Γ)
    {i j : ℕ} (hij : i ≤ j) (hj : j < T.length)
    (S : Finset ℕ)
    (hocc : decide (∀ i' < T.length + 1 - (j + 1 - i),
      substringInclusive T i' (i' + (j + 1 - i) - 1) = substringInclusive T i j →
      ∀ x, i' ≤ x → x ≤ i' + (j + 1 - i) - 1 → x ∈ S) = true) :
    ∃ x ∈ Γ, x ∈ S := by
  have hdec := of_decide_eq_true hocc
  rcases hΓ.2 i j hij hj with ⟨i', j', hij', hj', hmatch, x, hxΓ, hix, hxj⟩
  have hlen_eq : j' + 1 - i' = j + 1 - i := by
    have hl := congrArg List.length hmatch
    rw [length_substringInclusive hij' hj', length_substringInclusive hij hj] at hl
    exact hl
  have hj'_eq : j' = i' + (j + 1 - i) - 1 := by omega
  subst hj'_eq
  exact ⟨x, hxΓ, hdec i' (by omega) hmatch x hix hxj⟩

/-- Every string attractor of `T_4 = tmWord 4` has size at least `4` (`γ(T_4) ≥ 4`). -/
theorem tmWord4_gamma_ge_four : 4 ≤ minAttractorSize (tmWord 4) := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_isStringAttractor_card_eq_minAttractorSize (tmWord 4)
  rw [← hcard]
  have hlen4 : (tmWord 4).length = 16 := by simp [tmWord_length]
  obtain ⟨x1, hx1Γ, hx1S⟩ := attractor_hits_occurrence_union hΓ (i := 1) (j := 4)
    (by omega) (by rw [hlen4]; omega) {1, 2, 3, 4} (by decide)
  obtain ⟨x2, hx2Γ, hx2S⟩ := attractor_hits_occurrence_union hΓ (i := 3) (j := 6)
    (by omega) (by rw [hlen4]; omega) {3, 4, 5, 6} (by decide)
  obtain ⟨x3, hx3Γ, hx3S⟩ := attractor_hits_occurrence_union hΓ (i := 5) (j := 8)
    (by omega) (by rw [hlen4]; omega) {5, 6, 7, 8} (by decide)
  obtain ⟨x4, hx4Γ, hx4S⟩ := attractor_hits_occurrence_union hΓ (i := 7) (j := 10)
    (by omega) (by rw [hlen4]; omega) {7, 8, 9, 10} (by decide)
  obtain ⟨x5, hx5Γ, hx5S⟩ := attractor_hits_occurrence_union hΓ (i := 9) (j := 12)
    (by omega) (by rw [hlen4]; omega) {9, 10, 11, 12} (by decide)
  obtain ⟨x6, hx6Γ, hx6S⟩ := attractor_hits_occurrence_union hΓ (i := 11) (j := 14)
    (by omega) (by rw [hlen4]; omega) {11, 12, 13, 14} (by decide)
  obtain ⟨x7, hx7Γ, hx7S⟩ := attractor_hits_occurrence_union hΓ (i := 5) (j := 6)
    (by omega) (by rw [hlen4]; omega) {5, 6, 9, 10} (by decide)
  have hsub : ({x1, x4, x6} : Finset ℕ) ⊆ Γ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hb1 : 1 ≤ x1 ∧ x1 ≤ 4 := by simp at hx1S; omega
  have hb4 : 7 ≤ x4 ∧ x4 ≤ 10 := by simp at hx4S; omega
  have hb6 : 11 ≤ x6 ∧ x6 ≤ 14 := by simp at hx6S; omega
  have hcard3 : ({x1, x4, x6} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  by_contra hlt4
  have hle3 : Γ.card ≤ 3 := by omega
  have hΓ_eq : Γ = {x1, x4, x6} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rw [hΓ_eq] at hx2Γ hx3Γ hx5Γ hx7Γ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx2Γ hx3Γ hx5Γ hx7Γ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx2S hx3S hx5S hx7S
  omega

/-- Every string attractor of `T_5 = tmWord 5` has size at least `4` (`γ(T_5) ≥ 4`). -/
theorem tmWord5_gamma_ge_four : 4 ≤ minAttractorSize (tmWord 5) := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_isStringAttractor_card_eq_minAttractorSize (tmWord 5)
  rw [← hcard]
  have hlen5 : (tmWord 5).length = 32 := by simp [tmWord_length]
  obtain ⟨y1, hy1Γ, hy1S⟩ := attractor_hits_occurrence_union hΓ (i := 3) (j := 8)
    (by omega) (by rw [hlen5]; omega) {3, 4, 5, 6, 7, 8} (by decide)
  obtain ⟨y2, hy2Γ, hy2S⟩ := attractor_hits_occurrence_union hΓ (i := 11) (j := 16)
    (by omega) (by rw [hlen5]; omega) {11, 12, 13, 14, 15, 16} (by decide)
  obtain ⟨y3, hy3Γ, hy3S⟩ := attractor_hits_occurrence_union hΓ (i := 23) (j := 28)
    (by omega) (by rw [hlen5]; omega) {23, 24, 25, 26, 27, 28} (by decide)
  obtain ⟨y4, hy4Γ, hy4S⟩ := attractor_hits_occurrence_union hΓ (i := 15) (j := 20)
    (by omega) (by rw [hlen5]; omega) {15, 16, 17, 18, 19, 20} (by decide)
  obtain ⟨y5, hy5Γ, hy5S⟩ := attractor_hits_occurrence_union hΓ (i := 19) (j := 24)
    (by omega) (by rw [hlen5]; omega) {19, 20, 21, 22, 23, 24} (by decide)
  obtain ⟨y6, hy6Γ, hy6S⟩ := attractor_hits_occurrence_union hΓ (i := 9) (j := 12)
    (by omega) (by rw [hlen5]; omega) {9, 10, 11, 12, 17, 18, 19, 20} (by decide)
  have hsub : ({y1, y2, y3} : Finset ℕ) ⊆ Γ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hb1 : 3 ≤ y1 ∧ y1 ≤ 8 := by simp at hy1S; omega
  have hb2 : 11 ≤ y2 ∧ y2 ≤ 16 := by simp at hy2S; omega
  have hb3 : 23 ≤ y3 ∧ y3 ≤ 28 := by simp at hy3S; omega
  have hcard3 : ({y1, y2, y3} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  by_contra hlt4
  have hle3 : Γ.card ≤ 3 := by omega
  have hΓ_eq : Γ = {y1, y2, y3} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rw [hΓ_eq] at hy4Γ hy5Γ hy6Γ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy4Γ hy5Γ hy6Γ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy4S hy5S hy6S
  omega

/-- **Thue–Morse Constant-Attractor Guard (`thue_morse_gamma_four_guard`):**
On the overlap-free Thue–Morse words `tmWord 4` (length `16`) and `tmWord 5` (length `32`),
`minAttractorSize (tmWord 4) = 4` and `minAttractorSize (tmWord 5) = 4` (`γ(T_4) = γ(T_5) = 4`),
together with exact `δ(T_4) = 5 / 2` and `δ(T_5) = 20 / 7` and overlap-freeness from
`PNP.FW65ThueMorseAndAvoidabilityTheorem`. -/
theorem thue_morse_gamma_four_guard :
    minAttractorSize (tmWord 4) = 4 ∧
    minAttractorSize (tmWord 5) = 4 ∧
    deltaRat (tmWord 4) = 5 / 2 ∧
    deltaRat (tmWord 5) = 20 / 7 ∧
    ¬ HasOverlap (tmWord 4) ∧
    ¬ HasOverlap (tmWord 5) := by
  have h4 : minAttractorSize (tmWord 4) = 4 :=
    minAttractorSize_eq_of_attractor_and_ge tmWord4_has_attractor_four (by decide)
      tmWord4_gamma_ge_four
  have h5 : minAttractorSize (tmWord 5) = 4 :=
    minAttractorSize_eq_of_attractor_and_ge tmWord5_has_attractor_four (by decide)
      tmWord5_gamma_ge_four
  exact ⟨h4, h5,
    deltaRat_eq_of_checkDeltaEqBool (T := tmWord 4) (p := 5) (q := 2) (k₀ := 4) (by decide),
    deltaRat_eq_of_checkDeltaEqBool (T := tmWord 5) (p := 20) (q := 7) (k₀ := 7) (by decide),
    (fw65_thue_morse_overlap_free 4).1,
    (fw65_thue_morse_overlap_free 5).1⟩

/-! ## Section 6: Sentinel-Separated Block Strings and Proper-Interval Sum Utilities -/

/-- Interleave a list of blocks `bs` with strictly increasing unique sentinels
`base, base + 1, ..., base + bs.length`. -/
def joinWithSentinels (base : ℕ) : List (List ℕ) → List ℕ
  | [] => [base]
  | b :: bs => base :: (b ++ joinWithSentinels (base + 1) bs)

/-- Exact length of `joinWithSentinels base bs`. -/
theorem length_joinWithSentinels (base : ℕ) (bs : List (List ℕ)) :
    (joinWithSentinels base bs).length = (bs.map List.length).sum + bs.length + 1 := by
  induction bs generalizing base with
  | nil => simp [joinWithSentinels]
  | cons b bs ih =>
    simp only [joinWithSentinels, List.length_cons, List.length_append, ih (base + 1),
      List.map_cons, List.sum_cons]
    omega

/-- Helper: every character in `joinWithSentinels base bs` is `< base + bs.length + 1` whenever
all block characters are `< base`. -/
theorem mem_joinWithSentinels_lt (base : ℕ) (bs : List (List ℕ))
    (hlt : ∀ b ∈ bs, ∀ a ∈ b, a < base) :
    ∀ a ∈ joinWithSentinels base bs, a < base + bs.length + 1 := by
  induction bs generalizing base with
  | nil => intro a ha; simp [joinWithSentinels] at ha; omega
  | cons b bs ih =>
    intro a ha
    simp only [joinWithSentinels, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | hb | htail
    · simp; omega
    · have := hlt b List.mem_cons_self a hb; simp; omega
    · have h1 := ih (base + 1) (fun b' hb' x hx => by
        have := hlt b' (List.mem_cons_of_mem _ hb') x hx; omega) a htail
      simp; omega

/-- Helper: count of any sentinel `base + r` (`r ≤ bs.length`) in `joinWithSentinels base bs` is
exactly `1` whenever all block characters are `< base`. -/
theorem count_sent_joinWithSentinels (base : ℕ) (bs : List (List ℕ))
    (hlt : ∀ b ∈ bs, ∀ a ∈ b, a < base) :
    (∀ r ≤ bs.length, (joinWithSentinels base bs).count (base + r) = 1) ∧
    (∀ a, base + bs.length + 1 ≤ a → (joinWithSentinels base bs).count a = 0) := by
  induction bs generalizing base with
  | nil =>
    constructor
    · intro r hr
      simp only [List.length_nil, Nat.le_zero] at hr; subst hr
      simp [joinWithSentinels]
    · intro a ha
      rw [List.count_eq_zero]; simp only [joinWithSentinels, List.mem_singleton]; omega
  | cons b bs ih =>
    have hlt' : ∀ b' ∈ bs, ∀ a ∈ b', a < base + 1 := fun b' hb' a ha => by
      have := hlt b' (List.mem_cons_of_mem _ hb') a ha; omega
    have hb_cnt : ∀ a, base ≤ a → b.count a = 0 := fun a ha =>
      List.count_eq_zero.mpr fun hmem => by have := hlt b List.mem_cons_self a hmem; omega
    rcases ih (base + 1) hlt' with ⟨ih1, _⟩
    constructor
    · intro r hr
      simp only [joinWithSentinels, List.count_cons, List.count_append]
      rw [hb_cnt (base + r) (by omega)]
      cases r with
      | zero =>
        have hno : ∀ (L : List (List ℕ)) (c : ℕ), base < c →
            (∀ b' ∈ L, ∀ a ∈ b', a < base) → base ∉ joinWithSentinels c L := by
          intro L; induction L with
          | nil => intro c hc _; simp [joinWithSentinels]; omega
          | cons x xs ihL =>
            intro c hc hLx
            simp only [joinWithSentinels, List.mem_cons, List.mem_append, not_or]
            exact ⟨by omega, fun h => by have := hLx x List.mem_cons_self base h; omega,
              ihL (c + 1) (by omega) (fun b' hb' => hLx b' (List.mem_cons_of_mem _ hb'))⟩
        have hnot : base ∉ joinWithSentinels (base + 1) bs :=
          hno bs (base + 1) (by omega) (fun b' hb' => hlt b' (List.mem_cons_of_mem _ hb'))
        simp [List.count_eq_zero.mpr hnot]
      | succ r' =>
        have hne : (base == base + (r' + 1)) = false := by simp
        have hEq : base + (r' + 1) = (base + 1) + r' := by omega
        rw [hne, hEq, ih1 r' (by simp at hr; omega)]; simp
    · intro a ha
      rw [List.count_eq_zero]
      intro hmem
      have hlt_a := mem_joinWithSentinels_lt base (b :: bs) hlt a hmem
      rw [List.length_cons] at hlt_a ha; omega

/-- Any nonempty sentinel-free infix of `joinWithSentinels base bs` must be an infix of some single
block `b ∈ bs`. -/
theorem infix_block_of_no_sent (base : ℕ) (bs : List (List ℕ))
    (hlt : ∀ b ∈ bs, ∀ a ∈ b, a < base)
    {u : List ℕ} (hne : u ≠ []) (hu : ∀ a ∈ u, a < base)
    (hinf : u <:+: joinWithSentinels base bs) :
    ∃ i : Fin bs.length, u <:+: bs[i.1] := by
  induction bs generalizing base with
  | nil =>
    rcases hinf with ⟨x, y, hxy⟩
    have hlen := congrArg List.length hxy
    simp only [joinWithSentinels, List.length_append, List.length_singleton] at hlen
    have hu_len : 1 ≤ u.length := List.length_pos_of_ne_nil hne
    have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; subst hy; simp only [List.nil_append, List.append_nil] at hxy
    have := hu base (by rw [hxy]; exact List.mem_singleton_self _); omega
  | cons b bs ih =>
    rcases hinf with ⟨x, y, hxy⟩
    cases x with
    | nil =>
      cases u with
      | nil => exact (hne rfl).elim
      | cons a u' =>
        simp only [joinWithSentinels, List.nil_append, List.cons_append, List.cons.injEq] at hxy
        have := hu a List.mem_cons_self; omega
    | cons x0 xs =>
      simp only [joinWithSentinels, List.cons_append, List.cons.injEq] at hxy
      rcases hxy with ⟨_, hrest⟩
      by_cases hle : xs.length + u.length ≤ b.length
      · refine ⟨⟨0, by simp⟩, b.take xs.length, b.drop (xs.length + u.length), ?_⟩
        have hu_eq : u = (b.drop xs.length).take u.length := by
          have h1 := congrArg (fun L => (L.drop xs.length).take u.length) hrest
          simp only [List.append_assoc, List.drop_left, List.take_left] at h1
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)] at h1
          exact h1
        calc b.take xs.length ++ u ++ b.drop (xs.length + u.length)
            = b.take xs.length ++ ((b.drop xs.length).take u.length ++ (b.drop xs.length).drop u.length) := by
              rw [List.append_assoc, ← hu_eq, List.drop_drop]
          _ = b.take xs.length ++ b.drop xs.length := by rw [List.take_append_drop]
          _ = b := List.take_append_drop xs.length b
      · by_cases hge : b.length ≤ xs.length
        · have hinf' : u <:+: joinWithSentinels (base + 1) bs := by
            refine ⟨xs.drop b.length, y, ?_⟩
            have h1 := congrArg (List.drop b.length) hrest
            rw [List.drop_left, List.append_assoc, List.drop_append_of_le_length hge] at h1
            simpa [List.append_assoc] using h1
          have hlt' : ∀ b' ∈ bs, ∀ a ∈ b', a < base + 1 := fun b' hb' a ha => by
            have := hlt b' (List.mem_cons_of_mem _ hb') a ha; omega
          rcases ih (base + 1) hlt' (fun a ha => by have := hu a ha; omega) hinf' with ⟨i, hi⟩
          exact ⟨⟨i.1 + 1, by simp⟩, hi⟩
        · have hidx : b.length - xs.length < u.length := by omega
          have hget1 := congrArg (fun L => L[b.length]?) hrest
          have hposL : (xs ++ u ++ y)[b.length]? = some (u[b.length - xs.length]'hidx) := by
            rw [List.append_assoc, List.getElem?_append_right (by omega),
              List.getElem?_append_left (by omega), List.getElem?_eq_getElem hidx]
          have hposR : (b ++ joinWithSentinels (base + 1) bs)[b.length]? = some (base + 1) := by
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
            cases bs <;> simp [joinWithSentinels]
          rw [hposL, hposR, Option.some.injEq] at hget1
          have := hu (u[b.length - xs.length]'hidx) (List.getElem_mem hidx); omega

/-- Any nonempty sentinel-free word `u` occurring twice disjointly in `joinWithSentinels base bs`
(where every block is `Nodup` and `< base`) must occur in two **distinct** blocks `i₁ ≠ i₂`. -/
theorem two_occ_distinct_blocks (base : ℕ) (bs : List (List ℕ))
    (hlt : ∀ b ∈ bs, (∀ a ∈ b, a < base) ∧ b.Nodup)
    {u : List ℕ} (hne : u ≠ []) (hu : ∀ a ∈ u, a < base)
    {x y z : List ℕ} (heq : x ++ u ++ y ++ u ++ z = joinWithSentinels base bs) :
    ∃ i₁ i₂ : Fin bs.length, i₁ ≠ i₂ ∧ u <:+: bs[i₁.1] ∧ u <:+: bs[i₂.1] := by
  induction bs generalizing base x with
  | nil =>
    have hinf : u <:+: joinWithSentinels base [] := ⟨x, y ++ u ++ z, by simpa [List.append_assoc] using heq⟩
    rcases infix_block_of_no_sent base [] (fun _ h => absurd h List.not_mem_nil) hne hu hinf with ⟨i, _⟩
    exact absurd i.2 (by simp)
  | cons b bs ih =>
    cases x with
    | nil =>
      cases u with
      | nil => exact (hne rfl).elim
      | cons a u' =>
        simp only [joinWithSentinels, List.nil_append, List.cons_append, List.cons.injEq] at heq
        have := hu a List.mem_cons_self; omega
    | cons x0 xs =>
      simp only [joinWithSentinels, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨_, hrest⟩
      have hb_nodup : b.Nodup := (hlt b List.mem_cons_self).2
      have hlt' : ∀ b' ∈ bs, (∀ a ∈ b', a < base + 1) ∧ b'.Nodup := fun b' hb' =>
        ⟨fun a ha => by have := (hlt b' (List.mem_cons_of_mem _ hb')).1 a ha; omega,
         (hlt b' (List.mem_cons_of_mem _ hb')).2⟩
      have hsentR : (b ++ joinWithSentinels (base + 1) bs)[b.length]? = some (base + 1) := by
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; cases bs <;> simp [joinWithSentinels]
      by_cases h1 : xs.length + u.length ≤ b.length
      · have hu_in_b : u <:+: b := by
          refine ⟨b.take xs.length, b.drop (xs.length + u.length), ?_⟩
          have hu_eq : u = (b.drop xs.length).take u.length := by
            have h := congrArg (fun L => (L.drop xs.length).take u.length) hrest
            simp only [List.append_assoc, List.drop_left, List.take_left] at h
            rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by simp; omega)] at h
            exact h
          calc b.take xs.length ++ u ++ b.drop (xs.length + u.length)
              = b.take xs.length ++ ((b.drop xs.length).take u.length ++ (b.drop xs.length).drop u.length) := by
                rw [List.append_assoc, ← hu_eq, List.drop_drop]
            _ = b.take xs.length ++ b.drop xs.length := by rw [List.take_append_drop]
            _ = b := List.take_append_drop xs.length b
        have hnot2 : ¬ (xs.length + u.length + y.length + u.length ≤ b.length) := by
          intro h2
          have hu0_pos : 0 < u.length := List.length_pos_of_ne_nil hne
          set a := u[0]'hu0_pos
          have ha1 : b[xs.length]'(by omega) = a := by
            have h := congrArg (fun L => L[xs.length]?) hrest
            rw [List.append_assoc, List.append_assoc, List.append_assoc,
              List.getElem?_append_right (le_refl _), Nat.sub_self,
              List.getElem?_append_left hu0_pos, List.getElem?_eq_getElem hu0_pos,
              List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at h
            exact (Option.some.inj h).symm
          have ha2 : b[xs.length + u.length + y.length]'(by omega) = a := by
            have h := congrArg (fun L => L[xs.length + u.length + y.length]?) hrest
            rw [List.append_assoc (xs ++ u ++ y) u z,
              List.getElem?_append_right (by simp; omega),
              show xs.length + u.length + y.length - (xs ++ u ++ y).length = 0 from by simp; omega,
              List.getElem?_append_left hu0_pos, List.getElem?_eq_getElem hu0_pos,
              List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at h
            exact (Option.some.inj h).symm
          have hne_idx : xs.length ≠ xs.length + u.length + y.length := by omega
          exact hne_idx (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hb_nodup)
            (a₁ := ⟨xs.length, by omega⟩) (a₂ := ⟨xs.length + u.length + y.length, by omega⟩)
            (ha1.trans ha2.symm)))
        have hge2 : b.length ≤ xs.length + u.length + y.length := by
          by_contra hlt2
          have hidx : b.length - (xs.length + u.length + y.length) < u.length := by omega
          have h := congrArg (fun L => L[b.length]?) hrest
          rw [List.append_assoc (xs ++ u ++ y) u z,
            List.getElem?_append_right (by simp; omega),
            show b.length - (xs ++ u ++ y).length = b.length - (xs.length + u.length + y.length) from by
              simp; omega,
            List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx,
            hsentR, Option.some.injEq] at h
          have := hu _ (List.getElem_mem hidx); omega
        have hinf2 : u <:+: joinWithSentinels (base + 1) bs := by
          refine ⟨(xs ++ u ++ y).drop b.length, z, ?_⟩
          have h := congrArg (List.drop b.length) hrest
          rw [List.drop_left, List.append_assoc (xs ++ u ++ y) u z,
            List.drop_append_of_le_length (by simp; omega)] at h
          simpa [List.append_assoc] using h
        rcases infix_block_of_no_sent (base + 1) bs (fun b' hb' => (hlt' b' hb').1) hne
          (fun a ha => by have := hu a ha; omega) hinf2 with ⟨j, hj⟩
        exact ⟨⟨0, by simp⟩, ⟨j.1 + 1, by simp⟩,
          fun h => Nat.succ_ne_zero j.1 (congrArg Fin.val h).symm, hu_in_b, hj⟩
      · have hge1 : b.length ≤ xs.length := by
          by_contra hlt1
          have hidx : b.length - xs.length < u.length := by omega
          have h := congrArg (fun L => L[b.length]?) hrest
          rw [List.append_assoc, List.append_assoc, List.append_assoc,
            List.getElem?_append_right (by omega), List.getElem?_append_left hidx,
            List.getElem?_eq_getElem hidx, hsentR, Option.some.injEq] at h
          have := hu _ (List.getElem_mem hidx); omega
        have heq' : xs.drop b.length ++ u ++ y ++ u ++ z = joinWithSentinels (base + 1) bs := by
          have h := congrArg (List.drop b.length) hrest
          rw [List.drop_left, List.append_assoc, List.append_assoc, List.append_assoc,
            List.drop_append_of_le_length hge1] at h
          simpa [List.append_assoc] using h
        rcases ih (base + 1) hlt' (fun a ha => by have := hu a ha; omega) heq' with
          ⟨i₁, i₂, hne', hi₁, hi₂⟩
        exact ⟨⟨i₁.1 + 1, by simp⟩, ⟨i₂.1 + 1, by simp⟩,
          fun h => hne' (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)),
          hi₁, hi₂⟩



/-- Length of `(List.finRange n).flatMap (fun i => List.replicate R (f i))`. -/
theorem length_finRange_flatMap_replicate {α : Type*} (n R : ℕ) (f : Fin n → α) :
    ((List.finRange n).flatMap fun i => List.replicate R (f i)).length = n * R := by
  have hgen : ∀ L : List (Fin n),
      (L.flatMap fun i => List.replicate R (f i)).length = L.length * R := by
    intro L; induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_replicate,
        ih, List.length_cons]; ring
  rw [hgen, List.length_finRange]

/-- Exact element lookup in `(List.finRange n).flatMap (fun i => List.replicate R (f i))`. -/
theorem getElem_finRange_flatMap_replicate {α : Type*} {n R : ℕ} (f : Fin n → α)
    (k : Fin n) (r : Fin R) :
    ((List.finRange n).flatMap fun i => List.replicate R (f i))[k.1 * R + r.1]'(by
      rw [length_finRange_flatMap_replicate]; nlinarith [k.2, r.2]) = f k := by
  have hR : 0 < R := Nat.pos_of_ne_zero (by have := r.2; omega)
  have hgen : ∀ (L : List (Fin n)) (idx : ℕ) (hidx : idx < L.length * R),
      (L.flatMap fun i => List.replicate R (f i))[idx]'(by
        have hl : (L.flatMap fun i => List.replicate R (f i)).length = L.length * R := by
          clear hidx; induction L with
          | nil => simp
          | cons a as ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_replicate,
              ih, List.length_cons]; ring
        omega) = f (L[idx / R]'((Nat.div_lt_iff_lt_mul hR).mpr hidx)) := by
    intro L; induction L with
    | nil => intro idx hidx; simp at hidx
    | cons a as ih =>
      intro idx hidx
      simp only [List.flatMap_cons]
      by_cases hlt : idx < R
      · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_replicate]
        simp [Nat.div_eq_of_lt hlt]
      · rw [List.getElem_append_right (by simp; omega)]
        have hsub : idx - R < as.length * R := by
          rw [List.length_cons] at hidx
          have hmul : (as.length + 1) * R = as.length * R + R := by ring
          omega
        have hd : idx / R = (idx - R) / R + 1 := by
          have h1 : idx = (idx - R) + R := by omega
          conv_lhs => rw [h1]
          exact Nat.add_div_right (idx - R) hR
        simpa [List.length_replicate, hd] using ih (idx - R) hsub
  rw [hgen (List.finRange n) (k.1 * R + r.1) (by rw [List.length_finRange]; nlinarith [k.2, r.2])]
  have hd : (k.1 * R + r.1) / R = k.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt r.2, Nat.zero_add]
  congr 1; apply Fin.ext; simp [hd]

/-- Sum of a constant-valued map over a list. -/
theorem sum_map_const {α : Type*} (L : List α) (f : α → ℕ) (c : ℕ) (hc : ∀ a ∈ L, f a = c) :
    (L.map f).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      hc a List.mem_cons_self, ih (fun b hb => hc b (List.mem_cons_of_mem _ hb))]
    ring

/-- Convert a list-map sum `(L.map f).sum` into a `Finset` sum over `Fin L.length`. -/
theorem sum_map_eq_sum_fin {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i.1] := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.length_cons, Fin.sum_univ_succ]
    simp

/-- Every injective endomorphism of `Fin n` is bijective. -/
theorem fin_bijective_of_injective {n : ℕ} {f : Fin n → Fin n} (hinj : Function.Injective f) :
    Function.Bijective f := by
  refine ⟨hinj, fun y => ?_⟩
  have hEq : Finset.univ.image f = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_image_of_injective _ hinj])
  rcases Finset.mem_image.mp (hEq.symm ▸ Finset.mem_univ y) with ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

/-- Half-open integer interval `[l, r)` as a `Finset ℕ`. -/
def finInterval (l r : ℕ) : Finset ℕ :=
  (Finset.range r).filter (l ≤ ·)

/-- Membership characterization for `finInterval l r`. -/
theorem mem_finInterval {l r i : ℕ} : i ∈ finInterval l r ↔ l ≤ i ∧ i < r := by
  simp only [finInterval, Finset.mem_filter, Finset.mem_range, and_comm]

/-- **Proper-Interval Exact Inclusion-Exclusion Identity (`proper_interval_sum_eq`):**
For any inclusion-free (proper) family of `K` intervals `[l a, r a)` (`l` and `r` strictly
increasing) and any weight function `f : ℕ → ℕ`, the sum over all intervals equals the sum over
their union plus the sum over the `K - 1` consecutive overlaps `[l (j + 1), r j)`. -/
theorem proper_interval_sum_eq :
    ∀ {K : ℕ} (l r : Fin K → ℕ) (f : ℕ → ℕ),
      (∀ a b : Fin K, a.1 < b.1 → l a < l b) →
      (∀ a b : Fin K, a.1 < b.1 → r a < r b) →
      (∀ a : Fin K, l a ≤ r a) →
      ∑ a : Fin K, ∑ i ∈ finInterval (l a) (r a), f i =
        (∑ i ∈ (Finset.univ : Finset (Fin K)).biUnion (fun a => finInterval (l a) (r a)), f i) +
        ∑ j : Fin (K - 1),
          ∑ i ∈ finInterval (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩), f i
  | 0, _, _, _, _, _, _ => by simp
  | 1, l, r, f, _, _, _ => by
    have h0 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    have he : (Finset.univ : Finset (Fin (1 - 1))) = ∅ := by decide
    rw [h0, he]; simp
  | k + 2, l, r, f, hl, hr, hlr => by
    let l' : Fin (k + 1) → ℕ := fun a => l a.castSucc
    let r' : Fin (k + 1) → ℕ := fun a => r a.castSucc
    have ih := proper_interval_sum_eq l' r' f
      (fun a b hab => hl a.castSucc b.castSucc hab)
      (fun a b hab => hr a.castSucc b.castSucc hab)
      (fun a => hlr a.castSucc)
    set U : Finset ℕ := (Finset.univ : Finset (Fin (k + 1))).biUnion (fun a => finInterval (l' a) (r' a))
    set Ilast : Finset ℕ := finInterval (l (Fin.last (k + 1))) (r (Fin.last (k + 1)))
    have hbiEq : (Finset.univ : Finset (Fin (k + 2))).biUnion (fun a => finInterval (l a) (r a)) =
        U ∪ Ilast := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, U, Ilast, l', r']
      constructor
      · rintro ⟨a, ha⟩
        exact Fin.lastCases (fun h => Or.inr h) (fun a' h => Or.inl ⟨a', h⟩) a ha
      · rintro (⟨a', ha'⟩ | hlast)
        · exact ⟨a'.castSucc, ha'⟩
        · exact ⟨Fin.last (k + 1), hlast⟩
    have hinter : U ∩ Ilast = finInterval (l (Fin.last (k + 1))) (r ⟨k, by omega⟩) := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_finInterval,
        U, Ilast, l', r']
      constructor
      · rintro ⟨⟨a, ha1, ha2⟩, hlo, _⟩
        have hle : r a.castSucc ≤ r ⟨k, by omega⟩ := by
          by_cases heq : a.1 = k
          · exact le_of_eq (congrArg r (Fin.ext heq))
          · exact le_of_lt (hr a.castSucc ⟨k, by omega⟩ (by simp only [Fin.val_castSucc]; omega))
        exact ⟨hlo, lt_of_lt_of_le ha2 hle⟩
      · rintro ⟨hlo, hhi⟩
        have hlk : l ⟨k, by omega⟩ < l (Fin.last (k + 1)) := hl ⟨k, by omega⟩ (Fin.last (k + 1)) (by simp)
        have hrk : r ⟨k, by omega⟩ < r (Fin.last (k + 1)) := hr ⟨k, by omega⟩ (Fin.last (k + 1)) (by simp)
        exact ⟨⟨⟨k, by omega⟩, le_of_lt (lt_of_lt_of_le hlk hlo), hhi⟩, hlo, lt_trans hhi hrk⟩
    have hUI := Finset.sum_union_inter (s₁ := U) (s₂ := Ilast) (f := f)
    rw [hinter] at hUI
    rw [Fin.sum_univ_castSucc, hbiEq]
    have hcast : ∑ j : Fin (k + 2 - 1),
        ∑ i ∈ finInterval (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩), f i =
        (∑ j : Fin (k + 1 - 1),
          ∑ i ∈ finInterval (l' ⟨j.1 + 1, by omega⟩) (r' ⟨j.1, by omega⟩), f i) +
        ∑ i ∈ finInterval (l (Fin.last (k + 1))) (r ⟨k, by omega⟩), f i := by
      change ∑ j : Fin (k + 1),
          ∑ i ∈ finInterval (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩), f i =
        (∑ j : Fin k,
          ∑ i ∈ finInterval (l' ⟨j.1 + 1, by omega⟩) (r' ⟨j.1, by omega⟩), f i) +
        ∑ i ∈ finInterval (l (Fin.last (k + 1))) (r ⟨k, by omega⟩), f i
      rw [Fin.sum_univ_castSucc (n := k)]
      rfl
    rw [hcast]
    change (∑ a : Fin (k + 1), ∑ i ∈ finInterval (l' a) (r' a), f i) +
      ∑ i ∈ Ilast, f i = _
    omega


/-! ## Section 7: Attractor Block-Tree Structure and Unique-Substring `k`-Attractor Helpers -/

/-- Block-tree height `h = ⌊log₂ ⌈n / γ⌉⌋ + 1` for text length `n` and attractor size `γ`. -/
def blockTreeHeight (n γ : ℕ) : ℕ :=
  Nat.log 2 ((n + γ - 1) / γ) + 1

/-- Block length `s_ℓ = 2 ^ (h - ℓ)` at level `ℓ` of a height-`h` attractor block tree. -/
def blockSizeAt (h ℓ : ℕ) : ℕ :=
  2 ^ (h - ℓ)

/-- Number of valid blocks `⌈n / s_ℓ⌉` covering `[0, n)` at level `ℓ`. -/
def numBlocksAt (n h ℓ : ℕ) : ℕ :=
  (n + blockSizeAt h ℓ - 1) / blockSizeAt h ℓ

/-- Every block size `blockSizeAt h ℓ` is strictly positive. -/
theorem blockSizeAt_pos (h ℓ : ℕ) : 0 < blockSizeAt h ℓ := by
  exact Nat.pow_pos (by decide : 0 < 2)

/-- At the leaf level `ℓ = h`, the block size equals `1`. -/
theorem blockSizeAt_leaf (h : ℕ) : blockSizeAt h h = 1 := by
  simp [blockSizeAt]

/-- For `ℓ < h`, the block size halves from level `ℓ` to level `ℓ + 1`:
`blockSizeAt h ℓ = 2 * blockSizeAt h (ℓ + 1)`. -/
theorem blockSizeAt_succ_mul_two {h ℓ : ℕ} (hℓ : ℓ < h) :
    blockSizeAt h ℓ = 2 * blockSizeAt h (ℓ + 1) := by
  unfold blockSizeAt
  have hsub : h - ℓ = (h - (ℓ + 1)) + 1 := by omega
  rw [hsub, pow_succ, Nat.mul_comm]

/-- Top-level coverage: `n ≤ γ * 2 ^ (blockTreeHeight n γ)` whenever `1 ≤ γ`. -/
theorem length_le_gamma_mul_topBlock {n γ : ℕ} (hγ : 1 ≤ γ) :
    n ≤ γ * blockSizeAt (blockTreeHeight n γ) 0 := by
  unfold blockSizeAt blockTreeHeight
  simp only [Nat.sub_zero]
  set q := (n + γ - 1) / γ
  have hlt : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  have hqle : q + 1 ≤ 2 ^ (Nat.log 2 q + 1) := hlt
  have hdiv : n ≤ γ * (q + 1) := by
    have hrem : (n + γ - 1) % γ < γ := Nat.mod_lt _ (by omega)
    have hdm : γ * q + (n + γ - 1) % γ = n + γ - 1 := Nat.div_add_mod (n + γ - 1) γ
    have : γ * (q + 1) = γ * q + γ := by ring
    omega
  exact le_trans hdiv (Nat.mul_le_mul_left γ hqle)

/-- Number of top-level (`ℓ = 0`) blocks is at most `γ` (and in particular `≤ 2 * γ`). -/
theorem numBlocksAt_zero_le {n γ : ℕ} (hγ : 1 ≤ γ) :
    numBlocksAt n (blockTreeHeight n γ) 0 ≤ γ := by
  unfold numBlocksAt
  set s := blockSizeAt (blockTreeHeight n γ) 0
  have hs : 0 < s := blockSizeAt_pos _ 0
  have hcov : n ≤ γ * s := length_le_gamma_mul_topBlock hγ
  have hnum : n + s - 1 < (γ + 1) * s := by
    have : (γ + 1) * s = γ * s + s := by ring
    omega
  have hdivlt : (n + s - 1) / s < γ + 1 := (Nat.div_lt_iff_lt_mul hs).mpr hnum
  omega

/-- The set of marked blocks at level `ℓ`: at level `0`, all valid top-level blocks; at level
`ℓ ≥ 1`, every valid block within distance `1` (`b ∈ {x / s_ℓ - 1, x / s_ℓ, x / s_ℓ + 1}`) of some
attractor position `x ∈ Γ`. -/
def markedBlocks (n : ℕ) (Γ : Finset ℕ) (h ℓ : ℕ) : Finset ℕ :=
  if ℓ = 0 then
    Finset.range (numBlocksAt n h 0)
  else
    (Finset.range (numBlocksAt n h ℓ)).filter fun b =>
      ∃ x ∈ Γ, x / blockSizeAt h ℓ ≤ b + 1 ∧ b ≤ x / blockSizeAt h ℓ + 1

/-- Every attractor position marks at most `3` blocks at level `ℓ ≥ 1`, so
`|(markedBlocks n Γ h ℓ)| ≤ 3 * Γ.card`. -/
theorem markedBlocks_card_le {n : ℕ} {Γ : Finset ℕ} {h ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (markedBlocks n Γ h ℓ).card ≤ 3 * Γ.card := by
  classical
  set s := blockSizeAt h ℓ
  let nbr : ℕ → Finset ℕ := fun x =>
    ({x / s - 1, x / s, x / s + 1} : Finset ℕ)
  have hsub : markedBlocks n Γ h ℓ ⊆ Γ.biUnion nbr := by
    intro b hb
    simp only [markedBlocks, hℓ, ↓reduceIte, Finset.mem_filter, Finset.mem_range] at hb
    rcases hb with ⟨_, x, hxΓ, h1, h2⟩
    refine Finset.mem_biUnion.mpr ⟨x, hxΓ, ?_⟩
    simp only [nbr, Finset.mem_insert, Finset.mem_singleton]
    change x / s ≤ b + 1 at h1
    change b ≤ x / s + 1 at h2
    omega
  calc (markedBlocks n Γ h ℓ).card
      ≤ (Γ.biUnion nbr).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ Γ, (nbr x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ Γ, 3 := by
        apply Finset.sum_le_sum
        intro x _
        calc (nbr x).card
            ≤ ({x / s, x / s + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ ≤ (({x / s + 1} : Finset ℕ).card + 1) + 1 := by
              have := Finset.card_insert_le (x / s) ({x / s + 1} : Finset ℕ)
              omega
          _ = 3 := by simp
    _ = 3 * Γ.card := by simp [Nat.mul_comm]

/-- Number of child blocks at level `ℓ` (`1 ≤ ℓ ≤ h`) whose parent block `b / 2` is marked at
level `ℓ - 1`. Only these blocks need entries in the block tree. -/
def storedBlocksAt (n : ℕ) (Γ : Finset ℕ) (h ℓ : ℕ) : Finset ℕ :=
  if ℓ = 0 then
    Finset.range (numBlocksAt n h 0)
  else
    (Finset.range (numBlocksAt n h ℓ)).filter fun b =>
      b / 2 ∈ markedBlocks n Γ h (ℓ - 1)

/-- At level `ℓ = 0`, `storedBlocksAt` has size `≤ γ`. -/
theorem storedBlocksAt_zero_card_le {n : ℕ} {Γ : Finset ℕ} (hγ : 1 ≤ Γ.card) :
    (storedBlocksAt n Γ (blockTreeHeight n Γ.card) 0).card ≤ Γ.card := by
  simp only [storedBlocksAt, ↓reduceIte, Finset.card_range]
  exact numBlocksAt_zero_le hγ

/-- At every level `ℓ ≥ 1`, each marked parent block at level `ℓ - 1` has at most `2` children, so
`|(storedBlocksAt n Γ h ℓ)| ≤ 2 * |(markedBlocks n Γ h (ℓ - 1))|`. -/
theorem storedBlocksAt_card_le_two_mul_marked {n : ℕ} {Γ : Finset ℕ} {h ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (storedBlocksAt n Γ h ℓ).card ≤ 2 * (markedBlocks n Γ h (ℓ - 1)).card := by
  classical
  let kids : ℕ → Finset ℕ := fun p => ({2 * p, 2 * p + 1} : Finset ℕ)
  have hsub : storedBlocksAt n Γ h ℓ ⊆ (markedBlocks n Γ h (ℓ - 1)).biUnion kids := by
    intro b hb
    simp only [storedBlocksAt, hℓ, ↓reduceIte, Finset.mem_filter, Finset.mem_range] at hb
    refine Finset.mem_biUnion.mpr ⟨b / 2, hb.2, ?_⟩
    simp only [kids, Finset.mem_insert, Finset.mem_singleton]
    omega
  calc (storedBlocksAt n Γ h ℓ).card
      ≤ ((markedBlocks n Γ h (ℓ - 1)).biUnion kids).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ markedBlocks n Γ h (ℓ - 1), (kids p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ markedBlocks n Γ h (ℓ - 1), 2 := by
        apply Finset.sum_le_sum
        intro p _
        calc (kids p).card
            ≤ ({2 * p + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp
    _ = 2 * (markedBlocks n Γ h (ℓ - 1)).card := by simp [Nat.mul_comm]

/-- Total number of stored nodes across all levels `0 ≤ ℓ ≤ h` of the attractor block tree. -/
def blockTreeTotalNodes (n : ℕ) (Γ : Finset ℕ) : ℕ :=
  let h := blockTreeHeight n Γ.card
  ∑ ℓ ∈ Finset.range (h + 1), (storedBlocksAt n Γ h ℓ).card

/-- **Space Bound (`attractorBlockTree_space_bound`):** The total number of stored nodes across all
levels `0 .. h` of the Kempa–Prezza attractor block tree is at most
`Γ.card + 6 * Γ.card * blockTreeHeight n Γ.card = O(γ log(n / γ))`. -/
theorem attractorBlockTree_space_bound {n : ℕ} {Γ : Finset ℕ} (hγ : 1 ≤ Γ.card) :
    blockTreeTotalNodes n Γ ≤ Γ.card + 6 * Γ.card * blockTreeHeight n Γ.card := by
  unfold blockTreeTotalNodes
  set h := blockTreeHeight n Γ.card
  rw [Finset.sum_range_succ']
  have h0 : (storedBlocksAt n Γ h 0).card ≤ Γ.card := storedBlocksAt_zero_card_le hγ
  have htail :
      ∑ k ∈ Finset.range h, (storedBlocksAt n Γ h (k + 1)).card ≤ 6 * Γ.card * h := by
    calc ∑ k ∈ Finset.range h, (storedBlocksAt n Γ h (k + 1)).card
        ≤ ∑ _k ∈ Finset.range h, 6 * Γ.card := by
          apply Finset.sum_le_sum
          intro k _
          have h2 := storedBlocksAt_card_le_two_mul_marked (n := n) (Γ := Γ) (h := h)
            (ℓ := k + 1) (Nat.succ_ne_zero k)
          simp only [Nat.add_sub_cancel] at h2
          by_cases hk0 : k = 0
          · subst hk0
            have hm0 : (markedBlocks n Γ h 0).card ≤ Γ.card := by
              simp only [markedBlocks, ↓reduceIte, Finset.card_range]
              exact numBlocksAt_zero_le hγ
            omega
          · have hmk := markedBlocks_card_le (n := n) (Γ := Γ) (h := h) (ℓ := k) hk0
            omega
      _ = 6 * Γ.card * h := by simp [Nat.mul_comm]
  omega

/-- **Key 1-Hop Redirect Lemma (`exists_marked_redirect_for_block`):**
Given a string attractor `Γ` of nonempty `T` (`n = T.length`), every valid block `b` at level
`ℓ` (`1 ≤ ℓ ≤ h`, `b * s_ℓ < n`) has an equal occurrence `[src .. src + L - 1]` in `T` (where
`L = min s_ℓ (n - b * s_ℓ)`) such that EVERY character offset `t < L` lands at a position
`src + t` whose level-`ℓ` block `(src + t) / s_ℓ` is **marked** at level `ℓ`! -/
theorem exists_marked_redirect_for_block {α : Type*} {T : List α} {Γ : Finset ℕ}
    (hΓ : IsStringAttractor T Γ) (h ℓ b : ℕ) (hℓ : ℓ ≠ 0)
    (hb : b * blockSizeAt h ℓ < T.length) :
    ∃ src : ℕ,
      let s := blockSizeAt h ℓ
      let L := min s (T.length - b * s)
      src + L ≤ T.length ∧
      subslice T src L = subslice T (b * s) L ∧
      ∀ t < L, (src + t) / s ∈ markedBlocks T.length Γ h ℓ := by
  set s := blockSizeAt h ℓ
  set L := min s (T.length - b * s)
  have hs : 0 < s := blockSizeAt_pos h ℓ
  have hLpos : 0 < L := by omega
  have hle : b * s ≤ b * s + L - 1 := by omega
  have hlt : b * s + L - 1 < T.length := by omega
  rcases hΓ.2 (b * s) (b * s + L - 1) hle hlt with
    ⟨i', j', hi'j', hj'lt, hsubeq, x, hxΓ, hi'x, hxj'⟩
  have hlenEq : j' + 1 - i' = L := by
    have h1 := congrArg List.length hsubeq
    rw [length_substringInclusive hi'j' hj'lt, length_substringInclusive hle hlt] at h1
    omega
  refine ⟨i', ?_, ?_, ?_⟩
  · omega
  · have h1 : subslice T i' L = substringInclusive T i' j' := by
      rw [substringInclusive_eq_subslice, hlenEq]
    have h2 : subslice T (b * s) L = substringInclusive T (b * s) (b * s + L - 1) := by
      rw [substringInclusive_eq_subslice]
      congr 1; omega
    rw [h1, h2, hsubeq]
  · intro t ht
    simp only [markedBlocks, hℓ, ↓reduceIte, Finset.mem_filter, Finset.mem_range]
    have hposlt : i' + t < T.length := by omega
    refine ⟨?_, x, hxΓ, ?_, ?_⟩
    · unfold numBlocksAt
      have hmul : ((i' + t) / s) * s ≤ i' + t := Nat.div_mul_le_self (i' + t) s
      have hnum : ((i' + t) / s) * s < T.length + s - 1 := by omega
      have hlt' : (i' + t) / s < (T.length + s - 1) / s := by
        by_contra hge
        have hge' : (T.length + s - 1) / s ≤ (i' + t) / s := Nat.le_of_not_lt hge
        have hrem : (T.length + s - 1) % s < s := Nat.mod_lt _ hs
        have hdm : s * ((T.length + s - 1) / s) + (T.length + s - 1) % s = T.length + s - 1 :=
          Nat.div_add_mod _ s
        have hmul2 : s * ((T.length + s - 1) / s) ≤ s * ((i' + t) / s) :=
          Nat.mul_le_mul_left s hge'
        have hcomm : s * ((i' + t) / s) = ((i' + t) / s) * s := Nat.mul_comm _ _
        omega
      exact hlt'
    · have hxle : x ≤ i' + t + s := by omega
      have hdiv : x / s ≤ (i' + t + s) / s := Nat.div_le_div_right hxle
      rw [Nat.add_div_right _ hs] at hdiv
      exact hdiv
    · have htle : i' + t ≤ x + s := by omega
      have hdiv : (i' + t) / s ≤ (x + s) / s := Nat.div_le_div_right htle
      rw [Nat.add_div_right _ hs] at hdiv
      exact hdiv

/-- Concrete Kempa–Prezza attractor block tree for a nonempty text `T` and attractor `Γ`:
stores a redirect source `redirect ℓ b` for every level `1 ≤ ℓ ≤ h` and block `b`, and stores the
exact character `leafVal b = T[b]?` at every marked leaf `ℓ = h`. -/
structure AttractorBlockTree {α : Type*} (T : List α) (Γ : Finset ℕ) where
  -- Tree height `h = blockTreeHeight T.length Γ.card`.
  height : ℕ
  -- Proof that `height = blockTreeHeight T.length Γ.card`.
  hHeight : height = blockTreeHeight T.length Γ.card
  -- Redirect source position `src` for unmarked block `b` at level `ℓ`.
  redirect : ℕ → ℕ → ℕ
  -- Redirect soundness: for every level `1 ≤ ℓ ≤ height` and valid block `b`, `redirect ℓ b`
  -- copies the exact block slice into marked blocks at level `ℓ`.
  hRedirect :
    ∀ ℓ b, 1 ≤ ℓ → ℓ ≤ height → b * blockSizeAt height ℓ < T.length →
      let s := blockSizeAt height ℓ
      let L := min s (T.length - b * s)
      let src := redirect ℓ b
      src + L ≤ T.length ∧
      subslice T src L = subslice T (b * s) L ∧
      ∀ t < L, (src + t) / s ∈ markedBlocks T.length Γ height ℓ
  -- Leaf symbol table for marked leaf blocks (`ℓ = height`, `s_height = 1`).
  leafVal : ℕ → Option α
  -- Exact leaf table agreement on marked leaf blocks.
  hLeaf : ∀ b ∈ markedBlocks T.length Γ height height, leafVal b = T[b]?

/-- Construct a verified `AttractorBlockTree T Γ` from any string attractor `Γ` of `T`. -/
noncomputable def buildAttractorBlockTree {α : Type*} (T : List α) (Γ : Finset ℕ)
    (hΓ : IsStringAttractor T Γ) : AttractorBlockTree T Γ := by
  classical
  let h := blockTreeHeight T.length Γ.card
  let red : ℕ → ℕ → ℕ := fun ℓ b =>
    if hcond : 1 ≤ ℓ ∧ ℓ ≤ h ∧ b * blockSizeAt h ℓ < T.length then
      Classical.choose (exists_marked_redirect_for_block hΓ h ℓ b (by omega) hcond.2.2)
    else 0
  refine ⟨h, rfl, red, ?_, fun b => T[b]?, fun _ _ => rfl⟩
  intro ℓ b hℓ1 hℓh hb
  have hcond : 1 ≤ ℓ ∧ ℓ ≤ h ∧ b * blockSizeAt h ℓ < T.length := ⟨hℓ1, hℓh, hb⟩
  simp only [red, hcond]
  exact Classical.choose_spec (exists_marked_redirect_for_block hΓ h ℓ b (by omega) hb)

/-- Recursive level-by-level block-tree descent from marked block `(b, off)` at level `ℓ` down to
level `bt.height`, executing at most `1` redirect hop + `1` child descent per level. -/
def blockTreeDescend {α : Type*} {T : List α} {Γ : Finset ℕ}
    (bt : AttractorBlockTree T Γ) : ℕ → ℕ → ℕ → ℕ → Option α
  | 0, _, b, _ => bt.leafVal b
  | rem + 1, ℓ, b, off =>
      let ℓ' := ℓ + 1
      let s' := blockSizeAt bt.height ℓ'
      let childB := 2 * b + off / s'
      let childOff := off % s'
      if childB ∈ markedBlocks T.length Γ bt.height ℓ' then
        blockTreeDescend bt rem ℓ' childB childOff
      else
        let src := bt.redirect ℓ' childB
        let pos' := src + childOff
        blockTreeDescend bt rem ℓ' (pos' / s') (pos' % s')

/-- Top-level random-access query `blockTreeAccess bt q` extracting `T[q]?` via `bt`. -/
def blockTreeAccess {α : Type*} {T : List α} {Γ : Finset ℕ}
    (bt : AttractorBlockTree T Γ) (q : ℕ) : Option α :=
  let s0 := blockSizeAt bt.height 0
  blockTreeDescend bt bt.height 0 (q / s0) (q % s0)

/-- Exact step-count upper bound for `blockTreeAccess bt q`: at most `2` operations (1 child step
+ at most 1 redirect) per level plus `1` leaf read, i.e., `2 * bt.height + 1`. -/
def blockTreeAccessSteps {α : Type*} {T : List α} {Γ : Finset ℕ}
    (bt : AttractorBlockTree T Γ) : ℕ :=
  2 * bt.height + 1

/-- Inductive invariant of `blockTreeDescend`: whenever `ℓ + rem = bt.height`, `b` is marked at
level `ℓ`, `off < blockSizeAt bt.height ℓ`, and `b * blockSizeAt bt.height ℓ + off < T.length`,
`blockTreeDescend bt rem ℓ b off` returns `T[b * blockSizeAt bt.height ℓ + off]?`. -/
theorem blockTreeDescend_eq_getElem? {α : Type*} {T : List α} {Γ : Finset ℕ}
    (bt : AttractorBlockTree T Γ) :
    ∀ rem ℓ b off,
      ℓ + rem = bt.height →
      b ∈ markedBlocks T.length Γ bt.height ℓ →
      off < blockSizeAt bt.height ℓ →
      b * blockSizeAt bt.height ℓ + off < T.length →
      blockTreeDescend bt rem ℓ b off = T[b * blockSizeAt bt.height ℓ + off]?
  | 0, ℓ, b, off, hsum, hmark, hoff, _ => by
      have hℓh : ℓ = bt.height := by omega
      subst hℓh
      have hs1 : blockSizeAt bt.height bt.height = 1 := blockSizeAt_leaf bt.height
      have hoff0 : off = 0 := by omega
      subst hoff0
      simp only [blockTreeDescend, hs1, Nat.mul_one, Nat.add_zero]
      exact bt.hLeaf b hmark
  | rem + 1, ℓ, b, off, hsum, _hmark, hoff, hlt => by
      have hℓlt : ℓ < bt.height := by omega
      have hs_eq : blockSizeAt bt.height ℓ = 2 * blockSizeAt bt.height (ℓ + 1) :=
        blockSizeAt_succ_mul_two hℓlt
      set s' := blockSizeAt bt.height (ℓ + 1)
      have hs'pos : 0 < s' := blockSizeAt_pos bt.height (ℓ + 1)
      set childB := 2 * b + off / s'
      set childOff := off % s'
      have hpos_eq : childB * s' + childOff = b * blockSizeAt bt.height ℓ + off := by
        have hdm : s' * (off / s') + off % s' = off := Nat.div_add_mod off s'
        have hmul1 : childB * s' = b * (2 * s') + s' * (off / s') := by
          dsimp only [childB]; ring
        rw [hs_eq]
        omega
      have hchildOff_lt : childOff < s' := Nat.mod_lt off hs'pos
      have hchild_lt : childB * s' + childOff < T.length := by omega
      simp only [blockTreeDescend]
      split_ifs with hcm
      · change blockTreeDescend bt rem (ℓ + 1) childB childOff = _
        rw [blockTreeDescend_eq_getElem? bt rem (ℓ + 1) childB childOff (by omega) hcm
          hchildOff_lt hchild_lt, hpos_eq]
      · change blockTreeDescend bt rem (ℓ + 1)
          ((bt.redirect (ℓ + 1) childB + childOff) / s')
          ((bt.redirect (ℓ + 1) childB + childOff) % s') = _
        have hcb_lt : childB * s' < T.length := by omega
        have hred := bt.hRedirect (ℓ + 1) childB (by omega) (by omega) hcb_lt
        dsimp only at hred
        rcases hred with ⟨hsrc_le, hsub_eq, hmark_all⟩
        set src := bt.redirect (ℓ + 1) childB
        set L := min s' (T.length - childB * s')
        have hoff_L : childOff < L := by omega
        have hmark' : (src + childOff) / s' ∈ markedBlocks T.length Γ bt.height (ℓ + 1) :=
          hmark_all childOff hoff_L
        have hpos'_eq : ((src + childOff) / s') * s' + (src + childOff) % s' = src + childOff := by
          have := Nat.div_add_mod (src + childOff) s'
          rw [Nat.mul_comm] at this
          exact this
        have hpos'_lt : ((src + childOff) / s') * s' + (src + childOff) % s' < T.length := by
          omega
        rw [blockTreeDescend_eq_getElem? bt rem (ℓ + 1)
          ((src + childOff) / s') ((src + childOff) % s')
          (by omega) hmark' (Nat.mod_lt _ hs'pos) hpos'_lt, hpos'_eq]
        have hget := getElem?_eq_of_subslice_eq hsub_eq hoff_L
        rw [hget, hpos_eq]

/-- Helper: if position `p < T.length` has a **unique** character `T[p]` in `T` (occurring at no
other index), then any `k`-attractor (`k ≥ 1`) must contain `p`. -/
theorem mem_kAttractor_of_unique_char {T : List ℕ} {k : ℕ} {Γ : Finset ℕ}
    (hΓ : IsKStringAttractor T k Γ) (hk : 1 ≤ k) {p : ℕ} (hp : p < T.length)
    (huniq : ∀ q (hq : q < T.length), T[q] = T[p] → q = p) :
    p ∈ Γ := by
  rcases hΓ.2 p p (le_refl p) hp (by omega) with
    ⟨i', j', hi'j', hj'lt, hsub, x, hxΓ, hi'x, hxj'⟩
  have hlen : j' + 1 - i' = 1 := by
    have h1 := congrArg List.length hsub
    rw [length_substringInclusive hi'j' hj'lt, length_substringInclusive (le_refl p) hp] at h1
    omega
  have hi'j : i' = j' := by omega
  have hxi' : x = i' := by omega
  subst hi'j; subst hxi'
  have hget := getElem?_eq_of_subslice_eq (S := T) (T := T) (i := x) (j := p) (k := 1) (t := 0)
    (by simpa [substringInclusive_eq_subslice] using hsub) (by decide)
  simp only [Nat.add_zero, List.getElem?_eq_getElem hj'lt, List.getElem?_eq_getElem hp,
    Option.some.injEq] at hget
  have hxp : x = p := huniq x hj'lt hget
  rwa [← hxp]

/-- Helper: if a length-2 substring at `[p, p + 1]` occurs **uniquely** in `T`, then any
`k`-attractor (`k ≥ 2`) must contain `p` or `p + 1`. -/
theorem mem_kAttractor_pair_of_unique_len2 {T : List ℕ} {k : ℕ} {Γ : Finset ℕ}
    (hΓ : IsKStringAttractor T k Γ) (hk : 2 ≤ k) {p : ℕ} (hp : p + 1 < T.length)
    (huniq : ∀ q (hq : q + 1 < T.length),
      T[q]'(by omega) = T[p]'(by omega) → T[q + 1]'hq = T[p + 1]'hp → q = p) :
    p ∈ Γ ∨ p + 1 ∈ Γ := by
  rcases hΓ.2 p (p + 1) (by omega) hp (by omega) with
    ⟨i', j', hi'j', hj'lt, hsub, x, hxΓ, hi'x, hxj'⟩
  have hlen : j' + 1 - i' = 2 := by
    have h1 := congrArg List.length hsub
    rw [length_substringInclusive hi'j' hj'lt, length_substringInclusive (by omega) hp] at h1
    omega
  have hj'eq : j' = i' + 1 := by omega
  subst hj'eq
  have hsub' : subslice T i' 2 = subslice T p 2 := by
    rw [substringInclusive_eq_subslice, substringInclusive_eq_subslice] at hsub
    have h1 : i' + 1 + 1 - i' = 2 := by omega
    have h2 : p + 1 + 1 - p = 2 := by omega
    rwa [h1, h2] at hsub
  have hg0 := getElem?_eq_of_subslice_eq hsub' (t := 0) (by decide)
  have hg1 := getElem?_eq_of_subslice_eq hsub' (t := 1) (by decide)
  simp only [Nat.add_zero, List.getElem?_eq_getElem (by omega : i' < T.length),
    List.getElem?_eq_getElem (by omega : p < T.length), Option.some.injEq] at hg0
  simp only [List.getElem?_eq_getElem hj'lt, List.getElem?_eq_getElem hp,
    Option.some.injEq] at hg1
  have hi'p : i' = p := huniq i' hj'lt hg0 hg1
  rw [hi'p] at hi'x hxj'
  have hx : x = p ∨ x = p + 1 := by omega
  rcases hx with rfl | rfl
  · exact Or.inl hxΓ
  · exact Or.inr hxΓ

/-- Executable polynomial-time `NP` verifier for `k`-ATTRACTOR. -/
def verifyKStringAttractorBool (k : ℕ) (inst : List ℕ × ℕ)
    (Γ : Finset ℕ) : Bool :=
  let T := inst.1
  let n := T.length
  decide (Γ.card ≤ inst.2) &&
    decide (∀ x ∈ Γ, x < n) &&
    (List.range n).all fun i =>
      (List.range n).all fun j =>
        if i ≤ j ∧ j + 1 - i ≤ k then
          let L := j + 1 - i
          let target := substringInclusive T i j
          (List.range (n + 1 - L)).any fun i' =>
            let j' := i' + L - 1
            decide (substringInclusive T i' j' = target) &&
              decide (∃ x ∈ Γ, i' ≤ x ∧ x ≤ j')
        else true

/-- Executable polynomial-time `NP` verifier for `MINIMUM STRING ATTRACTOR`. -/
def verifyMinimumStringAttractorBool (inst : List ℕ × ℕ)
    (Γ : Finset ℕ) : Bool :=
  decide (Γ.card ≤ inst.2) && checkStringAttractorBool inst.1 Γ

/-- Exact soundness and completeness of `verifyKStringAttractorBool`. -/
theorem verifyKStringAttractorBool_eq_true_iff (k : ℕ)
    (inst : List ℕ × ℕ) (Γ : Finset ℕ) :
    verifyKStringAttractorBool k inst Γ = true ↔
      IsKStringAttractor inst.1 k Γ ∧ Γ.card ≤ inst.2 := by
  unfold verifyKStringAttractorBool IsKStringAttractor
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hcard, hbound⟩, hcov⟩
    refine ⟨⟨hbound, ?_⟩, hcard⟩
    intro i j hij hj hlen
    have h1 := hcov i (by omega) j hj
    have hcond : i ≤ j ∧ j + 1 - i ≤ k := ⟨hij, hlen⟩
    split_ifs at h1
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ⟨i', hi'lt, hsub, hex⟩
    refine ⟨i', i' + (j + 1 - i) - 1, by omega, by omega, hsub, hex⟩
  · rintro ⟨⟨hbound, hcov⟩, hcard⟩
    refine ⟨⟨hcard, hbound⟩, ?_⟩
    intro i hi j hj
    split_ifs with hcond
    · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      rcases hcov i j hcond.1 hj hcond.2 with ⟨i', j', hi'j', hj'lt, hsub, hex⟩
      have hlenEq : j' + 1 - i' = j + 1 - i := by
        have h1 := congrArg List.length hsub
        rw [length_substringInclusive hi'j' hj'lt, length_substringInclusive hcond.1 hj] at h1
        exact h1
      have hj'eq : i' + (j + 1 - i) - 1 = j' := by omega
      refine ⟨i', by omega, ?_, ?_⟩
      · rwa [hj'eq]
      · rwa [hj'eq]
    · rfl

/-- Exact soundness and completeness of `verifyMinimumStringAttractorBool`. -/
theorem verifyMinimumStringAttractorBool_eq_true_iff
    (inst : List ℕ × ℕ) (Γ : Finset ℕ) :
    verifyMinimumStringAttractorBool inst Γ = true ↔
      IsStringAttractor inst.1 Γ ∧ Γ.card ≤ inst.2 := by
  unfold verifyMinimumStringAttractorBool
  rw [Bool.and_eq_true, decide_eq_true_eq, checkStringAttractorBool_eq_true_iff, and_comm]

/-- Executable infix check `isInfixBool u v` deciding `u <:+: v` on any `DecidableEq` list. -/
def isInfixBool {α : Type*} [DecidableEq α] (u v : List α) : Bool :=
  decide (u.length ≤ v.length) &&
    (List.range (v.length + 1 - u.length)).any fun i =>
      decide ((v.drop i).take u.length = u)

/-- Exact soundness and completeness of `isInfixBool`. -/
theorem isInfixBool_eq_true_iff {α : Type*} [DecidableEq α] (u v : List α) :
    isInfixBool u v = true ↔ u <:+: v := by
  simp only [isInfixBool, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨hlen, i, hi, heq⟩
    refine ⟨v.take i, v.drop (i + u.length), ?_⟩
    calc v.take i ++ u ++ v.drop (i + u.length)
        = v.take i ++ (u ++ v.drop (i + u.length)) := List.append_assoc _ _ _
      _ = v.take i ++ ((v.drop i).take u.length ++ (v.drop i).drop u.length) := by
          rw [heq, List.drop_drop]
      _ = v.take i ++ v.drop i := by rw [List.take_append_drop]
      _ = v := List.take_append_drop i v
  · rintro ⟨s, t, rfl⟩
    refine ⟨by simp [List.length_append]; omega, s.length,
      by simp [List.length_append]; omega, ?_⟩
    rw [List.append_assoc, List.drop_left, List.take_left]


/-! ## Section 8: Linearized `3DM` and Macro Reduction String Classification -/

section Macro3DMCore
open PNP.GJ78StrongNP

/-! ### Part 3B: Linearizing `3DM` (`linearize3DM`) to Eliminate Shared `(w, x)` and `(x, y)` Pairs -/

/-- Single 3-triple linearization block (`OFF_j`, `ON1_j`, `ON2_j`) for triple index `j`. -/
def linearize3DMBlock (inst : ThreeDMInst) (j : Fin inst.triples.length) :
    List (Fin (inst.m + inst.triples.length + 3) × Fin (inst.m + inst.triples.length + 3) ×
      Fin (inst.m + inst.triples.length + 3)) :=
  let m' := inst.m + inst.triples.length + 3
  let tr := inst.triples[j.1]
  let f : Fin m' := ⟨inst.m + j.1, by omega⟩
  let w : Fin m' := ⟨tr.1.1, by have := tr.1.2; omega⟩
  let x : Fin m' := ⟨tr.2.1.1, by have := tr.2.1.2; omega⟩
  let y : Fin m' := ⟨tr.2.2.1, by have := tr.2.2.2; omega⟩
  [(f, f, f), (w, f, y), (f, x, f)]

/-- Three-triple linearization gadget replacing each triple `j = (w, x, y)` of a `3DM` instance
with `OFF_j = (f_j, f_j, f_j)`, `ON1_j = (w, f_j, y)`, and `ON2_j = (f_j, x, f_j)` over fresh
coordinate `f_j = m + j`, plus `3` isolated padding triples `(m + T + r, m + T + r, m + T + r)`.
This preserves `ThreeDMYes` exactly, guarantees `3 ≤ m'`, and ensures NO two distinct triple
indices share `(w, x)` or `(x, y)`. -/
def linearize3DM (inst : ThreeDMInst) : ThreeDMInst :=
  let m' := inst.m + inst.triples.length + 3
  let core := (List.finRange inst.triples.length).flatMap (linearize3DMBlock inst)
  let pad : List (Fin m' × Fin m' × Fin m') :=
    (List.finRange 3).map fun r =>
      let d : Fin m' := ⟨inst.m + inst.triples.length + r.1, by omega⟩
      (d, d, d)
  ⟨m', core ++ pad⟩

/-- The linearized `3DM` instance always has domain size `m' = inst.m + inst.triples.length + 3 ≥ 3`. -/
theorem linearize3DM_m (inst : ThreeDMInst) :
    (linearize3DM inst).m = inst.m + inst.triples.length + 3 := rfl

/-- Exact triple count of `linearize3DM inst`: `3 * inst.triples.length + 3`. -/
theorem linearize3DM_length (inst : ThreeDMInst) :
    (linearize3DM inst).triples.length = 3 * inst.triples.length + 3 := by
  simp only [linearize3DM, List.length_append, List.length_map, List.length_finRange]
  have hflat : ∀ L : List (Fin inst.triples.length),
      (L.flatMap (linearize3DMBlock inst)).length = 3 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have h3 : (linearize3DMBlock inst a).length = 3 := rfl
      omega
  rw [hflat, List.length_finRange]

/-- Exact element lookup in `(linearize3DM inst).triples` for core index `3 * j + r` (`r < 3`). -/
theorem linearize3DM_getElem_core (inst : ThreeDMInst) (j : Fin inst.triples.length) {r : ℕ}
    (hr : r < 3) :
    (linearize3DM inst).triples[3 * j.1 + r]'(by rw [linearize3DM_length]; omega) =
      (linearize3DMBlock inst j)[r]'(by change r < 3; exact hr) := by
  have hblen : ∀ L : List (Fin inst.triples.length),
      (L.flatMap (linearize3DMBlock inst)).length = 3 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have h3 : (linearize3DMBlock inst a).length = 3 := rfl
      omega
  have hclen : ((List.finRange inst.triples.length).flatMap (linearize3DMBlock inst)).length =
      3 * inst.triples.length := by rw [hblen, List.length_finRange]
  have hgetApp :
      (linearize3DM inst).triples[3 * j.1 + r]'(by rw [linearize3DM_length]; omega) =
      ((List.finRange inst.triples.length).flatMap (linearize3DMBlock inst))[3 * j.1 + r]'(by
        rw [hclen]; omega) :=
    List.getElem_append_left (lt_of_lt_of_eq (by omega) hclen.symm)
  rw [hgetApp]
  have hgen : ∀ (L : List (Fin inst.triples.length)) (idx : ℕ) (hidx : idx < 3 * L.length),
      (L.flatMap (linearize3DMBlock inst))[idx]'(by rw [hblen]; exact hidx) =
        (linearize3DMBlock inst (L[idx / 3]'(by omega)))[idx % 3]'(by
          change idx % 3 < 3; exact Nat.mod_lt idx (by decide)) := by
    intro L
    induction L with
    | nil => intro idx hidx; simp at hidx
    | cons a as ih =>
      intro idx hidx
      simp only [List.flatMap_cons]
      have h3 : (linearize3DMBlock inst a).length = 3 := rfl
      by_cases hlt : idx < 3
      · rw [List.getElem_append_left (by omega)]
        have hd : idx / 3 = 0 := Nat.div_eq_of_lt hlt
        have hm : idx % 3 = idx := Nat.mod_eq_of_lt hlt
        simp only [hd, hm, List.getElem_cons_zero]
      · rw [List.getElem_append_right (by omega)]
        have hsub : idx - 3 < 3 * as.length := by rw [List.length_cons] at hidx; omega
        have hd : idx / 3 = (idx - 3) / 3 + 1 := by omega
        have hm : idx % 3 = (idx - 3) % 3 := by omega
        simpa only [h3, hd, hm, List.getElem_cons_succ] using ih (idx - 3) hsub
  have hfin : (List.finRange inst.triples.length).length = inst.triples.length :=
    List.length_finRange
  rw [hgen (List.finRange inst.triples.length) (3 * j.1 + r) (by omega)]
  have hd : (3 * j.1 + r) / 3 = j.1 := by omega
  have hm : (3 * j.1 + r) % 3 = r := by omega
  have hfinElem : (List.finRange inst.triples.length)[(3 * j.1 + r) / 3]'(by omega) = j := by
    apply Fin.ext; simp [hd]
  simp only [hfinElem, hm]
  rfl

/-- Exact element lookup in `(linearize3DM inst).triples` for padding index `3 * T + r` (`r < 3`). -/
theorem linearize3DM_getElem_pad (inst : ThreeDMInst) {r : ℕ} (hr : r < 3) :
    let m' := inst.m + inst.triples.length + 3
    let d : Fin m' := ⟨inst.m + inst.triples.length + r, by omega⟩
    (linearize3DM inst).triples[3 * inst.triples.length + r]'(by rw [linearize3DM_length]; omega) =
      (d, d, d) := by
  have hclen : ((List.finRange inst.triples.length).flatMap (linearize3DMBlock inst)).length =
      3 * inst.triples.length := by
    have htot := linearize3DM_length inst
    simp only [linearize3DM, List.length_append, List.length_map, List.length_finRange] at htot
    omega
  have hgetApp :
      (linearize3DM inst).triples[3 * inst.triples.length + r]'(by rw [linearize3DM_length]; omega) =
      ((List.finRange 3).map fun r0 =>
        let d : Fin (inst.m + inst.triples.length + 3) := ⟨inst.m + inst.triples.length + r0.1, by omega⟩
        (d, d, d))[3 * inst.triples.length + r -
          ((List.finRange inst.triples.length).flatMap (linearize3DMBlock inst)).length]'(by
          simp only [List.length_map, List.length_finRange]; omega) :=
    List.getElem_append_right (le_of_eq_of_le hclen (by omega))
  rw [hgetApp]
  simp only [hclen, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_finRange]
  rfl

/-- Every member of `(linearize3DM inst).triples` has one of the 4 gadget forms (`OFF`, `ON1`,
`ON2`, `DUMMY`). -/
theorem mem_linearize3DM_triples_iff (inst : ThreeDMInst)
    (tr : Fin (linearize3DM inst).m × Fin (linearize3DM inst).m × Fin (linearize3DM inst).m) :
    tr ∈ (linearize3DM inst).triples ↔
      (∃ j : Fin inst.triples.length,
        let t := inst.triples[j.1]
        let f : Fin (linearize3DM inst).m := ⟨inst.m + j.1, by simp [linearize3DM]; omega⟩
        let w : Fin (linearize3DM inst).m := ⟨t.1.1, by have := t.1.2; simp [linearize3DM]; omega⟩
        let x : Fin (linearize3DM inst).m := ⟨t.2.1.1, by have := t.2.1.2; simp [linearize3DM]; omega⟩
        let y : Fin (linearize3DM inst).m := ⟨t.2.2.1, by have := t.2.2.2; simp [linearize3DM]; omega⟩
        tr = (f, f, f) ∨ tr = (w, f, y) ∨ tr = (f, x, f)) ∨
      (∃ r : Fin 3,
        let d : Fin (linearize3DM inst).m :=
          ⟨inst.m + inst.triples.length + r.1, by change _ < inst.m + inst.triples.length + 3; omega⟩
        tr = (d, d, d)) := by
  constructor
  · intro h
    rcases List.mem_append.mp h with hc | hp
    · rcases List.mem_flatMap.mp hc with ⟨j, _, hj⟩
      refine Or.inl ⟨j, ?_⟩
      change tr ∈ [_, _, _] at hj
      rcases List.mem_cons.mp hj with h1 | h23
      · exact Or.inl h1
      · rcases List.mem_cons.mp h23 with h2 | h3
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (List.mem_singleton.mp h3))
    · rcases List.mem_map.mp hp with ⟨r, _, hr⟩
      exact Or.inr ⟨r, hr.symm⟩
  · rintro (⟨j, hj⟩ | ⟨r, hr⟩)
    · refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩)
      change tr ∈ [_, _, _]
      rcases hj with h1 | h2 | h3
      · rw [h1]; exact List.mem_cons_self
      · rw [h2]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [h3]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨r, List.mem_finRange r, hr.symm⟩)

/-- **Linearity of `linearize3DM`:** NO two distinct triple indices `i ≠ j` in
`(linearize3DM inst).triples` share `(w, x)` AND NO two distinct triple indices share `(x, y)`. -/
theorem linearize3DM_linear (inst : ThreeDMInst) :
    (∀ i j : Fin (linearize3DM inst).triples.length,
      ((linearize3DM inst).triples[i.1]).1 = ((linearize3DM inst).triples[j.1]).1 →
      ((linearize3DM inst).triples[i.1]).2.1 = ((linearize3DM inst).triples[j.1]).2.1 →
      i = j) ∧
    (∀ i j : Fin (linearize3DM inst).triples.length,
      ((linearize3DM inst).triples[i.1]).2.1 = ((linearize3DM inst).triples[j.1]).2.1 →
      ((linearize3DM inst).triples[i.1]).2.2 = ((linearize3DM inst).triples[j.1]).2.2 →
      i = j) := by
  have hlen := linearize3DM_length inst
  set T := inst.triples.length
  have hdesc : ∀ i : Fin (linearize3DM inst).triples.length,
      let tr := (linearize3DM inst).triples[i.1]
      (i.1 < 3 * T ∧ i.1 % 3 = 0 ∧
        tr.1.1 = inst.m + i.1 / 3 ∧ tr.2.1.1 = inst.m + i.1 / 3 ∧ tr.2.2.1 = inst.m + i.1 / 3) ∨
      (i.1 < 3 * T ∧ i.1 % 3 = 1 ∧
        tr.1.1 < inst.m ∧ tr.2.1.1 = inst.m + i.1 / 3 ∧ tr.2.2.1 < inst.m) ∨
      (i.1 < 3 * T ∧ i.1 % 3 = 2 ∧
        tr.1.1 = inst.m + i.1 / 3 ∧ tr.2.1.1 < inst.m ∧ tr.2.2.1 = inst.m + i.1 / 3) ∨
      (3 * T ≤ i.1 ∧
        tr.1.1 = inst.m + T + (i.1 - 3 * T) ∧
        tr.2.1.1 = inst.m + T + (i.1 - 3 * T) ∧
        tr.2.2.1 = inst.m + T + (i.1 - 3 * T)) := by
    intro i
    by_cases hlt : i.1 < 3 * T
    · have hq : i.1 / 3 < T := by omega
      have hrm : i.1 % 3 = 0 ∨ i.1 % 3 = 1 ∨ i.1 % 3 = 2 := by omega
      have heq_idx : 3 * (i.1 / 3) + i.1 % 3 = i.1 := by omega
      have hg : (linearize3DM inst).triples[i.1] =
          (linearize3DMBlock inst ⟨i.1 / 3, hq⟩)[i.1 % 3]'(by
            change i.1 % 3 < 3; exact Nat.mod_lt _ (by decide)) := by
        simpa only [heq_idx] using linearize3DM_getElem_core inst ⟨i.1 / 3, hq⟩ (r := i.1 % 3) (by omega)
      have h1 := (inst.triples[i.1 / 3]).1.2
      have h2 := (inst.triples[i.1 / 3]).2.1.2
      have h3 := (inst.triples[i.1 / 3]).2.2.2
      rcases hrm with h0 | h1m | h2m
      · left; simp [hg, h0, hlt, linearize3DMBlock]
      · right; left; simp [hg, h1m, hlt, linearize3DMBlock, h1, h3]
      · right; right; left; simp [hg, h2m, hlt, linearize3DMBlock, h2]
    · right; right; right
      have hsub : i.1 - 3 * inst.triples.length < 3 := by omega
      have heq_idx : 3 * inst.triples.length + (i.1 - 3 * inst.triples.length) = i.1 := by omega
      have hg := linearize3DM_getElem_pad inst hsub
      simp only [heq_idx] at hg
      rw [hg]
      exact ⟨by omega, rfl, rfl, rfl⟩
  constructor
  · intro i j hw hx
    have hwi : ((linearize3DM inst).triples[i.1]).1.1 = ((linearize3DM inst).triples[j.1]).1.1 :=
      congrArg Fin.val hw
    have hxi : ((linearize3DM inst).triples[i.1]).2.1.1 = ((linearize3DM inst).triples[j.1]).2.1.1 :=
      congrArg Fin.val hx
    rcases hdesc i with hi | hi | hi | hi <;> rcases hdesc j with hj | hj | hj | hj <;>
      exact Fin.ext (by omega)
  · intro i j hx hy
    have hxi : ((linearize3DM inst).triples[i.1]).2.1.1 = ((linearize3DM inst).triples[j.1]).2.1.1 :=
      congrArg Fin.val hx
    have hyi : ((linearize3DM inst).triples[i.1]).2.2.1 = ((linearize3DM inst).triples[j.1]).2.2.1 :=
      congrArg Fin.val hy
    rcases hdesc i with hi | hi | hi | hi <;> rcases hdesc j with hj | hj | hj | hj <;>
      exact Fin.ext (by omega)

/-- **Exact `3DM` Equivalence under `linearize3DM`:**
`ThreeDMYes inst ↔ ThreeDMYes (linearize3DM inst)`. -/
theorem threeDMYes_linearize3DM_iff (inst : ThreeDMInst) :
    ThreeDMYes inst ↔ ThreeDMYes (linearize3DM inst) := by
  set m := inst.m
  set T := inst.triples.length
  have hm' : (linearize3DM inst).m = m + T + 3 := rfl
  constructor
  · rintro ⟨f, g, hf, hg, hmem⟩
    classical
    have hex : ∀ w : Fin m, ∃ j : Fin T, inst.triples[j.1] = (w, f w, g w) := by
      intro w
      rcases List.getElem_of_mem (hmem w) with ⟨idx, hlt, heq⟩
      exact ⟨⟨idx, hlt⟩, heq⟩
    let idx : Fin m → Fin T := fun w => Classical.choose (hex w)
    have hidx_val : ∀ w : Fin m, inst.triples[(idx w).1] = (w, f w, g w) :=
      fun w => Classical.choose_spec (hex w)
    have hidx_inj : Function.Injective idx := by
      intro w₁ w₂ heq
      have h1 := (congrArg (fun j : Fin T => inst.triples[j.1]) heq).trans (hidx_val w₂)
      exact congrArg Prod.fst ((hidx_val w₁).symm.trans h1)
    let f' : Fin (linearize3DM inst).m → Fin (linearize3DM inst).m := fun u =>
      if hu : u.1 < m then ⟨m + (idx ⟨u.1, hu⟩).1, by omega⟩
      else if hu2 : u.1 < m + T then
        if hw : ∃ w : Fin m, idx w = ⟨u.1 - m, by omega⟩ then
          ⟨(f (Classical.choose hw)).1, by omega⟩
        else u
      else u
    let g' : Fin (linearize3DM inst).m → Fin (linearize3DM inst).m := fun u =>
      if hu : u.1 < m then ⟨(g ⟨u.1, hu⟩).1, by omega⟩ else u
    have hf'_val : ∀ u : Fin (linearize3DM inst).m,
        (∃ (hu : u.1 < m), (f' u).1 = m + (idx ⟨u.1, hu⟩).1) ∨
        (∃ (_ : ¬u.1 < m) (_ : u.1 < m + T) (w : Fin m),
          (idx w).1 = u.1 - m ∧ (f' u).1 = (f w).1) ∨
        (¬u.1 < m ∧ u.1 < m + T ∧ (∀ w : Fin m, (idx w).1 ≠ u.1 - m) ∧ (f' u).1 = u.1) ∨
        (m + T ≤ u.1 ∧ (f' u).1 = u.1) := by
      intro u
      by_cases h1 : u.1 < m
      · left; exact ⟨h1, by simp [f', h1]⟩
      · by_cases h2 : u.1 < m + T
        · by_cases hw : ∃ w : Fin m, idx w = ⟨u.1 - m, by omega⟩
          · right; left
            refine ⟨h1, h2, Classical.choose hw, congrArg Fin.val (Classical.choose_spec hw), ?_⟩
            simp [f', h1, h2, hw]
          · right; right; left
            refine ⟨h1, h2, fun w hweq => hw ⟨w, Fin.ext hweq⟩, ?_⟩
            simp [f', h1, h2, hw]
        · right; right; right
          exact ⟨by omega, by simp [f', h1, h2]⟩
    have hf'_inj : Function.Injective f' := by
      intro u₁ u₂ heq
      have hv := congrArg Fin.val heq
      rcases hf'_val u₁ with ⟨h1, hv1⟩ | ⟨h1, h1', w1, hj1, hv1⟩ | ⟨h1, h1', hno1, hv1⟩ | ⟨h1, hv1⟩ <;>
        rcases hf'_val u₂ with ⟨h2, hv2⟩ | ⟨h2, h2', w2, hj2, hv2⟩ | ⟨h2, h2', hno2, hv2⟩ | ⟨h2, hv2⟩
      · have hj : idx ⟨u₁.1, h1⟩ = idx ⟨u₂.1, h2⟩ := Fin.ext (by omega)
        have hw := congrArg Fin.val (hidx_inj hj)
        exact Fin.ext hw
      · have := (f w2).2; omega
      · exact absurd (by omega : (idx ⟨u₁.1, h1⟩).1 = u₂.1 - m) (hno2 ⟨u₁.1, h1⟩)
      · have := (idx ⟨u₁.1, h1⟩).2; omega
      · have := (f w1).2; omega
      · have hweq : w1 = w2 := hf.1 (Fin.ext (by omega))
        subst hweq; exact Fin.ext (by omega)
      · have := (f w1).2; omega
      · have := (f w1).2; omega
      · exact absurd (by omega : (idx ⟨u₂.1, h2⟩).1 = u₁.1 - m) (hno1 ⟨u₂.1, h2⟩)
      · have := (f w2).2; omega
      · exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
      · have := (idx ⟨u₂.1, h2⟩).2; omega
      · have := (f w2).2; omega
      · exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
    have hg'_inj : Function.Injective g' := by
      intro u₁ u₂ heq
      have hv := congrArg Fin.val heq
      dsimp only [g'] at hv
      by_cases h1 : u₁.1 < m <;> by_cases h2 : u₂.1 < m
      · simp only [h1, h2, ↓reduceDIte] at hv
        have hw := congrArg Fin.val (hg.1 (Fin.ext hv))
        exact Fin.ext hw
      · simp only [h1, h2, ↓reduceDIte] at hv
        have := (g ⟨u₁.1, h1⟩).2; omega
      · simp only [h1, h2, ↓reduceDIte] at hv
        have := (g ⟨u₂.1, h2⟩).2; omega
      · simp only [h1, h2, ↓reduceDIte] at hv
        exact Fin.ext hv
    refine ⟨f', g', fin_bijective_of_injective hf'_inj, fin_bijective_of_injective hg'_inj, fun u => ?_⟩
    rw [mem_linearize3DM_triples_iff]
    by_cases hu : u.1 < m
    · left
      let w : Fin m := ⟨u.1, hu⟩
      refine ⟨idx w, Or.inr (Or.inl ?_)⟩
      have hv := hidx_val w
      dsimp only [f', g']
      simp only [hu, ↓reduceDIte, Prod.mk.injEq]
      refine ⟨Fin.ext ?_, Fin.ext rfl, Fin.ext ?_⟩
      · exact (congrArg (fun p => p.1.1) hv).symm
      · exact (congrArg (fun p => p.2.2.1) hv).symm
    · by_cases hu2 : u.1 < m + T
      · left
        let j : Fin T := ⟨u.1 - m, by omega⟩
        refine ⟨j, ?_⟩
        by_cases hw : ∃ w : Fin m, idx w = j
        · right; right
          have hcw : idx (Classical.choose hw) = j := Classical.choose_spec hw
          have hv := (congrArg (fun x : Fin T => inst.triples[x.1]) hcw).symm.trans
            (hidx_val (Classical.choose hw))
          dsimp only [f', g']
          simp only [hu, hu2, Prod.mk.injEq, ↓reduceDIte]
          have h1 : (if hw' : ∃ w : Fin m, idx w = j then
              (⟨(f (Classical.choose hw')).1, by omega⟩ : Fin (linearize3DM inst).m) else u) =
              ⟨(inst.triples[j.1]).2.1.1, by have := (inst.triples[j.1]).2.1.2; omega⟩ := by
            simp only [hw, ↓reduceDIte]
            exact Fin.ext (congrArg (fun p => p.2.1.1) hv).symm
          exact ⟨Fin.ext (by dsimp only [j]; omega), h1, Fin.ext (by dsimp only [j]; omega)⟩
        · left
          dsimp only [f', g']
          simp only [hu, hu2, Prod.mk.injEq, ↓reduceDIte]
          have h1 : (if hw' : ∃ w : Fin m, idx w = j then
              (⟨(f (Classical.choose hw')).1, by omega⟩ : Fin (linearize3DM inst).m) else u) =
              ⟨inst.m + j.1, by omega⟩ := by
            simp only [hw, ↓reduceDIte]
            exact Fin.ext (by dsimp only [j]; omega)
          exact ⟨Fin.ext (by dsimp only [j]; omega), h1, Fin.ext (by dsimp only [j]; omega)⟩
      · right
        refine ⟨⟨u.1 - (m + T), by omega⟩, ?_⟩
        dsimp only [f', g']
        simp only [hu, hu2, ↓reduceDIte, Prod.mk.injEq]
        refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> (dsimp only; omega)
  · rintro ⟨f', g', hf', hg', hmem'⟩
    have hstep : ∀ w : Fin m, ∃ j : Fin T,
        (inst.triples[j.1]).1.1 = w.1 ∧
        (f' (f' ⟨w.1, by omega⟩)).1 = (inst.triples[j.1]).2.1.1 ∧
        (g' ⟨w.1, by omega⟩).1 = (inst.triples[j.1]).2.2.1 := by
      intro w
      let w' : Fin (linearize3DM inst).m := ⟨w.1, by omega⟩
      have h1 := hmem' w'
      rcases (mem_linearize3DM_triples_iff inst _).mp h1 with ⟨j1, hj1⟩ | ⟨r, hr⟩
      · rcases hj1 with h | h | h
        · have hv := congrArg (fun p => p.1.1) h; dsimp only [w'] at hv; omega
        · have hw1 : (inst.triples[j1.1]).1.1 = w.1 := by
            have hv := congrArg (fun p => p.1.1) h; dsimp only [w'] at hv; exact hv.symm
          have hfw : (f' w').1 = m + j1.1 := by
            have hv := congrArg (fun p => p.2.1.1) h; dsimp only at hv; exact hv
          have hgw : (g' w').1 = (inst.triples[j1.1]).2.2.1 := by
            have hv := congrArg (fun p => p.2.2.1) h; dsimp only at hv; exact hv
          have h2 := hmem' (f' w')
          rcases (mem_linearize3DM_triples_iff inst _).mp h2 with ⟨j2, hj2⟩ | ⟨r2, hr2⟩
          · rcases hj2 with h' | h' | h'
            · have hEq : f' (f' w') = f' w' := Fin.ext (by
                have h1' := congrArg (fun p => p.1.1) h'; dsimp only at h1'
                have h2' := congrArg (fun p => p.2.1.1) h'; dsimp only at h2'
                omega)
              have hv := congrArg Fin.val (hf'.1 hEq)
              dsimp only [w'] at hv hfw
              omega
            · have hlt := (inst.triples[j2.1]).1.2
              have h1' := congrArg (fun p => p.1.1) h'; dsimp only at h1'; omega
            · have hj12 : j2 = j1 := Fin.ext (by
                have h1' := congrArg (fun p => p.1.1) h'; dsimp only at h1'; omega)
              subst hj12
              have hff : (f' (f' w')).1 = (inst.triples[j2.1]).2.1.1 := by
                have hv := congrArg (fun p => p.2.1.1) h'; dsimp only at hv; exact hv
              exact ⟨j2, hw1, hff, hgw⟩
          · have h1' := congrArg (fun p => p.1.1) hr2; dsimp only at h1'; omega
        · have hv := congrArg (fun p => p.1.1) h; dsimp only [w'] at hv; omega
      · have hv := congrArg (fun p => p.1.1) hr; dsimp only [w'] at hv; omega
    have hlt_ff : ∀ w : Fin m, (f' (f' ⟨w.1, by omega⟩)).1 < m := by
      intro w; rcases hstep w with ⟨j, _, hff, _⟩; have := (inst.triples[j.1]).2.1.2; omega
    have hlt_g : ∀ w : Fin m, (g' ⟨w.1, by omega⟩).1 < m := by
      intro w; rcases hstep w with ⟨j, _, _, hgw⟩; have := (inst.triples[j.1]).2.2.2; omega
    let f : Fin m → Fin m := fun w => ⟨(f' (f' ⟨w.1, by omega⟩)).1, hlt_ff w⟩
    let g : Fin m → Fin m := fun w => ⟨(g' ⟨w.1, by omega⟩).1, hlt_g w⟩
    have hf_inj : Function.Injective f := by
      intro w₁ w₂ heq
      have h1 : f' (f' ⟨w₁.1, by omega⟩) = f' (f' ⟨w₂.1, by omega⟩) :=
        Fin.ext (by have := congrArg Fin.val heq; exact this)
      have h2 := congrArg Fin.val (hf'.1 (hf'.1 h1))
      exact Fin.ext h2
    have hg_inj : Function.Injective g := by
      intro w₁ w₂ heq
      have h1 : g' ⟨w₁.1, by omega⟩ = g' ⟨w₂.1, by omega⟩ :=
        Fin.ext (by have := congrArg Fin.val heq; exact this)
      have h2 := congrArg Fin.val (hg'.1 h1)
      exact Fin.ext h2
    refine ⟨f, g, fin_bijective_of_injective hf_inj, fin_bijective_of_injective hg_inj, fun w => ?_⟩
    rcases hstep w with ⟨j, hw1, hff, hgw⟩
    have heq : (w, f w, g w) = inst.triples[j.1] := by
      ext
      · exact hw1.symm
      · exact hff
      · exact hgw
    rw [heq]
    exact List.getElem_mem _

/-! ### Part 3C: Unified `macro3DMString`, Character Weight `charWt`, and Substring Classification -/

/-- Repetition multiplicity `R = 20 * m + 20` for each element block in `macro3DMString`. -/
def macroReps (m : ℕ) : ℕ := 20 * m + 20

/-- Length-3 element word `M_w = [2w, 2w+1, z_L]` (`z_L = 5m`). -/
def mWordW (m w : ℕ) : List ℕ := [2 * w, 2 * w + 1, 5 * m]

/-- Length-3 element word `M_x = [z_L, 2m+x, z_R]` (`z_R = 5m+1`). -/
def mWordX (m x : ℕ) : List ℕ := [5 * m, 2 * m + x, 5 * m + 1]

/-- Length-3 element word `M_y = [z_R, 3m+2y, 3m+2y+1]`. -/
def mWordY (m y : ℕ) : List ℕ := [5 * m + 1, 3 * m + 2 * y, 3 * m + 2 * y + 1]

/-- Length-7 triple word `T_j = [2w, 2w+1, z_L, 2m+x, z_R, 3m+2y, 3m+2y+1]`. -/
def mWordT (m : ℕ) (tr : Fin m × Fin m × Fin m) : List ℕ :=
  [2 * tr.1.1, 2 * tr.1.1 + 1, 5 * m, 2 * m + tr.2.1.1, 5 * m + 1,
   3 * m + 2 * tr.2.2.1, 3 * m + 2 * tr.2.2.1 + 1]

/-- Ordered list of `3 * m * R + T` sentinel-free blocks for `macro3DMString inst`. -/
def macro3DMBlocks (inst : ThreeDMInst) : List (List ℕ) :=
  ((List.finRange inst.m).flatMap fun w => List.replicate (macroReps inst.m) (mWordW inst.m w.1)) ++
  ((List.finRange inst.m).flatMap fun x => List.replicate (macroReps inst.m) (mWordX inst.m x.1)) ++
  ((List.finRange inst.m).flatMap fun y => List.replicate (macroReps inst.m) (mWordY inst.m y.1)) ++
  (inst.triples.map (mWordT inst.m))

/-- Unified `3DM` macro-compression target string at pointer cost `h = 2` with distinct flanks
`z_L = 5m` and `z_R = 5m + 1`. -/
def macro3DMString (inst : ThreeDMInst) : List ℕ :=
  joinWithSentinels (5 * inst.m + 2) (macro3DMBlocks inst)

/-- Baseline cost `(3*m*R + T + 1) + 2*(3*m*R) + 5*T = 9*m*R + 6*T + 1` of `macro3DMString inst`. -/
def macro3DMBase (inst : ThreeDMInst) : ℕ :=
  9 * inst.m * macroReps inst.m + 6 * inst.triples.length + 1

/-- Alphabet size `5*m + 2 + (3*m*R + T + 1)` of `macro3DMString inst`. -/
def macro3DMAlpha (inst : ThreeDMInst) : ℕ :=
  5 * inst.m + 2 + (3 * inst.m * macroReps inst.m + inst.triples.length + 1)

/-- Linearity predicate on `ThreeDMInst`: no two distinct triple indices share `(w, x)` or
`(x, y)`. -/
def IsLinear3DM (inst : ThreeDMInst) : Prop :=
  (∀ i j : Fin inst.triples.length,
    (inst.triples[i.1]).1 = (inst.triples[j.1]).1 →
    (inst.triples[i.1]).2.1 = (inst.triples[j.1]).2.1 → i = j) ∧
  (∀ i j : Fin inst.triples.length,
    (inst.triples[i.1]).2.1 = (inst.triples[j.1]).2.1 →
    (inst.triples[i.1]).2.2 = (inst.triples[j.1]).2.2 → i = j)

/-- Element-word predicate: `u` is one of the `3 * m` length-3 element words `M_w`, `M_x`, `M_y`. -/
def IsElemWord (m : ℕ) (u : List ℕ) : Prop :=
  (∃ w < m, u = mWordW m w) ∨ (∃ x < m, u = mWordX m x) ∨ (∃ y < m, u = mWordY m y)

/-- Character weight `charWt m a`: `0` on flank symbols `z_L = 5m`, `z_R = 5m + 1`, and `1` on
every other character (element letters and sentinels). -/
def charWt (m a : ℕ) : ℕ :=
  if a = 5 * m ∨ a = 5 * m + 1 then 0 else 1

/-- Additive word weight `wordWt m u = ∑_{a ∈ u} charWt m a`. -/
def wordWt (m : ℕ) (u : List ℕ) : ℕ :=
  (u.map (charWt m)).sum

/-- `wordWt` is additive under list concatenation. -/
theorem wordWt_append (m : ℕ) (u v : List ℕ) :
    wordWt m (u ++ v) = wordWt m u + wordWt m v := by
  simp [wordWt, List.map_append, List.sum_append]

/-- Character-weight evaluation lemmas for non-flank letters and flank letters `z_L`, `z_R`. -/
theorem charWt_eval (m : ℕ) :
    charWt m (5 * m) = 0 ∧ charWt m (5 * m + 1) = 0 ∧
    ∀ a, a ≠ 5 * m → a ≠ 5 * m + 1 → charWt m a = 1 :=
  ⟨by simp [charWt], by simp [charWt], fun a h1 h2 => by simp [charWt, h1, h2]⟩

/-- Exact block weights of `mWordW`, `mWordX`, `mWordY`, and `mWordT`. -/
theorem wordWt_elem_and_triple {m : ℕ} :
    (∀ w < m, wordWt m (mWordW m w) = 2) ∧
    (∀ x < m, wordWt m (mWordX m x) = 1) ∧
    (∀ y < m, wordWt m (mWordY m y) = 2) ∧
    (∀ tr : Fin m × Fin m × Fin m, wordWt m (mWordT m tr) = 5) := by
  rcases charWt_eval m with ⟨hzL, hzR, h1⟩
  refine ⟨fun w hw => ?_, fun x hx => ?_, fun y hy => ?_, fun tr => ?_⟩
  · simp [mWordW, wordWt, hzL, h1 (2 * w) (by omega) (by omega), h1 (2 * w + 1) (by omega) (by omega)]
  · simp [mWordX, wordWt, hzL, hzR, h1 (2 * m + x) (by omega) (by omega)]
  · simp [mWordY, wordWt, hzR, h1 (3 * m + 2 * y) (by omega) (by omega),
      h1 (3 * m + 2 * y + 1) (by omega) (by omega)]
  · have := tr.1.2; have := tr.2.1.2; have := tr.2.2.2
    simp [mWordT, wordWt, hzL, hzR, h1 (2 * tr.1.1) (by omega) (by omega),
      h1 (2 * tr.1.1 + 1) (by omega) (by omega), h1 (2 * m + tr.2.1.1) (by omega) (by omega),
      h1 (3 * m + 2 * tr.2.2.1) (by omega) (by omega),
      h1 (3 * m + 2 * tr.2.2.1 + 1) (by omega) (by omega)]

/-- Exact block count `(macro3DMBlocks inst).length = 3 * m * R + T`. -/
theorem length_macro3DMBlocks (inst : ThreeDMInst) :
    (macro3DMBlocks inst).length = 3 * inst.m * macroReps inst.m + inst.triples.length := by
  simp only [macro3DMBlocks, List.length_append, List.length_map,
    length_finRange_flatMap_replicate]
  ring

/-- Exact length of `macro3DMString inst`: `12 * m * R + 8 * T + 1`. -/
theorem length_macro3DMString (inst : ThreeDMInst) :
    (macro3DMString inst).length = 12 * inst.m * macroReps inst.m + 8 * inst.triples.length + 1 := by
  rw [macro3DMString, length_joinWithSentinels, length_macro3DMBlocks]
  simp only [macro3DMBlocks, List.map_append, List.sum_append]
  rw [sum_map_const _ List.length 3 (fun b hb => by
        rcases List.mem_flatMap.mp hb with ⟨w, _, hw⟩; rw [List.eq_of_mem_replicate hw]; rfl),
      sum_map_const _ List.length 3 (fun b hb => by
        rcases List.mem_flatMap.mp hb with ⟨x, _, hx⟩; rw [List.eq_of_mem_replicate hx]; rfl),
      sum_map_const _ List.length 3 (fun b hb => by
        rcases List.mem_flatMap.mp hb with ⟨y, _, hy⟩; rw [List.eq_of_mem_replicate hy]; rfl),
      sum_map_const _ List.length 7 (fun b hb => by
        rcases List.mem_map.mp hb with ⟨tr, _, rfl⟩; rfl),
      length_finRange_flatMap_replicate, length_finRange_flatMap_replicate,
      length_finRange_flatMap_replicate, List.length_map]
  ring

/-- Every block of `macro3DMBlocks inst` has all characters `< 5 * inst.m + 2` and is `Nodup`. -/
theorem macro3DMBlocks_props (inst : ThreeDMInst) :
    ∀ b ∈ macro3DMBlocks inst, (∀ a ∈ b, a < 5 * inst.m + 2) ∧ b.Nodup := by
  intro b hb
  simp only [macro3DMBlocks, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_replicate, List.mem_map] at hb
  rcases hb with ((⟨w, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨y, _, rfl⟩) | ⟨tr, _, rfl⟩
  · have := w.2
    refine ⟨fun a ha => ?_, ?_⟩
    · simp only [mWordW, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    · simp only [mWordW, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true, not_or]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  · have := x.2
    refine ⟨fun a ha => ?_, ?_⟩
    · simp only [mWordX, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    · simp only [mWordX, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true, not_or]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  · have := y.2
    refine ⟨fun a ha => ?_, ?_⟩
    · simp only [mWordY, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    · simp only [mWordY, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true, not_or]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  · have := tr.1.2; have := tr.2.1.2; have := tr.2.2.2
    refine ⟨fun a ha => ?_, ?_⟩
    · simp only [mWordT, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · simp only [mWordT, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true, not_or]
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩

/-- Exact total weight identity:
`wordWt inst.m (macro3DMString inst) + inst.m * macroReps inst.m = macro3DMBase inst`. -/
theorem wordWt_macro3DMString (inst : ThreeDMInst) :
    wordWt inst.m (macro3DMString inst) + inst.m * macroReps inst.m = macro3DMBase inst := by
  have hjoin : ∀ (base : ℕ) (bs : List (List ℕ)), 5 * inst.m + 2 ≤ base →
      wordWt inst.m (joinWithSentinels base bs) =
        (bs.map (wordWt inst.m)).sum + bs.length + 1 := by
    intro base bs hge
    induction bs generalizing base with
    | nil =>
      simp only [joinWithSentinels, wordWt, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.length_nil]
      rw [(charWt_eval inst.m).2.2 base (by omega) (by omega)]; omega
    | cons b bs ih =>
      simp only [joinWithSentinels, List.map_cons, List.sum_cons, List.length_cons]
      have hhd : wordWt inst.m (base :: (b ++ joinWithSentinels (base + 1) bs)) =
          charWt inst.m base + wordWt inst.m b + wordWt inst.m (joinWithSentinels (base + 1) bs) := by
        simp [wordWt, List.map_append, List.sum_append, Nat.add_assoc]
      rw [hhd, (charWt_eval inst.m).2.2 base (by omega) (by omega), ih (base + 1) (by omega)]; omega
  rw [macro3DMString, hjoin _ _ (le_refl _), length_macro3DMBlocks]
  simp only [macro3DMBlocks, List.map_append, List.sum_append]
  rw [sum_map_const _ (wordWt inst.m) 2 (fun b hb => by
        rcases List.mem_flatMap.mp hb with ⟨w, _, hw⟩
        rw [List.eq_of_mem_replicate hw]; exact wordWt_elem_and_triple.1 w.1 w.2),
      sum_map_const _ (wordWt inst.m) 1 (fun b hb => by
        rcases List.mem_flatMap.mp hb with ⟨x, _, hx⟩
        rw [List.eq_of_mem_replicate hx]; exact wordWt_elem_and_triple.2.1 x.1 x.2),
      sum_map_const _ (wordWt inst.m) 2 (fun b hb => by
        rcases List.mem_flatMap.mp hb with ⟨y, _, hy⟩
        rw [List.eq_of_mem_replicate hy]; exact wordWt_elem_and_triple.2.2.1 y.1 y.2),
      sum_map_const _ (wordWt inst.m) 5 (fun b hb => by
        rcases List.mem_map.mp hb with ⟨tr, _, rfl⟩; exact wordWt_elem_and_triple.2.2.2 tr),
      length_finRange_flatMap_replicate, length_finRange_flatMap_replicate,
      length_finRange_flatMap_replicate, List.length_map]
  unfold macro3DMBase; ring

/-- Complete enumeration of all length-`≥ 3` infixes of `mWordT m tr`: any such infix is either
`mWordW m tr.1`, `mWordX m tr.2.1`, `mWordY m tr.2.2`, OR contains `[2w+1, z_L, 2m+x]` or
`[2m+x, z_R, 3m+2y]` (uniquely identifying `(w, x)` or `(x, y)`), AND every non-`mWordX` infix of
length `≥ 3` has `wordWt ≥ 2`. -/
theorem infix_mWordT_len_ge3 {m : ℕ} {tr : Fin m × Fin m × Fin m} {u : List ℕ}
    (hlen : 3 ≤ u.length) (hinf : u <:+: mWordT m tr) :
    (u = mWordW m tr.1.1 ∨ u = mWordX m tr.2.1.1 ∨ u = mWordY m tr.2.2.1 ∨
      ((2 * tr.1.1 + 1 ∈ u ∧ 2 * m + tr.2.1.1 ∈ u) ∨
       (2 * m + tr.2.1.1 ∈ u ∧ 3 * m + 2 * tr.2.2.1 ∈ u))) ∧
    (u = mWordX m tr.2.1.1 ∨ 2 ≤ wordWt m u) := by
  rcases hinf with ⟨x, y, hxy⟩
  have hsum : x.length + u.length + y.length = 7 := by
    have := congrArg List.length hxy; simp only [List.length_append] at this; exact this
  have hu_eq : u = ((mWordT m tr).drop x.length).take u.length := by
    rw [← hxy, List.append_assoc, List.drop_left, List.take_left]
  rcases charWt_eval m with ⟨hzL, hzR, h1⟩
  have := tr.1.2; have := tr.2.1.2; have := tr.2.2.2
  have ha := h1 (2 * tr.1.1) (by omega) (by omega)
  have hb := h1 (2 * tr.1.1 + 1) (by omega) (by omega)
  have hc := h1 (2 * m + tr.2.1.1) (by omega) (by omega)
  have hd := h1 (3 * m + 2 * tr.2.2.1) (by omega) (by omega)
  have he := h1 (3 * m + 2 * tr.2.2.1 + 1) (by omega) (by omega)
  have hcases : x.length = 0 ∨ x.length = 1 ∨ x.length = 2 ∨ x.length = 3 ∨ x.length = 4 := by omega
  rcases hcases with hx0 | hx1 | hx2 | hx3 | hx4
  · have hl : u.length = 3 ∨ u.length = 4 ∨ u.length = 5 ∨ u.length = 6 ∨ u.length = 7 := by omega
    rcases hl with h | h | h | h | h <;>
      (rw [hu_eq, hx0, h]; simp [mWordT, mWordW, wordWt, hzL, hzR, ha, hb, hc, hd, he])
  · have hl : u.length = 3 ∨ u.length = 4 ∨ u.length = 5 ∨ u.length = 6 := by omega
    rcases hl with h | h | h | h <;>
      (rw [hu_eq, hx1, h]; simp [mWordT, wordWt, hzL, hzR, hb, hc, hd, he])
  · have hl : u.length = 3 ∨ u.length = 4 ∨ u.length = 5 := by omega
    rcases hl with h | h | h <;>
      (rw [hu_eq, hx2, h]; simp [mWordT, mWordX, wordWt, hzL, hzR, hc, hd, he])
  · have hl : u.length = 3 ∨ u.length = 4 := by omega
    rcases hl with h | h <;>
      (rw [hu_eq, hx3, h]; simp [mWordT, wordWt, hzR, hc, hd, he])
  · have hl : u.length = 3 := by omega
    rw [hu_eq, hx4, hl]; simp [mWordT, mWordY, wordWt, hzR, hd, he]

/-- **Exact Repeated Substring Classification (`macro3DM_repeated_len_ge3`):**
For any linear `3DM` instance `inst`, every sentinel-free word `u` of length `≥ 3` that occurs
as an infix of two distinct block indices `i₁ ≠ i₂` of `macro3DMBlocks inst` MUST be one of the
`3 * inst.m` length-3 element words (`IsElemWord inst.m u`). -/
theorem macro3DM_repeated_len_ge3 {inst : ThreeDMInst} (hlin : IsLinear3DM inst)
    {u : List ℕ} (hlen : 3 ≤ u.length)
    {i₁ i₂ : Fin (macro3DMBlocks inst).length} (hne : i₁ ≠ i₂)
    (h1 : u <:+: (macro3DMBlocks inst)[i₁.1]) (h2 : u <:+: (macro3DMBlocks inst)[i₂.1]) :
    IsElemWord inst.m u := by
  have hlen3 : ∀ {b : List ℕ}, b.length = 3 → u <:+: b → u = b := by
    rintro b hb ⟨x, y, hxy⟩
    have hl := congrArg List.length hxy; simp only [List.length_append] at hl
    simpa [List.eq_nil_of_length_eq_zero (by omega : x.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : y.length = 0)] using hxy
  set N0 := 3 * inst.m * macroReps inst.m
  let pre := ((List.finRange inst.m).flatMap fun w => List.replicate (macroReps inst.m) (mWordW inst.m w.1)) ++
    ((List.finRange inst.m).flatMap fun x => List.replicate (macroReps inst.m) (mWordX inst.m x.1)) ++
    ((List.finRange inst.m).flatMap fun y => List.replicate (macroReps inst.m) (mWordY inst.m y.1))
  have hpreLen : pre.length = N0 := by
    simp only [pre, List.length_append, length_finRange_flatMap_replicate]; ring
  have hidx_cls : ∀ i : Fin (macro3DMBlocks inst).length,
      (i.1 < N0 ∧ IsElemWord inst.m (macro3DMBlocks inst)[i.1]) ∨
      (∃ j : Fin inst.triples.length, i.1 = N0 + j.1 ∧
        (macro3DMBlocks inst)[i.1] = mWordT inst.m (inst.triples[j.1])) := by
    intro i
    by_cases hlt : i.1 < N0
    · left; refine ⟨hlt, ?_⟩
      have hmem : (macro3DMBlocks inst)[i.1] ∈ pre := by
        change (pre ++ inst.triples.map (mWordT inst.m))[i.1] ∈ pre
        rw [List.getElem_append_left (by rw [hpreLen]; exact hlt)]
        exact List.getElem_mem _
      simp only [pre, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_replicate] at hmem
      rcases hmem with (⟨w, _, hw⟩ | ⟨x, _, hx⟩) | ⟨y, _, hy⟩
      · exact Or.inl ⟨w.1, w.2, hw⟩
      · exact Or.inr (Or.inl ⟨x.1, x.2, hx⟩)
      · exact Or.inr (Or.inr ⟨y.1, y.2, hy⟩)
    · right
      have hi2 : i.1 < N0 + inst.triples.length := by
        simpa only [length_macro3DMBlocks] using i.2
      have hjlt : i.1 - N0 < inst.triples.length := by omega
      refine ⟨⟨i.1 - N0, hjlt⟩, by dsimp only; omega, ?_⟩
      change (pre ++ inst.triples.map (mWordT inst.m))[i.1] = _
      rw [List.getElem_append_right (by rw [hpreLen]; omega), List.getElem_map]
      simp only [hpreLen]
  have helemLen : ∀ b, IsElemWord inst.m b → b.length = 3 := by
    rintro b (⟨w, _, rfl⟩ | ⟨x, _, rfl⟩ | ⟨y, _, rfl⟩) <;> rfl
  rcases hidx_cls i₁ with ⟨_, he1⟩ | ⟨j₁, hj₁, ht1⟩
  · rwa [hlen3 (helemLen _ he1) h1]
  · rcases hidx_cls i₂ with ⟨_, he2⟩ | ⟨j₂, hj₂, ht2⟩
    · rwa [hlen3 (helemLen _ he2) h2]
    · rw [ht1] at h1; rw [ht2] at h2
      have hneJ : j₁ ≠ j₂ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; omega))
      rcases (infix_mWordT_len_ge3 hlen h1).1 with hW | hX | hY | hpair
      · exact Or.inl ⟨(inst.triples[j₁.1]).1.1, (inst.triples[j₁.1]).1.2, hW⟩
      · exact Or.inr (Or.inl ⟨(inst.triples[j₁.1]).2.1.1, (inst.triples[j₁.1]).2.1.2, hX⟩)
      · exact Or.inr (Or.inr ⟨(inst.triples[j₁.1]).2.2.1, (inst.triples[j₁.1]).2.2.2, hY⟩)
      · have hsub : ∀ a ∈ u, a ∈ mWordT inst.m (inst.triples[j₂.1]) := fun a ha => h2.subset ha
        have := (inst.triples[j₁.1]).1.2; have := (inst.triples[j₁.1]).2.1.2
        have := (inst.triples[j₁.1]).2.2.2; have := (inst.triples[j₂.1]).1.2
        have := (inst.triples[j₂.1]).2.1.2; have := (inst.triples[j₂.1]).2.2.2
        rcases hpair with ⟨hw1, hx1⟩ | ⟨hx1, hy1⟩
        · have hw2 := hsub _ hw1; have hx2 := hsub _ hx1
          simp only [mWordT, List.mem_cons, List.not_mem_nil, or_false] at hw2 hx2
          exact absurd (hlin.1 j₁ j₂ (Fin.ext (by omega)) (Fin.ext (by omega))) hneJ
        · have hx2 := hsub _ hx1; have hy2 := hsub _ hy1
          simp only [mWordT, List.mem_cons, List.not_mem_nil, or_false] at hx2 hy2
          exact absurd (hlin.2 j₁ j₂ (Fin.ext (by omega)) (Fin.ext (by omega))) hneJ

/-- Every sentinel-free infix `u` of `macro3DMString inst` of length `≥ 3` is either `mWordX inst.m x`
(weight `1`) or has `2 ≤ wordWt inst.m u`. -/
theorem macro3DM_len_ge3_wordWt (inst : ThreeDMInst) {u : List ℕ} (hlen : 3 ≤ u.length)
    (hu : ∀ a ∈ u, a < 5 * inst.m + 2) (hinf : u <:+: macro3DMString inst) :
    (∃ x < inst.m, u = mWordX inst.m x) ∨ 2 ≤ wordWt inst.m u := by
  have hne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases infix_block_of_no_sent (5 * inst.m + 2) (macro3DMBlocks inst)
      (fun b hb => (macro3DMBlocks_props inst b hb).1) hne hu hinf with ⟨i, hi⟩
  set b := (macro3DMBlocks inst)[i.1]
  have hmem : b ∈ macro3DMBlocks inst := List.getElem_mem i.2
  simp only [macro3DMBlocks, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_replicate, List.mem_map] at hmem
  have hlen3 : ∀ {b0 : List ℕ}, b0.length = 3 → u <:+: b0 → u = b0 := by
    rintro b0 hb ⟨x, y, hxy⟩
    have hl := congrArg List.length hxy; simp only [List.length_append] at hl
    simpa [List.eq_nil_of_length_eq_zero (by omega : x.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : y.length = 0)] using hxy
  rcases hmem with ((⟨w, _, hw⟩ | ⟨x, _, hx⟩) | ⟨y, _, hy⟩) | ⟨tr, _, ht⟩
  · rw [hw] at hi; rw [hlen3 rfl hi]; exact Or.inr (by rw [wordWt_elem_and_triple.1 w.1 w.2])
  · rw [hx] at hi; rw [hlen3 rfl hi]; exact Or.inl ⟨x.1, x.2, rfl⟩
  · rw [hy] at hi; rw [hlen3 rfl hi]; exact Or.inr (by rw [wordWt_elem_and_triple.2.2.1 y.1 y.2])
  · rw [ht.symm] at hi
    rcases (infix_mWordT_len_ge3 hlen hi).2 with hX | hW
    · exact Or.inl ⟨tr.2.1.1, tr.2.1.2, hX⟩
    · exact Or.inr hW

/-- The 8-symbol block encoding the `j`-th triple `(w, x, y)` of a `3DM` instance `inst`
(`m = inst.m`, `t = inst.triples.length`):
`[sep_j, z_j, z_j, a_j, z_j, b_j, z_j, c_j]`, where
`a_j = w`, `b_j = m + x`, `c_j = 2*m + y`, `z_j = 3*m + j`, and `sep_j = 3*m + t + j`. -/
def attr3DMBlock (m t j : ℕ) (tr : Fin m × Fin m × Fin m) : List ℕ :=
  let a := tr.1.1
  let b := m + tr.2.1.1
  let c := 2 * m + tr.2.2.1
  let z := 3 * m + j
  let sep := 3 * m + t + j
  [sep, z, z, a, z, b, z, c]

/-- The string `T` produced from a `3DM` instance `inst`: concatenation of all `t` 8-symbol triple
blocks followed by the unique trailing sentinel `sep_t = 3 * m + 2 * t`. -/
def attr3DMString (inst : ThreeDMInst) : List ℕ :=
  let t := inst.triples.length
  (List.finRange t).flatMap (fun j => attr3DMBlock inst.m t j.1 (inst.triples[j.1])) ++
    [3 * inst.m + 2 * t]

/-- Exact length `8 * inst.triples.length + 1` of `attr3DMString inst`. -/
theorem length_attr3DMString (inst : ThreeDMInst) :
    (attr3DMString inst).length = 8 * inst.triples.length + 1 := by
  unfold attr3DMString
  rw [List.length_append, List.length_singleton, List.length_flatMap]
  have hmap :
      ((List.finRange inst.triples.length).map
        (fun j => (attr3DMBlock inst.m inst.triples.length j.1 inst.triples[j.1]).length)) =
      List.replicate inst.triples.length 8 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [attr3DMBlock]
  rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- Final sentinel character at index `8 * inst.triples.length` of `attr3DMString inst`. -/
theorem getElem_attr3DMString_last (inst : ThreeDMInst) :
    (attr3DMString inst)[8 * inst.triples.length]'(by rw [length_attr3DMString]; omega) =
      3 * inst.m + 2 * inst.triples.length := by
  unfold attr3DMString
  have hbodyLen :
      ((List.finRange inst.triples.length).flatMap
        (fun j => attr3DMBlock inst.m inst.triples.length j.1 (inst.triples[j.1]))).length =
      8 * inst.triples.length := by
    have h1 := length_attr3DMString inst
    unfold attr3DMString at h1
    rw [List.length_append, List.length_singleton] at h1
    omega
  rw [List.getElem_append_right (by omega)]
  simp [hbodyLen]

/-- Non-dependent character formula for offset `d` in block `j` of `attr3DMString inst`. -/
def attr3DMChar (inst : ThreeDMInst) (j : Fin inst.triples.length) : ℕ → ℕ
  | 0 => 3 * inst.m + inst.triples.length + j.1
  | 1 => 3 * inst.m + j.1
  | 2 => 3 * inst.m + j.1
  | 3 => (inst.triples[j.1]).1.1
  | 4 => 3 * inst.m + j.1
  | 5 => inst.m + (inst.triples[j.1]).2.1.1
  | 6 => 3 * inst.m + j.1
  | _ => 2 * inst.m + (inst.triples[j.1]).2.2.1

/-- Character lookup inside the `8 * inst.triples.length`-character body of `attr3DMString inst`. -/
theorem getElem_attr3DMString_body (inst : ThreeDMInst) {p : ℕ}
    (hp : p < 8 * inst.triples.length) :
    (attr3DMString inst)[p]'(by rw [length_attr3DMString]; omega) =
      attr3DMChar inst ⟨p / 8, by omega⟩ (p % 8) := by
  unfold attr3DMString
  have hflatLen : ∀ L : List (Fin inst.triples.length),
      (L.flatMap (fun j => attr3DMBlock inst.m inst.triples.length j.1
        (inst.triples[j.1]))).length = 8 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have h8 : (attr3DMBlock inst.m inst.triples.length x.1 (inst.triples[x.1])).length = 8 := rfl
      omega
  have hbodyLen :
      ((List.finRange inst.triples.length).flatMap
        (fun j => attr3DMBlock inst.m inst.triples.length j.1 (inst.triples[j.1]))).length =
      8 * inst.triples.length := by
    rw [hflatLen, List.length_finRange]
  rw [List.getElem_append_left (by omega)]
  have hgen : ∀ (L : List (Fin inst.triples.length)) (idx : ℕ) (hidx : idx < 8 * L.length),
      (L.flatMap (fun j => attr3DMBlock inst.m inst.triples.length j.1 (inst.triples[j.1])))[idx]'(by
        rw [hflatLen]; exact hidx) =
      (attr3DMBlock inst.m inst.triples.length (L[idx / 8]'(by omega)).1
        (inst.triples[(L[idx / 8]'(by omega)).1]))[idx % 8]'(by
          change idx % 8 < 8; exact Nat.mod_lt idx (by decide)) := by
    intro L
    induction L with
    | nil => intro idx hidx; simp at hidx
    | cons x xs ih =>
      intro idx hidx
      simp only [List.flatMap_cons]
      have hxlen :
          (attr3DMBlock inst.m inst.triples.length x.1 (inst.triples[x.1])).length = 8 := rfl
      by_cases h8 : idx < 8
      · rw [List.getElem_append_left (by omega)]
        have hd0 : idx / 8 = 0 := Nat.div_eq_of_lt h8
        have hm : idx % 8 = idx := Nat.mod_eq_of_lt h8
        simp only [hd0, hm, List.getElem_cons_zero]
      · rw [List.getElem_append_right (by omega)]
        have hsub : idx - 8 < 8 * xs.length := by rw [List.length_cons] at hidx; omega
        have hdiv : idx / 8 = (idx - 8) / 8 + 1 := by omega
        have hmod : idx % 8 = (idx - 8) % 8 := by omega
        have hih := ih (idx - 8) hsub
        simpa only [hxlen, hdiv, hmod, List.getElem_cons_succ] using hih
  have hfin : (List.finRange inst.triples.length).length = inst.triples.length :=
    List.length_finRange
  have hget := hgen (List.finRange inst.triples.length) p (by omega)
  have hfinElem : ((List.finRange inst.triples.length)[p / 8]'(by omega)).1 = p / 8 := by simp
  rw [hget]
  simp only [hfinElem, attr3DMBlock]
  have hcases : p % 8 = 0 ∨ p % 8 = 1 ∨ p % 8 = 2 ∨ p % 8 = 3 ∨
      p % 8 = 4 ∨ p % 8 = 5 ∨ p % 8 = 6 ∨ p % 8 = 7 := by omega
  rcases hcases with hm | hm | hm | hm | hm | hm | hm | hm <;> simp only [hm, attr3DMChar] <;> rfl

/-- Block-coordinate character lookup at `8 * j + d` (`d < 8`) in `attr3DMString inst`. -/
theorem getElem_attr3DMString_block (inst : ThreeDMInst)
    (j : Fin inst.triples.length) {d : ℕ} (hd : d < 8) :
    (attr3DMString inst)[8 * j.1 + d]'(by rw [length_attr3DMString]; omega) =
      attr3DMChar inst j d := by
  rw [getElem_attr3DMString_body inst (by omega)]
  have hdiv : (8 * j.1 + d) / 8 = j.1 := by omega
  have hmod : (8 * j.1 + d) % 8 = d := by omega
  have hfin : (⟨(8 * j.1 + d) / 8, by omega⟩ : Fin inst.triples.length) = j := Fin.ext hdiv
  rw [hfin, hmod]

/-- Forward `3DM → attr3DMString` string-attractor construction: any YES-instance of `3DM` with
`0 < inst.m` admits a full string attractor of `attr3DMString inst` of size
`≤ 4 * inst.triples.length + inst.m + 1`. -/
theorem exists_attr3DM_attractor_of_yes {inst : ThreeDMInst} (hm0 : inst.m ≠ 0)
    (hYes : ThreeDMYes inst) :
    ∃ Γ : Finset ℕ, IsStringAttractor (attr3DMString inst) Γ ∧
      Γ.card ≤ 4 * inst.triples.length + inst.m + 1 := by
  have hcov : threeDMCovered inst = true := threeDMCovered_of_yes hYes
  have hTpos : 0 < inst.triples.length := by
    rcases hYes with ⟨f, g, _, _, hmem⟩
    exact List.length_pos_of_mem (hmem ⟨0, by omega⟩)
  set t := inst.triples.length
  set T := attr3DMString inst
  have hTlen : T.length = 8 * t + 1 := length_attr3DMString inst
  rcases (threeDMYes_iff_finset inst).mp hYes with ⟨Mset, hMcard, hMmem, hM1, hM2, hM3⟩
  -- Pick a representative index `idxOf tr : Fin t` for each triple `tr ∈ Mset`.
  have hexIdx : ∀ tr : Fin inst.m × Fin inst.m × Fin inst.m,
      tr ∈ Mset → ∃ j : Fin t, inst.triples[j.1] = tr := by
    intro tr htr
    rcases List.getElem_of_mem (hMmem tr htr) with ⟨idx, hlt, heq⟩
    exact ⟨⟨idx, hlt⟩, heq⟩
  classical
  let Midx : Finset (Fin t) :=
    Mset.attach.image fun p => Classical.choose (hexIdx p.1 p.2)
  have hMidx_val : ∀ p : { x // x ∈ Mset },
      inst.triples[(Classical.choose (hexIdx p.1 p.2)).1] = p.1 :=
    fun p => Classical.choose_spec (hexIdx p.1 p.2)
  have hMidx_card : Midx.card = inst.m := by
    rw [← hMcard, ← Finset.card_attach (s := Mset)]
    apply Finset.card_image_of_injective
    intro p1 p2 heq
    dsimp only at heq
    apply Subtype.ext
    rw [← hMidx_val p1, ← hMidx_val p2]
    exact congrArg (fun j : Fin t => inst.triples[j.1]) heq
  have hMidx_cover : ∀ (proj : Fin inst.m × Fin inst.m × Fin inst.m → Fin inst.m),
      (∀ a ∈ Mset, ∀ b ∈ Mset, proj a = proj b → a = b) →
      ∀ v : Fin inst.m, ∃ j ∈ Midx, proj (inst.triples[j.1]) = v := by
    intro proj hinj v
    have himg : Mset.image proj = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_image_of_injOn hinj, hMcard, Finset.card_fin])
    rcases Finset.mem_image.mp (himg.symm ▸ Finset.mem_univ v) with ⟨tr, htr, rfl⟩
    exact ⟨Classical.choose (hexIdx tr htr),
      Finset.mem_image.mpr ⟨⟨tr, htr⟩, Finset.mem_attach _ _, rfl⟩,
      by rw [hMidx_val ⟨tr, htr⟩]⟩
  -- Build Γ: all `t + 1` sentinels `8 * r`, plus `{8j+1, 8j+3, 8j+5, 8j+7}` for `j ∈ Midx`
  -- and `{8j+2, 8j+4, 8j+6}` for `j ∉ Midx`.
  let sentSet : Finset ℕ := (Finset.range (t + 1)).image (fun r => 8 * r)
  let blockPicks : Fin t → Finset ℕ := fun j =>
    if j ∈ Midx then {8 * j.1 + 1, 8 * j.1 + 3, 8 * j.1 + 5, 8 * j.1 + 7}
    else {8 * j.1 + 2, 8 * j.1 + 4, 8 * j.1 + 6}
  let Γ : Finset ℕ := sentSet ∪ (Finset.univ : Finset (Fin t)).biUnion blockPicks
  refine ⟨Γ, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rw [hTlen]
    rcases Finset.mem_union.mp hp with hs | hb
    · rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
      have := Finset.mem_range.mp hr; omega
    · rcases Finset.mem_biUnion.mp hb with ⟨j, _, hj⟩
      by_cases hjm : j ∈ Midx <;>
        simp only [blockPicks, hjm, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
      · rcases hj with rfl | rfl | rfl | rfl <;> omega
      · rcases hj with rfl | rfl | rfl <;> omega
  · intro i q hiq hq
    have hq8 : q < 8 * t + 1 := by omega
    by_cases hsent : (i + 7) / 8 ≤ q / 8
    · refine ⟨i, q, hiq, hq, rfl, 8 * (q / 8), ?_, by omega, by omega⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q / 8, Finset.mem_range.mpr (by omega), rfl⟩)
    · set j := i / 8
      have hjlt : j < t := by omega
      let jFin : Fin t := ⟨j, hjlt⟩
      have hsubBlock : ∀ jf : Fin t, blockPicks jf ⊆ Γ := fun jf x hx =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨jf, Finset.mem_univ _, hx⟩)
      by_cases hlen2 : i < q
      · have hex : ∃ x ∈ blockPicks jFin, i ≤ x ∧ x ≤ q := by
          by_cases hjm : jFin ∈ Midx <;>
            simp only [blockPicks, hjm, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
          · by_cases h1 : i ≤ 8 * j + 1
            · exact ⟨8 * j + 1, Or.inl rfl, h1, by omega⟩
            · by_cases h3 : i ≤ 8 * j + 3
              · exact ⟨8 * j + 3, Or.inr (Or.inl rfl), h3, by omega⟩
              · by_cases h5 : i ≤ 8 * j + 5
                · exact ⟨8 * j + 5, Or.inr (Or.inr (Or.inl rfl)), h5, by omega⟩
                · exact ⟨8 * j + 7, Or.inr (Or.inr (Or.inr rfl)), by omega, by omega⟩
          · by_cases h2 : i ≤ 8 * j + 2
            · exact ⟨8 * j + 2, Or.inl rfl, h2, by omega⟩
            · by_cases h4 : i ≤ 8 * j + 4
              · exact ⟨8 * j + 4, Or.inr (Or.inl rfl), h4, by omega⟩
              · exact ⟨8 * j + 6, Or.inr (Or.inr rfl), by omega, by omega⟩
        rcases hex with ⟨x, hx, h1, h2⟩
        exact ⟨i, q, hiq, hq, rfl, x, hsubBlock jFin hx, h1, h2⟩
      · have hqi : q = i := by omega
        subst q
        have hsingle : ∀ p (hp : p < T.length), T[p] = T[i] → p ∈ Γ →
            ∃ i' j', i' ≤ j' ∧ j' < T.length ∧
              substringInclusive T i' j' = substringInclusive T i i ∧
              ∃ x ∈ Γ, i' ≤ x ∧ x ≤ j' := by
          intro p hp heq hpΓ
          refine ⟨p, p, le_refl _, hp, ?_, p, hpΓ, le_refl _, le_refl _⟩
          rw [substringInclusive_eq_subslice, substringInclusive_eq_subslice]
          have hp1 : p + 1 - p = 1 := by omega
          have hi1 : i + 1 - i = 1 := by omega
          rw [hp1, hi1]
          apply subslice_eq_of_forall_getElem? (by omega) (by omega)
          intro r hr
          have hr0 : r = 0 := by omega
          subst hr0
          simp only [Nat.add_zero, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hq, heq]
        have hlen' := length_attr3DMString inst
        have hgeti := getElem_attr3DMString_body inst (p := i) (by omega)
        have hzCov : T[i] = 3 * inst.m + j →
            ∃ i' j', i' ≤ j' ∧ j' < T.length ∧
              substringInclusive T i' j' = substringInclusive T i i ∧
              ∃ x ∈ Γ, i' ≤ x ∧ x ≤ j' := by
          intro hTi
          by_cases hjm : jFin ∈ Midx
          · refine hsingle (8 * j + 1) (by omega) ?_ (hsubBlock jFin (by simp [blockPicks, hjm, jFin]))
            change (attr3DMString inst)[8 * j + 1]'(by omega) = T[i]
            rw [hTi, getElem_attr3DMString_block inst jFin (d := 1) (by decide)]; rfl
          · refine hsingle (8 * j + 2) (by omega) ?_ (hsubBlock jFin (by simp [blockPicks, hjm, jFin]))
            change (attr3DMString inst)[8 * j + 2]'(by omega) = T[i]
            rw [hTi, getElem_attr3DMString_block inst jFin (d := 2) (by decide)]; rfl
        have hmod : i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨
            i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
        rcases hmod with hm | hm | hm | hm | hm | hm | hm
        · exact hzCov (by rw [show T[i] = (attr3DMString inst)[i] from rfl, hgeti]; simp [hm, attr3DMChar, j])
        · exact hzCov (by rw [show T[i] = (attr3DMString inst)[i] from rfl, hgeti]; simp [hm, attr3DMChar, j])
        · rcases hMidx_cover Prod.fst hM1 (inst.triples[j]).1 with ⟨j', hj'M, hj'eq⟩
          refine hsingle (8 * j'.1 + 3) (by omega) ?_ (hsubBlock j' (by simp [blockPicks, hj'M]))
          change (attr3DMString inst)[8 * j'.1 + 3]'(by omega) = (attr3DMString inst)[i]'hq
          rw [hgeti, getElem_attr3DMString_block inst j' (d := 3) (by decide)]
          simp only [hm, attr3DMChar]; exact congrArg Fin.val hj'eq
        · exact hzCov (by rw [show T[i] = (attr3DMString inst)[i] from rfl, hgeti]; simp [hm, attr3DMChar, j])
        · rcases hMidx_cover (fun p => p.2.1) hM2 (inst.triples[j]).2.1 with ⟨j', hj'M, hj'eq⟩
          refine hsingle (8 * j'.1 + 5) (by omega) ?_ (hsubBlock j' (by simp [blockPicks, hj'M]))
          change (attr3DMString inst)[8 * j'.1 + 5]'(by omega) = (attr3DMString inst)[i]'hq
          rw [hgeti, getElem_attr3DMString_block inst j' (d := 5) (by decide)]
          simp only [hm, attr3DMChar]; exact congrArg (fun u : Fin inst.m => inst.m + u.1) hj'eq
        · exact hzCov (by rw [show T[i] = (attr3DMString inst)[i] from rfl, hgeti]; simp [hm, attr3DMChar, j])
        · rcases hMidx_cover (fun p => p.2.2) hM3 (inst.triples[j]).2.2 with ⟨j', hj'M, hj'eq⟩
          refine hsingle (8 * j'.1 + 7) (by omega) ?_ (hsubBlock j' (by simp [blockPicks, hj'M]))
          change (attr3DMString inst)[8 * j'.1 + 7]'(by omega) = (attr3DMString inst)[i]'hq
          rw [hgeti, getElem_attr3DMString_block inst j' (d := 7) (by decide)]
          simp only [hm, attr3DMChar]; exact congrArg (fun u : Fin inst.m => 2 * inst.m + u.1) hj'eq
  · -- Cardinality bound: `Γ.card ≤ (t + 1) + 3 * t + m = 4 * t + m + 1`.
    have hsentCard : sentSet.card ≤ t + 1 := by
      calc sentSet.card ≤ (Finset.range (t + 1)).card := Finset.card_image_le
        _ = t + 1 := Finset.card_range _
    have hbiCard :
        ((Finset.univ : Finset (Fin t)).biUnion blockPicks).card ≤ 3 * t + inst.m := by
      calc ((Finset.univ : Finset (Fin t)).biUnion blockPicks).card
          ≤ ∑ j : Fin t, (blockPicks j).card := Finset.card_biUnion_le
        _ ≤ ∑ j : Fin t, (3 + if j ∈ Midx then 1 else 0) := by
            apply Finset.sum_le_sum
            intro j _
            by_cases hjm : j ∈ Midx
            · simp only [blockPicks, hjm, ↓reduceIte]
              have h1 := Finset.card_insert_le (8 * j.1 + 1) {8 * j.1 + 3, 8 * j.1 + 5, 8 * j.1 + 7}
              have h2 := Finset.card_insert_le (8 * j.1 + 3) {8 * j.1 + 5, 8 * j.1 + 7}
              have h3 := Finset.card_insert_le (8 * j.1 + 5) ({8 * j.1 + 7} : Finset ℕ)
              simp only [Finset.card_singleton] at h3
              omega
            · simp only [blockPicks, hjm, ↓reduceIte]
              have h1 := Finset.card_insert_le (8 * j.1 + 2) {8 * j.1 + 4, 8 * j.1 + 6}
              have h2 := Finset.card_insert_le (8 * j.1 + 4) ({8 * j.1 + 6} : Finset ℕ)
              simp only [Finset.card_singleton] at h2
              omega
        _ = 3 * t + Midx.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, Nat.mul_comm, Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.univ_inter, Nat.cast_id]
        _ = 3 * t + inst.m := by rw [hMidx_card]
    calc Γ.card
        ≤ sentSet.card + ((Finset.univ : Finset (Fin t)).biUnion blockPicks).card :=
          Finset.card_union_le _ _
      _ ≤ (t + 1) + (3 * t + inst.m) := Nat.add_le_add hsentCard hbiCard
      _ = 4 * t + inst.m + 1 := by ring


end Macro3DMCore

end PNP.KNP23SubstringComplexityDeltaCore

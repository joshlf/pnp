/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Boppana97AverageSensitivityCore
import PNP.Boppana97DNFInfluenceBoundCore
import PNP.Rossman19CriticalityCore

/-!
# Cover-Size-Refined Switching Encoding and Fourier Norm Bounds (`LT21`)

This module mechanizes the cover-size-refined Razborov switching-lemma encoding and its Fourier
`L₁` and `L₂` consequences from Victor Lecomte and Li-Yang Tan, *"Sharper bounds on the Fourier
concentration of DNFs"* (*62nd IEEE FOCS*, 2021, `https://doi.org/10.1109/FOCS52979.2021.00094`;
`https://doi.org/10.48550/arXiv.2109.04525`).

## Main Results

1. **Read-`k` DNFs, Uniform-Width DNFs, and `{0, 1}` vs. `{±1}` Fourier Bridges (`Section 1`):**
   - `dnfVarRead`, `dnfHasRead`, `dnfHasExactVarWidth`, `ReadKDNF`, `dnfClean` (dropping
     contradictory terms), `termDedupVars` / `dnfNormalize` (deduplicating literals per term
     without changing semantics, variable sets, size, or read), and `bool01` alongside exact
     scaling `fourierCoeff_pm1_eq_neg_two_mul_bool01`.
2. **Restriction-Depth Fourier Coefficient Bounds (`Section 2`):**
   - `restrOfS`, `mkRestr`, exact restriction-averaging identity `fourierCoeff_eq_avg_restrOfS`,
     **`Lemma 7`** (`lt21_lemma7_pm1`, `lt21_lemma7_bool01`), and **`Lemma 10`**
     (`lt21_lemma10_level_l1_le_card`).
3. **Repaired Cover-Size Encoding & Exact Bijection (`Section 3`):**
   - Fully computable `coverEncode` (`Algorithm 1` with repaired line-8 satisfaction invariant
     `T_j(x^{dt} ∘ x^{sat}_{S_j}) ≡ 1` and canonical increasing `Fin n` order in `c` and `a`)
     and `coverDecode` (`Algorithm 2`).
   - Existence of decision-tree-depth-preserving partial extensions (`exists_dtDepth_preserving`),
     **repaired `Claim 13`** (`coverEncode_invariants`, relaxing the false printed `l < d` to
     `l ≤ d`), **`Claim 14`** (`coverDecode_coverEncode` with explicit falsification invariant),
     and **`Lemma 11`** (`lt21_lemma11_mansour_l1_bound`, warmup Mansour `L₁` bound).
4. **Modal Cover Families `S_{d, u}`, `numCovers`, and `L₁`/`L₂` Bounds (`Section 4`):**
   - **`Fact 16`** (`lt21_fact16_cover_properties`), **`Definition 17`** (`familySdu`),
     **`Lemma 18`** (`lt21_lemma18_abs_fourier_Sdu`), **`Lemma 19`** (`lt21_lemma19_sum_Sdu_card`),
     **`Lemma 20`** (`lt21_lemma20_onenorm_Sdu`), **`Definition 21`** (`coverSet`, `numCovers`),
     **`Lemma 22`** (`lt21_lemma22_prob_le_numCovers`), and **`Lemma 23`**
     (`lt21_lemma23_twonorm_Sdu`).
5. **Kernel-Checked `decide` Witnesses (`Section 5`):**
   - `or3_claim13_eq_witness`: concrete `OR_3` witness refuting the printed strict `l < d` bound
     (`cover.card = 3 = d`) and checking exact round-trip decoding.
   - `nonMono_dnf_encode_decode_witness`: exact round-trip decoding on a non-monotone mixed-width
     read-2 DNF.
-/

set_option autoImplicit false

namespace PNP.LT21DNFCoverEncodingCore

open scoped BigOperators
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Rossman19CriticalityCore

/-! ## Section 1: Read-`k` DNFs, Normalization, and `{0, 1}` Fourier Bridge -/

/-- Number of terms in DNF `F` that mention variable `v`. -/
def dnfVarRead {n : ℕ} (F : DNF n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin F.length => v ∈ (F.get j).vars)).card

/-- Read-`k` predicate for a DNF: every variable occurs in at most `k` terms. -/
def dnfHasRead {n : ℕ} (F : DNF n) (k : ℕ) : Prop :=
  ∀ v : Fin n, dnfVarRead F v ≤ k

/-- Exact variable-width predicate: every term mentions exactly `w` distinct variables. -/
def dnfHasExactVarWidth {n : ℕ} (F : DNF n) (w : ℕ) : Prop :=
  ∀ T ∈ F, T.vars.card = w

/-- Bundled width-`w`, read-`k` DNF on `n` Boolean variables. -/
structure ReadKDNF (n w k : ℕ) where
  -- Underlying DNF formula.
  dnf : DNF n
  -- Every term mentions at most `w` distinct variables.
  width_le : dnf.hasVarWidth w
  -- Every variable occurs in at most `k` terms.
  read_le : dnfHasRead dnf k

/-- Monotonicity of `dnfHasRead` in `k`. -/
theorem dnfHasRead_mono {n k₁ k₂ : ℕ} {F : DNF n} (h : dnfHasRead F k₁) (hle : k₁ ≤ k₂) :
    dnfHasRead F k₂ :=
  fun v => (h v).trans hle

/-- Exact variable-width `w` implies variable-width at most `w`. -/
theorem dnfHasExactVarWidth_toVarWidth {n w : ℕ} {F : DNF n} (h : dnfHasExactVarWidth F w) :
    F.hasVarWidth w :=
  fun T hT => le_of_eq (h T hT)

/-- Filtering terms of a DNF never increases `dnfVarRead`. -/
theorem dnfVarRead_filter_le {n : ℕ} (F : DNF n) (p : Term n → Bool) (v : Fin n) :
    dnfVarRead (F.filter p) v ≤ dnfVarRead F v := by
  have hcount : ∀ (G : DNF n),
      dnfVarRead G v = G.countP (fun T => decide (v ∈ T.vars)) := by
    intro G
    unfold dnfVarRead
    induction G with
    | nil => simp
    | cons T Ts ih =>
        rw [List.countP_cons]
        have hsplit :
            (Finset.univ.filter (fun j : Fin (T :: Ts).length =>
                v ∈ ((T :: Ts).get j).vars)).card =
              (if v ∈ T.vars then 1 else 0) +
                (Finset.univ.filter (fun j : Fin Ts.length =>
                  v ∈ (Ts.get j).vars)).card := by
          rw [Finset.card_filter, Finset.card_filter]
          exact Fin.sum_univ_succ (n := Ts.length)
            (fun j : Fin (Ts.length + 1) => if v ∈ ((T :: Ts).get j).vars then 1 else 0)
        rw [hsplit, ih]
        by_cases hv : v ∈ T.vars <;> simp [hv, Nat.add_comm]
  rw [hcount, hcount]
  induction F with
  | nil => simp
  | cons T Ts ih =>
      simp only [List.filter_cons]
      cases p T
      · simp only [Bool.false_eq_true, ↓reduceIte, List.countP_cons]
        omega
      · simp only [↓reduceIte, List.countP_cons]
        omega

/-- Filtering terms of a DNF preserves `dnfHasRead k`. -/
theorem dnfHasRead_filter {n k : ℕ} {F : DNF n} (h : dnfHasRead F k) (p : Term n → Bool) :
    dnfHasRead (F.filter p) k :=
  fun v => (dnfVarRead_filter_le F p v).trans (h v)

/-- Drop all contradictory terms (`x_i ∧ ¬x_i`) from a DNF without changing its semantics. -/
def dnfClean {n : ℕ} (F : DNF n) : DNF n :=
  F.filter (fun T => !T.isContradictory)

/-- `dnfClean F` computes the exact same Boolean function as `F`. -/
theorem dnfClean_eval {n : ℕ} (F : DNF n) (x : Fin n → Bool) :
    (dnfClean F).eval x = F.eval x := by
  unfold dnfClean DNF.eval
  induction F with
  | nil => rfl
  | cons T Ts ih =>
      simp only [List.filter_cons, List.any_cons]
      cases hc : T.isContradictory
      · simp [ih]
      · simp [Term.eval_eq_false_of_contradictory hc x, ih]

/-- Every term in `dnfClean F` is non-contradictory. -/
theorem dnfClean_not_contradictory {n : ℕ} (F : DNF n) {T : Term n} (hT : T ∈ dnfClean F) :
    T.isContradictory = false := by
  have h := (List.mem_filter.mp hT).2
  cases hc : T.isContradictory <;> simp_all

/-- `dnfClean F` has length at most `F.length`. -/
theorem dnfClean_length_le {n : ℕ} (F : DNF n) : (dnfClean F).length ≤ F.length :=
  List.length_filter_le _ _

/-- `dnfClean F` preserves `hasVarWidth`. -/
theorem dnfClean_hasVarWidth {n w : ℕ} {F : DNF n} (h : F.hasVarWidth w) :
    (dnfClean F).hasVarWidth w :=
  fun T hT => h T (List.mem_filter.mp hT).1

/-- `dnfClean F` preserves `dnfHasExactVarWidth`. -/
theorem dnfClean_hasExactVarWidth {n w : ℕ} {F : DNF n} (h : dnfHasExactVarWidth F w) :
    dnfHasExactVarWidth (dnfClean F) w :=
  fun T hT => h T (List.mem_filter.mp hT).1

/-- `dnfClean F` preserves `dnfHasRead`. -/
theorem dnfClean_hasRead {n k : ℕ} {F : DNF n} (h : dnfHasRead F k) :
    dnfHasRead (dnfClean F) k :=
  dnfHasRead_filter h _

/-- Canonical increasing list of distinct variables appearing in `T`. -/
def termVarsList {n : ℕ} (T : Term n) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (v ∈ T.map Lit.var))

/-- `termVarsList T` has no duplicates. -/
theorem termVarsList_nodup {n : ℕ} (T : Term n) : (termVarsList T).Nodup :=
  (List.nodup_finRange n).filter _

/-- `termVarsList T` contains exactly the elements of `T.vars`. -/
theorem termVarsList_toFinset {n : ℕ} (T : Term n) : (termVarsList T).toFinset = T.vars := by
  ext v
  simp [termVarsList, Term.vars]

/-- `(termVarsList T).length = T.vars.card`. -/
theorem termVarsList_length {n : ℕ} (T : Term n) : (termVarsList T).length = T.vars.card := by
  rw [← List.toFinset_card_of_nodup (termVarsList_nodup T), termVarsList_toFinset]

/-- Canonical deduplicated term on a non-contradictory term's distinct variables. -/
def termDedupVars {n : ℕ} (T : Term n) : Term n :=
  (termVarsList T).map (fun v => ⟨v, termSatVal T v⟩)

/-- `termDedupVars T` has length equal to `T.vars.card`. -/
theorem termDedupVars_length {n : ℕ} (T : Term n) : (termDedupVars T).length = T.vars.card := by
  simp [termDedupVars, termVarsList_length]

/-- `termDedupVars T` mentions the exact same variable set as `T`. -/
theorem termDedupVars_vars {n : ℕ} (T : Term n) : (termDedupVars T).vars = T.vars := by
  ext v
  simp [termDedupVars, Term.vars, termVarsList]

/-- For a non-contradictory term `T`, `termDedupVars T` evaluates identically to `T`. -/
theorem termDedupVars_eval {n : ℕ} {T : Term n} (hnc : T.isContradictory = false)
    (x : Fin n → Bool) : Term.eval x (termDedupVars T) = Term.eval x T := by
  have hcons : ∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁.var = l₂.var → l₁.pos = l₂.pos := by
    intro l₁ hl₁ l₂ hl₂ hv
    by_contra hp
    have hc : T.isContradictory = true := by
      unfold Term.isContradictory
      exact List.any_eq_true.mpr
        ⟨l₁, hl₁, List.any_eq_true.mpr ⟨l₂, hl₂, decide_eq_true ⟨hv, hp⟩⟩⟩
    rw [hnc] at hc; cases hc
  have hsat : ∀ l ∈ T, termSatVal T l.var = l.pos := by
    intro l hl
    unfold termSatVal
    cases hf : T.find? (fun l' => decide (l'.var = l.var)) with
    | none =>
        have := List.find?_eq_none.mp hf l hl
        simp at this
    | some l' =>
        have hmem := List.mem_of_find?_eq_some hf
        have hvar : l'.var = l.var :=
          of_decide_eq_true (List.find?_some (p := fun l' : Lit n => decide (l'.var = l.var)) hf)
        exact hcons l' hmem l hl hvar
  apply Bool.eq_iff_iff.mpr
  unfold Term.eval
  simp only [List.all_eq_true, termDedupVars, List.mem_map, termVarsList, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · intro h l hl
    have h1 := h ⟨l.var, termSatVal T l.var⟩ ⟨l.var, ⟨l, hl, rfl⟩, rfl⟩
    rw [hsat l hl] at h1
    exact h1
  · intro h l' hl'
    rcases hl' with ⟨v, hv, rfl⟩
    obtain ⟨l, hlT, rfl⟩ := hv
    have h1 := h l hlT
    rw [hsat l hlT]
    exact h1

/-- Normalize a DNF by dropping contradictory terms and deduplicating each term's literals so
literal length equals variable width. -/
def dnfNormalize {n : ℕ} (F : DNF n) : DNF n :=
  (dnfClean F).map termDedupVars

/-- `dnfNormalize F` computes the exact same Boolean function as `F`. -/
theorem dnfNormalize_eval {n : ℕ} (F : DNF n) (x : Fin n → Bool) :
    (dnfNormalize F).eval x = F.eval x := by
  rw [← dnfClean_eval F x]
  unfold dnfNormalize DNF.eval
  have hgen : ∀ (G : DNF n), (∀ T ∈ G, T.isContradictory = false) →
      (G.map termDedupVars).any (Term.eval x) = G.any (Term.eval x) := by
    intro G
    induction G with
    | nil => intro _; rfl
    | cons T Ts ih =>
        intro hG
        simp only [List.map_cons, List.any_cons]
        rw [termDedupVars_eval (hG T List.mem_cons_self) x,
          ih (fun U hU => hG U (List.mem_cons_of_mem T hU))]
  exact hgen (dnfClean F) (fun T hT => dnfClean_not_contradictory F hT)

/-- `dnfNormalize F` converts `F.hasVarWidth w` into literal-length width `hasWidth w`. -/
theorem dnfNormalize_hasWidth {n w : ℕ} {F : DNF n} (h : F.hasVarWidth w) :
    (dnfNormalize F).hasWidth w := by
  intro T hT
  obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT
  rw [termDedupVars_length]
  exact dnfClean_hasVarWidth h U hU

/-- `dnfNormalize F` preserves `dnfHasRead`. -/
theorem dnfNormalize_hasRead {n k : ℕ} {F : DNF n} (h : dnfHasRead F k) :
    dnfHasRead (dnfNormalize F) k := by
  intro v
  have hlen : (dnfNormalize F).length = (dnfClean F).length := by simp [dnfNormalize]
  have hvr : dnfVarRead (dnfNormalize F) v = dnfVarRead (dnfClean F) v := by
    unfold dnfVarRead
    refine Finset.card_bij (fun j _ => Fin.cast hlen j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hget : (dnfNormalize F).get j = termDedupVars ((dnfClean F).get (Fin.cast hlen j)) := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp only [dnfNormalize, List.getElem_map]
        rfl
      rwa [hget, termDedupVars_vars] at hj
    · intro j₁ _ j₂ _ heq
      have hval : j₁.val = j₂.val := by simpa using congrArg Fin.val heq
      exact Fin.ext hval
    · intro j hj
      refine ⟨Fin.cast hlen.symm j, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hget : (dnfNormalize F).get (Fin.cast hlen.symm j) = termDedupVars ((dnfClean F).get j) := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp only [dnfNormalize, List.getElem_map]
        rfl
      rw [hget, termDedupVars_vars]
      exact hj
  rw [hvr]
  exact dnfClean_hasRead h v

/-- `{0, 1}`-valued real encoding of a Boolean function: `true ↦ 1`, `false ↦ 0`. -/
def bool01 {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℝ :=
  if f x then 1 else 0

/-- Pointwise relation between `pm1` and `bool01`: `pm1 f x = 1 - 2 * bool01 f x`. -/
theorem pm1_eq_one_sub_two_bool01 {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    pm1 f x = 1 - 2 * bool01 f x := by
  unfold pm1 boolSign bool01
  cases f x <;> norm_num

/-- `|bool01 f x| ≤ 1` for every input `x`. -/
theorem abs_bool01_le_one {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    |bool01 f x| ≤ 1 := by
  unfold bool01
  cases f x <;> norm_num

/-- `|pm1 f x| = 1` for every input `x`. -/
theorem abs_pm1_eq_one {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    |pm1 f x| = 1 := by
  unfold pm1 boolSign
  cases f x <;> norm_num

/-- `|fourierChar S x| = 1` for every subset `S` and assignment `x`. -/
theorem abs_fourierChar_eq_one {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    |fourierChar S x| = 1 := by
  unfold fourierChar
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  unfold boolSign
  cases x i <;> norm_num

/-- Any `[-1, 1]`-bounded real function has all Fourier coefficients bounded in absolute value
by `1`. -/
theorem abs_fourierCoeff_le_one_of_abs_le_one {n : ℕ} {g : (Fin n → Bool) → ℝ}
    (hg : ∀ x, |g x| ≤ 1) (S : Finset (Fin n)) : |fourierCoeff g S| ≤ 1 := by
  unfold fourierCoeff
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc
    (2 : ℝ)⁻¹ ^ n * |∑ x : Fin n → Bool, g x * fourierChar S x|
        ≤ (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, |g x * fourierChar S x| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (2 : ℝ)⁻¹ ^ n * ∑ _x : Fin n → Bool, (1 : ℝ) := by
          gcongr with x _
          rw [abs_mul, abs_fourierChar_eq_one, mul_one]
          exact hg x
    _ = (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, card_boolFun, nsmul_eq_mul, mul_one]
          norm_cast
    _ = 1 := by rw [← mul_pow]; norm_num

/-- On every nonempty set `S`, `fourierCoeff (pm1 f) S = -2 * fourierCoeff (bool01 f) S`. -/
theorem fourierCoeff_pm1_eq_neg_two_mul_bool01 {n : ℕ} (f : (Fin n → Bool) → Bool)
    {S : Finset (Fin n)} (hS : S ≠ ∅) :
    fourierCoeff (pm1 f) S = -2 * fourierCoeff (bool01 f) S := by
  unfold fourierCoeff
  simp_rw [pm1_eq_one_sub_two_bool01, sub_mul, one_mul]
  rw [Finset.sum_sub_distrib, sum_fourierChar S, ite_eq_right hS, zero_sub]
  have h2 : ∑ x : Fin n → Bool, 2 * bool01 f x * fourierChar S x =
      2 * ∑ x : Fin n → Bool, bool01 f x * fourierChar S x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [h2]
  ring

/-- On `S = ∅`, `fourierCoeff (bool01 f) ∅ = acceptProb f`. -/
theorem fourierCoeff_bool01_empty {n : ℕ} (f : (Fin n → Bool) → Bool) :
    fourierCoeff (bool01 f) ∅ = acceptProb f := by
  unfold fourierCoeff acceptProb bool01 fourierChar
  congr 1
  simp only [Finset.prod_empty, mul_one, Finset.card_filter]
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  cases f x <;> simp

/-- On `S = ∅`, `fourierCoeff (pm1 f) ∅ = 1 - 2 * acceptProb f`. -/
theorem fourierCoeff_pm1_empty {n : ℕ} (f : (Fin n → Bool) → Bool) :
    fourierCoeff (pm1 f) ∅ = 1 - 2 * acceptProb f := by
  rw [← fourierCoeff_bool01_empty]
  unfold fourierCoeff
  simp_rw [pm1_eq_one_sub_two_bool01, sub_mul, one_mul]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ x : Fin n → Bool, fourierChar (∅ : Finset (Fin n)) x = (2 : ℝ) ^ n := by
    simp [fourierChar]
  have h2 : ∑ x : Fin n → Bool, 2 * bool01 f x * fourierChar (∅ : Finset (Fin n)) x =
      2 * ∑ x : Fin n → Bool, bool01 f x * fourierChar (∅ : Finset (Fin n)) x := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  rw [h1, h2, mul_sub]
  have hpow : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [hpow]
  ring

/-! ## Section 2: Restrictions Outside `S` and Lemmas 7 & 10 -/

/-- Build the restriction leaving `S` free (`none`) and fixing every `i ∉ S` to `some (x i)`. -/
def mkRestr {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : Restriction n :=
  fun i => if i ∈ S then none else some (x i)

/-- The set of restrictions whose free variables are exactly `S`. -/
def restrOfS {n : ℕ} (S : Finset (Fin n)) : Finset (Restriction n) :=
  Finset.univ.filter (fun ρ : Restriction n => stars ρ = S)

/-- `stars (mkRestr S x) = S`. -/
@[simp]
theorem stars_mkRestr {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    stars (mkRestr S x) = S := by
  ext i
  simp [stars, mkRestr]

/-- `mkRestr S x ∈ restrOfS S`. -/
theorem mkRestr_mem_restrOfS {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    mkRestr S x ∈ restrOfS S := by
  simp [restrOfS]

/-- Helper: `i ∈ stars ρ` implies `ρ i = none`. -/
theorem stars_eq_none_of_mem {n : ℕ} {ρ : Restriction n} {i : Fin n} (h : i ∈ stars ρ) :
    ρ i = none :=
  (Finset.mem_filter.mp h).2

/-- Every restriction with `stars ρ = S` equals `mkRestr S (completeAssign ρ y)` for any `y`. -/
theorem eq_mkRestr_of_stars {n : ℕ} {ρ : Restriction n} {S : Finset (Fin n)}
    (hS : stars ρ = S) (y : Fin n → Bool) :
    ρ = mkRestr S (completeAssign ρ y) := by
  funext i
  by_cases hi : i ∈ S
  · have hnone : ρ i = none := stars_eq_none_of_mem (hS.symm ▸ hi)
    simp [mkRestr, hi, hnone]
  · have hne : ρ i ≠ none := fun h => hi (hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    cases hρ : ρ i with
    | none => exact absurd hρ hne
    | some b => simp [mkRestr, hi, completeAssign, hρ]

/-- Cardinality of `restrOfS S` is `2 ^ (n - S.card)`. -/
theorem card_restrOfS {n : ℕ} (S : Finset (Fin n)) :
    (restrOfS S).card = 2 ^ (n - S.card) := by
  let U : Finset (Fin n) := Finset.univ \ S
  have hcardU : U.card = n - S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hbij : (restrOfS S).card = Fintype.card (U → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun ρ _ (u : U) => (ρ u.1).getD false) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
      have hs1 : stars ρ₁ = S := (Finset.mem_filter.mp hρ₁).2
      have hs2 : stars ρ₂ = S := (Finset.mem_filter.mp hρ₂).2
      funext i
      by_cases hi : i ∈ S
      · have h1 : ρ₁ i = none := stars_eq_none_of_mem (hs1.symm ▸ hi)
        have h2 : ρ₂ i = none := stars_eq_none_of_mem (hs2.symm ▸ hi)
        rw [h1, h2]
      · have hiU : i ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        have hne1 : ρ₁ i ≠ none := fun h => hi (hs1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hne2 : ρ₂ i ≠ none := fun h => hi (hs2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hval := congrFun heq ⟨i, hiU⟩
        cases h1 : ρ₁ i with
        | none => exact absurd h1 hne1
        | some b₁ =>
          cases h2 : ρ₂ i with
          | none => exact absurd h2 hne2
          | some b₂ => simp [h1, h2] at hval; simp [hval]
    · intro g _
      let ρ : Restriction n := fun i =>
        if h : i ∈ S then none else some (g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)
      refine ⟨ρ, ?_, ?_⟩
      · simp only [restrOfS, Finset.mem_filter, Finset.mem_univ, true_and]
        ext i; by_cases hi : i ∈ S <;> simp [stars, ρ, hi]
      · funext ⟨i, hiU⟩
        have hnot : i ∉ S := (Finset.mem_sdiff.mp hiU).2
        simp [ρ, hnot]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcardU]

/-- Exact averaging identity: `ĝ(S)` equals the average of `(g|_ρ)^(S)` over `ρ ∈ restrOfS S`. -/
theorem fourierCoeff_eq_avg_restrOfS {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff g S =
      (2 : ℝ)⁻¹ ^ (n - S.card) *
        ∑ ρ ∈ restrOfS S, fourierCoeff (fun y => g (completeAssign ρ y)) S := by
  have hinner :
      ∑ ρ ∈ restrOfS S, ∑ y : Fin n → Bool, g (completeAssign ρ y) * fourierChar S y =
        (2 : ℝ) ^ (n - S.card) * ∑ x : Fin n → Bool, g x * fourierChar S x := by
    have hchi : ∀ ρ ∈ restrOfS S, ∀ y : Fin n → Bool,
        fourierChar S y = fourierChar S (completeAssign ρ y) := by
      intro ρ hρ y
      have hS : stars ρ = S := (Finset.mem_filter.mp hρ).2
      unfold fourierChar
      apply Finset.prod_congr rfl
      intro i hi
      have hnone : ρ i = none := stars_eq_none_of_mem (hS.symm ▸ hi)
      simp [completeAssign, hnone]
    have hrew :
        ∑ ρ ∈ restrOfS S, ∑ y : Fin n → Bool, g (completeAssign ρ y) * fourierChar S y =
          ∑ ρ ∈ restrOfS S, ∑ y : Fin n → Bool,
            g (completeAssign ρ y) * fourierChar S (completeAssign ρ y) := by
      apply Finset.sum_congr rfl; intro ρ hρ
      apply Finset.sum_congr rfl; intro y _
      rw [hchi ρ hρ y]
    rw [hrew, ← Finset.sum_product']
    have hfib :
        ∑ p ∈ restrOfS S ×ˢ (Finset.univ : Finset (Fin n → Bool)),
            g (completeAssign p.1 p.2) * fourierChar S (completeAssign p.1 p.2) =
          ∑ x : Fin n → Bool,
            (((restrOfS S ×ˢ (Finset.univ : Finset (Fin n → Bool))).filter
              (fun p => completeAssign p.1 p.2 = x)).card : ℝ) *
              (g x * fourierChar S x) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Restriction n × (Fin n → Bool) =>
          completeAssign p.1 p.2) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hfib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    congr 1
    have hcard_fib :
        ((restrOfS S ×ˢ (Finset.univ : Finset (Fin n → Bool))).filter
          (fun p => completeAssign p.1 p.2 = x)).card = 2 ^ (n - S.card) := by
      rw [← card_agree_on_finset S x]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true] at hp ⊢
        rcases hp with ⟨hρ, hcomp⟩
        have hS : stars p.1 = S := (Finset.mem_filter.mp hρ).2
        intro i hi
        have hnone : p.1 i = none := stars_eq_none_of_mem (hS.symm ▸ hi)
        have hx := congrFun hcomp i
        simpa [completeAssign, hnone] using hx
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp₁ hp₂
        have h1 : p₁.1 = mkRestr S x := by
          rw [eq_mkRestr_of_stars (Finset.mem_filter.mp hp₁.1).2 p₁.2, hp₁.2]
        have h2 : p₂.1 = mkRestr S x := by
          rw [eq_mkRestr_of_stars (Finset.mem_filter.mp hp₂.1).2 p₂.2, hp₂.2]
        exact Prod.ext (h1.trans h2.symm) heq
      · intro y hy
        have hagree := (Finset.mem_filter.mp hy).2
        refine ⟨(mkRestr S x, y), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        refine ⟨mkRestr_mem_restrOfS S x, ?_⟩
        funext i
        by_cases hi : i ∈ S
        · simp [completeAssign, mkRestr, hi, hagree i hi]
        · simp [completeAssign, mkRestr, hi]
    exact_mod_cast hcard_fib
  unfold fourierCoeff
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ (n - S.card)), mul_assoc, hinner]
  have hcancel : (2 : ℝ)⁻¹ ^ (n - S.card) * (2 : ℝ) ^ (n - S.card) = 1 := by
    rw [← mul_pow]; norm_num
  calc
    (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, g x * fourierChar S x
        = (2 : ℝ)⁻¹ ^ n * (1 * ∑ x : Fin n → Bool, g x * fourierChar S x) := by ring
    _ = (2 : ℝ)⁻¹ ^ n *
          ((2 : ℝ)⁻¹ ^ (n - S.card) * (2 : ℝ) ^ (n - S.card) *
            ∑ x : Fin n → Bool, g x * fourierChar S x) := by rw [hcancel]
    _ = (2 : ℝ)⁻¹ ^ n *
          ((2 : ℝ)⁻¹ ^ (n - S.card) *
            ((2 : ℝ) ^ (n - S.card) * ∑ x : Fin n → Bool, g x * fourierChar S x)) := by ring

/-- **Lecomte–Tan (2021) Lemma 7 (`{±1}` form):**
`|f̂(S)| ≤ Pr_{x_{S̄}}[DT(f_{S | x_{S̄}}) = |S|]` for every Boolean function `f` and `S ⊆ [n]`. -/
theorem lt21_lemma7_pm1 {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    |fourierCoeff (pm1 f) S| ≤
      (2 : ℝ)⁻¹ ^ (n - S.card) *
        (((restrOfS S).filter (fun ρ => dtDepth (restrictBool f ρ) = S.card)).card : ℝ) := by
  rw [fourierCoeff_eq_avg_restrOfS (pm1 f) S, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  calc
    |∑ ρ ∈ restrOfS S, fourierCoeff (fun y => pm1 f (completeAssign ρ y)) S|
        ≤ ∑ ρ ∈ restrOfS S, |fourierCoeff (pm1 (restrictBool f ρ)) S| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ρ ∈ restrOfS S, if dtDepth (restrictBool f ρ) = S.card then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum; intro ρ hρ
          have hstars : stars ρ = S := (Finset.mem_filter.mp hρ).2
          by_cases hdep : dtDepth (restrictBool f ρ) = S.card
          · rw [ite_eq_left hdep]
            exact abs_fourierCoeff_le_one_of_abs_le_one
              (fun y => le_of_eq (abs_pm1_eq_one _ y)) S
          · rw [ite_eq_right hdep]
            have hle : dtDepth (restrictBool f ρ) ≤ S.card := by
              simpa [hstars] using dtDepth_restrictBool_le_stars f ρ
            have hlt : dtDepth (restrictBool f ρ) < S.card := lt_of_le_of_ne hle hdep
            have hdeg : fourierDeg (restrictBool f ρ) < S.card :=
              lt_of_le_of_lt (fourierDeg_le_dtDepth _) hlt
            rw [fourierCoeff_eq_zero_of_gt_fourierDeg hdeg, abs_zero]
    _ = (((restrOfS S).filter (fun ρ => dtDepth (restrictBool f ρ) = S.card)).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          apply Finset.sum_congr rfl; intro ρ _; split_ifs <;> simp

/-- **Lecomte–Tan (2021) Lemma 7 (`{0, 1}` form):**
`|f̂_{0,1}(S)| ≤ Pr_{x_{S̄}}[DT(f_{S | x_{S̄}}) = |S|]` for every Boolean function `f` and `S ⊆ [n]`. -/
theorem lt21_lemma7_bool01 {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    |fourierCoeff (bool01 f) S| ≤
      (2 : ℝ)⁻¹ ^ (n - S.card) *
        (((restrOfS S).filter (fun ρ => dtDepth (restrictBool f ρ) = S.card)).card : ℝ) := by
  by_cases hS : S = ∅
  · subst hS
    have hfilt :
        (restrOfS (∅ : Finset (Fin n))).filter
            (fun ρ => dtDepth (restrictBool f ρ) = (∅ : Finset (Fin n)).card) =
          restrOfS ∅ := by
      ext ρ
      rw [Finset.mem_filter, and_iff_left_iff_imp, Finset.card_empty]
      intro hρ
      have hle := dtDepth_restrictBool_le_stars f ρ
      have hs : stars ρ = ∅ := (Finset.mem_filter.mp hρ).2
      rw [hs, Finset.card_empty] at hle
      exact Nat.eq_zero_of_le_zero hle
    rw [hfilt, card_restrOfS, Finset.card_empty, Nat.sub_zero, Nat.cast_pow, Nat.cast_ofNat]
    have h1 : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [h1]
    exact abs_fourierCoeff_le_one_of_abs_le_one (abs_bool01_le_one f) ∅
  · have hpm := fourierCoeff_pm1_eq_neg_two_mul_bool01 f hS
    have habs : |fourierCoeff (bool01 f) S| = (1 / 2 : ℝ) * |fourierCoeff (pm1 f) S| := by
      rw [hpm, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [habs]
    have h7 := lt21_lemma7_pm1 f S
    have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ (n - S.card) *
        (((restrOfS S).filter (fun ρ => dtDepth (restrictBool f ρ) = S.card)).card : ℝ) := by
      positivity
    linarith

/-- The set of restrictions `ρ` with `|stars ρ| = d` achieving full decision-tree depth `d`. -/
noncomputable def fullDepthRestr {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) :
    Finset (Restriction n) :=
  by classical
  exact Finset.univ.filter (fun ρ : Restriction n =>
    (stars ρ).card = d ∧ dtDepth (restrictBool f ρ) = d)

/-- Exact partition of `fullDepthRestr f d` across `S` with `|S| = d`. -/
theorem sum_card_restrOfS_fullDepth {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = d),
        ((restrOfS S).filter (fun ρ => dtDepth (restrictBool f ρ) = d)).card =
      (fullDepthRestr f d).card := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1
    ext ρ
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, restrOfS,
      fullDepthRestr]
    constructor
    · rintro ⟨S, hSc, hst, hdt⟩; exact ⟨hst.symm ▸ hSc, hdt⟩
    · rintro ⟨hst, hdt⟩; exact ⟨stars ρ, hst, rfl, hdt⟩
  · intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have hs1 : stars ρ = S₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have hs2 : stars ρ = S₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    exact hne (hs1.symm.trans hs2)

/-- **Lecomte–Tan (2021) Lemma 10 (`{±1}` and `{0, 1}` forms):**
`∑_{|S|=d} |f̂(S)| ≤ 2^{-(n - d)} · #{(S, x_{S̄}) : |S| = d ∧ DT(f_{S | x_{S̄}}) = d}`. -/
theorem lt21_lemma10_level_l1_le_card {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = d),
        |fourierCoeff (pm1 f) S| ≤
      (2 : ℝ)⁻¹ ^ (n - d) * ((fullDepthRestr f d).card : ℝ)) ∧
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = d),
        |fourierCoeff (bool01 f) S| ≤
      (2 : ℝ)⁻¹ ^ (n - d) * ((fullDepthRestr f d).card : ℝ)) := by
  have hmain : ∀ (g : (Fin n → Bool) → ℝ),
      (∀ S, |fourierCoeff g S| ≤ (2 : ℝ)⁻¹ ^ (n - S.card) *
        (((restrOfS S).filter (fun ρ => dtDepth (restrictBool f ρ) = S.card)).card : ℝ)) →
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = d),
          |fourierCoeff g S| ≤
        (2 : ℝ)⁻¹ ^ (n - d) * ((fullDepthRestr f d).card : ℝ) := by
    intro g hg
    calc
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = d),
          |fourierCoeff g S|
          ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = d),
              (2 : ℝ)⁻¹ ^ (n - d) *
                (((restrOfS S).filter (fun ρ => dtDepth (restrictBool f ρ) = d)).card : ℝ) := by
            apply Finset.sum_le_sum; intro S hS
            have hcard : S.card = d := (Finset.mem_filter.mp hS).2
            simpa [hcard] using hg S
      _ = (2 : ℝ)⁻¹ ^ (n - d) *
            ((∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = d),
              ((restrOfS S).filter (fun ρ => dtDepth (restrictBool f ρ) = d)).card : ℕ) : ℝ) := by
            rw [← Finset.mul_sum, Nat.cast_sum]
      _ = (2 : ℝ)⁻¹ ^ (n - d) * ((fullDepthRestr f d).card : ℝ) := by
            rw [sum_card_restrOfS_fullDepth]
  exact ⟨hmain (pm1 f) (lt21_lemma7_pm1 f), hmain (bool01 f) (lt21_lemma7_bool01 f)⟩

/-! ## Section 3: Repaired Cover-Size Encoding (`Algorithms 1 & 2`) and Bijection (`Claims 13 & 14`) -/

/-- First term index in `F` that is not dead under restriction `ρ`. -/
def firstAliveIdx {n : ℕ} (F : DNF n) (ρ : Restriction n) : Option (Fin F.length) :=
  (List.finRange F.length).find? (fun j => !(termIsDead ρ (F.get j)))

/-- First term index in `F` satisfied by complete assignment `x`. -/
def firstSatIdx {n : ℕ} (F : DNF n) (x : Fin n → Bool) : Option (Fin F.length) :=
  (List.finRange F.length).find? (fun j => Term.eval x (F.get j))

/-- Specification of `firstAliveIdx`: if `some j`, `F.get j` is alive and every earlier term is
dead. -/
theorem firstAliveIdx_eq_some_spec {n : ℕ} {F : DNF n} {ρ : Restriction n} {j : Fin F.length}
    (h : firstAliveIdx F ρ = some j) :
    termIsDead ρ (F.get j) = false ∧ ∀ i : Fin F.length, i < j → termIsDead ρ (F.get i) = true := by
  have hsome := List.find?_some h
  have hlive : termIsDead ρ (F.get j) = false := by
    cases hd : termIsDead ρ (F.get j) <;> simp_all
  refine ⟨hlive, fun i hij => ?_⟩
  have hnot := List.find?_eq_some_iff_append.mp h
  rcases hnot with ⟨_, as, bs, hrange, hprev⟩
  have hi_in : i ∈ as := by
    have hmem : i ∈ List.finRange F.length := List.mem_finRange i
    rw [hrange] at hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact h1
    · exfalso
      rcases List.mem_cons.mp h2 with rfl | h3
      · exact lt_irrefl i hij
      · have hsorted : (List.finRange F.length).Pairwise (· < ·) :=
          List.pairwise_iff_getElem.mpr fun _ _ _ _ hij => by simpa using hij
        rw [hrange] at hsorted
        have hlt := (List.pairwise_append.mp hsorted).2.1
        have hji : j < i := (List.pairwise_cons.mp hlt).1 i h3
        exact lt_asymm hij hji
  have hpi := hprev i hi_in
  cases hd : termIsDead ρ (F.get i) <;> simp_all

/-- If `firstAliveIdx F ρ = none`, every term of `F` is dead under `ρ`. -/
theorem firstAliveIdx_eq_none_spec {n : ℕ} {F : DNF n} {ρ : Restriction n}
    (h : firstAliveIdx F ρ = none) (j : Fin F.length) :
    termIsDead ρ (F.get j) = true := by
  have h1 := List.find?_eq_none.mp h j (List.mem_finRange j)
  cases hd : termIsDead ρ (F.get j) <;> simp_all

/-- `firstSatIdx F x = some j` whenever `F.get j` is satisfied and all earlier terms are false. -/
theorem firstSatIdx_eq_some_of_min {n : ℕ} {F : DNF n} {x : Fin n → Bool} {j : Fin F.length}
    (hsat : Term.eval x (F.get j) = true)
    (hprev : ∀ i : Fin F.length, i < j → Term.eval x (F.get i) = false) :
    firstSatIdx F x = some j := by
  unfold firstSatIdx
  have hsplit : ∃ as bs, List.finRange F.length = as ++ j :: bs ∧
      ∀ a ∈ as, a < j := by
    obtain ⟨as, bs, heq⟩ := List.append_of_mem (List.mem_finRange j)
    refine ⟨as, bs, heq, fun a ha => ?_⟩
    have hsorted : (List.finRange F.length).Pairwise (· < ·) :=
      List.pairwise_iff_getElem.mpr fun _ _ _ _ hij => by simpa using hij
    rw [heq] at hsorted
    exact (List.pairwise_append.mp hsorted).2.2 a ha j List.mem_cons_self
  obtain ⟨as, bs, hrange, hlt⟩ := hsplit
  rw [List.find?_eq_some_iff_append]
  refine ⟨hsat, as, bs, hrange, fun a ha => ?_⟩
  have hf := hprev a (hlt a ha)
  simpa [List.get_eq_getElem] using hf

/-- Existence of a single-coordinate extension preserving full decision-tree depth. -/
theorem exists_update_preserve_dtDepth {n : ℕ} (f : (Fin n → Bool) → Bool) (ρ : Restriction n)
    {v : Fin n} (hv : v ∈ stars ρ) (hdep : dtDepth (restrictBool f ρ) = (stars ρ).card) :
    ∃ b : Bool,
      dtDepth (restrictBool f (Function.update ρ v (some b))) =
        (stars (Function.update ρ v (some b))).card := by
  have hstars_upd : ∀ b : Bool,
      stars (Function.update ρ v (some b)) = (stars ρ).erase v := by
    intro b; ext i
    simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hi : i = v
    · subst hi; simp
    · simp [hi]
  have hcard_upd : ∀ b : Bool, (stars (Function.update ρ v (some b))).card + 1 = (stars ρ).card := by
    intro b; rw [hstars_upd b, Finset.card_erase_add_one hv]
  have hle0 := dtDepth_restrictBool_le_stars f (Function.update ρ v (some false))
  have hle1 := dtDepth_restrictBool_le_stars f (Function.update ρ v (some true))
  obtain ⟨t0, _, ht0, hd0⟩ := exists_dtree_of_dtDepth (restrictBool f (Function.update ρ v (some false)))
  obtain ⟨t1, _, ht1, hd1⟩ := exists_dtree_of_dtDepth (restrictBool f (Function.update ρ v (some true)))
  let t : DTree n := .branch v t0 t1
  have ht_eval : t.eval = restrictBool f ρ := by
    funext x
    simp only [t, DTree.eval, restrictBool]
    have hnone : ρ v = none := (Finset.mem_filter.mp hv).2
    cases hxv : x v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 := congrFun ht0 x
      rw [h0]; unfold restrictBool; congr 1; funext i
      by_cases hi : i = v
      · subst hi; simp [completeAssign, hnone, hxv]
      · simp [completeAssign, hi]
    · simp only [↓reduceIte]
      have h1 := congrFun ht1 x
      rw [h1]; unfold restrictBool; congr 1; funext i
      by_cases hi : i = v
      · subst hi; simp [completeAssign, hnone, hxv]
      · simp [completeAssign, hi]
  have hdep_le : dtDepth (restrictBool f ρ) ≤ 1 + max t0.depth t1.depth := by
    simpa [t, DTree.depth] using dtDepth_le_of_eval ht_eval
  have h0_le := hcard_upd false
  have h1_le := hcard_upd true
  by_cases hc : dtDepth (restrictBool f (Function.update ρ v (some false))) =
      (stars (Function.update ρ v (some false))).card
  · exact ⟨false, hc⟩
  · refine ⟨true, ?_⟩
    omega

/-- **Claim 13(ii) (Existence of `x^{dt}_{S_j}`):**
Whenever `dtDepth (restrictBool f ρ) = (stars ρ).card` and `A ⊆ stars ρ`, there exists an
assignment `α` such that `patchRestrict ρ A α` maintains full decision-tree depth `|stars ρ \ A|`. -/
theorem exists_dtDepth_preserving {n : ℕ} (f : (Fin n → Bool) → Bool) (ρ : Restriction n)
    (A : Finset (Fin n)) (hA : A ⊆ stars ρ) (hdep : dtDepth (restrictBool f ρ) = (stars ρ).card) :
    ∃ α : Fin n → Bool,
      dtDepth (restrictBool f (patchRestrict ρ A α)) = (stars (patchRestrict ρ A α)).card := by
  induction A using Finset.induction generalizing ρ with
  | empty =>
      refine ⟨fun _ => false, ?_⟩
      have hpe : patchRestrict ρ ∅ (fun _ => false) = ρ := by
        funext i; simp [patchRestrict]
      rw [hpe, hdep]
  | @insert v s hvs ih =>
      have hv : v ∈ stars ρ := hA (Finset.mem_insert_self v s)
      obtain ⟨b, hb⟩ := exists_update_preserve_dtDepth f ρ hv hdep
      let ρ' := Function.update ρ v (some b)
      have hs_sub : s ⊆ stars ρ' := by
        intro u hu
        have huv : u ≠ v := fun heq => hvs (heq ▸ hu)
        have hust : u ∈ stars ρ := hA (Finset.mem_insert_of_mem hu)
        simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and, ρ'] at hust ⊢
        simp [huv, hust]
      obtain ⟨α', hα'⟩ := ih ρ' hs_sub hb
      refine ⟨Function.update α' v b, ?_⟩
      have hpeq : patchRestrict ρ (insert v s) (Function.update α' v b) =
          patchRestrict ρ' s α' := by
        funext i
        by_cases hiv : i = v
        · subst hiv; simp [patchRestrict, ρ', hvs]
        · by_cases his : i ∈ s <;> simp [patchRestrict, ρ', hiv, his]
      rw [hpeq]
      exact hα'

/-- Canonical classical choice of `x^{dt}_{S_j}` maximizing remaining decision-tree depth. -/
noncomputable def canonicalChooseDt {n : ℕ} (F : DNF n) (ρ : Restriction n)
    (vs : List (Fin n)) : Fin n → Bool :=
  by classical
  exact if h : vs.toFinset ⊆ stars ρ ∧ dtDepth (restrictBool F.eval ρ) = (stars ρ).card then
    Classical.choose (exists_dtDepth_preserving F.eval ρ vs.toFinset h.1 h.2)
  else
    fun _ => false

/-- Predicate stating that a strategy `chooseDt` preserves full decision-tree depth along every
list `vs` whose variables are free in `ρ`. -/
def ValidDtStrategy {n : ℕ} (F : DNF n)
    (chooseDt : Restriction n → List (Fin n) → (Fin n → Bool)) : Prop :=
  ∀ (ρ : Restriction n) (vs : List (Fin n)),
    vs.toFinset ⊆ stars ρ → dtDepth (restrictBool F.eval ρ) = (stars ρ).card →
    dtDepth (restrictBool F.eval (patchRestrict ρ vs.toFinset (chooseDt ρ vs))) =
      (stars (patchRestrict ρ vs.toFinset (chooseDt ρ vs))).card

/-- `canonicalChooseDt F` is a valid depth-preserving strategy. -/
theorem canonicalChooseDt_valid {n : ℕ} (F : DNF n) :
    ValidDtStrategy F (canonicalChooseDt F) := by
  intro ρ vs hA hdep
  classical
  unfold canonicalChooseDt
  rw [dite_eq_left ⟨hA, hdep⟩]
  exact Classical.choose_spec (exists_dtDepth_preserving F.eval ρ vs.toFinset hA hdep)

/-- Plain-list patch of a restriction `ρ` on variables in `vs` by assignment `α`. -/
def patchList {n : ℕ} (ρ : Restriction n) (vs : List (Fin n)) (α : Fin n → Bool) :
    Restriction n :=
  fun i => if i ∈ vs then some (α i) else ρ i

/-- `patchList ρ vs α = patchRestrict ρ vs.toFinset α`. -/
theorem patchList_eq_patchRestrict {n : ℕ} (ρ : Restriction n) (vs : List (Fin n))
    (α : Fin n → Bool) :
    patchList ρ vs α = patchRestrict ρ vs.toFinset α := by
  funext i; simp [patchList, patchRestrict]

/-- Canonical increasing list of free variables of `ρ`. -/
def starsList {n : ℕ} (ρ : Restriction n) : List (Fin n) :=
  (List.finRange n).filter (fun v => (ρ v).isNone)

/-- `(starsList ρ).toFinset = stars ρ`. -/
theorem starsList_toFinset {n : ℕ} (ρ : Restriction n) : (starsList ρ).toFinset = stars ρ := by
  ext v; simp [starsList, stars, Option.isNone_iff_eq_none]

/-- `(starsList ρ).length = (stars ρ).card`. -/
theorem starsList_length {n : ℕ} (ρ : Restriction n) : (starsList ρ).length = (stars ρ).card := by
  have hnd : (starsList ρ).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd, starsList_toFinset]

/-- Canonical increasing list of variables of `T` not yet present in `cAcc`. -/
def newTermVars {n : ℕ} (T : Term n) (cAcc : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (v ∈ T.map Lit.var ∧ v ∉ cAcc))

/-- Canonical increasing list of variables of `T` left free (`none`) by `ρ`. -/
def liveTermVars {n : ℕ} (T : Term n) (ρ : Restriction n) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (v ∈ T.map Lit.var) && (ρ v).isNone)

/-- `(liveTermVars T ρ).toFinset = T.vars ∩ stars ρ`. -/
theorem liveTermVars_toFinset {n : ℕ} (T : Term n) (ρ : Restriction n) :
    (liveTermVars T ρ).toFinset = T.vars ∩ stars ρ := by
  ext v; simp [liveTermVars, Term.vars, stars, Option.isNone_iff_eq_none]

/-- `(liveTermVars T ρ).Nodup`. -/
theorem liveTermVars_nodup {n : ℕ} (T : Term n) (ρ : Restriction n) :
    (liveTermVars T ρ).Nodup :=
  (List.nodup_finRange n).filter _

/-- `(newTermVars T cAcc).Nodup`. -/
theorem newTermVars_nodup {n : ℕ} (T : Term n) (cAcc : List (Fin n)) :
    (newTermVars T cAcc).Nodup :=
  (List.nodup_finRange n).filter _

/-- Update an assignment `x` sequentially along a list of `(variable, bit)` pairs. -/
def updatePairs {n : ℕ} (x : Fin n → Bool) : List (Fin n × Bool) → Fin n → Bool
  | [] => x
  | (v, b) :: ps => updatePairs (Function.update x v b) ps

/-- Computable position list `σ_list = [idx < cList.length | ρ (cList[idx]) = none]`. -/
def sigmaListOf {n : ℕ} (ρ : Restriction n) (cList : List (Fin n)) : List ℕ :=
  (List.range cList.length).filter (fun idx =>
    match cList[idx]? with
    | some v => (ρ v).isNone
    | none => false)

/-- `Finset` view of `sigmaListOf`. -/
def sigmaOfList {n : ℕ} (S : Finset (Fin n)) (cList : List (Fin n)) : Finset ℕ :=
  (Finset.range cList.length).filter (fun idx =>
    (match cList[idx]? with
    | some v => decide (v ∈ S)
    | none => false) = true)

/-- `(sigmaListOf ρ cList).toFinset = sigmaOfList (stars ρ) cList`. -/
theorem sigmaListOf_toFinset {n : ℕ} (ρ : Restriction n) (cList : List (Fin n)) :
    (sigmaListOf ρ cList).toFinset = sigmaOfList (stars ρ) cList := by
  ext idx
  simp only [sigmaListOf, sigmaOfList, List.mem_toFinset, List.mem_filter, List.mem_range,
    Finset.mem_filter, Finset.mem_range]
  cases h : cList[idx]? with
  | none => simp
  | some v => simp [stars, Option.isNone_iff_eq_none]

/-- Output bundle of the cover-size-refined switching encoder (`Algorithm 1`). -/
structure CoverEncodeOut (n m : ℕ) where
  -- Complete assignment `x^{sat}` satisfying each covered term in order.
  xFinal : Fin n → Bool
  -- Ordered list of covered term indices `[j_1, ..., j_l]`.
  coverList : List (Fin m)
  -- Ordered deduplicated list `c` of variables in `⋃_{j ∈ cover} T_j`.
  cList : List (Fin n)
  -- Computable list of positions in `cList` holding variables of `S`.
  sigmaList : List ℕ
  -- Decision-tree-depth-preserving bits `a` for variables of `S` in canonical order.
  aBits : List Bool

/-- `Finset` view of the covered term indices `cover(S, x_{S̄})`. -/
def CoverEncodeOut.cover {n m : ℕ} (out : CoverEncodeOut n m) : Finset (Fin m) :=
  out.coverList.toFinset

/-- `Finset` view of the index subset `σ ⊆ [|c|]`. -/
def CoverEncodeOut.sigma {n m : ℕ} (out : CoverEncodeOut n m) : Finset ℕ :=
  out.sigmaList.toFinset

/-- Core plain-list loop of repaired `Algorithm 1` (`coverEncode`), 100% kernel-reducible. -/
def coverEncodeLoop {n : ℕ} (F : DNF n)
    (chooseDt : Restriction n → List (Fin n) → (Fin n → Bool)) :
    ℕ → Restriction n → Restriction n → List (Fin n) →
      (Fin n → Bool) × List (Fin F.length) × List (Fin n) × List Bool
  | 0, xSat, _, cAcc => (completeAssign xSat (fun _ => false), [], cAcc, [])
  | fuel + 1, xSat, xDt, cAcc =>
      if (starsList xDt).isEmpty then
        (completeAssign xSat (fun _ => false), [], cAcc, [])
      else
        match firstAliveIdx F xDt with
        | none => (completeAssign xSat (fun _ => false), [], cAcc, [])
        | some j =>
            let T := F.get j
            let sjList : List (Fin n) := liveTermVars T xDt
            let newVars : List (Fin n) := newTermVars T cAcc
            let satAssign : Fin n → Bool := termSatVal T
            let dtAssign : Fin n → Bool := chooseDt xDt sjList
            let xSat' := patchList xSat sjList satAssign
            let xDt' := patchList xDt sjList dtAssign
            let bits : List Bool := sjList.map dtAssign
            let res := coverEncodeLoop F chooseDt fuel xSat' xDt' (cAcc ++ newVars)
            (res.1, j :: res.2.1, res.2.2.1, bits ++ res.2.2.2)

/-- Repaired `Algorithm 1` (`Enc(S, x_{S̄})`) taking a restriction `ρ` and strategy `chooseDt`. -/
def coverEncode {n : ℕ} (F : DNF n)
    (chooseDt : Restriction n → List (Fin n) → (Fin n → Bool))
    (ρ : Restriction n) : CoverEncodeOut n F.length :=
  let res := coverEncodeLoop F chooseDt (starsList ρ).length ρ ρ []
  { xFinal := res.1
    coverList := res.2.1
    cList := res.2.2.1
    sigmaList := sigmaListOf ρ res.2.2.1
    aBits := res.2.2.2 }

/-- Plain-list core loop of repaired `Algorithm 2` (`Dec(x, σ, a)`), parameterized by a Boolean
membership oracle `inSigma : ℕ → Bool` so concrete witnesses reduce cleanly inside `decide`. -/
def coverDecodeCoreLoop {n : ℕ} (F : DNF n) (d : ℕ) (inSigma : ℕ → Bool) :
    ℕ → (Fin n → Bool) → List (Fin n) → List (Fin n) → List Bool → Option (Restriction n)
  | 0, x, curS, _, _ =>
      if d ≤ curS.length then some (fun i => if i ∈ curS then none else some (x i)) else none
  | fuel + 1, x, curS, cAcc, aRem =>
      if d ≤ curS.length then
        some (fun i => if i ∈ curS then none else some (x i))
      else
        match firstSatIdx F x with
        | none => none
        | some j =>
            let T := F.get j
            let newVars : List (Fin n) := newTermVars T cAcc
            let sjList : List (Fin n) :=
              (List.range newVars.length).filterMap (fun off =>
                if inSigma (cAcc.length + off) then newVars[off]? else none)
            let bits := aRem.take sjList.length
            let x' := updatePairs x (sjList.zip bits)
            coverDecodeCoreLoop F d inSigma fuel x' (curS ++ sjList) (cAcc ++ newVars)
              (aRem.drop sjList.length)

/-- Computable plain-list decoder `coverDecodeCore`. -/
def coverDecodeCore {n : ℕ} (F : DNF n) (d : ℕ) (x : Fin n → Bool) (inSigma : ℕ → Bool)
    (aBits : List Bool) : Option (Restriction n) :=
  coverDecodeCoreLoop F d inSigma d x [] [] aBits

/-- Repaired `Algorithm 2` (`Dec(x, σ, a)`) operating directly on `sigma : Finset ℕ`. -/
def coverDecode {n : ℕ} (F : DNF n) (d : ℕ) (x : Fin n → Bool) (sigma : Finset ℕ)
    (aBits : List Bool) : Option (Restriction n) :=
  coverDecodeCore F d x (fun k => decide (k ∈ sigma)) aBits

/-- Helper: `stars (patchRestrict ρ A α) = stars ρ \ A`. -/
theorem stars_patchRestrict {n : ℕ} (ρ : Restriction n) (A : Finset (Fin n)) (α : Fin n → Bool) :
    stars (patchRestrict ρ A α) = stars ρ \ A := by
  ext i
  unfold stars patchRestrict
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  by_cases hi : i ∈ A <;> simp [hi]

/-- Helper: `patchRestrict ρ A α` extends `ρ` whenever `A ⊆ stars ρ`. -/
theorem restrictExtends_patchRestrict {n : ℕ} {ρ : Restriction n} {A : Finset (Fin n)}
    (hA : A ⊆ stars ρ) (α : Fin n → Bool) :
    restrictExtends ρ (patchRestrict ρ A α) := by
  intro i b hi
  have hnot : i ∉ A := by
    intro hmem
    have hnone : ρ i = none := (Finset.mem_filter.mp (hA hmem)).2
    rw [hnone] at hi; cases hi
  simp [patchRestrict, hnot, hi]

/-- Helper: `updatePairs x (vs.zip (vs.map α))` updates `v ∈ vs` to `α v` and leaves `v ∉ vs`
unchanged. -/
private theorem updatePairs_zip_map {n : ℕ} (x α : Fin n → Bool) (vs : List (Fin n))
    (hnd : vs.Nodup) (i : Fin n) :
    updatePairs x (vs.zip (vs.map α)) i = if i ∈ vs then α i else x i := by
  induction vs generalizing x with
  | nil => simp [updatePairs]
  | cons v vs ih =>
      obtain ⟨hv_not, hnd_vs⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.zip_cons_cons, updatePairs, List.mem_cons]
      rw [ih (Function.update x v (α v)) hnd_vs]
      by_cases hiv : i = v
      · subst hiv; simp [hv_not]
      · by_cases hvs : i ∈ vs <;> simp [hiv, hvs]

/-- Helper: extracting elements of `newVars` at offsets belonging to `sigmaOfList S_all cFinal`
equals `newVars.filter (fun v => decide (v ∈ S_all))`. -/
private theorem filterMap_range_eq_filter {n : ℕ} (S_all : Finset (Fin n))
    (cAcc newVars cFinal : List (Fin n)) (inSigma : ℕ → Bool)
    (hin : ∀ idx, inSigma idx = decide (idx ∈ sigmaOfList S_all cFinal))
    (hpref : cAcc ++ newVars <+: cFinal) :
    (List.range newVars.length).filterMap (fun off =>
      if inSigma (cAcc.length + off) then newVars[off]? else none) =
      newVars.filter (fun v => decide (v ∈ S_all)) := by
  obtain ⟨tail, hcf⟩ := hpref
  have hstep : ∀ (k : ℕ) (hk : k ≤ newVars.length),
      (List.range k).filterMap (fun off =>
        if inSigma (cAcc.length + off) then newVars[off]? else none) =
        (newVars.take k).filter (fun v => decide (v ∈ S_all)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        rw [List.range_succ, List.filterMap_append, ih (by omega),
          List.take_succ_eq_append_getElem (by omega), List.filter_append]
        congr 1
        simp only [List.filterMap_cons, List.filterMap_nil, List.filter_cons, List.filter_nil, hin]
        have hget_nv : newVars[m]? = some newVars[m] := List.getElem?_eq_getElem (by omega)
        have hidx_lt : cAcc.length + m < cFinal.length := by
          rw [← hcf, List.length_append, List.length_append]; omega
        have hget_cf : cFinal[cAcc.length + m]? = some newVars[m] := by
          rw [← hcf, List.getElem?_append_left (by rw [List.length_append]; omega),
            List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          exact hget_nv
        have hval : cFinal[cAcc.length + m] = newVars[m] :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hidx_lt, hget_cf])
        have hmem_sig : cAcc.length + m ∈ sigmaOfList S_all cFinal ↔ newVars[m] ∈ S_all := by
          simp [sigmaOfList, hidx_lt, hval]
        by_cases hv : newVars[m] ∈ S_all
        · simp [hmem_sig.mpr hv, hget_nv, hv]
        · simp [mt hmem_sig.mp hv, hv]
  simpa [List.take_length] using hstep newVars.length (Nat.le_refl _)

/-- Helper: when `dtDepth (restrictBool F.eval ρ) = (stars ρ).card` and `1 ≤ (stars ρ).card`,
`firstAliveIdx F ρ = some j` with `((F.get j).vars ∩ stars ρ).Nonempty`. -/
private theorem firstAliveIdx_of_pos_dtDepth {n : ℕ} (F : DNF n) (ρ : Restriction n)
    (hpos : 0 < (stars ρ).card) (hdep : dtDepth (restrictBool F.eval ρ) = (stars ρ).card) :
    ∃ j : Fin F.length, firstAliveIdx F ρ = some j ∧ ((F.get j).vars ∩ stars ρ).Nonempty := by
  have hnc : ¬ ∃ b : Bool, ∀ x, restrictBool F.eval ρ x = b := by
    rw [← dtDepth_eq_zero_iff]
    omega
  cases hf : firstAliveIdx F ρ with
  | none =>
      exfalso
      apply hnc
      refine ⟨false, fun x => ?_⟩
      unfold restrictBool DNF.eval
      apply List.any_eq_false.mpr
      intro T hTF
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hTF
      rw [term_eval_eq_false_of_isDead (firstAliveIdx_eq_none_spec hf j) x]
      decide
  | some j =>
      refine ⟨j, rfl, ?_⟩
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hnc
      refine ⟨true, fun x => ?_⟩
      have hlive := (firstAliveIdx_eq_some_spec hf).1
      have hlv_nil : termLiveVars ρ (F.get j) = [] := by
        cases hlv : termLiveVars ρ (F.get j) with
        | nil => rfl
        | cons v vs =>
            have hv := mem_termLiveVars (hlv ▸ List.mem_cons_self)
            have hmem : v ∈ (F.get j).vars ∩ stars ρ :=
              Finset.mem_inter.mpr ⟨hv.2, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.1⟩⟩
            rw [hempty] at hmem; cases hmem
      unfold restrictBool DNF.eval
      exact List.any_eq_true.mpr
        ⟨F.get j, List.get_mem F j, term_eval_eq_true_of_liveVars_nil hlive hlv_nil x⟩

/-- Master structural invariant of `coverEncodeLoop` establishing **repaired `Claim 13`**,
**`Fact 16`**, and the prefix/agreement properties needed for **`Claim 14`**. -/
private theorem coverEncodeLoop_invariants {n : ℕ} (F : DNF n)
    (chooseDt : Restriction n → List (Fin n) → (Fin n → Bool))
    (hstrat : ValidDtStrategy F chooseDt) :
    ∀ (fuel : ℕ) (xSat xDt : Restriction n) (cAcc : List (Fin n)),
      stars xSat = stars xDt →
      (stars xDt).card ≤ fuel →
      dtDepth (restrictBool F.eval xDt) = (stars xDt).card →
      cAcc.Nodup →
      Disjoint (stars xDt) cAcc.toFinset →
      let res := coverEncodeLoop F chooseDt fuel xSat xDt cAcc
      (∀ i ∉ stars xDt, res.1 i = (xSat i).getD false) ∧
      res.2.1.toFinset.card ≤ (stars xDt).card ∧
      (∀ j ∈ res.2.1.toFinset, termIsDead xDt (F.get j) = false ∧
        ((F.get j).vars ∩ stars xDt).Nonempty) ∧
      stars xDt ⊆ res.2.1.toFinset.biUnion (fun j => (F.get j).vars) ∧
      cAcc <+: res.2.2.1 ∧
      res.2.2.1.Nodup ∧
      res.2.2.1.toFinset = cAcc.toFinset ∪ res.2.1.toFinset.biUnion (fun j => (F.get j).vars) ∧
      res.2.2.2.length = (stars xDt).card := by
  intro fuel
  induction fuel with
  | zero =>
      intro xSat xDt cAcc hst hfuel _ hnd _
      have h0 : (stars xDt).card = 0 := Nat.eq_zero_of_le_zero hfuel
      have hemp : stars xDt = ∅ := Finset.card_eq_zero.mp h0
      refine ⟨fun i hi => ?_, by simp [coverEncodeLoop], by simp [coverEncodeLoop],
        by simp [coverEncodeLoop, hemp], List.prefix_refl cAcc, hnd,
        by simp [coverEncodeLoop], by simp [coverEncodeLoop, h0]⟩
      have hne : xSat i ≠ none := fun h => hi (hst ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      cases h : xSat i with
      | none => exact absurd h hne
      | some b => simp [coverEncodeLoop, completeAssign, h]
  | succ fuel ih =>
      intro xSat xDt cAcc hst hfuel hdep hnd hdisj
      have hisEmpty_iff : (starsList xDt).isEmpty = true ↔ (stars xDt).card = 0 := by
        rw [List.isEmpty_iff_length_eq_zero, starsList_length]
      by_cases h0 : (stars xDt).card = 0
      · have hemp : stars xDt = ∅ := Finset.card_eq_zero.mp h0
        have he : (starsList xDt).isEmpty = true := hisEmpty_iff.mpr h0
        simp only [coverEncodeLoop, he, ↓reduceIte]
        refine ⟨fun i hi => ?_, by simp, by simp, by simp [hemp], List.prefix_refl cAcc,
          hnd, by simp, by simp [h0]⟩
        have hne : xSat i ≠ none := fun h => hi (hst ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        cases h : xSat i with
        | none => exact absurd h hne
        | some b => simp [completeAssign, h]
      · have hne_e : (starsList xDt).isEmpty = false :=
          Bool.eq_false_iff.mpr (mt hisEmpty_iff.mp h0)
        have hpos : 0 < (stars xDt).card := Nat.pos_of_ne_zero h0
        obtain ⟨j, hfa, hSj_ne⟩ := firstAliveIdx_of_pos_dtDepth F xDt hpos hdep
        have hj_alive : termIsDead xDt (F.get j) = false := (firstAliveIdx_eq_some_spec hfa).1
        let T := F.get j
        let sjList := liveTermVars T xDt
        let Sj : Finset (Fin n) := T.vars ∩ stars xDt
        have hsj_fin : sjList.toFinset = Sj := liveTermVars_toFinset T xDt
        let newVars := newTermVars T cAcc
        let xSat' := patchList xSat sjList (termSatVal T)
        let xDt' := patchList xDt sjList (chooseDt xDt sjList)
        have hxSat'_eq : xSat' = patchRestrict xSat Sj (termSatVal T) := by
          rw [← hsj_fin]; exact patchList_eq_patchRestrict xSat sjList _
        have hxDt'_eq : xDt' = patchRestrict xDt Sj (chooseDt xDt sjList) := by
          rw [← hsj_fin]; exact patchList_eq_patchRestrict xDt sjList _
        have hSj_sub : Sj ⊆ stars xDt := Finset.inter_subset_right
        have hst' : stars xSat' = stars xDt' := by
          rw [hxSat'_eq, hxDt'_eq, stars_patchRestrict, stars_patchRestrict, hst]
        have hcard_lt : (stars xDt').card < (stars xDt).card := by
          rw [hxDt'_eq, stars_patchRestrict]
          have := Finset.card_sdiff_add_card_inter (stars xDt) Sj
          rw [Finset.inter_eq_right.mpr hSj_sub] at this
          have hpos_sj : 0 < Sj.card := Finset.card_pos.mpr hSj_ne
          omega
        have hdep' : dtDepth (restrictBool F.eval xDt') = (stars xDt').card := by
          rw [hxDt'_eq, ← hsj_fin]
          exact hstrat xDt sjList (hsj_fin.symm ▸ hSj_sub) hdep
        have hnd' : (cAcc ++ newVars).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, newTermVars_nodup T cAcc, fun a ha b hb heq => ?_⟩
          subst heq
          have h1 := (List.mem_filter.mp hb).2
          simp only [decide_eq_true_eq] at h1
          exact h1.2 ha
        have hdisj' : Disjoint (stars xDt') (cAcc ++ newVars).toFinset := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rw [hxDt'_eq, stars_patchRestrict, Finset.mem_sdiff] at hv1
          simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset] at hv2
          rcases hv2 with hc | hnv
          · exact Finset.disjoint_left.mp hdisj hv1.1 (List.mem_toFinset.mpr hc)
          · have hvT : v ∈ T.vars := by
              have h1 := (List.mem_filter.mp hnv).2
              simp only [decide_eq_true_eq] at h1
              exact List.mem_toFinset.mpr h1.1
            exact hv1.2 (Finset.mem_inter.mpr ⟨hvT, hv1.1⟩)
        have hrec := ih xSat' xDt' (cAcc ++ newVars) hst' (by omega) hdep' hnd' hdisj'
        rcases hrec with ⟨hxf, hcov_card, hcov_live, hcov_sub, hpref, hnd_f, htofin, halen⟩
        have hres_eq : coverEncodeLoop F chooseDt (fuel + 1) xSat xDt cAcc =
            let r := coverEncodeLoop F chooseDt fuel xSat' xDt' (cAcc ++ newVars)
            (r.1, j :: r.2.1, r.2.2.1, sjList.map (chooseDt xDt sjList) ++ r.2.2.2) := by
          simp only [coverEncodeLoop, hne_e, Bool.false_eq_true, ↓reduceIte, hfa, T, sjList,
            newVars, xSat', xDt']
        rw [hres_eq]
        dsimp only
        refine ⟨?_, ?_, ?_, ?_, ?_, hnd_f, ?_, ?_⟩
        · intro i hi
          have hi' : i ∉ stars xDt' := by
            rw [hxDt'_eq, stars_patchRestrict, Finset.mem_sdiff]; intro h; exact hi h.1
          have hiSj : i ∉ Sj := fun h => hi (hSj_sub h)
          rw [hxf i hi', hxSat'_eq]
          simp [patchRestrict, hiSj]
        · rw [List.toFinset_cons]
          have h1 := Finset.card_insert_le j
            (coverEncodeLoop F chooseDt fuel xSat' xDt' (cAcc ++ newVars)).2.1.toFinset
          have hcard_sdiff : (stars xDt').card + Sj.card = (stars xDt).card := by
            rw [hxDt'_eq, stars_patchRestrict]
            have := Finset.card_sdiff_add_card_inter (stars xDt) Sj
            rwa [Finset.inter_eq_right.mpr hSj_sub] at this
          have hpos_sj : 1 ≤ Sj.card := Finset.card_pos.mpr hSj_ne
          omega
        · intro j' hj'
          rw [List.toFinset_cons] at hj'
          rcases Finset.mem_insert.mp hj' with rfl | hj''
          · exact ⟨hj_alive, hSj_ne⟩
          · obtain ⟨hlive', hne'⟩ := hcov_live j' hj''
            have hext : restrictExtends xDt xDt' := by
              rw [hxDt'_eq]; exact restrictExtends_patchRestrict hSj_sub _
            refine ⟨?_, ?_⟩
            · by_contra hdead
              have hdt : termIsDead xDt (F.get j') = true := by
                cases h : termIsDead xDt (F.get j') <;> simp_all
              have hdt' := termIsDead_mono hext hdt
              rw [hlive'] at hdt'; cases hdt'
            · obtain ⟨v, hv⟩ := hne'
              rw [Finset.mem_inter, hxDt'_eq, stars_patchRestrict, Finset.mem_sdiff] at hv
              exact ⟨v, Finset.mem_inter.mpr ⟨hv.1, hv.2.1⟩⟩
        · intro v hv
          rw [List.toFinset_cons, Finset.biUnion_insert, Finset.mem_union]
          by_cases hvSj : v ∈ Sj
          · exact Or.inl (Finset.mem_inter.mp hvSj).1
          · exact Or.inr (hcov_sub (by
              rw [hxDt'_eq, stars_patchRestrict]; exact Finset.mem_sdiff.mpr ⟨hv, hvSj⟩))
        · exact (List.prefix_append cAcc newVars).trans hpref
        · rw [htofin, List.toFinset_cons, Finset.biUnion_insert]
          ext v
          simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, newVars,
            newTermVars, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
            Term.vars, T]
          tauto
        · rw [List.length_append, List.length_map, ← List.toFinset_card_of_nodup (liveTermVars_nodup T xDt),
            hsj_fin, halen, hxDt'_eq, stars_patchRestrict]
          have := Finset.card_sdiff_add_card_inter (stars xDt) Sj
          rw [Finset.inter_eq_right.mpr hSj_sub] at this
          omega

/-- **Claim 14 Core Lemma:** `coverDecodeCoreLoop` exactly inverts `coverEncodeLoop` along every
inductive step for any oracle `inSigma` matching `sigmaOfList S_all cFinal`. -/
private theorem coverDecodeCoreLoop_eq_of_encodeLoop {n : ℕ} (F : DNF n)
    (chooseDt : Restriction n → List (Fin n) → (Fin n → Bool))
    (hstrat : ValidDtStrategy F chooseDt) (S_all : Finset (Fin n)) (ρ_init : Restriction n)
    (hS_init : stars ρ_init = S_all) :
    ∀ (fuel : ℕ) (xSat xDt : Restriction n) (cAcc curS : List (Fin n)) (inSigma : ℕ → Bool),
      stars xSat = stars xDt →
      stars xDt ⊆ S_all →
      curS.Nodup →
      curS.toFinset = S_all \ stars xDt →
      (∀ i ∉ S_all, xSat i = ρ_init i ∧ xDt i = ρ_init i) →
      (stars xDt).card ≤ fuel →
      dtDepth (restrictBool F.eval xDt) = (stars xDt).card →
      cAcc.Nodup →
      Disjoint (stars xDt) cAcc.toFinset →
      curS.toFinset ⊆ cAcc.toFinset →
      (∀ idx, inSigma idx =
        decide (idx ∈ sigmaOfList S_all (coverEncodeLoop F chooseDt fuel xSat xDt cAcc).2.2.1)) →
      coverDecodeCoreLoop F S_all.card inSigma fuel
        (fun i => if i ∈ curS then (xDt i).getD false else
          (coverEncodeLoop F chooseDt fuel xSat xDt cAcc).1 i)
        curS cAcc (coverEncodeLoop F chooseDt fuel xSat xDt cAcc).2.2.2 = some ρ_init := by
  intro fuel
  induction fuel with
  | zero =>
      intro xSat xDt cAcc curS inSigma hst _ hcur_nd hcurS hag hfuel _ _ _ _ _
      have h0 : (stars xDt).card = 0 := Nat.eq_zero_of_le_zero hfuel
      have hemp : stars xDt = ∅ := Finset.card_eq_zero.mp h0
      have hcur_eq : curS.toFinset = S_all := by rw [hcurS, hemp, Finset.sdiff_empty]
      have hlen : curS.length = S_all.card := by
        rw [← List.toFinset_card_of_nodup hcur_nd, hcur_eq]
      simp only [coverDecodeCoreLoop, hlen, le_refl, ↓reduceIte]
      congr 1
      funext i
      by_cases hi : i ∈ S_all
      · have hmem : i ∈ curS := List.mem_toFinset.mp (hcur_eq.symm ▸ hi)
        have hnone : ρ_init i = none := stars_eq_none_of_mem (hS_init.symm ▸ hi)
        simp [hmem, hnone]
      · have hnot : i ∉ curS := fun hm => hi (hcur_eq ▸ List.mem_toFinset.mpr hm)
        have hne : ρ_init i ≠ none := fun h => hi (hS_init ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hxs : xSat i = ρ_init i := (hag i hi).1
        cases hρ : ρ_init i with
        | none => exact absurd hρ hne
        | some b => simp [hnot, coverEncodeLoop, completeAssign, hxs, hρ]
  | succ fuel ih =>
      intro xSat xDt cAcc curS inSigma hst hsub hcur_nd hcurS hag hfuel hdep hnd hdisj hcur_sub hin
      have hisEmpty_iff : (starsList xDt).isEmpty = true ↔ (stars xDt).card = 0 := by
        rw [List.isEmpty_iff_length_eq_zero, starsList_length]
      by_cases h0 : (stars xDt).card = 0
      · have hemp : stars xDt = ∅ := Finset.card_eq_zero.mp h0
        have he : (starsList xDt).isEmpty = true := hisEmpty_iff.mpr h0
        have hcur_eq : curS.toFinset = S_all := by rw [hcurS, hemp, Finset.sdiff_empty]
        have hlen : curS.length = S_all.card := by
          rw [← List.toFinset_card_of_nodup hcur_nd, hcur_eq]
        simp only [coverDecodeCoreLoop, hlen, le_refl, ↓reduceIte]
        congr 1
        funext i
        by_cases hi : i ∈ S_all
        · have hmem : i ∈ curS := List.mem_toFinset.mp (hcur_eq.symm ▸ hi)
          have hnone : ρ_init i = none := stars_eq_none_of_mem (hS_init.symm ▸ hi)
          simp [hmem, hnone]
        · have hnot : i ∉ curS := fun hm => hi (hcur_eq ▸ List.mem_toFinset.mpr hm)
          have hne : ρ_init i ≠ none := fun h => hi (hS_init ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          have hxs : xSat i = ρ_init i := (hag i hi).1
          cases hρ : ρ_init i with
          | none => exact absurd hρ hne
          | some b => simp [hnot, coverEncodeLoop, he, completeAssign, hxs, hρ]
      · have hne_e : (starsList xDt).isEmpty = false :=
          Bool.eq_false_iff.mpr (mt hisEmpty_iff.mp h0)
        have hpos : 0 < (stars xDt).card := Nat.pos_of_ne_zero h0
        have hcur_lt : curS.length < S_all.card := by
          rw [← List.toFinset_card_of_nodup hcur_nd, hcurS]
          have := Finset.card_sdiff_add_card_inter S_all (stars xDt)
          rw [Finset.inter_eq_right.mpr hsub] at this
          omega
        obtain ⟨j, hfa, hSj_ne⟩ := firstAliveIdx_of_pos_dtDepth F xDt hpos hdep
        obtain ⟨hj_alive, hj_min⟩ := firstAliveIdx_eq_some_spec hfa
        let T := F.get j
        let sjList := liveTermVars T xDt
        let Sj : Finset (Fin n) := T.vars ∩ stars xDt
        have hsj_fin : sjList.toFinset = Sj := liveTermVars_toFinset T xDt
        let newVars := newTermVars T cAcc
        let xSat' := patchList xSat sjList (termSatVal T)
        let xDt' := patchList xDt sjList (chooseDt xDt sjList)
        have hxSat'_eq : xSat' = patchRestrict xSat Sj (termSatVal T) := by
          rw [← hsj_fin]; exact patchList_eq_patchRestrict xSat sjList _
        have hxDt'_eq : xDt' = patchRestrict xDt Sj (chooseDt xDt sjList) := by
          rw [← hsj_fin]; exact patchList_eq_patchRestrict xDt sjList _
        have hSj_sub : Sj ⊆ stars xDt := Finset.inter_subset_right
        have hst' : stars xSat' = stars xDt' := by
          rw [hxSat'_eq, hxDt'_eq, stars_patchRestrict, stars_patchRestrict, hst]
        have hsub' : stars xDt' ⊆ S_all := by
          rw [hxDt'_eq, stars_patchRestrict]; exact Finset.sdiff_subset.trans hsub
        have hcur_nd' : (curS ++ sjList).Nodup := by
          rw [List.nodup_append]
          refine ⟨hcur_nd, liveTermVars_nodup T xDt, fun a ha b hb heq => ?_⟩
          subst heq
          have ha_fin : a ∈ S_all \ stars xDt := hcurS ▸ List.mem_toFinset.mpr ha
          have hb_fin : a ∈ Sj := hsj_fin ▸ List.mem_toFinset.mpr hb
          exact (Finset.mem_sdiff.mp ha_fin).2 (hSj_sub hb_fin)
        have hcurS' : (curS ++ sjList).toFinset = S_all \ stars xDt' := by
          rw [List.toFinset_append, hcurS, hsj_fin, hxDt'_eq, stars_patchRestrict]
          ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
          by_cases hv : v ∈ Sj
          · have hvs : v ∈ S_all := hsub (hSj_sub hv)
            simp [hv, hvs]
          · simp [hv]
        have hag' : ∀ i ∉ S_all, xSat' i = ρ_init i ∧ xDt' i = ρ_init i := by
          intro i hi
          have hiSj : i ∉ Sj := fun h => hi (hsub (hSj_sub h))
          rw [hxSat'_eq, hxDt'_eq]
          simpa [patchRestrict, hiSj] using hag i hi
        have hcard_lt : (stars xDt').card < (stars xDt).card := by
          rw [hxDt'_eq, stars_patchRestrict]
          have := Finset.card_sdiff_add_card_inter (stars xDt) Sj
          rw [Finset.inter_eq_right.mpr hSj_sub] at this
          have hpos_sj : 0 < Sj.card := Finset.card_pos.mpr hSj_ne
          omega
        have hdep' : dtDepth (restrictBool F.eval xDt') = (stars xDt').card := by
          rw [hxDt'_eq, ← hsj_fin]
          exact hstrat xDt sjList (hsj_fin.symm ▸ hSj_sub) hdep
        have hnd' : (cAcc ++ newVars).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, newTermVars_nodup T cAcc, fun a ha b hb heq => ?_⟩
          subst heq
          have h1 := (List.mem_filter.mp hb).2
          simp only [decide_eq_true_eq] at h1
          exact h1.2 ha
        have hdisj' : Disjoint (stars xDt') (cAcc ++ newVars).toFinset := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rw [hxDt'_eq, stars_patchRestrict, Finset.mem_sdiff] at hv1
          simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset] at hv2
          rcases hv2 with hc | hnv
          · exact Finset.disjoint_left.mp hdisj hv1.1 (List.mem_toFinset.mpr hc)
          · have hvT : v ∈ T.vars := by
              have h1 := (List.mem_filter.mp hnv).2
              simp only [decide_eq_true_eq] at h1
              exact List.mem_toFinset.mpr h1.1
            exact hv1.2 (Finset.mem_inter.mpr ⟨hvT, hv1.1⟩)
        have hcur_sub' : (curS ++ sjList).toFinset ⊆ (cAcc ++ newVars).toFinset := by
          intro v hv
          rw [List.toFinset_append, Finset.mem_union] at hv
          simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset]
          rcases hv with hc | hsj
          · exact Or.inl (List.mem_toFinset.mp (hcur_sub hc))
          · right
            have hvSj : v ∈ Sj := hsj_fin ▸ hsj
            have hv_not : v ∉ cAcc := fun hmem =>
              Finset.disjoint_left.mp hdisj (hSj_sub hvSj) (List.mem_toFinset.mpr hmem)
            have hvT : v ∈ T.map Lit.var := List.mem_toFinset.mp (Finset.mem_inter.mp hvSj).1
            exact List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true ⟨hvT, hv_not⟩⟩
        have hinv_rec := coverEncodeLoop_invariants F chooseDt hstrat fuel xSat' xDt'
          (cAcc ++ newVars) hst' (by omega) hdep' hnd' hdisj'
        let res' := coverEncodeLoop F chooseDt fuel xSat' xDt' (cAcc ++ newVars)
        have hres_eq : coverEncodeLoop F chooseDt (fuel + 1) xSat xDt cAcc =
            (res'.1, j :: res'.2.1, res'.2.2.1, sjList.map (chooseDt xDt sjList) ++ res'.2.2.2) := by
          simp only [coverEncodeLoop, hne_e, Bool.false_eq_true, ↓reduceIte, hfa, T, sjList,
            newVars, xSat', xDt', res']
        have hin' : ∀ idx, inSigma idx = decide (idx ∈ sigmaOfList S_all res'.2.2.1) := by
          intro idx
          have := hin idx
          simpa [hres_eq] using this
        let x_cur : Fin n → Bool := fun i => if i ∈ curS then (xDt i).getD false else res'.1 i
        have hx_comp : x_cur = completeAssign xDt x_cur := by
          funext i
          cases hxd : xDt i with
          | none => simp [completeAssign, hxd]
          | some b =>
              simp only [completeAssign, hxd, Option.getD_some, x_cur]
              by_cases hc : i ∈ curS
              · simp [hc]
              · simp only [hc, ↓reduceIte]
                have hi_not_st : i ∉ stars xDt := by simp [stars, hxd]
                have hi_not_Sall : i ∉ S_all := by
                  intro hmem
                  exact hc (List.mem_toFinset.mp (hcurS.symm ▸ Finset.mem_sdiff.mpr ⟨hmem, hi_not_st⟩))
                have hi_not_st' : i ∉ stars xDt' := by
                  rw [hxDt'_eq, stars_patchRestrict, Finset.mem_sdiff]; intro h; exact hi_not_st h.1
                have hi_not_Sj : i ∉ Sj := fun h => hi_not_st (hSj_sub h)
                rw [hinv_rec.1 i hi_not_st', hxSat'_eq]
                have hxs_eq : xSat i = xDt i := (hag i hi_not_Sall).1.trans (hag i hi_not_Sall).2.symm
                simp [patchRestrict, hi_not_Sj, hxs_eq, hxd]
        have hsat_j : Term.eval x_cur T = true := by
          unfold Term.eval
          apply List.all_eq_true.mpr
          intro l hlT
          by_cases hlv : l.var ∈ Sj
          · have hnot_cur : l.var ∉ curS := fun hm =>
              (Finset.mem_sdiff.mp (hcurS ▸ List.mem_toFinset.mpr hm)).2 (hSj_sub hlv)
            have hnot_st' : l.var ∉ stars xDt' := by
              rw [hxDt'_eq, stars_patchRestrict, Finset.mem_sdiff]; intro h; exact h.2 hlv
            have hxval : x_cur l.var = termSatVal T l.var := by
              dsimp only [x_cur]
              rw [ite_eq_right hnot_cur, hinv_rec.1 l.var hnot_st', hxSat'_eq]
              simp [patchRestrict, hlv]
            have hpos_l : termSatVal T l.var = l.pos := termSatVal_eq_pos hj_alive hlT
            unfold Lit.eval
            rw [hxval, hpos_l]
            cases l.pos <;> rfl
          · have hnot_st : l.var ∉ stars xDt := fun hst_m =>
              hlv (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hlT), hst_m⟩)
            have hne_dt : xDt l.var ≠ none := fun hn =>
              hnot_st (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
            have hnf : litIsFalsified xDt l = false := by
              have h2 := (Bool.or_eq_false_iff.mp hj_alive).2
              exact Bool.eq_false_iff.mpr (List.any_eq_false.mp h2 l hlT)
            cases hxd : xDt l.var with
            | none => exact absurd hxd hne_dt
            | some b =>
                have hxval : x_cur l.var = b := by
                  have hcomp_i := congrFun hx_comp l.var
                  simpa [completeAssign, hxd] using hcomp_i
                unfold litIsFalsified at hnf
                rw [hxd] at hnf
                unfold Lit.eval
                rw [hxval]
                cases b <;> cases hp : l.pos <;> simp [hp] at hnf ⊢
        have hprev_false : ∀ i : Fin F.length, i < j → Term.eval x_cur (F.get i) = false := by
          intro i hij
          rw [hx_comp]
          exact term_eval_eq_false_of_isDead (hj_min i hij) x_cur
        have hfsat : firstSatIdx F x_cur = some j := firstSatIdx_eq_some_of_min hsat_j hprev_false
        have hsjList_eq :
            (List.range newVars.length).filterMap (fun off =>
              if inSigma (cAcc.length + off) then newVars[off]? else none) = sjList := by
          rw [filterMap_range_eq_filter S_all cAcc newVars res'.2.2.1 inSigma hin' hinv_rec.2.2.2.2.1]
          dsimp only [newVars, newTermVars, sjList, liveTermVars]
          rw [List.filter_filter]
          apply List.filter_congr
          intro v _
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
          constructor
          · rintro ⟨hvS, hvT, hvnc⟩
            refine ⟨hvT, ?_⟩
            by_contra hne
            have hnot_st : v ∉ stars xDt := by simp [stars, hne]
            have hcur_m : v ∈ curS.toFinset := hcurS ▸ Finset.mem_sdiff.mpr ⟨hvS, hnot_st⟩
            exact hvnc (List.mem_toFinset.mp (hcur_sub hcur_m))
          · rintro ⟨hvT, hnone⟩
            have hvst : v ∈ stars xDt := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnone⟩
            exact ⟨hsub hvst, hvT, fun hm => Finset.disjoint_left.mp hdisj hvst (List.mem_toFinset.mpr hm)⟩
        rw [hres_eq]
        dsimp only
        have hnot_le : ¬ S_all.card ≤ curS.length := by omega
        change coverDecodeCoreLoop F S_all.card inSigma (fuel + 1) x_cur curS cAcc
          (sjList.map (chooseDt xDt sjList) ++ res'.2.2.2) = some ρ_init
        simp only [coverDecodeCoreLoop, hnot_le, ↓reduceIte, hfsat]
        change coverDecodeCoreLoop F S_all.card inSigma fuel
          (updatePairs x_cur
            (((List.range newVars.length).filterMap (fun off =>
              if inSigma (cAcc.length + off) then newVars[off]? else none)).zip
              ((sjList.map (chooseDt xDt sjList) ++ res'.2.2.2).take
                ((List.range newVars.length).filterMap (fun off =>
                  if inSigma (cAcc.length + off) then newVars[off]? else none)).length)))
          (curS ++ (List.range newVars.length).filterMap (fun off =>
              if inSigma (cAcc.length + off) then newVars[off]? else none))
          (cAcc ++ newVars)
          ((sjList.map (chooseDt xDt sjList) ++ res'.2.2.2).drop
            ((List.range newVars.length).filterMap (fun off =>
              if inSigma (cAcc.length + off) then newVars[off]? else none)).length) = some ρ_init
        rw [hsjList_eq]
        have hlen_bits : (sjList.map (chooseDt xDt sjList)).length = sjList.length := List.length_map _
        rw [List.take_left' hlen_bits, List.drop_left' hlen_bits]
        have hx'_eq :
            updatePairs x_cur (sjList.zip (sjList.map (chooseDt xDt sjList))) =
              fun i => if i ∈ curS ++ sjList then (xDt' i).getD false else res'.1 i := by
          funext i
          rw [updatePairs_zip_map x_cur (chooseDt xDt sjList) sjList (liveTermVars_nodup T xDt) i]
          simp only [List.mem_append]
          by_cases hiSj : i ∈ sjList
          · simp [hiSj, xDt', patchList]
          · by_cases hiCur : i ∈ curS
            · simp [hiSj, hiCur, x_cur, xDt', patchList]
            · simp [hiSj, hiCur, x_cur]
        rw [hx'_eq]
        exact ih xSat' xDt' (cAcc ++ newVars) (curS ++ sjList) inSigma hst' hsub' hcur_nd'
          hcurS' hag' (by omega) hdep' hnd' hdisj' hcur_sub' hin'

/-- **Repaired Claim 13 (`coverEncode_invariants`):**
For any restriction `ρ` with `|stars ρ| = d` and `dtDepth (restrictBool F.eval ρ) = d`,
`coverEncode F chooseDt ρ` satisfies `cover.card ≤ d` (repaired from false printed `l < d`),
`stars ρ ⊆ ⋃_{j ∈ cover} T_j`, `cList.Nodup`, `cList.toFinset = ⋃_{j ∈ cover} T_j`,
`cList.length ≤ w * d` under `F.hasVarWidth w`, `sigma ⊆ Finset.range cList.length`,
`sigma.card = d`, `aBits.length = d`, and every `j ∈ cover` is alive under `ρ` and intersects
`stars ρ`. -/
theorem coverEncode_invariants {n w : ℕ} (F : DNF n)
    (chooseDt : Restriction n → List (Fin n) → (Fin n → Bool))
    (hstrat : ValidDtStrategy F chooseDt) {ρ : Restriction n}
    (hdep : dtDepth (restrictBool F.eval ρ) = (stars ρ).card) :
    let out := coverEncode F chooseDt ρ
    out.cover.card ≤ (stars ρ).card ∧
    stars ρ ⊆ out.cover.biUnion (fun j => (F.get j).vars) ∧
    out.cList.Nodup ∧
    out.cList.toFinset = out.cover.biUnion (fun j => (F.get j).vars) ∧
    (F.hasVarWidth w → out.cList.length ≤ w * (stars ρ).card) ∧
    out.sigma ⊆ Finset.range out.cList.length ∧
    out.sigma.card = (stars ρ).card ∧
    out.aBits.length = (stars ρ).card ∧
    (∀ j ∈ out.cover, termIsDead ρ (F.get j) = false ∧ ((F.get j).vars ∩ stars ρ).Nonempty) := by
  have hinv := coverEncodeLoop_invariants F chooseDt hstrat (starsList ρ).length ρ ρ []
    rfl (le_of_eq (starsList_length ρ).symm) hdep List.nodup_nil (by simp)
  rcases hinv with ⟨_, hcov_card, hcov_live, hcov_sub, _, hnd, htofin, halen⟩
  simp only [List.toFinset_nil, Finset.empty_union] at htofin
  dsimp only [coverEncode, CoverEncodeOut.cover, CoverEncodeOut.sigma]
  rw [sigmaListOf_toFinset]
  refine ⟨hcov_card, hcov_sub, hnd, htofin, ?_, by unfold sigmaOfList; exact Finset.filter_subset _ _,
    ?_, halen, hcov_live⟩
  · intro hw
    rw [← List.toFinset_card_of_nodup hnd, htofin]
    calc
      ((coverEncodeLoop F chooseDt (starsList ρ).length ρ ρ []).2.1.toFinset.biUnion
          (fun j => (F.get j).vars)).card
          ≤ ∑ j ∈ (coverEncodeLoop F chooseDt (starsList ρ).length ρ ρ []).2.1.toFinset,
              (F.get j).vars.card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ (coverEncodeLoop F chooseDt (starsList ρ).length ρ ρ []).2.1.toFinset, w :=
            Finset.sum_le_sum fun j _ => hw (F.get j) (List.get_mem F j)
      _ = (coverEncodeLoop F chooseDt (starsList ρ).length ρ ρ []).2.1.toFinset.card * w := by simp
      _ ≤ (stars ρ).card * w := Nat.mul_le_mul_right w hcov_card
      _ = w * (stars ρ).card := Nat.mul_comm _ _
  · let cl := (coverEncodeLoop F chooseDt (starsList ρ).length ρ ρ []).2.2.1
    change (sigmaOfList (stars ρ) cl).card = (stars ρ).card
    refine Finset.card_bij (fun idx hidx => cl[idx]'(Finset.mem_range.mp (Finset.mem_filter.mp hidx).1))
      ?_ ?_ ?_
    · intro idx hidx
      have hf := (Finset.mem_filter.mp hidx).2
      have hlt : idx < cl.length := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
      simpa [List.getElem?_eq_getElem hlt] using hf
    · intro i₁ hi₁ i₂ hi₂ heq
      exact (List.Nodup.getElem_inj_iff hnd).mp heq
    · intro v hv
      have hmem : v ∈ cl := List.mem_toFinset.mp (htofin.symm ▸ hcov_sub hv)
      obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨idx, ?_, hget⟩
      simp only [sigmaOfList, Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt, by rw [List.getElem?_eq_getElem hlt, hget]; exact decide_eq_true hv⟩

/-- **Repaired Claim 14 (`coverDecode_coverEncode`):**
`coverDecode` is an exact left inverse of `coverEncode` on every restriction `ρ` with
`dtDepth (restrictBool F.eval ρ) = (stars ρ).card`. -/
theorem coverDecode_coverEncode {n : ℕ} (F : DNF n)
    (chooseDt : Restriction n → List (Fin n) → (Fin n → Bool))
    (hstrat : ValidDtStrategy F chooseDt) {ρ : Restriction n}
    (hdep : dtDepth (restrictBool F.eval ρ) = (stars ρ).card) :
    let out := coverEncode F chooseDt ρ
    coverDecode F (stars ρ).card out.xFinal out.sigma out.aBits = some ρ := by
  have hlen : (starsList ρ).length = (stars ρ).card := starsList_length ρ
  have h := coverDecodeCoreLoop_eq_of_encodeLoop F chooseDt hstrat (stars ρ) ρ rfl
    (stars ρ).card ρ ρ [] []
    (fun k => decide (k ∈ sigmaOfList (stars ρ) (coverEncodeLoop F chooseDt (stars ρ).card ρ ρ []).2.2.1))
    rfl (Finset.Subset.refl _) List.nodup_nil (by simp)
    (fun _ _ => ⟨rfl, rfl⟩) (Nat.le_refl _) hdep List.nodup_nil (by simp) (by simp) (fun _ => rfl)
  simpa [coverDecode, coverDecodeCore, coverEncode, CoverEncodeOut.sigma,
    sigmaListOf_toFinset, hlen] using h

/-- Canonical encoding `coverEncodeF` using `canonicalChooseDt F`. -/
noncomputable abbrev coverEncodeF {n : ℕ} (F : DNF n) (ρ : Restriction n) :
    CoverEncodeOut n F.length :=
  coverEncode F (canonicalChooseDt F) ρ

/-- Counting bound via the encoding injection: if every `ρ ∈ R` has `|stars ρ| = d`, full
decision-tree depth `d`, and `cList.length ≤ U`, then `R.card ≤ 2^n * C(U, d) * 2^d`. -/
theorem card_le_of_coverEncode_bound {n d U : ℕ} (F : DNF n) (R : Finset (Restriction n))
    (hR : ∀ ρ ∈ R, (stars ρ).card = d ∧ dtDepth (restrictBool F.eval ρ) = d ∧
      (coverEncodeF F ρ).cList.length ≤ U) :
    R.card ≤ 2 ^ n * Nat.choose U d * 2 ^ d := by
  let Target :=
    ((Finset.univ : Finset (Fin n → Bool)) ×ˢ (Finset.range U).powersetCard d) ×ˢ
      (Finset.univ : Finset (Fin d → Bool))
  have hcard_T : Target.card = 2 ^ n * Nat.choose U d * 2 ^ d := by
    simp only [Target, Finset.card_product, Finset.card_univ, card_boolFun,
      Finset.card_powersetCard, Finset.card_range]
  rw [← hcard_T]
  let enc : Restriction n → ((Fin n → Bool) × Finset ℕ) × (Fin d → Bool) := fun ρ =>
    let out := coverEncodeF F ρ
    ((out.xFinal, out.sigma), fun k => out.aBits.getD k.1 false)
  refine Finset.card_le_card_of_injOn enc ?_ ?_
  · intro ρ hρ
    obtain ⟨hst, hdep, hU⟩ := hR ρ hρ
    have hinv := coverEncode_invariants (w := 0) F (canonicalChooseDt F)
      (canonicalChooseDt_valid F) (by rw [hst, hdep])
    have hsig_sub : (coverEncodeF F ρ).sigma ⊆ Finset.range U :=
      hinv.2.2.2.2.2.1.trans (Finset.range_mono hU)
    have hsig_card : (coverEncodeF F ρ).sigma.card = d := by
      rw [hinv.2.2.2.2.2.2.1, hst]
    simp only [Finset.mem_coe, Target, enc, Finset.mem_product, Finset.mem_univ,
      Finset.mem_powersetCard, true_and, and_true]
    exact ⟨hsig_sub, hsig_card⟩
  · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
    obtain ⟨hst1, hdep1, _⟩ := hR ρ₁ hρ₁
    obtain ⟨hst2, hdep2, _⟩ := hR ρ₂ hρ₂
    have hinv1 := coverEncode_invariants (w := 0) F (canonicalChooseDt F)
      (canonicalChooseDt_valid F) (by rw [hst1, hdep1])
    have hinv2 := coverEncode_invariants (w := 0) F (canonicalChooseDt F)
      (canonicalChooseDt_valid F) (by rw [hst2, hdep2])
    have hx : (coverEncodeF F ρ₁).xFinal = (coverEncodeF F ρ₂).xFinal :=
      congrArg (fun p => p.1.1) heq
    have hs : (coverEncodeF F ρ₁).sigma = (coverEncodeF F ρ₂).sigma :=
      congrArg (fun p => p.1.2) heq
    have ha_fn : (fun k : Fin d => (coverEncodeF F ρ₁).aBits.getD k.1 false) =
        (fun k : Fin d => (coverEncodeF F ρ₂).aBits.getD k.1 false) :=
      congrArg (fun p => p.2) heq
    have ha : (coverEncodeF F ρ₁).aBits = (coverEncodeF F ρ₂).aBits := by
      have hl1 : (coverEncodeF F ρ₁).aBits.length = d := by rw [hinv1.2.2.2.2.2.2.2.1, hst1]
      have hl2 : (coverEncodeF F ρ₂).aBits.length = d := by rw [hinv2.2.2.2.2.2.2.2.1, hst2]
      apply List.ext_getElem (hl1.trans hl2.symm)
      intro k hk1 hk2
      have hkf : k < d := by omega
      have hget := congrFun ha_fn ⟨k, hkf⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
        List.getElem?_eq_getElem hk2] using hget
    have hd1 := coverDecode_coverEncode F (canonicalChooseDt F) (canonicalChooseDt_valid F)
      (by rw [hst1, hdep1])
    have hd2 := coverDecode_coverEncode F (canonicalChooseDt F) (canonicalChooseDt_valid F)
      (by rw [hst2, hdep2])
    rw [hst1] at hd1
    rw [hst2] at hd2
    change coverDecode F d (coverEncodeF F ρ₁).xFinal (coverEncodeF F ρ₁).sigma
      (coverEncodeF F ρ₁).aBits = some ρ₁ at hd1
    change coverDecode F d (coverEncodeF F ρ₂).xFinal (coverEncodeF F ρ₂).sigma
      (coverEncodeF F ρ₂).aBits = some ρ₂ at hd2
    rw [hx, hs, ha] at hd1
    exact Option.some.inj (hd1.symm.trans hd2)

/-- **Lecomte–Tan (2021) Lemma 11 (Warmup Mansour `L₁` Bound):**
For every variable-width-`w` DNF `F` and every degree `d`,
`∑_{|S| = d} |f̂(S)| ≤ C(w d, d) * 2^{2 d}` (in both `{±1}` and `{0, 1}` conventions). -/
theorem lt21_lemma11_mansour_l1_bound {n w d : ℕ} (F : DNF n) (hw : F.hasVarWidth w) :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = d),
        |fourierCoeff (pm1 F.eval) S| ≤
      (Nat.choose (w * d) d : ℝ) * (2 : ℝ) ^ (2 * d)) ∧
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = d),
        |fourierCoeff (bool01 F.eval) S| ≤
      (Nat.choose (w * d) d : ℝ) * (2 : ℝ) ^ (2 * d)) := by
  by_cases hdn : n < d
  · have hemp :
        (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = d) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro S hS
      have h1 : S.card ≤ n := by simpa using Finset.card_le_univ S
      have h2 : S.card = d := (Finset.mem_filter.mp hS).2
      omega
    rw [hemp, Finset.sum_empty]
    exact ⟨by positivity, by positivity⟩
  · have hle : d ≤ n := Nat.le_of_not_lt hdn
    have hcard : (fullDepthRestr F.eval d).card ≤ 2 ^ n * Nat.choose (w * d) d * 2 ^ d := by
      apply card_le_of_coverEncode_bound F (fullDepthRestr F.eval d)
      intro ρ hρ
      classical
      have hmem := (Finset.mem_filter.mp hρ).2
      refine ⟨hmem.1, hmem.2, ?_⟩
      have hinv := coverEncode_invariants (w := w) F (canonicalChooseDt F)
        (canonicalChooseDt_valid F) (by rw [hmem.1, hmem.2])
      simpa [hmem.1] using hinv.2.2.2.2.1 hw
    have hpow : (2 : ℝ)⁻¹ ^ (n - d) * ((2 ^ n * Nat.choose (w * d) d * 2 ^ d : ℕ) : ℝ) =
        (Nat.choose (w * d) d : ℝ) * (2 : ℝ) ^ (2 * d) := by
      push_cast
      have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - d) * (2 : ℝ) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hsplit]
      have hcan : (2 : ℝ)⁻¹ ^ (n - d) * (2 : ℝ) ^ (n - d) = 1 := by
        rw [← mul_pow]; norm_num
      have h2d : (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
        rw [← pow_add, two_mul]
      calc
        (2 : ℝ)⁻¹ ^ (n - d) * ((2 : ℝ) ^ (n - d) * (2 : ℝ) ^ d * (Nat.choose (w * d) d : ℝ) *
            (2 : ℝ) ^ d)
            = ((2 : ℝ)⁻¹ ^ (n - d) * (2 : ℝ) ^ (n - d)) *
                ((Nat.choose (w * d) d : ℝ) * ((2 : ℝ) ^ d * (2 : ℝ) ^ d)) := by ring
        _ = (Nat.choose (w * d) d : ℝ) * (2 : ℝ) ^ (2 * d) := by rw [hcan, one_mul, h2d]
    have hcardR : ((fullDepthRestr F.eval d).card : ℝ) ≤
        ((2 ^ n * Nat.choose (w * d) d * 2 ^ d : ℕ) : ℝ) := by exact_mod_cast hcard
    have h10 := lt21_lemma10_level_l1_le_card F.eval d
    have hbound : (2 : ℝ)⁻¹ ^ (n - d) * ((fullDepthRestr F.eval d).card : ℝ) ≤
        (Nat.choose (w * d) d : ℝ) * (2 : ℝ) ^ (2 * d) := by
      rw [← hpow]
      gcongr
    exact ⟨h10.1.trans hbound, h10.2.trans hbound⟩

/-! ## Section 4: Modal Cover Families `S_{d, u}`, `numCovers`, and Lemmas 18–23 -/

/-- Cover term set `cover(S, x_{S̄})` produced by `coverEncodeF`. -/
noncomputable def coverOf {n : ℕ} (F : DNF n) (ρ : Restriction n) : Finset (Fin F.length) :=
  (coverEncodeF F ρ).cover

/-- Cover union size `u(S, x_{S̄}) = |⋃_{j ∈ cover(S, x_{S̄})} T_j|`. -/
noncomputable def coverSizeOf {n : ℕ} (F : DNF n) (ρ : Restriction n) : ℕ :=
  (coverEncodeF F ρ).cList.length

/-- **Lecomte–Tan (2021) Fact 16:**
For every restriction `ρ` with `dtDepth (restrictBool F.eval ρ) = |stars ρ|`:
(i) `stars ρ ⊆ ⋃_{j ∈ cover} T_j`, (ii) `|cover| ≤ |stars ρ|`, (iii) every `T_j` (`j ∈ cover`)
is alive under `ρ`, (iv) every `T_j` (`j ∈ cover`) contains at least one variable of `stars ρ`,
and `coverSizeOf F ρ = |⋃_{j ∈ cover} T_j|`. -/
theorem lt21_fact16_cover_properties {n : ℕ} (F : DNF n) {ρ : Restriction n}
    (hdep : dtDepth (restrictBool F.eval ρ) = (stars ρ).card) :
    stars ρ ⊆ (coverOf F ρ).biUnion (fun j => (F.get j).vars) ∧
    (coverOf F ρ).card ≤ (stars ρ).card ∧
    (∀ j ∈ coverOf F ρ, termIsDead ρ (F.get j) = false) ∧
    (∀ j ∈ coverOf F ρ, ((F.get j).vars ∩ stars ρ).Nonempty) ∧
    coverSizeOf F ρ = ((coverOf F ρ).biUnion (fun j => (F.get j).vars)).card := by
  have hinv := coverEncode_invariants (w := 0) F (canonicalChooseDt F)
    (canonicalChooseDt_valid F) hdep
  refine ⟨hinv.2.1, hinv.1, fun j hj => (hinv.2.2.2.2.2.2.2.2 j hj).1,
    fun j hj => (hinv.2.2.2.2.2.2.2.2 j hj).2, ?_⟩
  unfold coverSizeOf coverOf coverEncodeF
  rw [← List.toFinset_card_of_nodup hinv.2.2.1, hinv.2.2.2.1]

/-- Number of restrictions `ρ ∈ restrOfS S` achieving full depth `|S|` and cover size `u`. -/
noncomputable def coverSizeCount {n : ℕ} (F : DNF n) (S : Finset (Fin n)) (u : ℕ) : ℕ :=
  by classical
  exact ((restrOfS S).filter (fun ρ =>
    dtDepth (restrictBool F.eval ρ) = S.card ∧ coverSizeOf F ρ = u)).card

/-- Modal cover size `u* ∈ {0, ..., w * |S|}` maximizing `coverSizeCount F S u`. -/
noncomputable def modalCoverSize {n : ℕ} (F : DNF n) (w : ℕ) (S : Finset (Fin n)) : ℕ :=
  by classical
  exact Classical.choose (Finset.exists_max_image (Finset.range (w * S.card + 1))
    (fun u => coverSizeCount F S u) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩)

/-- `modalCoverSize F w S ≤ w * S.card` and it maximizes `coverSizeCount F S u` over
`u ≤ w * S.card`. -/
theorem modalCoverSize_spec {n : ℕ} (F : DNF n) (w : ℕ) (S : Finset (Fin n)) :
    modalCoverSize F w S ≤ w * S.card ∧
      ∀ u ≤ w * S.card, coverSizeCount F S u ≤ coverSizeCount F S (modalCoverSize F w S) := by
  classical
  have h := Classical.choose_spec (Finset.exists_max_image (Finset.range (w * S.card + 1))
    (fun u => coverSizeCount F S u) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩)
  exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp h.1),
    fun u hu => h.2 u (Finset.mem_range.mpr (Nat.lt_succ_of_le hu))⟩

/-- **Definition 17 (`S_{d, u}`):** Family of size-`d` subsets `S` whose modal cover size is `u`. -/
noncomputable def familySdu {n : ℕ} (F : DNF n) (w d u : ℕ) : Finset (Finset (Fin n)) :=
  by classical
  exact (Finset.univ : Finset (Finset (Fin n))).filter
    (fun S => S.card = d ∧ modalCoverSize F w S = u)

/-- For fixed `d`, the families `familySdu F w d u` (`u ≤ w * d`) partition `{S | S.card = d}`. -/
theorem familySdu_partition {n : ℕ} (F : DNF n) (w d : ℕ) :
    (Finset.range (w * d + 1)).biUnion (fun u => familySdu F w d u) =
      (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = d) := by
  classical
  ext S
  simp only [Finset.mem_biUnion, Finset.mem_range, familySdu, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, _, hcard, _⟩; exact hcard
  · intro hcard
    refine ⟨modalCoverSize F w S, ?_, hcard, rfl⟩
    have hle := (modalCoverSize_spec F w S).1
    rw [hcard] at hle
    exact Nat.lt_succ_of_le hle

/-- Distinct values `u₁ ≠ u₂` produce disjoint `familySdu` families. -/
theorem familySdu_disjoint {n : ℕ} (F : DNF n) (w d : ℕ) {u₁ u₂ : ℕ} (hne : u₁ ≠ u₂) :
    Disjoint (familySdu F w d u₁) (familySdu F w d u₂) := by
  classical
  rw [Finset.disjoint_left]
  intro S h1 h2
  have hm1 := (Finset.mem_filter.mp h1).2.2
  have hm2 := (Finset.mem_filter.mp h2).2.2
  exact hne (hm1.symm.trans hm2)

/-- **Lecomte–Tan (2021) Lemma 18:**
If `S ∈ familySdu F w d u` and `F.hasVarWidth w`, then
`|f̂(S)| ≤ (w d + 1) · Pr_{x_{S̄}}[DT(f_{S | x_{S̄}}) = d ∧ u(S, x_{S̄}) = u]` (both `{±1}` & `{0, 1}`). -/
theorem lt21_lemma18_abs_fourier_Sdu {n w d u : ℕ} (F : DNF n) (hw : F.hasVarWidth w)
    {S : Finset (Fin n)} (hS : S ∈ familySdu F w d u) :
    (|fourierCoeff (pm1 F.eval) S| ≤
      ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n - d) * (coverSizeCount F S u : ℝ)) ∧
    (|fourierCoeff (bool01 F.eval) S| ≤
      ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n - d) * (coverSizeCount F S u : ℝ)) := by
  classical
  have hSc : S.card = d := (Finset.mem_filter.mp hS).2.1
  have hSm : modalCoverSize F w S = u := (Finset.mem_filter.mp hS).2.2
  have hcount_le :
      ((restrOfS S).filter (fun ρ => dtDepth (restrictBool F.eval ρ) = S.card)).card ≤
        (w * d + 1) * coverSizeCount F S u := by
    have hpart :
        (restrOfS S).filter (fun ρ => dtDepth (restrictBool F.eval ρ) = S.card) =
          (Finset.range (w * d + 1)).biUnion (fun u' =>
            (restrOfS S).filter (fun ρ =>
              dtDepth (restrictBool F.eval ρ) = S.card ∧ coverSizeOf F ρ = u')) := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hρ, hdt⟩
        have hst : stars ρ = S := (Finset.mem_filter.mp hρ).2
        have hinv := coverEncode_invariants (w := w) F (canonicalChooseDt F)
          (canonicalChooseDt_valid F) (by rw [hst, hdt])
        have hle := hinv.2.2.2.2.1 hw
        rw [hst, hSc] at hle
        exact ⟨coverSizeOf F ρ, Nat.lt_succ_of_le hle, hρ, hdt, rfl⟩
      · rintro ⟨_, _, hρ, hdt, _⟩
        exact ⟨hρ, hdt⟩
    rw [hpart]
    calc
      ((Finset.range (w * d + 1)).biUnion (fun u' =>
          (restrOfS S).filter (fun ρ =>
            dtDepth (restrictBool F.eval ρ) = S.card ∧ coverSizeOf F ρ = u'))).card
          ≤ ∑ u' ∈ Finset.range (w * d + 1), coverSizeCount F S u' := Finset.card_biUnion_le
      _ ≤ ∑ _u' ∈ Finset.range (w * d + 1), coverSizeCount F S u := by
            apply Finset.sum_le_sum; intro u' hu'
            rw [← hSm]
            exact (modalCoverSize_spec F w S).2 u' (by rw [hSc]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hu'))
      _ = (w * d + 1) * coverSizeCount F S u := by simp
  have hcountR :
      (((restrOfS S).filter (fun ρ => dtDepth (restrictBool F.eval ρ) = S.card)).card : ℝ) ≤
        ((w * d + 1 : ℕ) : ℝ) * (coverSizeCount F S u : ℝ) := by exact_mod_cast hcount_le
  have hpm := lt21_lemma7_pm1 F.eval S
  have h01 := lt21_lemma7_bool01 F.eval S
  have hstep : (2 : ℝ)⁻¹ ^ (n - S.card) *
      (((restrOfS S).filter (fun ρ => dtDepth (restrictBool F.eval ρ) = S.card)).card : ℝ) ≤
      ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n - d) * (coverSizeCount F S u : ℝ) := by
    rw [hSc]
    have h1 : (2 : ℝ)⁻¹ ^ (n - d) *
        (((restrOfS S).filter (fun ρ => dtDepth (restrictBool F.eval ρ) = d)).card : ℝ) ≤
        (2 : ℝ)⁻¹ ^ (n - d) * (((w * d + 1 : ℕ) : ℝ) * (coverSizeCount F S u : ℝ)) := by
      have hcountR' : (((restrOfS S).filter (fun ρ => dtDepth (restrictBool F.eval ρ) = d)).card : ℝ) ≤
          ((w * d + 1 : ℕ) : ℝ) * (coverSizeCount F S u : ℝ) := by simpa [hSc] using hcountR
      gcongr
    linarith
  exact ⟨hpm.trans hstep, h01.trans hstep⟩

/-- Set of full-depth restrictions `ρ` with `|stars ρ| = d` and exact cover size `u`. -/
noncomputable def fullDepthRestrWithU {n : ℕ} (F : DNF n) (d u : ℕ) : Finset (Restriction n) :=
  by classical
  exact Finset.univ.filter (fun ρ : Restriction n =>
    (stars ρ).card = d ∧ dtDepth (restrictBool F.eval ρ) = d ∧ coverSizeOf F ρ = u)

/-- **Lecomte–Tan (2021) Lemma 19:**
`∑_{S ∈ S_{d, u}} |f̂(S)| ≤ (w d + 1) · 2^{-(n - d)} · |fullDepthRestrWithU F d u|`. -/
theorem lt21_lemma19_sum_Sdu_card {n w d u : ℕ} (F : DNF n) (hw : F.hasVarWidth w) :
    (∑ S ∈ familySdu F w d u, |fourierCoeff (pm1 F.eval) S| ≤
      ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n - d) * ((fullDepthRestrWithU F d u).card : ℝ)) ∧
    (∑ S ∈ familySdu F w d u, |fourierCoeff (bool01 F.eval) S| ≤
      ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n - d) * ((fullDepthRestrWithU F d u).card : ℝ)) := by
  classical
  have hsum_count : ∑ S ∈ familySdu F w d u, coverSizeCount F S u ≤
      (fullDepthRestrWithU F d u).card := by
    unfold coverSizeCount
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro ρ hρ
      simp only [Finset.mem_biUnion, Finset.mem_filter, restrOfS, familySdu, Finset.mem_univ,
        true_and, fullDepthRestrWithU] at hρ ⊢
      rcases hρ with ⟨S, ⟨hSc, _⟩, hst, hdt, hcu⟩
      exact ⟨hst.symm ▸ hSc, hSc ▸ hdt, hcu⟩
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ρ h1 h2
      have hs1 : stars ρ = S₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hs2 : stars ρ = S₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      exact hne (hs1.symm.trans hs2)
  have hsumR : (∑ S ∈ familySdu F w d u, (coverSizeCount F S u : ℝ)) ≤
      ((fullDepthRestrWithU F d u).card : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hsum_count
  have hmain : ∀ (g : (Fin n → Bool) → ℝ),
      (∀ S ∈ familySdu F w d u,
        |fourierCoeff g S| ≤
          ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n - d) * (coverSizeCount F S u : ℝ)) →
      ∑ S ∈ familySdu F w d u, |fourierCoeff g S| ≤
        ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n - d) * ((fullDepthRestrWithU F d u).card : ℝ) := by
    intro g hg
    calc
      ∑ S ∈ familySdu F w d u, |fourierCoeff g S|
          ≤ ∑ S ∈ familySdu F w d u,
              ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n - d) * (coverSizeCount F S u : ℝ) :=
            Finset.sum_le_sum hg
      _ = ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n - d) *
            ∑ S ∈ familySdu F w d u, (coverSizeCount F S u : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n - d) *
            ((fullDepthRestrWithU F d u).card : ℝ) := by gcongr
  exact ⟨hmain _ (fun S hS => (lt21_lemma18_abs_fourier_Sdu F hw hS).1),
    hmain _ (fun S hS => (lt21_lemma18_abs_fourier_Sdu F hw hS).2)⟩

/-- **Lecomte–Tan (2021) Lemma 20 (Refined `L₁` Norm Bound on `S_{d, u}`):**
For every variable-width-`w` DNF `F` and every `d, u : ℕ`,
`∑_{S ∈ S_{d, u}} |f̂(S)| ≤ (w d + 1) · C(u, d) · 2^{2 d}` (in both `{±1}` and `{0, 1}` forms). -/
theorem lt21_lemma20_onenorm_Sdu {n w d u : ℕ} (F : DNF n) (hw : F.hasVarWidth w) :
    (∑ S ∈ familySdu F w d u, |fourierCoeff (pm1 F.eval) S| ≤
      ((w * d + 1 : ℕ) : ℝ) * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (2 * d)) ∧
    (∑ S ∈ familySdu F w d u, |fourierCoeff (bool01 F.eval) S| ≤
      ((w * d + 1 : ℕ) : ℝ) * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (2 * d)) := by
  by_cases hdn : n < d
  · have hemp : familySdu F w d u = ∅ := by
      classical
      apply Finset.eq_empty_of_forall_notMem
      intro S hS
      have h1 : S.card ≤ n := by simpa using Finset.card_le_univ S
      have h2 : S.card = d := (Finset.mem_filter.mp hS).2.1
      omega
    rw [hemp, Finset.sum_empty]
    exact ⟨by positivity, by positivity⟩
  · have hle : d ≤ n := Nat.le_of_not_lt hdn
    have hcard : (fullDepthRestrWithU F d u).card ≤ 2 ^ n * Nat.choose u d * 2 ^ d := by
      apply card_le_of_coverEncode_bound F (fullDepthRestrWithU F d u)
      intro ρ hρ
      classical
      have hmem := (Finset.mem_filter.mp hρ).2
      exact ⟨hmem.1, hmem.2.1, le_of_eq hmem.2.2⟩
    have hpow :
        ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n - d) *
            ((2 ^ n * Nat.choose u d * 2 ^ d : ℕ) : ℝ) =
          ((w * d + 1 : ℕ) : ℝ) * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (2 * d) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - d) * (2 : ℝ) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hsplit]
      have hcan : (2 : ℝ)⁻¹ ^ (n - d) * (2 : ℝ) ^ (n - d) = 1 := by
        rw [← mul_pow]; norm_num
      have h2d : (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
        rw [← pow_add, two_mul]
      calc
        ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n - d) *
            ((2 : ℝ) ^ (n - d) * (2 : ℝ) ^ d * (Nat.choose u d : ℝ) * (2 : ℝ) ^ d)
            = ((w * d + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (n - d) * (2 : ℝ) ^ (n - d)) *
                ((Nat.choose u d : ℝ) * ((2 : ℝ) ^ d * (2 : ℝ) ^ d)) := by ring
        _ = ((w * d + 1 : ℕ) : ℝ) * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (2 * d) := by
              rw [hcan, mul_one, ← h2d]; ring
    have hcardR : ((fullDepthRestrWithU F d u).card : ℝ) ≤
        ((2 ^ n * Nat.choose u d * 2 ^ d : ℕ) : ℝ) := by exact_mod_cast hcard
    have h19 := lt21_lemma19_sum_Sdu_card (d := d) (u := u) F hw
    have hbound : ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n - d) *
        ((fullDepthRestrWithU F d u).card : ℝ) ≤
        ((w * d + 1 : ℕ) : ℝ) * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (2 * d) := by
      rw [← hpow]
      gcongr
    exact ⟨h19.1.trans hbound, h19.2.trans hbound⟩

/-- **Definition 21 (Set of Valid Covers):**
Term index subsets `𝒯 ⊆ [|F|]` covering `S` with `|𝒯| ≤ |S|`, union size `|⋃_{j ∈ 𝒯} T_j| = u`,
and every term `T_j` (`j ∈ 𝒯`) intersecting `S`. -/
def coverSet {n : ℕ} (F : DNF n) (S : Finset (Fin n)) (u : ℕ) :
    Finset (Finset (Fin F.length)) :=
  Finset.univ.filter fun 𝒯 =>
    S ⊆ 𝒯.biUnion (fun j => (F.get j).vars) ∧
    𝒯.card ≤ S.card ∧
    (𝒯.biUnion (fun j => (F.get j).vars)).card = u ∧
    ∀ j ∈ 𝒯, ((F.get j).vars ∩ S).Nonempty

/-- **Definition 21 (`numCovers`):** Number of valid covers of `S` with union size `u`. -/
def numCovers {n : ℕ} (F : DNF n) (S : Finset (Fin n)) (u : ℕ) : ℕ :=
  (coverSet F S u).card

/-- **Lecomte–Tan (2021) Lemma 22:**
`Pr_{x_{S̄}}[DT(f_{S | x_{S̄}}) = d ∧ u(S, x_{S̄}) = u] ≤ 2^d · 2^{-u} · numCovers(S, u)`. -/
theorem lt21_lemma22_prob_le_numCovers {n u : ℕ} (F : DNF n) (S : Finset (Fin n)) :
    (2 : ℝ)⁻¹ ^ (n - S.card) * (coverSizeCount F S u : ℝ) ≤
      (2 : ℝ) ^ S.card * (2 : ℝ)⁻¹ ^ u * (numCovers F S u : ℝ) := by
  classical
  let R := (restrOfS S).filter (fun ρ =>
    dtDepth (restrictBool F.eval ρ) = S.card ∧ coverSizeOf F ρ = u)
  change (2 : ℝ)⁻¹ ^ (n - S.card) * (R.card : ℝ) ≤
    (2 : ℝ) ^ S.card * (2 : ℝ)⁻¹ ^ u * ((coverSet F S u).card : ℝ)
  by_cases hEmpty : coverSet F S u = ∅
  · have hR0 : R = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro ρ hρ
      have hmem := Finset.mem_filter.mp hρ
      have hst : stars ρ = S := (Finset.mem_filter.mp hmem.1).2
      have hf16 := lt21_fact16_cover_properties F (by rw [hst, hmem.2.1])
      have hcov_in : coverOf F ρ ∈ coverSet F S u := by
        simp only [coverSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hst ▸ hf16.1, hst ▸ hf16.2.1, hf16.2.2.2.2.symm.trans hmem.2.2,
          fun j hj => hst ▸ hf16.2.2.2.1 j hj⟩
      rw [hEmpty] at hcov_in; cases hcov_in
    rw [hR0, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  · obtain ⟨𝒯₀, h𝒯₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have h𝒯₀_spec := (Finset.mem_filter.mp h𝒯₀).2
    have hdu : S.card ≤ u := by
      rw [← h𝒯₀_spec.2.2.1]
      exact Finset.card_le_card h𝒯₀_spec.1
    have hun : u ≤ n := by
      rw [← h𝒯₀_spec.2.2.1]
      simpa using Finset.card_le_univ (𝒯₀.biUnion (fun j => (F.get j).vars))
    have hfib_le : ∀ 𝒯 ∈ coverSet F S u,
        (R.filter (fun ρ => coverOf F ρ = 𝒯)).card ≤ 2 ^ (n - u) := by
      intro 𝒯 h𝒯
      let U := 𝒯.biUnion (fun j => (F.get j).vars)
      have hUcard : U.card = u := (Finset.mem_filter.mp h𝒯).2.2.2.1
      have hcard_compl : (Finset.univ \ U).card = n - u := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hUcard]
      have hcard_fn : Fintype.card ((Finset.univ \ U : Finset (Fin n)) → Bool) = 2 ^ (n - u) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcard_compl]
      rw [← hcard_fn, ← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun ρ (v : (Finset.univ \ U : Finset (Fin n))) =>
        (ρ v.1).getD false) (fun _ _ => Finset.mem_univ _) ?_
      intro ρ₁ hρ₁ ρ₂ hρ₂ heq
      have h1 := Finset.mem_filter.mp hρ₁
      have h2 := Finset.mem_filter.mp hρ₂
      have hm1 := Finset.mem_filter.mp h1.1
      have hm2 := Finset.mem_filter.mp h2.1
      have hst1 : stars ρ₁ = S := (Finset.mem_filter.mp hm1.1).2
      have hst2 : stars ρ₂ = S := (Finset.mem_filter.mp hm2.1).2
      have hf1 := lt21_fact16_cover_properties F (by rw [hst1, hm1.2.1])
      have hf2 := lt21_fact16_cover_properties F (by rw [hst2, hm2.2.1])
      funext v
      by_cases hvS : v ∈ S
      · have hn1 : ρ₁ v = none := stars_eq_none_of_mem (hst1.symm ▸ hvS)
        have hn2 : ρ₂ v = none := stars_eq_none_of_mem (hst2.symm ▸ hvS)
        rw [hn1, hn2]
      · have hne1 : ρ₁ v ≠ none := fun h => hvS (hst1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
        have hne2 : ρ₂ v ≠ none := fun h => hvS (hst2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
        by_cases hvU : v ∈ U
        · obtain ⟨j, hj𝒯, hvj⟩ := Finset.mem_biUnion.mp hvU
          have halive1 : termIsDead ρ₁ (F.get j) = false := hf1.2.2.1 j (h1.2.symm ▸ hj𝒯)
          have halive2 : termIsDead ρ₂ (F.get j) = false := hf2.2.2.1 j (h2.2.symm ▸ hj𝒯)
          obtain ⟨l, hlT, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hvj)
          have hnf1 : litIsFalsified ρ₁ l = false :=
            Bool.eq_false_iff.mpr (List.any_eq_false.mp (Bool.or_eq_false_iff.mp halive1).2 l hlT)
          have hnf2 : litIsFalsified ρ₂ l = false :=
            Bool.eq_false_iff.mpr (List.any_eq_false.mp (Bool.or_eq_false_iff.mp halive2).2 l hlT)
          cases hr1 : ρ₁ l.var with
          | none => exact absurd hr1 hne1
          | some b₁ =>
            cases hr2 : ρ₂ l.var with
            | none => exact absurd hr2 hne2
            | some b₂ =>
              unfold litIsFalsified at hnf1 hnf2
              rw [hr1] at hnf1; rw [hr2] at hnf2
              cases b₁ <;> cases b₂ <;> cases hp : l.pos <;> simp_all
        · have hvC : v ∈ (Finset.univ \ U : Finset (Fin n)) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩
          have hval := congrFun heq ⟨v, hvC⟩
          cases hr1 : ρ₁ v with
          | none => exact absurd hr1 hne1
          | some b₁ =>
            cases hr2 : ρ₂ v with
            | none => exact absurd hr2 hne2
            | some b₂ => simp [hr1, hr2] at hval; simp [hval]
    have hR_le : R.card ≤ (coverSet F S u).card * 2 ^ (n - u) := by
      have hmaps : ∀ ρ ∈ R, coverOf F ρ ∈ coverSet F S u := by
        intro ρ hρ
        have hmem := Finset.mem_filter.mp hρ
        have hst : stars ρ = S := (Finset.mem_filter.mp hmem.1).2
        have hf16 := lt21_fact16_cover_properties F (by rw [hst, hmem.2.1])
        simp only [coverSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hst ▸ hf16.1, hst ▸ hf16.2.1, hf16.2.2.2.2.symm.trans hmem.2.2,
          fun j hj => hst ▸ hf16.2.2.2.1 j hj⟩
      calc
        R.card = ∑ 𝒯 ∈ coverSet F S u, (R.filter (fun ρ => coverOf F ρ = 𝒯)).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext ρ
                simp only [Finset.mem_biUnion, Finset.mem_filter]
                exact ⟨fun h => ⟨coverOf F ρ, hmaps ρ h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
              · intro t₁ _ t₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]; intro ρ h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ ≤ ∑ _𝒯 ∈ coverSet F S u, 2 ^ (n - u) := Finset.sum_le_sum hfib_le
        _ = (coverSet F S u).card * 2 ^ (n - u) := by simp
    have hR_leR : (R.card : ℝ) ≤ ((coverSet F S u).card : ℝ) * (2 : ℝ) ^ (n - u) := by
      exact_mod_cast hR_le
    have hpow : (2 : ℝ)⁻¹ ^ (n - S.card) * (2 : ℝ) ^ (n - u) =
        (2 : ℝ) ^ S.card * (2 : ℝ)⁻¹ ^ u := by
      have hsplit : n - S.card = (n - u) + (u - S.card) := by omega
      have hu_eq : u = S.card + (u - S.card) := by omega
      rw [hsplit, pow_add]
      have hcan : (2 : ℝ)⁻¹ ^ (n - u) * (2 : ℝ) ^ (n - u) = 1 := by rw [← mul_pow]; norm_num
      have hcan2 : (2 : ℝ) ^ S.card * (2 : ℝ)⁻¹ ^ S.card = 1 := by rw [← mul_pow]; norm_num
      calc
        (2 : ℝ)⁻¹ ^ (n - u) * (2 : ℝ)⁻¹ ^ (u - S.card) * (2 : ℝ) ^ (n - u)
            = ((2 : ℝ)⁻¹ ^ (n - u) * (2 : ℝ) ^ (n - u)) * (2 : ℝ)⁻¹ ^ (u - S.card) := by ring
        _ = (2 : ℝ)⁻¹ ^ (u - S.card) := by rw [hcan, one_mul]
        _ = ((2 : ℝ) ^ S.card * (2 : ℝ)⁻¹ ^ S.card) * (2 : ℝ)⁻¹ ^ (u - S.card) := by rw [hcan2, one_mul]
        _ = (2 : ℝ) ^ S.card * ((2 : ℝ)⁻¹ ^ S.card * (2 : ℝ)⁻¹ ^ (u - S.card)) := by ring
        _ = (2 : ℝ) ^ S.card * (2 : ℝ)⁻¹ ^ u := by rw [← pow_add, ← hu_eq]
    calc
      (2 : ℝ)⁻¹ ^ (n - S.card) * (R.card : ℝ)
          ≤ (2 : ℝ)⁻¹ ^ (n - S.card) * (((coverSet F S u).card : ℝ) * (2 : ℝ) ^ (n - u)) := by gcongr
      _ = ((2 : ℝ)⁻¹ ^ (n - S.card) * (2 : ℝ) ^ (n - u)) * ((coverSet F S u).card : ℝ) := by ring
      _ = (2 : ℝ) ^ S.card * (2 : ℝ)⁻¹ ^ u * ((coverSet F S u).card : ℝ) := by rw [hpow]

/-- **Lecomte–Tan (2021) Lemma 23 (Refined `L₂` Fourier Weight Bound on `S_{d, u}`):**
If `∀ S, S.card = d → (numCovers F S u : ℝ) ≤ B`, then
`∑_{S ∈ S_{d, u}} f̂(S)² ≤ (w d + 1)² · C(u, d) · 2^{3 d} · 2^{-u} · B` (both `{±1}` & `{0, 1}`). -/
theorem lt21_lemma23_twonorm_Sdu {n w d u : ℕ} (F : DNF n) (hw : F.hasVarWidth w) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ S : Finset (Fin n), S.card = d → (numCovers F S u : ℝ) ≤ B) :
    (∑ S ∈ familySdu F w d u, (fourierCoeff (pm1 F.eval) S) ^ 2 ≤
      ((w * d + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (3 * d) * (2 : ℝ)⁻¹ ^ u * B) ∧
    (∑ S ∈ familySdu F w d u, (fourierCoeff (bool01 F.eval) S) ^ 2 ≤
      ((w * d + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (3 * d) * (2 : ℝ)⁻¹ ^ u * B) := by
  have hmain : ∀ (g : (Fin n → Bool) → ℝ),
      (∀ S ∈ familySdu F w d u,
        |fourierCoeff g S| ≤
          ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n - d) * (coverSizeCount F S u : ℝ)) →
      (∑ S ∈ familySdu F w d u, |fourierCoeff g S| ≤
        ((w * d + 1 : ℕ) : ℝ) * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (2 * d)) →
      ∑ S ∈ familySdu F w d u, (fourierCoeff g S) ^ 2 ≤
        ((w * d + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (3 * d) * (2 : ℝ)⁻¹ ^ u * B := by
    intro g h18 h20
    have hmax : ∀ S ∈ familySdu F w d u,
        |fourierCoeff g S| ≤ ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ u * B := by
      intro S hS
      have hSc : S.card = d := by classical exact (Finset.mem_filter.mp hS).2.1
      have h22 := lt21_lemma22_prob_le_numCovers (u := u) F S
      rw [hSc] at h22
      have hcovB := hB S hSc
      calc
        |fourierCoeff g S|
            ≤ ((w * d + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (n - d) * (coverSizeCount F S u : ℝ)) := by
              have := h18 S hS; linarith
        _ ≤ ((w * d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ u * (numCovers F S u : ℝ)) := by gcongr
        _ ≤ ((w * d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ u * B) := by gcongr
        _ = ((w * d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ u * B := by ring
    have hpow3 : (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ d = (2 : ℝ) ^ (3 * d) := by
      rw [← pow_add]; congr 1; omega
    calc
      ∑ S ∈ familySdu F w d u, (fourierCoeff g S) ^ 2
          = ∑ S ∈ familySdu F w d u, |fourierCoeff g S| * |fourierCoeff g S| := by
            apply Finset.sum_congr rfl; intro S _; rw [sq, abs_mul_abs_self]
      _ ≤ ∑ S ∈ familySdu F w d u,
            |fourierCoeff g S| * (((w * d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ u * B) := by
            apply Finset.sum_le_sum; intro S hS
            exact mul_le_mul_of_nonneg_left (hmax S hS) (abs_nonneg _)
      _ = (∑ S ∈ familySdu F w d u, |fourierCoeff g S|) *
            (((w * d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ u * B) := by
            rw [← Finset.sum_mul]
      _ ≤ (((w * d + 1 : ℕ) : ℝ) * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (2 * d)) *
            (((w * d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ u * B) := by
            gcongr
      _ = ((w * d + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u d : ℝ) *
            ((2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ d) * (2 : ℝ)⁻¹ ^ u * B := by ring
      _ = ((w * d + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (3 * d) *
            (2 : ℝ)⁻¹ ^ u * B := by rw [hpow3]
  exact ⟨hmain _ (fun S hS => (lt21_lemma18_abs_fourier_Sdu F hw hS).1)
      (lt21_lemma20_onenorm_Sdu F hw).1,
    hmain _ (fun S hS => (lt21_lemma18_abs_fourier_Sdu F hw hS).2)
      (lt21_lemma20_onenorm_Sdu F hw).2⟩

/-! ## Section 5: Kernel-Checked `decide` Witnesses (`OR_3` `l = d` & Non-Monotone Bijection) -/

/-- Concrete `OR_3 = x_0 ∨ x_1 ∨ x_2` DNF on `3` variables (width `1`, read `1`). -/
def or3DNF : DNF 3 :=
  [[⟨0, true⟩], [⟨1, true⟩], [⟨2, true⟩]]

/-- Concrete non-monotone mixed-width read-2 DNF on `4` variables:
`(¬x_0 ∧ x_1) ∨ (x_0 ∧ ¬x_2 ∧ x_3) ∨ (¬x_1 ∧ x_2)`. -/
def nonMonoMixedDNF : DNF 4 :=
  [[⟨0, false⟩, ⟨1, true⟩], [⟨0, true⟩, ⟨2, false⟩, ⟨3, true⟩], [⟨1, false⟩, ⟨2, true⟩]]

/-- Boolean check that `coverDecodeCore` recovers `ρ` pointwise on all `i : Fin n`. -/
def checkDecodeEq {n : ℕ} (F : DNF n) (d : ℕ) (out : CoverEncodeOut n F.length)
    (ρ : Restriction n) : Bool :=
  match coverDecodeCore F d out.xFinal (fun k => decide (k ∈ out.sigmaList)) out.aBits with
  | some ρ' => (List.finRange n).all (fun i => decide (ρ' i = ρ i))
  | none => false

/-- Soundness of `checkDecodeEq`: returning `true` yields exact equality `coverDecodeCore ... = some ρ`. -/
theorem checkDecodeEq_sound {n : ℕ} {F : DNF n} {d : ℕ} {out : CoverEncodeOut n F.length}
    {ρ : Restriction n} (h : checkDecodeEq F d out ρ = true) :
    coverDecodeCore F d out.xFinal (fun k => decide (k ∈ out.sigmaList)) out.aBits = some ρ := by
  unfold checkDecodeEq at h
  cases hd : coverDecodeCore F d out.xFinal (fun k => decide (k ∈ out.sigmaList)) out.aBits with
  | none => rw [hd] at h; cases h
  | some ρ' =>
      rw [hd] at h
      congr 1; funext i
      exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

/-- **Formal Refutation of `Claim 13(v)`'s Printed `l < d` Bound (`OR_3` Witness):**
On `OR_3` with `S = {0, 1, 2}` (`d = 3`) and all-false `chooseDt`, `coverEncode` produces
`coverList = [0, 1, 2]` (length `3 = d`, `Nodup`, refuting `l < d`) while `coverDecodeCore`
recovers the empty restriction exactly, verified by kernel `decide`. -/
theorem or3_claim13_eq_witness :
    let ρ0 : Restriction 3 := fun _ => none
    let out := coverEncode or3DNF (fun _ _ _ => false) ρ0
    out.coverList.length = 3 ∧
    out.coverList.Nodup ∧
    (starsList ρ0).length = 3 ∧
    ¬ (out.coverList.length < (starsList ρ0).length) ∧
    out.cList.length = 3 ∧
    coverDecodeCore or3DNF 3 out.xFinal (fun k => decide (k ∈ out.sigmaList)) out.aBits =
      some ρ0 := by
  have hdec :
      let ρ0 : Restriction 3 := fun _ => none
      let out := coverEncode or3DNF (fun _ _ _ => false) ρ0
      out.coverList.length = 3 ∧
      out.coverList.Nodup ∧
      (starsList ρ0).length = 3 ∧
      ¬ (out.coverList.length < (starsList ρ0).length) ∧
      out.cList.length = 3 ∧
      checkDecodeEq or3DNF 3 out ρ0 = true := by decide
  exact ⟨hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2.1,
    checkDecodeEq_sound hdec.2.2.2.2.2⟩

/-- **Non-Monotone Mixed-Width DNF Encode/Decode Bijection Witness:**
On `nonMonoMixedDNF` (`(¬x_0 ∧ x_1) ∨ (x_0 ∧ ¬x_2 ∧ x_3) ∨ (¬x_1 ∧ x_2)`) with `S = {0, 1, 2}`
and `x_3 = true`, `coverEncode` and `coverDecodeCore` satisfy exact round-trip inversion with
`coverList.length = 2 ≤ 3` and `cList.length = 4`, verified by kernel `decide`. -/
theorem nonMono_dnf_encode_decode_witness :
    let ρ : Restriction 4 := fun i => if i = 3 then some true else none
    let dtStrat : Restriction 4 → List (Fin 4) → (Fin 4 → Bool) :=
      fun _ _ i => if i = 0 then true else false
    let out := coverEncode nonMonoMixedDNF dtStrat ρ
    out.coverList.length = 2 ∧
    out.coverList.Nodup ∧
    out.cList.length = 4 ∧
    out.sigmaList.length = 3 ∧
    out.aBits.length = 3 ∧
    coverDecodeCore nonMonoMixedDNF 3 out.xFinal (fun k => decide (k ∈ out.sigmaList)) out.aBits =
      some ρ := by
  have hdec :
      let ρ : Restriction 4 := fun i => if i = 3 then some true else none
      let dtStrat : Restriction 4 → List (Fin 4) → (Fin 4 → Bool) :=
        fun _ _ i => if i = 0 then true else false
      let out := coverEncode nonMonoMixedDNF dtStrat ρ
      out.coverList.length = 2 ∧
      out.coverList.Nodup ∧
      out.cList.length = 4 ∧
      out.sigmaList.length = 3 ∧
      out.aBits.length = 3 ∧
      checkDecodeEq nonMonoMixedDNF 3 out ρ = true := by decide
  exact ⟨hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2.1,
    checkDecodeEq_sound hdec.2.2.2.2.2⟩

end PNP.LT21DNFCoverEncodingCore

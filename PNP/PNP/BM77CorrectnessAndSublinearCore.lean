/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BM77ShiftTablesCore
import Mathlib.Data.Finset.Card

/-!
# Boyer–Moore (1977) Search Correctness, Sublinear `⌊n/m⌋` Best-Case, Rivest LB & Quadratic Blowup
(`PNP.BM77CorrectnessAndSublinearCore`)

Building on the safe-shift tables of `PNP.BM77ShiftTablesCore`, this module formalizes:

1. **Executable Boyer–Moore search (`bmSearchFirst`, `bmSearchAll`, `bmSearchWithCount`):**
   Purely structural right-to-left search routines with exact character-comparison accounting
   and full soundness & completeness (`bmSearchFirst_eq_some_iff`, `bmSearchFirst_eq_none_iff`,
   `bmSearchAll_eq_allOccurrences`).
2. **Sublinear Best-Case (`⌊n / m⌋` comparisons) Theorem (`bmCount_sublinear_best_case`):**
   Exact proof that whenever every probed rightmost alignment position `T[(k + 1) * m - 1]`
   avoids the alphabet of `P` (in particular whenever `∀ c ∈ T, c ∉ P`, including `P = a^{m-1} b`,
   `T = c^n` and binary `P = a^m`, `T = b^n`), Boyer–Moore performs **exact `⌊n / m⌋`**
   character comparisons (`≤ ⌊n / m⌋`, strictly sublinear `< n` for `m ≥ 2` and `n ≥ m`).
3. **Adversary Information-Theoretic Lower Bounds (Rivest 1977 / Yao 1979):**
   Over an explicit adaptive character-probe decision tree model (`ProbeTree α n`):
   - **Universal sublinear lower bound (`rivest_universal_sublinear_lb`):** for EVERY pattern `P`
     of length `m ≥ 1` over `|Σ| ≥ 2` and EVERY correct deterministic matcher, there exists a
     text of length `n` forcing `≥ ⌊n / m⌋` probes — proving Boyer–Moore's `⌊n / m⌋` best case
     is information-theoretically tight!
   - **Worst-case linear lower bound (`rivest_worst_case_linear_lb`):** for `P = a^{m-1} b`
     (`a ≠ b`, `1 ≤ m ≤ n`), EVERY correct deterministic matcher probes `≥ n - m + 1` text
     positions on `T = a^n`.
4. **Worst-Case `Ω(nm)` Quadratic Blowup of Unpatched Boyer–Moore
   (`bmUnpatched_quadratic_witness`):**
   When reporting all occurrences of a periodic pattern `P = a^m` inside `T = a^n` (`1 ≤ m ≤ n`),
   unpatched Boyer–Moore re-scans the entire pattern at every match and performs exact
   `(n - m + 1) * m` comparisons (`≥ (n / 2) * m` for `n ≥ 2 * m`).
-/

namespace PNP.BM77CorrectnessAndSublinearCore

open PNP.BM77ShiftTablesCore

/-! ## Section 1: Executable Boyer–Moore Search & Exact Completeness -/

section Search

variable {α : Type} [DecidableEq α]

/-- Fuel-bounded first-occurrence Boyer–Moore search returning `(firstOffset?, comparisons)`.
When called with `T.length + 1 ≤ s + fuel`, the fuel never expires before `s + P.length > T.length`
because every shift is at least `1`. -/
def bmSearchFirstFuel (P T : List α) (s : ℕ) : ℕ → Option ℕ × ℕ
  | 0 => (none, 0)
  | fuel + 1 =>
      if s + P.length ≤ T.length then
        match rtlScanDown P T s 0 P.length 0 with
        | .matched comps => (some s, comps)
        | .mismatch j comps =>
            let shift := match T[s + j]? with
              | some ch => bmShift P j ch
              | none => 1
            let res := bmSearchFirstFuel P T (s + shift) fuel
            (res.1, comps + res.2)
      else
        (none, 0)

/-- Executable first-occurrence Boyer–Moore search instrumented with exact comparison count. -/
def bmSearchFirstWithCount (P T : List α) : Option ℕ × ℕ :=
  bmSearchFirstFuel P T 0 (T.length + 1)

/-- Executable first-occurrence Boyer–Moore search returning the leftmost occurrence of `P` in `T`. -/
def bmSearchFirst (P T : List α) : Option ℕ :=
  (bmSearchFirstWithCount P T).1

/-- Fuel-bounded all-occurrences Boyer–Moore search returning `(offsets, comparisons)`.
After a full match at `s`, unpatched Boyer–Moore shifts by `minPeriod P` and restarts the
right-to-left scan from scratch (`lo = 0`). -/
def bmSearchAllFuel (P T : List α) (s : ℕ) : ℕ → List ℕ × ℕ
  | 0 => ([], 0)
  | fuel + 1 =>
      if s + P.length ≤ T.length then
        match rtlScanDown P T s 0 P.length 0 with
        | .matched comps =>
            let shift := minPeriod P
            let res := bmSearchAllFuel P T (s + shift) fuel
            (s :: res.1, comps + res.2)
        | .mismatch j comps =>
            let shift := match T[s + j]? with
              | some ch => bmShift P j ch
              | none => 1
            let res := bmSearchAllFuel P T (s + shift) fuel
            (res.1, comps + res.2)
      else
        ([], 0)

/-- Executable all-occurrences Boyer–Moore search instrumented with exact comparison count. -/
def bmSearchWithCount (P T : List α) : List ℕ × ℕ :=
  bmSearchAllFuel P T 0 (T.length + 1)

/-- Executable all-occurrences Boyer–Moore search returning all occurrences of `P` in `T`. -/
def bmSearchAll (P T : List α) : List ℕ :=
  (bmSearchWithCount P T).1

/-- Invariant theorem for `bmSearchAllFuel`: whenever `0 < P.length` and `T.length + 1 ≤ s + fuel`,
the returned offset list equals `allOccurrencesFrom P T s`. -/
theorem bmSearchAllFuel_fst {P T : List α} (hP : 0 < P.length) :
    ∀ (fuel s : ℕ), T.length + 1 ≤ s + fuel →
      (bmSearchAllFuel P T s fuel).1 = allOccurrencesFrom P T s
  | 0, s, hinv => by
      simp only [bmSearchAllFuel]
      exact (allOccurrencesFrom_eq_nil_of_gt (by omega)).symm
  | fuel + 1, s, hinv => by
      simp only [bmSearchAllFuel]
      split_ifs with hbound
      · cases hscan : rtlScanDown P T s 0 P.length 0 with
        | matched comps =>
            have ⟨_, hall⟩ := rtlScanDown_matched_spec hscan
            have hocc : OccursAt P T s := ⟨hbound, fun i hi => hall i (Nat.zero_le i) (by omega)⟩
            have hpos : 1 ≤ minPeriod P := minPeriod_pos P
            have hrec := bmSearchAllFuel_fst (T := T) hP fuel (s + minPeriod P) (by omega)
            simp only [hrec]
            exact (allOccurrencesFrom_cons_skip (by omega) hocc
              (minPeriod_safe hP hocc)).symm
        | mismatch j comps =>
            have ⟨_, hj_lt, _, hne, hsuf⟩ := rtlScanDown_mismatch_spec hscan
            have hsj_lt : s + j < T.length := by omega
            have hT : T[s + j]? = some (T[s + j]'hsj_lt) := List.getElem?_eq_getElem hsj_lt
            simp only [hT]
            have hpos : 1 ≤ bmShift P j (T[s + j]'hsj_lt) := bmShift_pos P j _
            have hrec := bmSearchAllFuel_fst (T := T) hP fuel
              (s + bmShift P j (T[s + j]'hsj_lt)) (by omega)
            simp only [hrec]
            have hno : ∀ k, s ≤ k → k < s + bmShift P j (T[s + j]'hsj_lt) → ¬ OccursAt P T k := by
              intro k hsk hlt
              rcases Nat.eq_or_lt_of_le hsk with rfl | hstrict
              · intro hocc
                exact hne (hocc.2 j (by omega))
              · have hne' : P[j]? ≠ some (T[s + j]'hsj_lt) := by rw [← hT]; exact hne
                exact bmShift_safe (by omega) (fun i hji hi => hsuf i hji (by omega))
                  hT hne' k hstrict hlt
            exact (allOccurrencesFrom_skip (by omega) hno).symm
      · exact (allOccurrencesFrom_eq_nil_of_gt (by omega)).symm

/-- **Exact Completeness of All-Occurrences Boyer–Moore (`bmSearchAll_eq_allOccurrences`):**
For every non-empty pattern `P` and text `T`, `bmSearchAll P T = allOccurrences P T`. -/
theorem bmSearchAll_eq_allOccurrences {P : List α} (hP : 0 < P.length) (T : List α) :
    bmSearchAll P T = allOccurrences P T := by
  unfold bmSearchAll bmSearchWithCount
  rw [bmSearchAllFuel_fst hP (T.length + 1) 0 (by omega), allOccurrencesFrom_zero]

/-- Membership characterization of `bmSearchAll P T`. -/
theorem mem_bmSearchAll {P : List α} (hP : 0 < P.length) (T : List α) (s : ℕ) :
    s ∈ bmSearchAll P T ↔ OccursAt P T s := by
  rw [bmSearchAll_eq_allOccurrences hP T, mem_allOccurrences]

/-- Invariant theorem for `bmSearchFirstFuel`: whenever `0 < P.length` and `T.length + 1 ≤ s + fuel`,
the returned option equals `(allOccurrencesFrom P T s).head?`. -/
theorem bmSearchFirstFuel_fst {P T : List α} (hP : 0 < P.length) :
    ∀ (fuel s : ℕ), T.length + 1 ≤ s + fuel →
      (bmSearchFirstFuel P T s fuel).1 = (allOccurrencesFrom P T s).head?
  | 0, s, hinv => by
      simp only [bmSearchFirstFuel]
      rw [allOccurrencesFrom_eq_nil_of_gt (by omega)]
      rfl
  | fuel + 1, s, hinv => by
      simp only [bmSearchFirstFuel]
      split_ifs with hbound
      · cases hscan : rtlScanDown P T s 0 P.length 0 with
        | matched comps =>
            have ⟨_, hall⟩ := rtlScanDown_matched_spec hscan
            have hocc : OccursAt P T s := ⟨hbound, fun i hi => hall i (Nat.zero_le i) (by omega)⟩
            have hpos : 1 ≤ minPeriod P := minPeriod_pos P
            rw [allOccurrencesFrom_cons_skip (s' := s + minPeriod P) (by omega) hocc
              (minPeriod_safe hP hocc)]
            rfl
        | mismatch j comps =>
            have ⟨_, hj_lt, _, hne, hsuf⟩ := rtlScanDown_mismatch_spec hscan
            have hsj_lt : s + j < T.length := by omega
            have hT : T[s + j]? = some (T[s + j]'hsj_lt) := List.getElem?_eq_getElem hsj_lt
            simp only [hT]
            have hpos : 1 ≤ bmShift P j (T[s + j]'hsj_lt) := bmShift_pos P j _
            have hrec := bmSearchFirstFuel_fst (T := T) hP fuel
              (s + bmShift P j (T[s + j]'hsj_lt)) (by omega)
            simp only [hrec]
            have hno : ∀ k, s ≤ k → k < s + bmShift P j (T[s + j]'hsj_lt) → ¬ OccursAt P T k := by
              intro k hsk hlt
              rcases Nat.eq_or_lt_of_le hsk with rfl | hstrict
              · intro hocc
                exact hne (hocc.2 j (by omega))
              · have hne' : P[j]? ≠ some (T[s + j]'hsj_lt) := by rw [← hT]; exact hne
                exact bmShift_safe (by omega) (fun i hji hi => hsuf i hji (by omega))
                  hT hne' k hstrict hlt
            rw [allOccurrencesFrom_skip (by omega) hno]
      · rw [allOccurrencesFrom_eq_nil_of_gt (by omega)]
        rfl

/-- `bmSearchFirst P T` equals `(allOccurrences P T).head?`. -/
theorem bmSearchFirst_eq_head {P : List α} (hP : 0 < P.length) (T : List α) :
    bmSearchFirst P T = (allOccurrences P T).head? := by
  unfold bmSearchFirst bmSearchFirstWithCount
  rw [bmSearchFirstFuel_fst hP (T.length + 1) 0 (by omega), allOccurrencesFrom_zero]

/-- **Exact Soundness & Completeness of First-Occurrence Boyer–Moore (`bmSearchFirst_eq_some_iff`):**
`bmSearchFirst P T = some s` iff `P` occurs at `s` and at no strictly smaller offset `s' < s`. -/
theorem bmSearchFirst_eq_some_iff {P : List α} (hP : 0 < P.length) (T : List α) (s : ℕ) :
    bmSearchFirst P T = some s ↔ (OccursAt P T s ∧ ∀ s' < s, ¬ OccursAt P T s') := by
  rw [bmSearchFirst_eq_head hP T]
  cases hall : allOccurrences P T with
  | nil =>
      simp only [List.head?_nil, reduceCtorEq, false_iff, not_and]
      intro hocc
      have hmem : s ∈ allOccurrences P T := (mem_allOccurrences P T s).mpr hocc
      rw [hall] at hmem
      cases hmem
  | cons a tl =>
      simp only [List.head?_cons, Option.some.injEq]
      have hpw : (a :: tl).Pairwise (· < ·) := by
        rw [← hall]; exact allOccurrences_pairwise_lt P T
      have ha_lt := (List.pairwise_cons.mp hpw).1
      constructor
      · rintro rfl
        refine ⟨(mem_allOccurrences P T a).mp (by rw [hall]; exact List.mem_cons_self), ?_⟩
        intro s' hs' hocc'
        have hmem' : s' ∈ a :: tl := by rw [← hall]; exact (mem_allOccurrences P T s').mpr hocc'
        rcases List.mem_cons.mp hmem' with rfl | htl
        · omega
        · have := ha_lt s' htl; omega
      · rintro ⟨hocc, hmin⟩
        have hmem : s ∈ a :: tl := by rw [← hall]; exact (mem_allOccurrences P T s).mpr hocc
        have ha_occ : OccursAt P T a :=
          (mem_allOccurrences P T a).mp (by rw [hall]; exact List.mem_cons_self)
        rcases List.mem_cons.mp hmem with rfl | htl
        · rfl
        · exact absurd ha_occ (hmin a (ha_lt s htl))

/-- `bmSearchFirst P T = none` iff `P` does not occur anywhere in `T`. -/
theorem bmSearchFirst_eq_none_iff {P : List α} (hP : 0 < P.length) (T : List α) :
    bmSearchFirst P T = none ↔ ∀ s, ¬ OccursAt P T s := by
  rw [bmSearchFirst_eq_head hP T]
  constructor
  · intro hnone s hocc
    have hmem : s ∈ allOccurrences P T := (mem_allOccurrences P T s).mpr hocc
    cases hall : allOccurrences P T with
    | nil => rw [hall] at hmem; cases hmem
    | cons a tl => rw [hall] at hnone; cases hnone
  · intro hno
    cases hall : allOccurrences P T with
    | nil => rfl
    | cons a tl =>
        have ha : OccursAt P T a :=
          (mem_allOccurrences P T a).mp (by rw [hall]; exact List.mem_cons_self)
        exact absurd ha (hno a)

end Search

/-! ## Section 2: Sublinear Best-Case (`⌊n / m⌋` Comparisons) Theorem -/

section SublinearBestCase

variable {α : Type} [DecidableEq α]

/-- General exact best-case comparison induction: if every `m`-th probed character
`T[(k + 1) * m - 1]` is absent from `P`, then `bmSearchAllFuel` jumps by `m` after a single
comparison at every step, performing exact `T.length / P.length - k` comparisons from `k * m`. -/
theorem bmSearchAllFuel_sublinear {P T : List α} (hP : 0 < P.length)
    (havoid : ∀ (k : ℕ) (h : k * P.length + (P.length - 1) < T.length),
      T[k * P.length + (P.length - 1)]'h ∉ P) :
    ∀ (fuel k : ℕ), T.length + 1 ≤ k * P.length + fuel →
      bmSearchAllFuel P T (k * P.length) fuel = ([], T.length / P.length - k)
  | 0, k, hinv => by
      simp only [bmSearchAllFuel]
      have hdiv : T.length / P.length < k := by
        have h1 : T.length < k * P.length := by omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
      have hsub : T.length / P.length - k = 0 := by omega
      rw [hsub]
  | fuel + 1, k, hinv => by
      simp only [bmSearchAllFuel]
      split_ifs with hbound
      · have hidx : k * P.length + (P.length - 1) < T.length := by omega
        set ch := T[k * P.length + (P.length - 1)]'hidx with hch_def
        have hch_not : ch ∉ P := havoid k hidx
        have hT : T[k * P.length + (P.length - 1)]? = some ch := List.getElem?_eq_getElem hidx
        have hne : P[0 + (P.length - 1)]? ≠ T[k * P.length + (0 + (P.length - 1))]? := by
          simp only [Nat.zero_add, hT]
          intro heq
          exact hch_not (List.mem_of_getElem? heq)
        have hscan : rtlScanDown P T (k * P.length) 0 P.length 0 =
            .mismatch (P.length - 1) 1 := by
          have hm : P.length - 1 + 1 = P.length := by omega
          have h1 := rtlScanDown_first_mismatch (P := P) (T := T)
            (s := k * P.length) (lo := 0) (k := P.length - 1) (acc := 0) hne
          simpa only [Nat.zero_add, hm] using h1
        rw [hscan]
        simp only [hT, bmShift_eq_length_of_not_mem hP hch_not]
        have hnext : k * P.length + P.length = (k + 1) * P.length := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hnext, bmSearchAllFuel_sublinear hP havoid fuel (k + 1) (by omega)]
        have hk1_le : k + 1 ≤ T.length / P.length := by
          exact (Nat.le_div_iff_mul_le hP).mpr (by rw [Nat.add_mul, Nat.one_mul]; exact hbound)
        ext1
        · rfl
        · dsimp only
          omega
      · have hdiv_le : T.length / P.length ≤ k := by
          by_contra hgt
          have h1 : k + 1 ≤ T.length / P.length := by omega
          have h2 := (Nat.le_div_iff_mul_le hP).mp h1
          rw [Nat.add_mul, Nat.one_mul] at h2
          omega
        have hsub : T.length / P.length - k = 0 := by omega
        rw [hsub]

/-- **Sublinear Best-Case (`⌊n / m⌋` Comparisons) Theorem (`bmCount_sublinear_best_case`):**
Whenever every character of text `T` is absent from pattern `P` (`0 < P.length`), Boyer–Moore
reports no occurrences and performs **exact `T.length / P.length`** character comparisons
(in particular `≤ T.length / P.length`). -/
theorem bmCount_sublinear_best_case {P T : List α} (hP : 0 < P.length)
    (hdisj : ∀ c ∈ T, c ∉ P) :
    bmSearchWithCount P T = ([], T.length / P.length) ∧
      (bmSearchWithCount P T).2 ≤ T.length / P.length := by
  have havoid : ∀ (k : ℕ) (h : k * P.length + (P.length - 1) < T.length),
      T[k * P.length + (P.length - 1)]'h ∉ P :=
    fun k h => hdisj _ (List.getElem_mem h)
  have heq := bmSearchAllFuel_sublinear hP havoid (T.length + 1) 0 (by omega)
  simp only [Nat.zero_mul, Nat.sub_zero] at heq
  unfold bmSearchWithCount
  exact ⟨heq, by rw [heq]⟩

/-- First-occurrence Boyer–Moore also performs exact `T.length / P.length` comparisons when `T`
avoids the alphabet of `P`. -/
theorem bmSearchFirstFuel_sublinear {P T : List α} (hP : 0 < P.length)
    (havoid : ∀ (k : ℕ) (h : k * P.length + (P.length - 1) < T.length),
      T[k * P.length + (P.length - 1)]'h ∉ P) :
    ∀ (fuel k : ℕ), T.length + 1 ≤ k * P.length + fuel →
      bmSearchFirstFuel P T (k * P.length) fuel = (none, T.length / P.length - k)
  | 0, k, hinv => by
      simp only [bmSearchFirstFuel]
      have hdiv : T.length / P.length < k :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have hsub : T.length / P.length - k = 0 := by omega
      rw [hsub]
  | fuel + 1, k, hinv => by
      simp only [bmSearchFirstFuel]
      split_ifs with hbound
      · have hidx : k * P.length + (P.length - 1) < T.length := by omega
        set ch := T[k * P.length + (P.length - 1)]'hidx
        have hch_not : ch ∉ P := havoid k hidx
        have hT : T[k * P.length + (P.length - 1)]? = some ch := List.getElem?_eq_getElem hidx
        have hne : P[0 + (P.length - 1)]? ≠ T[k * P.length + (0 + (P.length - 1))]? := by
          simp only [Nat.zero_add, hT]
          intro heq
          exact hch_not (List.mem_of_getElem? heq)
        have hscan : rtlScanDown P T (k * P.length) 0 P.length 0 =
            .mismatch (P.length - 1) 1 := by
          have hm : P.length - 1 + 1 = P.length := by omega
          have h1 := rtlScanDown_first_mismatch (P := P) (T := T)
            (s := k * P.length) (lo := 0) (k := P.length - 1) (acc := 0) hne
          simpa only [Nat.zero_add, hm] using h1
        rw [hscan]
        simp only [hT, bmShift_eq_length_of_not_mem hP hch_not]
        have hnext : k * P.length + P.length = (k + 1) * P.length := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hnext, bmSearchFirstFuel_sublinear hP havoid fuel (k + 1) (by omega)]
        have hk1_le : k + 1 ≤ T.length / P.length :=
          (Nat.le_div_iff_mul_le hP).mpr (by rw [Nat.add_mul, Nat.one_mul]; exact hbound)
        ext1
        · rfl
        · dsimp only; omega
      · have hdiv_le : T.length / P.length ≤ k := by
          by_contra hgt
          have h1 : k + 1 ≤ T.length / P.length := by omega
          have h2 := (Nat.le_div_iff_mul_le hP).mp h1
          rw [Nat.add_mul, Nat.one_mul] at h2
          omega
        have hsub : T.length / P.length - k = 0 := by omega
        rw [hsub]

/-- Concrete sublinear witness `P = a^{m-1} b`, `T = c^n` (`c ≠ a`, `c ≠ b`): Boyer–Moore performs
exact `n / m` comparisons, strictly beating every `Ω(n)` left-to-right scan whenever `m ≥ 2` and
`m ≤ n`. -/
theorem bmCount_sublinear_canonical_witness {m n : ℕ} (hm : 1 ≤ m)
    {a b c : α} (hca : c ≠ a) (hcb : c ≠ b) :
    let P := List.replicate (m - 1) a ++ [b]
    let T := List.replicate n c
    bmSearchWithCount P T = ([], n / m) ∧
      (2 ≤ m → m ≤ n → (bmSearchWithCount P T).2 < n) := by
  intro P T
  have hPlen : P.length = m := by simp [P]; omega
  have hTlen : T.length = n := by simp [T]
  have hdisj : ∀ x ∈ T, x ∉ P := by
    intro x hx hmem
    have hxc : x = c := List.eq_of_mem_replicate hx
    subst hxc
    simp only [P, List.mem_append, List.mem_replicate, List.mem_singleton] at hmem
    rcases hmem with ⟨_, rfl⟩ | rfl
    · exact hca rfl
    · exact hcb rfl
  have hbm := (bmCount_sublinear_best_case (P := P) (T := T) (by omega) hdisj).1
  rw [hPlen, hTlen] at hbm
  refine ⟨hbm, fun hm2 hmn => ?_⟩
  rw [hbm]
  exact Nat.div_lt_self (by omega) (by omega)

/-- Binary-alphabet sublinear witness `P = a^m`, `T = b^n` (`a ≠ b`, `m ≥ 1`): Boyer–Moore
achieves exact `n / m` comparisons even over a two-letter alphabet `|Σ| = 2`. -/
theorem bmCount_sublinear_binary_witness {m n : ℕ} (hm : 1 ≤ m) {a b : α} (hab : a ≠ b) :
    bmSearchWithCount (List.replicate m a) (List.replicate n b) = ([], n / m) := by
  have hdisj : ∀ x ∈ List.replicate n b, x ∉ List.replicate m a := by
    intro x hx hmem
    have h1 := List.eq_of_mem_replicate hx
    have h2 := List.eq_of_mem_replicate hmem
    exact hab (h2.symm.trans h1)
  have hbm := (bmCount_sublinear_best_case (P := List.replicate m a) (T := List.replicate n b)
    (by simp; omega) hdisj).1
  simpa using hbm

end SublinearBestCase

/-! ## Section 3: Adversary Information-Theoretic Lower Bounds (Rivest 1977 / Yao 1979) -/

section RivestLowerBound

variable {α : Type}

/-- Adaptive deterministic character-probe decision tree on texts of length `n`:
each internal node queries a single text position `idx : Fin n` and branches arbitrarily
on the character read (strictly generalizing equality-only comparison trees). -/
inductive ProbeTree (α : Type) (n : ℕ)
  -- Terminate and output whether pattern `P` occurs in the text.
  | answer (found : Bool)
  -- Read `T idx` and continue in the subtree `branch (T idx)`.
  | probe (idx : Fin n) (branch : α → ProbeTree α n)

/-- Output Boolean computed by running decision tree `t` on text `T`. -/
def evalTree {n : ℕ} : ProbeTree α n → (Fin n → α) → Bool
  | .answer b, _ => b
  | .probe idx br, T => evalTree (br (T idx)) T

/-- Exact number of character probes executed by decision tree `t` on text `T`. -/
def probeCount {n : ℕ} : ProbeTree α n → (Fin n → α) → ℕ
  | .answer _, _ => 0
  | .probe idx br, T => 1 + probeCount (br (T idx)) T

/-- Finite set of distinct text indices probed by decision tree `t` on text `T`. -/
def probedPositions {n : ℕ} : ProbeTree α n → (Fin n → α) → Finset (Fin n)
  | .answer _, _ => ∅
  | .probe idx br, T => insert idx (probedPositions (br (T idx)) T)

/-- Distinct probed positions never exceed total probe count. -/
theorem probedPositions_card_le_probeCount {n : ℕ} (t : ProbeTree α n) (T : Fin n → α) :
    (probedPositions t T).card ≤ probeCount t T := by
  induction t with
  | answer b => simp [probedPositions, probeCount]
  | probe idx br ih =>
      simp only [probedPositions, probeCount]
      have h1 := Finset.card_insert_le idx (probedPositions (br (T idx)) T)
      have h2 := ih (T idx)
      omega

/-- Indistinguishability lemma: if `T₁` and `T₂` agree on every position probed while running `t`
on `T₁`, then `t` produces the exact same output on `T₁` and `T₂`. -/
theorem evalTree_eq_of_agree_on_probed {n : ℕ} (t : ProbeTree α n) {T₁ T₂ : Fin n → α}
    (hagree : ∀ i ∈ probedPositions t T₁, T₁ i = T₂ i) :
    evalTree t T₁ = evalTree t T₂ := by
  induction t with
  | answer b => rfl
  | probe idx br ih =>
      simp only [probedPositions] at hagree
      have hidx : T₁ idx = T₂ idx := hagree idx (Finset.mem_insert_self idx _)
      simp only [evalTree, ← hidx]
      exact ih (T₁ idx) (fun i hi => hagree i (Finset.mem_insert_of_mem hi))

/-- Correctness specification for a deterministic probe-tree string matcher deciding whether
pattern `P` occurs anywhere in a length-`n` text. -/
def CorrectMatcher (P : List α) (n : ℕ) (t : ProbeTree α n) : Prop :=
  ∀ T : Fin n → α, evalTree t T = true ↔ ∃ s, OccursAt P (List.ofFn T) s

/-- **Universal Sublinear Probe Lower Bound (Rivest 1977 / Yao 1979):**
For EVERY pattern `P` of length `m ≥ 1` over an alphabet with at least two distinct symbols
`a ≠ b`, EVERY text length `n`, and EVERY correct deterministic probe tree `t`, there exists a
pattern-free text `T₀` of length `n` forcing `≥ ⌊n / m⌋` probes — proving Boyer–Moore's `⌊n / m⌋`
best-case is information-theoretically optimal! -/
theorem rivest_universal_sublinear_lb [DecidableEq α] {P : List α} (hP : 0 < P.length) (n : ℕ)
    {a b : α} (hab : a ≠ b) (t : ProbeTree α n) (hcorr : CorrectMatcher P n t) :
    ∃ T : Fin n → α, n / P.length ≤ probeCount t T := by
  -- Choose a symbol `d ∈ {a, b}` distinct from `P[0]`.
  let d : α := if P[0]'hP = a then b else a
  have hd_ne : d ≠ P[0]'hP := by
    dsimp only [d]
    split_ifs with h0
    · rw [h0]; exact hab.symm
    · exact Ne.symm h0
  let T₀ : Fin n → α := fun _ => d
  refine ⟨T₀, ?_⟩
  have hno_occ : ¬ ∃ s, OccursAt P (List.ofFn T₀) s := by
    rintro ⟨s, hbound, hall⟩
    have h0 := hall 0 hP
    rw [List.getElem?_eq_getElem hP, List.getElem?_eq_getElem (by simp at hbound ⊢; omega)] at h0
    simp only [Nat.add_zero, List.getElem_ofFn, Option.some.injEq, T₀] at h0
    exact hd_ne h0.symm
  have heval0 : evalTree t T₀ = false := by
    cases h : evalTree t T₀ with
    | false => rfl
    | true => exact absurd ((hcorr T₀).mp h) hno_occ
  -- Every disjoint block `[k * m, (k + 1) * m)` for `k < n / m` must be probed at least once.
  have hsurj : ∀ k ∈ Finset.range (n / P.length),
      ∃ i ∈ probedPositions t T₀, i.val / P.length = k := by
    intro k hk
    have hk_lt : k < n / P.length := Finset.mem_range.mp hk
    have hblock_end : (k + 1) * P.length ≤ n := by
      have h1 : k + 1 ≤ n / P.length := by omega
      exact (Nat.le_div_iff_mul_le hP).mp h1
    by_contra hnone
    -- Implant `P` inside block `k`: agrees with `T₀` on all probed positions!
    let T₁ : Fin n → α := fun i =>
      if h : k * P.length ≤ i.val ∧ i.val < k * P.length + P.length then
        P[i.val - k * P.length]'(by omega)
      else
        T₀ i
    have hagree : ∀ i ∈ probedPositions t T₀, T₀ i = T₁ i := by
      intro i hi
      have hdiv_ne : i.val / P.length ≠ k := fun heq => hnone ⟨i, hi, heq⟩
      have hnot_in : ¬ (k * P.length ≤ i.val ∧ i.val < k * P.length + P.length) := by
        rintro ⟨h1, h2⟩
        apply hdiv_ne
        have hdiv1 : k ≤ i.val / P.length :=
          (Nat.le_div_iff_mul_le hP).mpr h1
        have hdiv2 : i.val / P.length < k + 1 :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]; exact h2)
        omega
      simp [T₁, hnot_in]
    have heval1 : evalTree t T₁ = false := by
      rw [← evalTree_eq_of_agree_on_probed t hagree, heval0]
    have hocc1 : OccursAt P (List.ofFn T₁) (k * P.length) := by
      refine ⟨by simp only [List.length_ofFn]; rw [Nat.add_mul, Nat.one_mul] at hblock_end; omega,
        fun j hj => ?_⟩
      have hsum_lt : k * P.length + j < n := by
        rw [Nat.add_mul, Nat.one_mul] at hblock_end; omega
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by simp; exact hsum_lt)]
      simp only [List.getElem_ofFn, Option.some.injEq, T₁]
      have hcond : k * P.length ≤ k * P.length + j ∧
          k * P.length + j < k * P.length + P.length := by omega
      simp only [hcond, and_self, ↓reduceDIte]
      congr 1
      omega
    have htrue1 : evalTree t T₁ = true := (hcorr T₁).mpr ⟨k * P.length, hocc1⟩
    rw [heval1] at htrue1
    cases htrue1
  have hcard : (Finset.range (n / P.length)).card ≤ (probedPositions t T₀).card :=
    Finset.card_le_card_of_surjOn (fun i : Fin n => i.val / P.length) hsurj
  rw [Finset.card_range] at hcard
  exact le_trans hcard (probedPositions_card_le_probeCount t T₀)

/-- **Rivest (1977) Worst-Case `n - m + 1` Linear Probe Lower Bound (`rivest_worst_case_linear_lb`):**
For `P = a^{m-1} b` (`a ≠ b`, `1 ≤ m ≤ n`), EVERY correct deterministic probe tree `t` must probe
every single position `i ∈ [m - 1, n)` on `T = a^n`, forcing at least `n - m + 1` probes. -/
theorem rivest_worst_case_linear_lb {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {a b : α} (hab : a ≠ b) (t : ProbeTree α n)
    (hcorr : CorrectMatcher (List.replicate (m - 1) a ++ [b]) n t) :
    n - m + 1 ≤ probeCount t (fun _ => a) := by
  let P := List.replicate (m - 1) a ++ [b]
  have hPlen : P.length = m := by simp [P]; omega
  let T₀ : Fin n → α := fun _ => a
  have hno_occ : ¬ ∃ s, OccursAt P (List.ofFn T₀) s := by
    rintro ⟨s, hbound, hall⟩
    have hlast := hall (m - 1) (by omega)
    have hTlt : s + (m - 1) < (List.ofFn T₀).length := by omega
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hTlt] at hlast
    simp only [List.getElem_ofFn, Option.some.injEq, T₀] at hlast
    have hPb : P[m - 1]'(by omega) = b := by
      simp [P, List.getElem_append_right]
    rw [hPb] at hlast
    exact hab hlast.symm
  have heval0 : evalTree t T₀ = false := by
    cases h : evalTree t T₀ with
    | false => rfl
    | true => exact absurd ((hcorr T₀).mp h) hno_occ
  -- Every index `i` with `m - 1 ≤ i.val` must be probed on `T₀`.
  have hmust : ∀ i : Fin n, m - 1 ≤ i.val → i ∈ probedPositions t T₀ := by
    intro i hi
    by_contra hnot
    let T₁ : Fin n → α := fun j => if j = i then b else a
    have hagree : ∀ j ∈ probedPositions t T₀, T₀ j = T₁ j := by
      intro j hj
      have hne : j ≠ i := fun heq => hnot (heq ▸ hj)
      simp [T₀, T₁, hne]
    have heval1 : evalTree t T₁ = false := by
      rw [← evalTree_eq_of_agree_on_probed t hagree, heval0]
    have hocc1 : OccursAt P (List.ofFn T₁) (i.val - (m - 1)) := by
      refine ⟨by simp only [List.length_ofFn, hPlen]; omega, fun j hj => ?_⟩
      have hj_lt : j < m := by omega
      have hsum_lt : i.val - (m - 1) + j < n := by omega
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by simp; exact hsum_lt)]
      simp only [List.getElem_ofFn, Option.some.injEq, T₁]
      by_cases hlast : j = m - 1
      · subst hlast
        have hPb : P[m - 1]'hj = b := by simp [P, List.getElem_append_right]
        have hfin : (⟨i.val - (m - 1) + (m - 1), hsum_lt⟩ : Fin n) = i := by
          ext; dsimp only; omega
        rw [hPb, hfin]
        simp
      · have hj1 : j < m - 1 := by omega
        have hPa : P[j]'hj = a := by
          dsimp only [P]
          rw [List.getElem_append_left (by simp; omega)]
          exact List.getElem_replicate _
        have hfin_ne : (⟨i.val - (m - 1) + j, hsum_lt⟩ : Fin n) ≠ i := by
          intro hfin
          have hval := congrArg Fin.val hfin
          dsimp only at hval
          omega
        rw [hPa]
        simp [hfin_ne]
    have htrue1 : evalTree t T₁ = true := (hcorr T₁).mpr ⟨i.val - (m - 1), hocc1⟩
    rw [heval1] at htrue1
    cases htrue1
  have hsurj : ∀ k ∈ Finset.range (n - m + 1),
      ∃ i ∈ probedPositions t T₀, i.val - (m - 1) = k := by
    intro k hk
    have hk_lt : k < n - m + 1 := Finset.mem_range.mp hk
    let idx : Fin n := ⟨k + (m - 1), by omega⟩
    exact ⟨idx, hmust idx (by dsimp [idx]; omega), by dsimp [idx]; omega⟩
  have hcard : (Finset.range (n - m + 1)).card ≤ (probedPositions t T₀).card :=
    Finset.card_le_card_of_surjOn (fun i : Fin n => i.val - (m - 1)) hsurj
  rw [Finset.card_range] at hcard
  exact le_trans hcard (probedPositions_card_le_probeCount t T₀)

end RivestLowerBound

/-! ## Section 4: Worst-Case `Ω(nm)` Quadratic Blowup of Unpatched Boyer–Moore -/

section QuadraticBlowup

variable {α : Type} [DecidableEq α]

/-- Exact comparison count of unpatched `bmSearchAllFuel` on periodic `P = a^m`, `T = a^n`:
starting from offset `s`, every remaining alignment `s, s + 1, ..., n - m` performs a full `m`
comparisons and shifts by `minPeriod (a^m) = 1`. -/
theorem bmSearchAllFuel_replicate_exact {m n : ℕ} (hm : 1 ≤ m) (a : α) :
    ∀ (fuel s : ℕ), n + 1 ≤ s + fuel →
      (bmSearchAllFuel (List.replicate m a) (List.replicate n a) s fuel).2 =
        (n + 1 - m - s) * m
  | 0, s, hinv => by
      simp only [bmSearchAllFuel]
      have hzero : n + 1 - m - s = 0 := by omega
      rw [hzero, Nat.zero_mul]
  | fuel + 1, s, hinv => by
      simp only [bmSearchAllFuel, List.length_replicate]
      split_ifs with hbound
      · have hall : ∀ i, 0 ≤ i → i < 0 + m →
            (List.replicate m a)[i]? = (List.replicate n a)[s + i]? := by
          intro i _ hi
          rw [List.getElem?_eq_getElem (by simp; omega),
              List.getElem?_eq_getElem (by simp; omega)]
          simp
        have hscan : rtlScanDown (List.replicate m a) (List.replicate n a) s 0 m 0 =
            .matched m := by
          simpa using rtlScanDown_of_all_eq (acc := 0) hall
        rw [hscan, minPeriod_replicate (by omega) a]
        have hrec := bmSearchAllFuel_replicate_exact hm (n := n) a fuel (s + 1) (by omega)
        dsimp only
        rw [hrec]
        have hsub : n + 1 - m - s = 1 + (n + 1 - m - (s + 1)) := by omega
        rw [hsub, Nat.add_mul, Nat.one_mul]
      · have hzero : n + 1 - m - s = 0 := by omega
        rw [hzero, Nat.zero_mul]

/-- **Quadratic Blowup of Unpatched Boyer–Moore (`bmUnpatched_quadratic_witness`):**
On the periodic family `P = a^m`, `T = a^n` (`1 ≤ m ≤ n`), unpatched all-occurrences Boyer–Moore
performs exact `(n - m + 1) * m` comparisons (at least `(n / 2) * m` whenever `n ≥ 2 * m`,
exhibiting `Ω(n * m)` worst-case quadratic behavior). -/
theorem bmUnpatched_quadratic_witness {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (a : α) :
    (bmSearchWithCount (List.replicate m a) (List.replicate n a)).2 = (n - m + 1) * m ∧
      (2 * m ≤ n → (n / 2) * m ≤ (bmSearchWithCount (List.replicate m a) (List.replicate n a)).2) ∧
      (bmSearchAll (List.replicate m a) (List.replicate n a)).length = n - m + 1 := by
  have hexact := bmSearchAllFuel_replicate_exact hm (n := n) a (n + 1) 0 (by omega)
  have hcount : (bmSearchWithCount (List.replicate m a) (List.replicate n a)).2 = (n - m + 1) * m := by
    unfold bmSearchWithCount
    simp only [List.length_replicate]
    rw [hexact]
    congr 1
    omega
  refine ⟨hcount, fun h2m => ?_, ?_⟩
  · rw [hcount]
    exact Nat.mul_le_mul_right m (by omega)
  · rw [bmSearchAll_eq_allOccurrences (by simp; omega)]
    unfold allOccurrences
    simp only [List.length_replicate, hmn, ↓reduceIte]
    have hfilt : (List.range (n - m + 1)).filter
        (occursAtBool (List.replicate m a) (List.replicate n a)) = List.range (n - m + 1) := by
      apply List.filter_eq_self.mpr
      intro s hs
      rw [occursAtBool_eq_true_iff]
      have hs_lt : s < n - m + 1 := List.mem_range.mp hs
      refine ⟨by simp; omega, fun i hi => ?_⟩
      simp only [List.length_replicate] at hi
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
      simp
    rw [hfilt, List.length_range]

end QuadraticBlowup

end PNP.BM77CorrectnessAndSublinearCore

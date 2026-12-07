/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Range
import Mathlib.Data.List.Nodup

/-!
# Boyer–Moore (1977) Right-to-Left Alignment & Safe-Shift Tables (`PNP.BM77ShiftTablesCore`)

This module formalizes the foundational right-to-left pattern-alignment model and the exact
constructive shift tables of Robert S. Boyer and J. Strother Moore, *"A fast string searching
algorithm"*, *Communications of the ACM* 20(10):762–772 (1977), `doi:10.1145/359842.359859`:

1. **Pattern alignment & occurrence specification (`OccursAt`, `allOccurrences`,
   `allOccurrencesFrom`):** Concrete index-based alignment of a pattern `P : List α` inside a
   text `T : List α`, computable Boolean decision `occursAtBool`, equivalence with slice
   extraction `(T.drop s).take P.length = P`, and strictly sorted occurrence enumeration.
2. **Right-to-left scan model (`rtlScanDown`, `ScanResult`):** Structural right-to-left
   comparison over any sub-window `[lo, lo + k)` with exact comparison accounting and
   suffix-match / mismatch witnesses (reused directly by both classical Boyer–Moore and Galil's
   linear-time prefix-skipping rule).
3. **Constructive Bad-Character Shift (`badCharShift`, `delta1`, `classicBadCharShift`):**
   Exact rightmost-prior-occurrence shift `badCharShift P j c` together with Boyer–Moore's
   single-table `delta1 P c`, proving strict positivity (`badCharShift_pos`), exact
   absent-character maximal shift (`badCharShift_of_not_mem`), and safe-shift soundness
   (`badCharShift_safe`, `classicBadCharShift_safe`).
4. **Constructive Strong Good-Suffix Shift (`goodSuffixShift`, `delta2`, `weakGoodSuffixShift`):**
   Exact strong good-suffix compatibility predicate (`GoodSuffixCompatible`) requiring both
   suffix alignment and distinct preceding character when the shifted pattern covers the
   mismatch position, proving minimality (`goodSuffixShift_min`), safe-shift soundness
   (`goodSuffixShift_safe`), and strict dominance over the weak good-suffix rule
   (`weakGoodSuffixShift_le_goodSuffixShift`).
5. **Combined Boyer–Moore Shift & Period–Border Duality (`bmShift`, `minPeriod`, `maxBorder`):**
   Combined shift `bmShift P j c = max (badCharShift P j c) (goodSuffixShift P j)` with
   unconditional forward progress (`bmShift_pos`), safe-shift soundness (`bmShift_safe`),
   minimum period safety after a full match (`minPeriod_safe`), and exact period–border duality
   (`period_border_duality`).
-/

namespace PNP.BM77ShiftTablesCore

section Alignment

variable {α : Type}

/-- Pattern `P` occurs in text `T` at zero-based starting offset `s`. -/
def OccursAt (P T : List α) (s : ℕ) : Prop :=
  s + P.length ≤ T.length ∧ ∀ i : ℕ, i < P.length → P[i]? = T[s + i]?

/-- Direct in-bounds indexing characterization of `OccursAt P T s`. -/
theorem occursAt_iff_getElem (P T : List α) (s : ℕ) :
    OccursAt P T s ↔
      ∃ hbound : s + P.length ≤ T.length,
        ∀ (i : ℕ) (hi : i < P.length), P[i]'hi = T[s + i]'(by omega) := by
  constructor
  · rintro ⟨hbound, hall⟩
    refine ⟨hbound, fun i hi => ?_⟩
    have hq := hall i hi
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at hq
    exact Option.some.inj hq
  · rintro ⟨hbound, hall⟩
    refine ⟨hbound, fun i hi => ?_⟩
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)]
    exact congrArg some (hall i hi)

/-- Slice-equality characterization: `OccursAt P T s` iff `s + |P| ≤ |T|` and
`(T.drop s).take P.length = P`. -/
theorem occursAt_iff_drop_take (P T : List α) (s : ℕ) :
    OccursAt P T s ↔ s + P.length ≤ T.length ∧ (T.drop s).take P.length = P := by
  constructor
  · rintro ⟨hbound, hall⟩
    refine ⟨hbound, List.ext_getElem ?_ ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · intro i hi1 hi2
      have hq := hall i hi2
      rw [List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem (by omega)] at hq
      simp only [List.getElem_take, List.getElem_drop]
      exact (Option.some.inj hq).symm
  · rintro ⟨hbound, heq⟩
    refine ⟨hbound, fun i hi => ?_⟩
    have h1 : ((T.drop s).take P.length)[i]? = P[i]? := congrArg (fun l => l[i]?) heq
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop] at h1
    exact h1.symm

variable [DecidableEq α]

/-- Executable Boolean decision procedure for `OccursAt P T s`. -/
def occursAtBool (P T : List α) (s : ℕ) : Bool :=
  decide (s + P.length ≤ T.length) &&
    (List.range P.length).all (fun i => decide (P[i]? = T[s + i]?))

/-- `occursAtBool P T s = true` if and only if `OccursAt P T s`. -/
theorem occursAtBool_eq_true_iff (P T : List α) (s : ℕ) :
    occursAtBool P T s = true ↔ OccursAt P T s := by
  simp only [occursAtBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, OccursAt]

/-- Decidability of `OccursAt P T s` via `occursAtBool`. -/
instance instDecidableOccursAt (P T : List α) (s : ℕ) : Decidable (OccursAt P T s) :=
  decidable_of_iff (occursAtBool P T s = true) (occursAtBool_eq_true_iff P T s)

/-- Canonical strictly increasing list of all starting offsets where `P` occurs in `T`. -/
def allOccurrences (P T : List α) : List ℕ :=
  if P.length ≤ T.length then
    (List.range (T.length - P.length + 1)).filter (occursAtBool P T)
  else
    []

/-- Membership in `allOccurrences P T` is equivalent to `OccursAt P T s`. -/
theorem mem_allOccurrences (P T : List α) (s : ℕ) :
    s ∈ allOccurrences P T ↔ OccursAt P T s := by
  unfold allOccurrences
  split_ifs with hle
  · simp only [List.mem_filter, List.mem_range, occursAtBool_eq_true_iff]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by have := h.1; omega, h⟩
  · simp only [List.not_mem_nil, false_iff]
    intro h
    have := h.1
    omega

/-- `allOccurrences P T` is strictly increasing. -/
theorem allOccurrences_pairwise_lt (P T : List α) :
    (allOccurrences P T).Pairwise (· < ·) := by
  unfold allOccurrences
  split_ifs with hle
  · exact List.Pairwise.filter _ List.pairwise_lt_range
  · exact List.Pairwise.nil

/-- `allOccurrences P T` contains no duplicate offsets. -/
theorem allOccurrences_nodup (P T : List α) : (allOccurrences P T).Nodup :=
  (allOccurrences_pairwise_lt P T).imp (fun h => Nat.ne_of_lt h)

/-- Suffix of `allOccurrences P T` consisting of all occurrences at offsets `≥ s`. -/
def allOccurrencesFrom (P T : List α) (s : ℕ) : List ℕ :=
  (allOccurrences P T).filter (fun k => decide (s ≤ k))

/-- Starting at offset `0`, `allOccurrencesFrom P T 0` equals `allOccurrences P T`. -/
theorem allOccurrencesFrom_zero (P T : List α) :
    allOccurrencesFrom P T 0 = allOccurrences P T := by
  simp [allOccurrencesFrom]

/-- Once `s + P.length > T.length`, no further occurrences remain. -/
theorem allOccurrencesFrom_eq_nil_of_gt {P T : List α} {s : ℕ}
    (hgt : T.length < s + P.length) :
    allOccurrencesFrom P T s = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro k hk
  have hocc := (mem_allOccurrences P T k).mp hk
  have hbound := hocc.1
  simp only [decide_eq_true_eq]
  omega

/-- Helper: filtering a strictly increasing list by two predicates that agree on its elements
produces identical lists. -/
private theorem filter_congr_mem {β : Type} {l : List β} {p q : β → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.filter_cons, h a List.mem_cons_self]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- If no occurrence of `P` in `T` lies in `[s, s')`, then `allOccurrencesFrom` is unchanged
when advancing from `s` to `s'`. -/
theorem allOccurrencesFrom_skip {P T : List α} {s s' : ℕ}
    (hle : s ≤ s') (hno : ∀ k, s ≤ k → k < s' → ¬ OccursAt P T k) :
    allOccurrencesFrom P T s = allOccurrencesFrom P T s' := by
  unfold allOccurrencesFrom
  apply filter_congr_mem
  intro k hk
  have hocc : OccursAt P T k := (mem_allOccurrences P T k).mp hk
  by_cases h1 : s' ≤ k
  · have h2 : s ≤ k := by omega
    simp [h1, h2]
  · have h2 : ¬ s ≤ k := by
      intro hs
      exact hno k hs (by omega) hocc
    simp [h1, h2]

/-- Helper: extracting the minimum element `s` from a strictly increasing filtered list when `s`
belongs to the list and no element lies strictly between `s` and `s'`. -/
private theorem filter_ge_cons_of_pairwise {l : List ℕ} {s s' : ℕ}
    (hpw : l.Pairwise (· < ·)) (hmem : s ∈ l) (hlt : s < s')
    (hgap : ∀ k ∈ l, s < k → s' ≤ k) :
    l.filter (fun k => decide (s ≤ k)) = s :: l.filter (fun k => decide (s' ≤ k)) := by
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
      have hpw_cons := List.pairwise_cons.mp hpw
      have ha_lt : ∀ b ∈ tl, a < b := hpw_cons.1
      have hpw_tl : tl.Pairwise (· < ·) := hpw_cons.2
      rcases List.mem_cons.mp hmem with rfl | hmem_tl
      · have h1 : decide (s ≤ s) = true := by simp
        have h2 : decide (s' ≤ s) = false := by simp; omega
        simp only [List.filter_cons, h1, h2, ↓reduceIte]
        congr 1
        apply filter_congr_mem
        intro k hk
        have hsk_lt : s < k := ha_lt k hk
        have hsk : s' ≤ k := hgap k (List.mem_cons_of_mem s hk) hsk_lt
        have hle1 : s ≤ k := by omega
        simp [hle1, hsk]
      · have has : a < s := ha_lt s hmem_tl
        have h1 : decide (s ≤ a) = false := by simp; omega
        have h2 : decide (s' ≤ a) = false := by simp; omega
        simp only [List.filter_cons, h1, h2]
        exact ih hpw_tl hmem_tl (fun k hk hsk => hgap k (List.mem_cons_of_mem a hk) hsk)

/-- If `P` occurs at `s` and nowhere strictly in `(s, s')`, then `allOccurrencesFrom P T s`
splits cleanly as `s :: allOccurrencesFrom P T s'`. -/
theorem allOccurrencesFrom_cons_skip {P T : List α} {s s' : ℕ}
    (hlt : s < s') (hocc : OccursAt P T s) (hno : ∀ k, s < k → k < s' → ¬ OccursAt P T k) :
    allOccurrencesFrom P T s = s :: allOccurrencesFrom P T s' := by
  unfold allOccurrencesFrom
  apply filter_ge_cons_of_pairwise (allOccurrences_pairwise_lt P T)
    ((mem_allOccurrences P T s).mpr hocc) hlt
  intro k hk hsk
  have hok := (mem_allOccurrences P T k).mp hk
  by_contra hlt'
  exact hno k hsk (by omega) hok

end Alignment

/-! ## Section 2: Right-to-Left Scan Model -/

section RTLScan

variable {α : Type} [DecidableEq α]

/-- Outcome of a right-to-left scan of a pattern window, carrying exact comparison count. -/
inductive ScanResult
  -- All inspected positions in the window matched using `comps` character comparisons.
  | matched (comps : ℕ)
  -- First right-to-left mismatch occurred at pattern index `j` after `comps` comparisons.
  | mismatch (j : ℕ) (comps : ℕ)
  deriving DecidableEq, Repr

/-- Right-to-left character scan comparing `P[lo + k - 1]` down to `P[lo]` against
`T[s + lo + k - 1]` down to `T[s + lo]`, accumulating exact character comparisons in `acc`. -/
def rtlScanDown (P T : List α) (s lo : ℕ) : ℕ → ℕ → ScanResult
  | 0, acc => .matched acc
  | k + 1, acc =>
      let j := lo + k
      if P[j]? = T[s + j]? then
        rtlScanDown P T s lo k (acc + 1)
      else
        .mismatch j (acc + 1)

/-- Exact specification of a `.matched` outcome from `rtlScanDown`. -/
theorem rtlScanDown_matched_spec {P T : List α} {s lo k acc c : ℕ}
    (h : rtlScanDown P T s lo k acc = .matched c) :
    c = acc + k ∧ ∀ i, lo ≤ i → i < lo + k → P[i]? = T[s + i]? := by
  induction k generalizing acc with
  | zero =>
      simp only [rtlScanDown, ScanResult.matched.injEq] at h
      refine ⟨by omega, fun i h1 h2 => by omega⟩
  | succ k ih =>
      simp only [rtlScanDown] at h
      split_ifs at h with heq
      · obtain ⟨hc, hall⟩ := ih h
        refine ⟨by omega, fun i h1 h2 => ?_⟩
        by_cases hlast : i = lo + k
        · subst hlast; exact heq
        · exact hall i h1 (by omega)

/-- Exact specification of a `.mismatch` outcome from `rtlScanDown`: yields mismatch index
`j ∈ [lo, lo + k)`, exact comparison count `acc + (lo + k - j)`, mismatch at `j`, and full
suffix agreement strictly above `j`. -/
theorem rtlScanDown_mismatch_spec {P T : List α} {s lo k acc j c : ℕ}
    (h : rtlScanDown P T s lo k acc = .mismatch j c) :
    lo ≤ j ∧ j < lo + k ∧ c = acc + (lo + k - j) ∧
      P[j]? ≠ T[s + j]? ∧ ∀ i, j < i → i < lo + k → P[i]? = T[s + i]? := by
  induction k generalizing acc with
  | zero =>
      simp [rtlScanDown] at h
  | succ k ih =>
      simp only [rtlScanDown] at h
      split_ifs at h with heq
      · obtain ⟨hlo, hlt, hc, hne, hsuf⟩ := ih h
        refine ⟨hlo, by omega, by omega, hne, fun i hji hilt => ?_⟩
        by_cases hlast : i = lo + k
        · subst hlast; exact heq
        · exact hsuf i hji (by omega)
      · simp only [ScanResult.mismatch.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by omega, by omega, by omega, heq, fun i hji hilt => by omega⟩

/-- If every position in `[lo, lo + k)` agrees between `P` and `T` at offset `s`, then
`rtlScanDown` succeeds with exactly `acc + k` comparisons. -/
theorem rtlScanDown_of_all_eq {P T : List α} {s lo k acc : ℕ}
    (hall : ∀ i, lo ≤ i → i < lo + k → P[i]? = T[s + i]?) :
    rtlScanDown P T s lo k acc = .matched (acc + k) := by
  induction k generalizing acc with
  | zero => simp [rtlScanDown]
  | succ k ih =>
      have hlast : P[lo + k]? = T[s + (lo + k)]? := hall (lo + k) (by omega) (by omega)
      simp only [rtlScanDown, hlast, ↓reduceIte]
      have hrec := ih (acc := acc + 1) (fun i h1 h2 => hall i h1 (by omega))
      rw [hrec]
      congr 1
      omega

/-- Immediate first-step mismatch lemma: when the rightmost index `lo + k` disagrees,
`rtlScanDown` stops in `1` comparison. -/
theorem rtlScanDown_first_mismatch {P T : List α} {s lo k acc : ℕ}
    (hne : P[lo + k]? ≠ T[s + (lo + k)]?) :
    rtlScanDown P T s lo (k + 1) acc = .mismatch (lo + k) (acc + 1) := by
  simp [rtlScanDown, hne]

end RTLScan

/-! ## Section 3: Constructive Bad-Character Shift Table (`badCharShift` & `delta1`) -/

section BadCharacter

variable {α : Type} [DecidableEq α]

/-- Rightmost index `i < j` in `P` with `P[i]? = some c`, or `none` if `c` does not occur
strictly before index `j`. -/
def lastOccBefore (P : List α) : ℕ → α → Option ℕ
  | 0, _ => none
  | j + 1, c => if P[j]? = some c then some j else lastOccBefore P j c

/-- Specification when `lastOccBefore P j c = some i`: `i < j`, `P[i]? = some c`, and `c`
does not appear at any index strictly between `i` and `j`. -/
theorem lastOccBefore_eq_some_spec {P : List α} {j i : ℕ} {c : α}
    (h : lastOccBefore P j c = some i) :
    i < j ∧ P[i]? = some c ∧ ∀ k, i < k → k < j → P[k]? ≠ some c := by
  induction j with
  | zero => simp [lastOccBefore] at h
  | succ j ih =>
      simp only [lastOccBefore] at h
      split_ifs at h with heq
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨by omega, heq, fun k h1 h2 => by omega⟩
      · obtain ⟨hlt, hget, hnone⟩ := ih h
        refine ⟨by omega, hget, fun k h1 h2 => ?_⟩
        by_cases hk : k = j
        · subst hk; exact heq
        · exact hnone k h1 (by omega)

/-- Specification when `lastOccBefore P j c = none`: `c` does not occur anywhere before `j`. -/
theorem lastOccBefore_eq_none_spec {P : List α} {j : ℕ} {c : α}
    (h : lastOccBefore P j c = none) :
    ∀ k, k < j → P[k]? ≠ some c := by
  induction j with
  | zero => intro k hk; omega
  | succ j ih =>
      simp only [lastOccBefore] at h
      split_ifs at h with heq
      intro k hk
      by_cases hkj : k = j
      · subst hkj; exact heq
      · exact ih h k (by omega)

/-- If `c ∉ P`, then `lastOccBefore P j c = none` for every `j`. -/
theorem lastOccBefore_of_not_mem {P : List α} {j : ℕ} {c : α} (hc : c ∉ P) :
    lastOccBefore P j c = none := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have hne : P[j]? ≠ some c := by
        intro heq
        exact hc (List.mem_of_getElem? heq)
      simp [lastOccBefore, hne, ih]

/-- Extended Boyer–Moore bad-character shift upon mismatching `P[j]` against text character `c`:
aligns the rightmost occurrence `i < j` of `c` in `P` with the text position, or shifts completely
past `j` by `j + 1` if `c` never occurs before `j`. -/
def badCharShift (P : List α) (j : ℕ) (c : α) : ℕ :=
  match lastOccBefore P j c with
  | some i => j - i
  | none => j + 1

/-- `badCharShift P j c` is always at least `1`. -/
theorem badCharShift_pos (P : List α) (j : ℕ) (c : α) :
    1 ≤ badCharShift P j c := by
  unfold badCharShift
  cases h : lastOccBefore P j c with
  | none => dsimp only; omega
  | some i =>
      dsimp only
      have ⟨hlt, _, _⟩ := lastOccBefore_eq_some_spec h
      omega

/-- `badCharShift P j c` never exceeds `j + 1`. -/
theorem badCharShift_le (P : List α) (j : ℕ) (c : α) :
    badCharShift P j c ≤ j + 1 := by
  unfold badCharShift
  cases lastOccBefore P j c <;> dsimp only <;> omega

/-- When `c ∉ P`, `badCharShift P j c` achieves the full jump `j + 1`. -/
theorem badCharShift_of_not_mem {P : List α} {j : ℕ} {c : α} (hc : c ∉ P) :
    badCharShift P j c = j + 1 := by
  simp [badCharShift, lastOccBefore_of_not_mem hc]

/-- **Bad-Character Safe-Shift Soundness (`badCharShift_safe`):**
If `T[s + j]? = some c` and `P[j]? ≠ some c` (`j < P.length`), then NO valid occurrence of `P`
in `T` exists at any intermediate offset `s' ∈ (s, s + badCharShift P j c)`. -/
theorem badCharShift_safe {P T : List α} {s j : ℕ} {c : α}
    (hj : j < P.length) (hT : T[s + j]? = some c) (_hne : P[j]? ≠ some c) :
    ∀ s', s < s' → s' < s + badCharShift P j c → ¬ OccursAt P T s' := by
  intro s' hlt1 hlt2 hocc
  have hle : badCharShift P j c ≤ j + 1 := badCharShift_le P j c
  set d := s' - s with hd_def
  have hd_pos : 1 ≤ d := by omega
  have hd_lt : d < badCharShift P j c := by omega
  have hd_le_j : d ≤ j := by omega
  have hidx_lt : j - d < P.length := by omega
  have hmatch : P[j - d]? = some c := by
    have h1 := hocc.2 (j - d) hidx_lt
    have hsum : s' + (j - d) = s + j := by omega
    rw [hsum, hT] at h1
    exact h1
  unfold badCharShift at hd_lt
  cases hlo : lastOccBefore P j c with
  | none =>
      exact lastOccBefore_eq_none_spec hlo (j - d) (by omega) hmatch
  | some i =>
      rw [hlo] at hd_lt
      dsimp only at hd_lt
      have ⟨_, _, hnone⟩ := lastOccBefore_eq_some_spec hlo
      exact hnone (j - d) (by omega) (by omega) hmatch

/-- Classical Boyer–Moore (1977) single-index bad-character table `δ₁(c)`: distance from the
rightmost occurrence of `c` in `P` to the end of `P`, or `P.length` if `c ∉ P`. -/
def delta1 (P : List α) (c : α) : ℕ :=
  match lastOccBefore P P.length c with
  | some i => P.length - 1 - i
  | none => P.length

/-- Alignment shift derived from Boyer–Moore's classical `δ₁(c)` table at mismatch position `j`
(saturating to `0` when the rightmost occurrence of `c` in `P` lies strictly right of `j`). -/
def classicBadCharShift (P : List α) (j : ℕ) (c : α) : ℕ :=
  delta1 P c - (P.length - 1 - j)

/-- Helper: `lastOccBefore` is monotone in its upper bound: if `lastOccBefore P m c = some i`
with `i < j ≤ m`, then `lastOccBefore P j c = some i`. -/
private theorem lastOccBefore_eq_of_lt {P : List α} {m j i : ℕ} {c : α}
    (hjm : j ≤ m) (h : lastOccBefore P m c = some i) (hij : i < j) :
    lastOccBefore P j c = some i := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases heq_jm : j = m + 1
      · subst heq_jm; exact h
      · have hjm' : j ≤ m := by omega
        simp only [lastOccBefore] at h
        split_ifs at h with hget
        · simp only [Option.some.injEq] at h
          omega
        · exact ih hjm' h

/-- Helper: if `lastOccBefore P m c = none` and `j ≤ m`, then `lastOccBefore P j c = none`. -/
private theorem lastOccBefore_none_of_le {P : List α} {m j : ℕ} {c : α}
    (hjm : j ≤ m) (h : lastOccBefore P m c = none) :
    lastOccBefore P j c = none := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have hne : P[j]? ≠ some c := lastOccBefore_eq_none_spec h j (by omega)
      simp [lastOccBefore, hne, ih (by omega)]

/-- The extended `badCharShift P j c` always dominates `classicBadCharShift P j c`. -/
theorem classicBadCharShift_le_badCharShift {P : List α} {j : ℕ} (hj : j < P.length) (c : α) :
    classicBadCharShift P j c ≤ badCharShift P j c := by
  unfold classicBadCharShift delta1 badCharShift
  cases hm : lastOccBefore P P.length c with
  | none =>
      rw [lastOccBefore_none_of_le (Nat.le_of_lt hj) hm]
      dsimp only
      omega
  | some i =>
      by_cases hij : i < j
      · rw [lastOccBefore_eq_of_lt (Nat.le_of_lt hj) hm hij]
        dsimp only
        omega
      · dsimp only
        have hle : P.length - 1 - i ≤ P.length - 1 - j := by omega
        have hzero : (P.length - 1 - i) - (P.length - 1 - j) = 0 := Nat.sub_eq_zero_of_le hle
        rw [hzero]
        exact Nat.zero_le _

/-- Classical `delta1`-based bad-character shift is also safe. -/
theorem classicBadCharShift_safe {P T : List α} {s j : ℕ} {c : α}
    (hj : j < P.length) (hT : T[s + j]? = some c) (hne : P[j]? ≠ some c) :
    ∀ s', s < s' → s' < s + classicBadCharShift P j c → ¬ OccursAt P T s' := by
  intro s' h1 h2
  have hle := classicBadCharShift_le_badCharShift hj c
  exact badCharShift_safe hj hT hne s' h1 (by omega)

end BadCharacter

/-! ## Section 4: Constructive Strong Good-Suffix Shift Table (`goodSuffixShift` & `delta2`) -/

section GoodSuffix

variable {α : Type} [DecidableEq α]

/-- Linear bounded search returning the smallest `x ∈ [d, d + k]` satisfying `pred x = true`,
or `d + k` if none of `d, ..., d + k - 1` satisfies `pred`. -/
def findFirstShift (pred : ℕ → Bool) (d : ℕ) : ℕ → ℕ
  | 0 => d
  | k + 1 => if pred d then d else findFirstShift pred (d + 1) k

/-- `findFirstShift pred d k` is at least `d`. -/
theorem findFirstShift_ge (pred : ℕ → Bool) (d k : ℕ) :
    d ≤ findFirstShift pred d k := by
  induction k generalizing d with
  | zero => exact Nat.le_refl d
  | succ k ih =>
      simp only [findFirstShift]
      split_ifs
      · exact Nat.le_refl d
      · have := ih (d + 1); omega

/-- `findFirstShift pred d k` is at most `d + k`. -/
theorem findFirstShift_le (pred : ℕ → Bool) (d k : ℕ) :
    findFirstShift pred d k ≤ d + k := by
  induction k generalizing d with
  | zero => simp [findFirstShift]
  | succ k ih =>
      simp only [findFirstShift]
      split_ifs
      · omega
      · have := ih (d + 1); omega

/-- Every candidate strictly below `findFirstShift pred d k` (and `≥ d`) fails `pred`. -/
theorem findFirstShift_min (pred : ℕ → Bool) (d k : ℕ) :
    ∀ x, d ≤ x → x < findFirstShift pred d k → pred x = false := by
  induction k generalizing d with
  | zero =>
      intro x h1 h2
      simp only [findFirstShift] at h2
      omega
  | succ k ih =>
      intro x h1 h2
      simp only [findFirstShift] at h2
      split_ifs at h2 with hp
      · omega
      · by_cases hxd : x = d
        · subst hxd
          cases hpd : pred x with
          | false => rfl
          | true => exact absurd hpd hp
        · exact ih (d + 1) x (by omega) h2

/-- If `pred (d + k) = true`, then `findFirstShift pred d k` satisfies `pred`. -/
theorem findFirstShift_spec (pred : ℕ → Bool) (d k : ℕ) (htop : pred (d + k) = true) :
    pred (findFirstShift pred d k) = true := by
  induction k generalizing d with
  | zero => simpa [findFirstShift] using htop
  | succ k ih =>
      simp only [findFirstShift]
      split_ifs with hp
      · exact hp
      · apply ih (d + 1)
        have : d + 1 + k = d + (k + 1) := by omega
        rw [this]
        exact htop

/-- Exact strong good-suffix compatibility for pattern `P`, mismatch position `j`, and
candidate right shift `d`:
1. every overlapping position `i ∈ (j, |P|)` with `d ≤ i` agrees after shifting by `d`
   (`P[i - d]? = P[i]?`), and
2. if the shifted pattern still covers `j` (`d ≤ j`), then its aligned character differs
   from `P[j]` (`P[j - d]? ≠ P[j]?`). -/
def GoodSuffixCompatible (P : List α) (j d : ℕ) : Prop :=
  (∀ i, j < i → i < P.length → d ≤ i → P[i - d]? = P[i]?) ∧
    (d ≤ j → P[j - d]? ≠ P[j]?)

/-- Executable Boolean decision procedure for `GoodSuffixCompatible P j d`. -/
def goodSuffixCompatBool (P : List α) (j d : ℕ) : Bool :=
  (List.range P.length).all
    (fun i => decide (¬ (j < i ∧ d ≤ i)) || decide (P[i - d]? = P[i]?)) &&
    (decide (¬ (d ≤ j)) || decide (P[j - d]? ≠ P[j]?))

/-- `goodSuffixCompatBool P j d = true` iff `GoodSuffixCompatible P j d`. -/
theorem goodSuffixCompatBool_eq_true_iff (P : List α) (j d : ℕ) :
    goodSuffixCompatBool P j d = true ↔ GoodSuffixCompatible P j d := by
  simp only [goodSuffixCompatBool, GoodSuffixCompatible, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hji hi hdi => ?_, fun hdj => ?_⟩
    · rcases h1 i hi with hnot | heq
      · exact absurd ⟨hji, hdi⟩ hnot
      · exact heq
    · rcases h2 with hnot | hne
      · exact absurd hdj hnot
      · exact hne
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · by_cases hcond : j < i ∧ d ≤ i
      · exact Or.inr (h1 i hcond.1 hi hcond.2)
      · exact Or.inl hcond
    · by_cases hdj : d ≤ j
      · exact Or.inr (h2 hdj)
      · exact Or.inl hdj

/-- Shifting by the full pattern length `P.length` is always strong good-suffix compatible
when `j < P.length`. -/
theorem goodSuffixCompatible_length {P : List α} {j : ℕ} (hj : j < P.length) :
    GoodSuffixCompatible P j P.length := by
  refine ⟨fun i _ hi hle => by omega, fun hle => by omega⟩

/-- Constructive strong good-suffix shift `goodSuffixShift P j`: the smallest positive shift
`d ∈ [1, P.length]` satisfying `GoodSuffixCompatible P j d` (returning `1` for empty `P`). -/
def goodSuffixShift (P : List α) (j : ℕ) : ℕ :=
  if P.length = 0 then 1
  else findFirstShift (goodSuffixCompatBool P j) 1 (P.length - 1)

/-- `goodSuffixShift P j` is always at least `1`. -/
theorem goodSuffixShift_pos (P : List α) (j : ℕ) :
    1 ≤ goodSuffixShift P j := by
  unfold goodSuffixShift
  split_ifs
  · omega
  · exact findFirstShift_ge _ 1 _

/-- For non-empty `P`, `goodSuffixShift P j ≤ P.length`. -/
theorem goodSuffixShift_le {P : List α} (hP : 0 < P.length) (j : ℕ) :
    goodSuffixShift P j ≤ P.length := by
  unfold goodSuffixShift
  have hne : P.length ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hle := findFirstShift_le (goodSuffixCompatBool P j) 1 (P.length - 1)
  omega

/-- For `j < P.length`, `goodSuffixShift P j` satisfies `GoodSuffixCompatible`. -/
theorem goodSuffixShift_compat {P : List α} {j : ℕ} (hj : j < P.length) :
    GoodSuffixCompatible P j (goodSuffixShift P j) := by
  unfold goodSuffixShift
  have hne : P.length ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  rw [← goodSuffixCompatBool_eq_true_iff]
  apply findFirstShift_spec
  have heq : 1 + (P.length - 1) = P.length := by omega
  rw [heq, goodSuffixCompatBool_eq_true_iff]
  exact goodSuffixCompatible_length hj

/-- Minimality: no shift `d` with `1 ≤ d < goodSuffixShift P j` is `GoodSuffixCompatible`. -/
theorem goodSuffixShift_min {P : List α} (hP : 0 < P.length) (j : ℕ) :
    ∀ d, 1 ≤ d → d < goodSuffixShift P j → ¬ GoodSuffixCompatible P j d := by
  intro d h1 hlt hcompat
  unfold goodSuffixShift at hlt
  have hne : P.length ≠ 0 := by omega
  simp only [hne, ↓reduceIte] at hlt
  have hfalse := findFirstShift_min (goodSuffixCompatBool P j) 1 (P.length - 1) d h1 hlt
  have htrue := (goodSuffixCompatBool_eq_true_iff P j d).mpr hcompat
  rw [htrue] at hfalse
  cases hfalse

/-- **Strong Good-Suffix Safe-Shift Soundness (`goodSuffixShift_safe`):**
If `P[j + 1 .. m - 1] = T[s + j + 1 .. s + m - 1]` and `P[j] ≠ T[s + j]`, then NO valid
occurrence of `P` in `T` exists at any intermediate offset `s' ∈ (s, s + goodSuffixShift P j)`. -/
theorem goodSuffixShift_safe {P T : List α} {s j : ℕ}
    (hj : j < P.length)
    (hsuf : ∀ i, j < i → i < P.length → P[i]? = T[s + i]?)
    (hmis : P[j]? ≠ T[s + j]?) :
    ∀ s', s < s' → s' < s + goodSuffixShift P j → ¬ OccursAt P T s' := by
  intro s' hlt1 hlt2 hocc
  set d := s' - s with hd_def
  have hd_pos : 1 ≤ d := by omega
  have hd_lt : d < goodSuffixShift P j := by omega
  have hcompat : GoodSuffixCompatible P j d := by
    refine ⟨fun i hji hi hdi => ?_, fun hdj => ?_⟩
    · have h1 := hocc.2 (i - d) (by omega)
      have hsum : s' + (i - d) = s + i := by omega
      rw [hsum] at h1
      rw [h1, hsuf i hji hi]
    · have h1 := hocc.2 (j - d) (by omega)
      have hsum : s' + (j - d) = s + j := by omega
      rw [hsum] at h1
      rw [h1]
      exact Ne.symm hmis
  exact goodSuffixShift_min (by omega) j d hd_pos hd_lt hcompat

/-- Boyer–Moore (1977) text-pointer table `δ₂(j)` corresponding to `goodSuffixShift P j`:
the distance the right-to-left text pointer advances from `s + j` to `(s + shift) + (m - 1)`. -/
def delta2 (P : List α) (j : ℕ) : ℕ :=
  goodSuffixShift P j + (P.length - 1 - j)

/-- Weak good-suffix compatibility omitting the preceding-character mismatch constraint. -/
def WeakGoodSuffixCompatible (P : List α) (j d : ℕ) : Prop :=
  ∀ i, j < i → i < P.length → d ≤ i → P[i - d]? = P[i]?

/-- Executable Boolean predicate for `WeakGoodSuffixCompatible`. -/
def weakGoodSuffixCompatBool (P : List α) (j d : ℕ) : Bool :=
  (List.range P.length).all
    (fun i => decide (¬ (j < i ∧ d ≤ i)) || decide (P[i - d]? = P[i]?))

/-- `weakGoodSuffixCompatBool P j d = true` iff `WeakGoodSuffixCompatible P j d`. -/
theorem weakGoodSuffixCompatBool_eq_true_iff (P : List α) (j d : ℕ) :
    weakGoodSuffixCompatBool P j d = true ↔ WeakGoodSuffixCompatible P j d := by
  simp only [weakGoodSuffixCompatBool, WeakGoodSuffixCompatible, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h i hji hi hdi
    rcases h i hi with hnot | heq
    · exact absurd ⟨hji, hdi⟩ hnot
    · exact heq
  · intro h i hi
    by_cases hcond : j < i ∧ d ≤ i
    · exact Or.inr (h i hcond.1 hi hcond.2)
    · exact Or.inl hcond

/-- Constructive weak good-suffix shift (without the preceding-character inequality). -/
def weakGoodSuffixShift (P : List α) (j : ℕ) : ℕ :=
  if P.length = 0 then 1
  else findFirstShift (weakGoodSuffixCompatBool P j) 1 (P.length - 1)

/-- The strong good-suffix shift always dominates the weak good-suffix shift. -/
theorem weakGoodSuffixShift_le_goodSuffixShift {P : List α} {j : ℕ} (hj : j < P.length) :
    weakGoodSuffixShift P j ≤ goodSuffixShift P j := by
  by_contra hlt
  have hgt : goodSuffixShift P j < weakGoodSuffixShift P j := by omega
  have hcompat := goodSuffixShift_compat hj
  have hweak : WeakGoodSuffixCompatible P j (goodSuffixShift P j) := hcompat.1
  unfold weakGoodSuffixShift at hgt
  have hne : P.length ≠ 0 := by omega
  simp only [hne, ↓reduceIte] at hgt
  have hfalse := findFirstShift_min (weakGoodSuffixCompatBool P j) 1 (P.length - 1)
    (goodSuffixShift P j) (goodSuffixShift_pos P j) hgt
  have htrue := (weakGoodSuffixCompatBool_eq_true_iff P j (goodSuffixShift P j)).mpr hweak
  rw [htrue] at hfalse
  cases hfalse

end GoodSuffix

/-! ## Section 5: Combined Shift, Minimum Period & Period–Border Duality -/

section CombinedAndPeriod

variable {α : Type} [DecidableEq α]

/-- Combined Boyer–Moore alignment shift taking the maximum of the bad-character and strong
good-suffix shifts. -/
def bmShift (P : List α) (j : ℕ) (c : α) : ℕ :=
  max (badCharShift P j c) (goodSuffixShift P j)

/-- **Strict Forward Progress (`bmShift_pos`):** `bmShift P j c ≥ 1` unconditionally,
guaranteeing termination of Boyer–Moore search. -/
theorem bmShift_pos (P : List α) (j : ℕ) (c : α) :
    1 ≤ bmShift P j c :=
  le_trans (goodSuffixShift_pos P j) (le_max_right _ _)

/-- For `j < P.length`, `bmShift P j c ≤ P.length`. -/
theorem bmShift_le {P : List α} {j : ℕ} (hj : j < P.length) (c : α) :
    bmShift P j c ≤ P.length := by
  unfold bmShift
  exact max_le (le_trans (badCharShift_le P j c) (by omega))
    (goodSuffixShift_le (by omega) j)

/-- **Combined Boyer–Moore Safe-Shift Soundness (`bmShift_safe`):**
If `P[j + 1 .. m - 1] = T[s + j + 1 .. s + m - 1]`, `T[s + j]? = some c`, and `P[j]? ≠ some c`,
then NO valid occurrence of `P` in `T` lies in `(s, s + bmShift P j c)`. -/
theorem bmShift_safe {P T : List α} {s j : ℕ} {c : α}
    (hj : j < P.length)
    (hsuf : ∀ i, j < i → i < P.length → P[i]? = T[s + i]?)
    (hT : T[s + j]? = some c) (hne : P[j]? ≠ some c) :
    ∀ s', s < s' → s' < s + bmShift P j c → ¬ OccursAt P T s' := by
  intro s' h1 h2
  have hmis : P[j]? ≠ T[s + j]? := by rw [hT]; exact hne
  unfold bmShift at h2
  rcases le_total (badCharShift P j c) (goodSuffixShift P j) with hle | hle
  · rw [max_eq_right hle] at h2
    exact goodSuffixShift_safe hj hsuf hmis s' h1 h2
  · rw [max_eq_left hle] at h2
    exact badCharShift_safe hj hT hne s' h1 h2

/-- When `c ∉ P` and `0 < P.length`, mismatching at the rightmost pattern character `P.length - 1`
produces the full pattern-length jump `bmShift P (P.length - 1) c = P.length`. -/
theorem bmShift_eq_length_of_not_mem {P : List α} (hP : 0 < P.length) {c : α} (hc : c ∉ P) :
    bmShift P (P.length - 1) c = P.length := by
  unfold bmShift
  have hbc : badCharShift P (P.length - 1) c = P.length := by
    rw [badCharShift_of_not_mem hc]; omega
  have hgs : goodSuffixShift P (P.length - 1) ≤ P.length := goodSuffixShift_le hP _
  rw [hbc]
  exact max_eq_left hgs

/-- `d` is a positive period of pattern `P` if `1 ≤ d` and `P[i - d]? = P[i]?` for all
`d ≤ i < P.length`. -/
def IsPeriod (P : List α) (d : ℕ) : Prop :=
  1 ≤ d ∧ ∀ i, d ≤ i → i < P.length → P[i - d]? = P[i]?

/-- Executable Boolean decision procedure for `IsPeriod P d`. -/
def isPeriodBool (P : List α) (d : ℕ) : Bool :=
  decide (1 ≤ d) &&
    (List.range P.length).all (fun i => decide (¬ (d ≤ i)) || decide (P[i - d]? = P[i]?))

/-- `isPeriodBool P d = true` iff `IsPeriod P d`. -/
theorem isPeriodBool_eq_true_iff (P : List α) (d : ℕ) :
    isPeriodBool P d = true ↔ IsPeriod P d := by
  simp only [isPeriodBool, IsPeriod, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hdi hi => ?_⟩
    rcases h2 i hi with hnot | heq
    · exact absurd hdi hnot
    · exact heq
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    by_cases hdi : d ≤ i
    · exact Or.inr (h2 i hdi hi)
    · exact Or.inl hdi

/-- For any non-empty pattern `P`, `P.length` is trivially a period of `P`. -/
theorem isPeriod_length {P : List α} (hP : 0 < P.length) : IsPeriod P P.length :=
  ⟨hP, fun _ h1 h2 => by omega⟩

/-- Constructive minimum positive period of `P` (returning `1` for empty `P`). -/
def minPeriod (P : List α) : ℕ :=
  if P.length = 0 then 1
  else findFirstShift (isPeriodBool P) 1 (P.length - 1)

/-- `minPeriod P` is always at least `1`. -/
theorem minPeriod_pos (P : List α) : 1 ≤ minPeriod P := by
  unfold minPeriod
  split_ifs
  · omega
  · exact findFirstShift_ge _ 1 _

/-- For non-empty `P`, `minPeriod P ≤ P.length`. -/
theorem minPeriod_le {P : List α} (hP : 0 < P.length) : minPeriod P ≤ P.length := by
  unfold minPeriod
  have hne : P.length ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hle := findFirstShift_le (isPeriodBool P) 1 (P.length - 1)
  omega

/-- For non-empty `P`, `minPeriod P` is indeed a period of `P`. -/
theorem minPeriod_isPeriod {P : List α} (hP : 0 < P.length) : IsPeriod P (minPeriod P) := by
  unfold minPeriod
  have hne : P.length ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  rw [← isPeriodBool_eq_true_iff]
  apply findFirstShift_spec
  have heq : 1 + (P.length - 1) = P.length := by omega
  rw [heq, isPeriodBool_eq_true_iff]
  exact isPeriod_length hP

/-- Minimality: no `d` with `1 ≤ d < minPeriod P` is a period of `P`. -/
theorem minPeriod_min {P : List α} (hP : 0 < P.length) :
    ∀ d, 1 ≤ d → d < minPeriod P → ¬ IsPeriod P d := by
  intro d h1 hlt hper
  unfold minPeriod at hlt
  have hne : P.length ≠ 0 := by omega
  simp only [hne, ↓reduceIte] at hlt
  have hfalse := findFirstShift_min (isPeriodBool P) 1 (P.length - 1) d h1 hlt
  have htrue := (isPeriodBool_eq_true_iff P d).mpr hper
  rw [htrue] at hfalse
  cases hfalse

/-- **Full-Match Safe-Shift Soundness (`minPeriod_safe`):**
After a full match `OccursAt P T s`, no occurrence exists strictly in `(s, s + minPeriod P)`. -/
theorem minPeriod_safe {P T : List α} {s : ℕ} (hP : 0 < P.length) (hocc : OccursAt P T s) :
    ∀ s', s < s' → s' < s + minPeriod P → ¬ OccursAt P T s' := by
  intro s' h1 h2 hocc'
  set d := s' - s with hd_def
  have hd_pos : 1 ≤ d := by omega
  have hd_lt : d < minPeriod P := by omega
  have hper : IsPeriod P d := by
    refine ⟨hd_pos, fun i hdi hi => ?_⟩
    have h1' := hocc'.2 (i - d) (by omega)
    have h2' := hocc.2 i hi
    have hsum : s' + (i - d) = s + i := by omega
    rw [hsum] at h1'
    rw [h1', h2']
  exact minPeriod_min hP d hd_pos hd_lt hper

/-- A non-empty constant pattern `List.replicate m a` has minimum period `1`. -/
theorem minPeriod_replicate {m : ℕ} (hm : 0 < m) (a : α) :
    minPeriod (List.replicate m a) = 1 := by
  have hP : 0 < (List.replicate m a).length := by simp [hm]
  have hge : 1 ≤ minPeriod (List.replicate m a) := minPeriod_pos _
  have hper1 : IsPeriod (List.replicate m a) 1 := by
    refine ⟨by omega, fun i h1 hi => ?_⟩
    simp only [List.length_replicate] at hi
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
    simp
  by_contra hne
  have hlt : 1 < minPeriod (List.replicate m a) := by omega
  exact minPeriod_min hP 1 (by omega) hlt hper1

/-- `b` is a proper border length of `P` if `b < P.length` and the prefix of length `b`
equals the suffix of length `b`. -/
def IsBorder (P : List α) (b : ℕ) : Prop :=
  b < P.length ∧ ∀ i, i < b → P[i]? = P[P.length - b + i]?

/-- Maximum proper border length of `P`, defined directly as `P.length - minPeriod P`. -/
def maxBorder (P : List α) : ℕ :=
  P.length - minPeriod P

/-- **Period–Border Duality (`period_border_duality`):**
For every non-empty pattern `P`, `maxBorder P = P.length - minPeriod P` is the maximum proper
border length of `P`, and `minPeriod P + maxBorder P = P.length`. -/
theorem period_border_duality {P : List α} (hP : 0 < P.length) :
    IsBorder P (maxBorder P) ∧
      (∀ b, IsBorder P b → b ≤ maxBorder P) ∧
      minPeriod P + maxBorder P = P.length := by
  have hp_pos := minPeriod_pos P
  have hp_le := minPeriod_le hP
  have hper := minPeriod_isPeriod hP
  refine ⟨?_, ?_, by unfold maxBorder; omega⟩
  · refine ⟨by unfold maxBorder; omega, fun i hi => ?_⟩
    unfold maxBorder at hi ⊢
    have hidx : P.length - (P.length - minPeriod P) + i = minPeriod P + i := by omega
    rw [hidx]
    have h := hper.2 (minPeriod P + i) (by omega) (by omega)
    have hsub : minPeriod P + i - minPeriod P = i := by omega
    rw [hsub] at h
    exact h
  · intro b ⟨hb_lt, hb_eq⟩
    unfold maxBorder
    by_contra hgt
    have hd_pos : 1 ≤ P.length - b := by omega
    have hd_lt : P.length - b < minPeriod P := by omega
    have hper_b : IsPeriod P (P.length - b) := by
      refine ⟨hd_pos, fun i h1 h2 => ?_⟩
      have hi' : i - (P.length - b) < b := by omega
      have h := hb_eq (i - (P.length - b)) hi'
      have hsum : P.length - b + (i - (P.length - b)) = i := by omega
      rw [hsum] at h
      exact h
    exact minPeriod_min hP (P.length - b) hd_pos hd_lt hper_b

end CombinedAndPeriod

end PNP.BM77ShiftTablesCore

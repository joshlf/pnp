/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OgiwaraWatanabeLeftSetCore

/-!
# Ogiwara–Watanabe (1991) Recursive Tree-Pruning Engine

This module implements the core combinatorial tree-pruning algorithm from Ogiwara and
Watanabe (*SIAM J. Comput.* **20**(3):471–483, 1991; *STOC* 1990, pp. 457–467), reducing
a list of `k`-query truth-table candidate boundaries to at most `owBound k s` surviving
intervals while keeping the maximum witness `kMax` intact:

1. **Query Specifications and Oracle Restriction (`QuerySpec`, `restrictSpec`):**
   Models `r`-query truth tables (`r ≤ k`) together with variable-elimination restriction
   `restrictSpec qStar b`, shrinking query arity by at least `1` when `qStar ∈ qs` while
   preserving evaluation when `S qStar = b`.
2. **Strictly Ordered Intervals, Splitting, and Bucket Coordinates:**
   Proves that binary interval splitting halves interval width (`maxWidth`) and maintains
   strict ordering and witness membership via `bucketOf` and `macroOf`.
3. **Greedy Query Disjointness and Heavy-Query Pigeonhole:**
   Extracts pairwise query-disjoint subsets `D`: when `|D| ≥ s + 1`, the sparse census bound
   forces an all-`false` query tuple eliminating at least one interval; when `|D| ≤ s`, a
   choice-free pigeonhole argument finds a heavy query `qStar` appearing in `≥ 2 * owBound k s`
   candidate specifications.
4. **Recursive Pruning (`owPruneToBound`, `owPruneIntervals`):**
   Recursively branches `qStar ∈ {false, true}` at depth `k`, pulls back macro-intervals via
   `macroOf`, and proves `owPruneToBound_spec` and `owPruneIntervals_spec` with polynomial
   survivor bound `owBound k s = O(s^k)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.OgiwaraWatanabeTreePruningCore

open PNP.OgiwaraWatanabeLeftSetCore

/-! ## Section 1: Query Specifications and Variable Restriction -/

/-- A non-adaptive truth-table query specification paired with its `2 ^ qs.length`-bit tree. -/
structure QuerySpec where
  -- Ordered list of oracle query strings.
  qs : List Word
  -- Truth table binary tree (`vecTT` ordering) of bit length `2 ^ qs.length`.
  tt : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness predicate stating that `tt` has exact bit length `2 ^ qs.length`. -/
def QuerySpec.valid (sp : QuerySpec) : Prop :=
  sp.tt.length = 2 ^ sp.qs.length

/-- Evaluate a `QuerySpec` against oracle `S : Word → Bool`. -/
def QuerySpec.eval (sp : QuerySpec) (S : Word → Bool) : Bool :=
  evalTT sp.qs sp.tt S

/-- When every query in `qs` evaluates to `false` under `S`, `evalTT qs tt S` returns
`tt.headD false`. -/
theorem evalTT_eq_headD_of_all_false : ∀ (qs : List Word) (tt : List Bool) (S : Word → Bool),
    tt.length = 2 ^ qs.length →
    (∀ q ∈ qs, S q = false) →
    evalTT qs tt S = tt.headD false
  | [], _, _, _, _ => rfl
  | q :: qs, tt, S, hlen, hfalse => by
      have hSq : S q = false := hfalse q (by simp)
      have hpos : 0 < 2 ^ qs.length := Nat.pow_pos (by decide)
      have hhalf : 2 ^ qs.length ≤ tt.length := by
        rw [hlen, List.length_cons, Nat.pow_succ]; omega
      have htake_len : (tt.take (2 ^ qs.length)).length = 2 ^ qs.length := by
        rw [List.length_take, Nat.min_eq_left hhalf]
      have hhead : (tt.take (2 ^ qs.length)).headD false = tt.headD false := by
        cases tt with
        | nil => simp [List.length] at hhalf
        | cons b bs =>
            cases hw : 2 ^ qs.length with
            | zero => exact False.elim (by omega)
            | succ m => rfl
      have hih := evalTT_eq_headD_of_all_false qs (tt.take (2 ^ qs.length)) S htake_len
        (fun q' hq' => hfalse q' (by simp [hq']))
      rw [evalTT, ite_eq_right_iff.mpr (fun h => by simp [hSq] at h), hih, hhead]

/-- Remove all occurrences of `qStar` from a query list `qs`. -/
def restrictQS (qStar : Word) (qs : List Word) : List Word :=
  qs.filter (fun q => decide (q ≠ qStar))

/-- Every query remaining in `restrictQS qStar qs` already belonged to `qs`. -/
theorem restrictQS_mem {qStar : Word} {qs : List Word} {q : Word}
    (h : q ∈ restrictQS qStar qs) : q ∈ qs :=
  (List.mem_filter.mp h).1

/-- `qStar` never appears in `restrictQS qStar qs`. -/
theorem not_mem_restrictQS (qStar : Word) (qs : List Word) :
    qStar ∉ restrictQS qStar qs := by
  intro h
  have hf := (List.mem_filter.mp h).2
  simp at hf

/-- Restricting a query list never increases its length. -/
theorem restrictQS_length_le (qStar : Word) (qs : List Word) :
    (restrictQS qStar qs).length ≤ qs.length :=
  List.length_filter_le _ qs

/-- Restricting a query list containing `qStar` strictly decreases its length. -/
theorem restrictQS_length_lt_of_mem {qStar : Word} : ∀ {qs : List Word},
    qStar ∈ qs → (restrictQS qStar qs).length < qs.length
  | [], h => by simp at h
  | q :: qs, h => by
      simp only [restrictQS, List.filter_cons]
      by_cases hq : q = qStar
      · subst hq
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        exact Nat.lt_succ_of_le (restrictQS_length_le q qs)
      · simp only [ne_eq, hq, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
        have hmem : qStar ∈ qs := by
          rcases List.mem_cons.mp h with rfl | h'
          · exact False.elim (hq rfl)
          · exact h'
        exact Nat.succ_lt_succ (restrictQS_length_lt_of_mem hmem)

/-- Recursively restrict a truth-table tree `tt` on `qs` by fixing oracle value `S qStar = b`. -/
def restrictTT (qStar : Word) (b : Bool) : List Word → List Bool → List Bool
  | [], tt => tt
  | q :: qs, tt =>
      let half := 2 ^ qs.length
      if q = qStar then
        if b then restrictTT qStar b qs (tt.drop half)
        else restrictTT qStar b qs (tt.take half)
      else
        restrictTT qStar b qs (tt.take half) ++
        restrictTT qStar b qs (tt.drop half)

/-- Restrict a `QuerySpec` by substituting `S qStar := b`. -/
def restrictSpec (qStar : Word) (b : Bool) (sp : QuerySpec) : QuerySpec :=
  ⟨restrictQS qStar sp.qs, restrictTT qStar b sp.qs sp.tt⟩

private theorem restrictTT_length (qStar : Word) (b : Bool) :
    ∀ (qs : List Word) (tt : List Bool),
      tt.length = 2 ^ qs.length →
      (restrictTT qStar b qs tt).length = 2 ^ (restrictQS qStar qs).length
  | [], tt, hlen => by simpa [restrictTT, restrictQS] using hlen
  | q :: qs, tt, hlen => by
      have hhalf : 2 ^ qs.length ≤ tt.length := by
        rw [hlen, List.length_cons, Nat.pow_succ]; omega
      have htake : (tt.take (2 ^ qs.length)).length = 2 ^ qs.length := by
        rw [List.length_take, Nat.min_eq_left hhalf]
      have hdrop : (tt.drop (2 ^ qs.length)).length = 2 ^ qs.length := by
        rw [List.length_drop, hlen, List.length_cons, Nat.pow_succ]; omega
      by_cases hq : q = qStar
      · subst hq
        have hqs : restrictQS q (q :: qs) = restrictQS q qs := by
          simp [restrictQS, List.filter_cons]
        rw [hqs]
        simp only [restrictTT, ↓reduceIte]
        cases b
        · simpa using restrictTT_length q false qs (tt.take (2 ^ qs.length)) htake
        · simpa using restrictTT_length q true qs (tt.drop (2 ^ qs.length)) hdrop
      · have hqs : restrictQS qStar (q :: qs) = q :: restrictQS qStar qs := by
          simp [restrictQS, List.filter_cons, hq]
        rw [hqs]
        simp only [restrictTT, ite_eq_right_iff.mpr fun hc => False.elim (hq hc),
          List.length_append]
        have ih0 := restrictTT_length qStar b qs (tt.take (2 ^ qs.length)) htake
        have ih1 := restrictTT_length qStar b qs (tt.drop (2 ^ qs.length)) hdrop
        rw [ih0, ih1, List.length_cons, Nat.pow_succ]
        omega

/-- `restrictSpec` preserves `QuerySpec.valid`. -/
theorem restrictSpec_valid {sp : QuerySpec} (qStar : Word) (b : Bool)
    (h : sp.valid) : (restrictSpec qStar b sp).valid :=
  restrictTT_length qStar b sp.qs sp.tt h

private theorem evalTT_restrictTT (qStar : Word) (b : Bool) (S : Word → Bool)
    (hb : S qStar = b) :
    ∀ (qs : List Word) (tt : List Bool),
      tt.length = 2 ^ qs.length →
      evalTT (restrictQS qStar qs) (restrictTT qStar b qs tt) S = evalTT qs tt S
  | [], tt, _ => rfl
  | q :: qs, tt, hlen => by
      have hhalf : 2 ^ qs.length ≤ tt.length := by
        rw [hlen, List.length_cons, Nat.pow_succ]; omega
      have htake : (tt.take (2 ^ qs.length)).length = 2 ^ qs.length := by
        rw [List.length_take, Nat.min_eq_left hhalf]
      have hdrop : (tt.drop (2 ^ qs.length)).length = 2 ^ qs.length := by
        rw [List.length_drop, hlen, List.length_cons, Nat.pow_succ]; omega
      by_cases hq : q = qStar
      · subst hq
        have hqs : restrictQS q (q :: qs) = restrictQS q qs := by
          simp [restrictQS, List.filter_cons]
        rw [hqs]
        simp only [restrictTT, evalTT, ↓reduceIte, hb]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact evalTT_restrictTT q false S hb qs (tt.take (2 ^ qs.length)) htake
        · simp only [↓reduceIte]
          exact evalTT_restrictTT q true S hb qs (tt.drop (2 ^ qs.length)) hdrop
      · have hqs : restrictQS qStar (q :: qs) = q :: restrictQS qStar qs := by
          simp [restrictQS, List.filter_cons, hq]
        rw [hqs]
        simp only [restrictTT, evalTT, ite_eq_right_iff.mpr fun hc => False.elim (hq hc)]
        have hlen0 := restrictTT_length qStar b qs (tt.take (2 ^ qs.length)) htake
        cases hSq : S q
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← hlen0, List.take_left]
          exact evalTT_restrictTT qStar b S hb qs (tt.take (2 ^ qs.length)) htake
        · simp only [↓reduceIte]
          rw [← hlen0, List.drop_left]
          exact evalTT_restrictTT qStar b S hb qs (tt.drop (2 ^ qs.length)) hdrop

/-- Evaluating `(restrictSpec qStar b sp)` under any oracle satisfying `S qStar = b`
matches evaluating `sp` directly. -/
theorem restrictSpec_eval {sp : QuerySpec} {qStar : Word} {b : Bool} {S : Word → Bool}
    (hvalid : sp.valid) (hb : S qStar = b) :
    (restrictSpec qStar b sp).eval S = sp.eval S :=
  evalTT_restrictTT qStar b S hb sp.qs sp.tt hvalid

/-! ## Section 2: Strictly Ordered Intervals, Splitting, and Bucket Coordinates -/

/-- Inclusive integer interval `[iv.1, iv.2]`. -/
abbrev Interval := Nat × Nat

/-- A list of intervals is strictly ordered iff each interval is nonempty (`iv.1 ≤ iv.2`)
and every earlier interval ends strictly before every later interval begins (`a.2 < b.1`). -/
def StrictlyOrdered (Is : List Interval) : Prop :=
  (∀ iv ∈ Is, iv.1 ≤ iv.2) ∧ List.Pairwise (fun a b => a.2 < b.1) Is

/-- `StrictlyOrdered` holds for any singleton nonempty interval `[(a, b)]` with `a ≤ b`. -/
theorem strictlyOrdered_singleton {a b : Nat} (h : a ≤ b) :
    StrictlyOrdered [(a, b)] :=
  ⟨fun iv hiv => by simp only [List.mem_singleton] at hiv; subst hiv; exact h,
    List.pairwise_singleton _ _⟩

/-- Every sublist (or filtered subset) of a `StrictlyOrdered` list remains `StrictlyOrdered`. -/
theorem strictlyOrdered_sublist {Is₁ Is₂ : List Interval} (hsub : Is₁.Sublist Is₂)
    (h : StrictlyOrdered Is₂) : StrictlyOrdered Is₁ :=
  ⟨fun iv hiv => h.1 iv (hsub.mem hiv), h.2.sublist hsub⟩

/-- Predicate stating that `kMax` falls inside at least one interval in `Is`. -/
def InIntervals (kMax : Nat) (Is : List Interval) : Prop :=
  ∃ iv ∈ Is, iv.1 ≤ kMax ∧ kMax ≤ iv.2

/-- Maximum interval width `iv.2 - iv.1` across `Is`. -/
def maxWidth (Is : List Interval) : Nat :=
  Is.foldl (fun acc iv => max acc (iv.2 - iv.1)) 0

private theorem foldl_max_spec (Is : List Interval) (acc : Nat) :
    acc ≤ Is.foldl (fun a iv => max a (iv.2 - iv.1)) acc ∧
    ∀ iv ∈ Is, iv.2 - iv.1 ≤ Is.foldl (fun a iv => max a (iv.2 - iv.1)) acc := by
  induction Is generalizing acc with
  | nil => simp
  | cons iv rest ih =>
      have h := ih (max acc (iv.2 - iv.1))
      constructor
      · exact Nat.le_trans (Nat.le_max_left _ _) h.1
      · intro iv' hiv'
        rcases List.mem_cons.mp hiv' with rfl | hmem
        · exact Nat.le_trans (Nat.le_max_right _ _) h.1
        · exact h.2 iv' hmem

private theorem foldl_max_le (Is : List Interval) (acc M : Nat)
    (hacc : acc ≤ M) (hIs : ∀ iv ∈ Is, iv.2 - iv.1 ≤ M) :
    Is.foldl (fun a iv => max a (iv.2 - iv.1)) acc ≤ M := by
  induction Is generalizing acc with
  | nil => exact hacc
  | cons iv rest ih =>
      exact ih (max acc (iv.2 - iv.1))
        (max_le hacc (hIs iv (by simp))) (fun x hx => hIs x (by simp [hx]))

/-- Every interval in `Is` has `iv.2 - iv.1 ≤ maxWidth Is`. -/
theorem width_le_maxWidth {Is : List Interval} {iv : Interval} (h : iv ∈ Is) :
    iv.2 - iv.1 ≤ maxWidth Is :=
  (foldl_max_spec Is 0).2 iv h

/-- Split an interval `[lo, hi]` into `[lo, (lo + hi)/2]` and `[(lo + hi)/2 + 1, hi]` when
`lo < hi`, or leave singletons unchanged. -/
def splitInterval (iv : Interval) : List Interval :=
  if iv.1 < iv.2 then
    let mid := (iv.1 + iv.2) / 2
    [(iv.1, mid), (mid + 1, iv.2)]
  else [iv]

/-- Split every interval in `Is` in order. -/
def splitIntervals (Is : List Interval) : List Interval :=
  Is.flatMap splitInterval

/-- `splitIntervals` produces at most `2 * Is.length` intervals. -/
theorem splitIntervals_length_le (Is : List Interval) :
    (splitIntervals Is).length ≤ 2 * Is.length := by
  induction Is with
  | nil => simp [splitIntervals]
  | cons iv rest ih =>
      simp only [splitIntervals, List.flatMap_cons, List.length_append, List.length_cons]
      have hlen : (splitInterval iv).length ≤ 2 := by
        dsimp only [splitInterval]
        split <;> simp
      dsimp only [splitIntervals] at ih
      omega

/-- `splitIntervals` preserves `StrictlyOrdered`. -/
theorem splitIntervals_strictlyOrdered {Is : List Interval} (h : StrictlyOrdered Is) :
    StrictlyOrdered (splitIntervals Is) := by
  induction Is with
  | nil => exact ⟨fun _ hmem => by simp [splitIntervals] at hmem, List.Pairwise.nil⟩
  | cons iv rest ih =>
      have hiv : iv.1 ≤ iv.2 := h.1 iv (by simp)
      have hrest : StrictlyOrdered rest :=
        ⟨fun x hx => h.1 x (by simp [hx]), (List.pairwise_cons.mp h.2).2⟩
      have ihrest := ih hrest
      have hpair : ∀ x ∈ splitInterval iv, ∀ y ∈ splitIntervals rest, x.2 < y.1 := by
        intro x hx y hy
        obtain ⟨iv', hiv', hy'⟩ := List.mem_flatMap.mp hy
        have hlt : iv.2 < iv'.1 := (List.pairwise_cons.mp h.2).1 iv' hiv'
        have hx2 : x.2 ≤ iv.2 := by
          dsimp only [splitInterval] at hx
          split at hx
          · rcases List.mem_cons.mp hx with rfl | hx2
            · dsimp only; omega
            · rcases List.mem_singleton.mp hx2 with rfl
              rfl
          · rcases List.mem_singleton.mp hx with rfl
            rfl
        have hiv'1 : iv'.1 ≤ y.1 := by
          dsimp only [splitInterval] at hy'
          split at hy'
          · rcases List.mem_cons.mp hy' with rfl | hy2
            · rfl
            · rcases List.mem_singleton.mp hy2 with rfl
              dsimp only; omega
          · rcases List.mem_singleton.mp hy' with rfl
            rfl
        omega
      constructor
      · intro x hx
        rcases List.mem_flatMap.mp hx with ⟨a, ha, hxa⟩
        have ha_le : a.1 ≤ a.2 := h.1 a ha
        dsimp only [splitInterval] at hxa
        split at hxa
        · rcases List.mem_cons.mp hxa with rfl | hxa2
          · dsimp only; omega
          · rcases List.mem_singleton.mp hxa2 with rfl
            dsimp only; omega
        · rcases List.mem_singleton.mp hxa with rfl
          exact ha_le
      · rw [splitIntervals, List.flatMap_cons, List.pairwise_append]
        refine ⟨?_, ihrest.2, hpair⟩
        dsimp only [splitInterval]
        split
        · exact List.pairwise_pair.mpr (by dsimp only; omega)
        · exact List.pairwise_singleton _ _

/-- `splitIntervals` preserves upper bounds `iv.2 < N`. -/
theorem splitIntervals_upper_lt {Is : List Interval} {N : Nat}
    (h : ∀ iv ∈ Is, iv.2 < N) : ∀ iv' ∈ splitIntervals Is, iv'.2 < N := by
  intro iv' hiv'
  rcases List.mem_flatMap.mp hiv' with ⟨iv, hiv, hmem⟩
  have hN := h iv hiv
  dsimp only [splitInterval] at hmem
  split at hmem
  · rcases List.mem_cons.mp hmem with rfl | hmem2
    · dsimp only; omega
    · rcases List.mem_singleton.mp hmem2 with rfl
      exact hN
  · rcases List.mem_singleton.mp hmem with rfl
    exact hN

/-- `splitIntervals` preserves `InIntervals kMax`. -/
theorem splitIntervals_inIntervals {Is : List Interval} {kMax : Nat}
    (h : InIntervals kMax Is) : InIntervals kMax (splitIntervals Is) := by
  rcases h with ⟨iv, hiv, hlo, hhi⟩
  let mid := (iv.1 + iv.2) / 2
  by_cases hlt : iv.1 < iv.2
  · by_cases hle : kMax ≤ mid
    · refine ⟨(iv.1, mid), List.mem_flatMap.mpr ⟨iv, hiv, ?_⟩, hlo, hle⟩
      simp [splitInterval, hlt, mid]
    · refine ⟨(mid + 1, iv.2), List.mem_flatMap.mpr ⟨iv, hiv, ?_⟩, by omega, hhi⟩
      simp [splitInterval, hlt, mid]
  · refine ⟨iv, List.mem_flatMap.mpr ⟨iv, hiv, ?_⟩, hlo, hhi⟩
    simp [splitInterval, hlt]

/-- Splitting halves `maxWidth`: `maxWidth (splitIntervals Is) ≤ maxWidth Is / 2`. -/
theorem splitIntervals_maxWidth_le {Is : List Interval} :
    maxWidth (splitIntervals Is) ≤ maxWidth Is / 2 := by
  apply foldl_max_le _ 0 _ (Nat.zero_le _)
  intro x hx
  rcases List.mem_flatMap.mp hx with ⟨iv, hiv, hmem⟩
  have hw : iv.2 - iv.1 ≤ maxWidth Is := width_le_maxWidth hiv
  dsimp only [splitInterval] at hmem
  split at hmem
  · rcases List.mem_cons.mp hmem with rfl | hmem2
    · dsimp only; omega
    · rcases List.mem_singleton.mp hmem2 with rfl
      dsimp only; omega
  · rcases List.mem_singleton.mp hmem with rfl
    omega

/-- Bucket coordinate of `kMax` relative to a strictly increasing list of split points `pts`. -/
def bucketOf (pts : List Nat) (kMax : Nat) : Nat :=
  (pts.filter (fun p => decide (p ≤ kMax))).length

/-- Macro-interval coordinate of bucket index `t` relative to selected indices `B`. -/
def macroOf (B : List Nat) (t : Nat) : Nat :=
  (B.filter (fun j => decide (j + 1 ≤ t))).length

/-- `bucketOf pts kMax` never exceeds `pts.length`. -/
theorem bucketOf_le (pts : List Nat) (kMax : Nat) :
    bucketOf pts kMax ≤ pts.length :=
  List.length_filter_le _ pts

/-- `macroOf B t` never exceeds `B.length`. -/
theorem macroOf_le (B : List Nat) (t : Nat) :
    macroOf B t ≤ B.length :=
  List.length_filter_le _ B

private theorem pairwise_lt_getElem {L : List Nat} (hp : L.Pairwise (· < ·))
    {i j : Nat} (hi : i < L.length) (hj : j < L.length) (hij : i < j) :
    L[i] < L[j] :=
  List.pairwise_iff_getElem.mp hp i j hi hj hij

private theorem pairwise_lt_le_iff {L : List Nat} (hp : L.Pairwise (· < ·))
    {i j : Nat} (hi : i < L.length) (hj : j < L.length) :
    L[i] ≤ L[j] ↔ i ≤ j := by
  constructor
  · intro hle
    by_contra hlt
    have hgt : j < i := Nat.lt_of_not_le hlt
    have := pairwise_lt_getElem hp hj hi hgt
    omega
  · intro hle
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (pairwise_lt_getElem hp hi hj hlt)

/-- For any strictly increasing point list `pts`, `j + 1 ≤ bucketOf pts kMax` holds iff
`pts[j] ≤ kMax`. -/
theorem succ_le_bucketOf_iff : ∀ {pts : List Nat} (_ : pts.Pairwise (· < ·))
    {kMax j : Nat} (hj : j < pts.length),
    j + 1 ≤ bucketOf pts kMax ↔ pts[j] ≤ kMax
  | [], _, _, _, hj => by simp at hj
  | p :: ps, hp, kMax, j, hj => by
      have hpc := List.pairwise_cons.mp hp
      have ih : ∀ j' (hj' : j' < ps.length), j' + 1 ≤ bucketOf ps kMax ↔ ps[j'] ≤ kMax :=
        fun j' hj' => succ_le_bucketOf_iff hpc.2 hj'
      by_cases hp_le : p ≤ kMax
      · have hstep : bucketOf (p :: ps) kMax = bucketOf ps kMax + 1 := by
          simp [bucketOf, List.filter_cons, hp_le]
        rw [hstep]
        cases j with
        | zero =>
            simp only [List.getElem_cons_zero, hp_le, iff_true]
            omega
        | succ j' =>
            simp only [List.length_cons] at hj
            simp only [List.getElem_cons_succ]
            have := ih j' (by omega)
            omega
      · have hzero : bucketOf (p :: ps) kMax = 0 := by
          have hall : ∀ q ∈ p :: ps, ¬(q ≤ kMax) := by
            intro q hq hqle
            rcases List.mem_cons.mp hq with rfl | hqs
            · omega
            · have := hpc.1 q hqs
              omega
          have hf : ((p :: ps).filter (fun q => decide (q ≤ kMax))) = [] :=
            List.filter_eq_nil_iff.mpr fun q hq => by simp [hall q hq]
          simp [bucketOf, hf]
        rw [hzero]
        let L := p :: ps
        have hnot : ¬(L[j] ≤ kMax) := by
          cases j with
          | zero => simp [L, hp_le]
          | succ j' =>
              have hj' : j' < ps.length := by simp only [List.length_cons] at hj; omega
              have hmem : ps[j'] ∈ ps := List.getElem_mem _
              have := hpc.1 _ hmem
              simp only [L, List.getElem_cons_succ]
              omega
        simpa [L] using hnot

/-- Complement characterization: `bucketOf pts kMax ≤ j ↔ kMax < pts[j]`. -/
theorem bucketOf_le_iff {pts : List Nat} (hp : pts.Pairwise (· < ·))
    {kMax j : Nat} (hj : j < pts.length) :
    bucketOf pts kMax ≤ j ↔ kMax < pts[j] := by
  have h := succ_le_bucketOf_iff hp hj (kMax := kMax)
  omega

/-- Mapping `pts` along `B` shifts `bucketOf` cleanly to `macroOf B (bucketOf pts kMax)`. -/
theorem bucketOf_map_eq_macroOf {pts B : List Nat} (hpts : pts.Pairwise (· < ·))
    (hB_bound : ∀ j ∈ B, j < pts.length) (kMax : Nat) :
    bucketOf (B.map fun j => pts[j]!) kMax = macroOf B (bucketOf pts kMax) := by
  induction B with
  | nil => simp [bucketOf, macroOf]
  | cons j js ih =>
      have hj : j < pts.length := hB_bound j (by simp)
      have hjs := ih (fun x hx => hB_bound x (by simp [hx]))
      have hiff := succ_le_bucketOf_iff hpts hj (kMax := kMax)
      by_cases hp : pts[j] ≤ kMax
      · have hle : j + 1 ≤ bucketOf pts kMax := hiff.mpr hp
        have hdec : decide (j + 1 ≤ bucketOf pts kMax) = true := decide_eq_true hle
        have hmac : macroOf (j :: js) (bucketOf pts kMax) = macroOf js (bucketOf pts kMax) + 1 := by
          simp only [macroOf, List.filter_cons, hdec, ↓reduceIte, List.length_cons]
        rw [hmac]
        simp only [bucketOf, List.map_cons, List.filter_cons, getElem!_pos pts j hj,
          hp, decide_true, ↓reduceIte, List.length_cons]
        dsimp only [bucketOf] at hjs
        omega
      · have hnot : ¬(j + 1 ≤ bucketOf pts kMax) := fun h => hp (hiff.mp h)
        have hdec : decide (j + 1 ≤ bucketOf pts kMax) = false := decide_eq_false hnot
        have hmac : macroOf (j :: js) (bucketOf pts kMax) = macroOf js (bucketOf pts kMax) := by
          simp only [macroOf, List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte]
        rw [hmac]
        simp only [bucketOf, List.map_cons, List.filter_cons, getElem!_pos pts j hj,
          hp, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hjs

/-- `macroOf B 0 = 0` for any list `B : List Nat`. -/
theorem macroOf_zero (B : List Nat) : macroOf B 0 = 0 := by
  have hf : B.filter (fun j => decide (j + 1 ≤ 0)) = [] :=
    List.filter_eq_nil_iff.mpr fun j _ => by simp
  simp [macroOf, hf]

/-- For strictly increasing `B` and `idx < B.length`, `macroOf B (B[idx] + 1) = idx + 1`. -/
theorem macroOf_succ_getElem {B : List Nat} (hB : B.Pairwise (· < ·))
    {idx : Nat} (hidx : idx < B.length) :
    macroOf B (B[idx] + 1) = idx + 1 := by
  induction B generalizing idx with
  | nil => simp at hidx
  | cons b bs ih =>
      have hpc := List.pairwise_cons.mp hB
      cases idx with
      | zero =>
          have hall : bs.filter (fun j => decide (j + 1 ≤ b + 1)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro j hj
            have hlt := hpc.1 j hj
            simp only [decide_eq_true_eq]
            omega
          have hself : decide (b + 1 ≤ b + 1) = true := decide_eq_true (Nat.le_refl _)
          simp only [macroOf, List.getElem_cons_zero, List.filter_cons, hself, ↓reduceIte,
            hall, List.length_singleton]
      | succ idx' =>
          simp only [List.length_cons] at hidx
          have hmem : bs[idx'] ∈ bs := List.getElem_mem _
          have hlt := hpc.1 _ hmem
          have hih := @ih hpc.2 idx' (by omega)
          have hle : decide (b + 1 ≤ bs[idx'] + 1) = true := by
            simp only [decide_eq_true_eq]; omega
          simp only [macroOf, List.getElem_cons_succ, List.filter_cons, hle, ↓reduceIte,
            List.length_cons]
          dsimp only [macroOf] at hih
          omega

/-- Extract strictly increasing left endpoints `Is.tail.map (·.1)` from `Is : List Interval`. -/
theorem tail_fst_pairwise_lt : ∀ {Is : List Interval}, StrictlyOrdered Is →
    (Is.tail.map (·.1)).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.nil
  | _ :: b :: rest, h => by
      have hpa := List.pairwise_cons.mp h.2
      have hpb := List.pairwise_cons.mp hpa.2
      have hbc : StrictlyOrdered (b :: rest) :=
        ⟨fun x hx => h.1 x (by simp [hx]), hpa.2⟩
      have ih := tail_fst_pairwise_lt hbc
      simp only [List.tail_cons, List.map_cons, List.pairwise_cons]
      refine ⟨?_, by simpa [List.tail_cons] using ih⟩
      intro y hy
      rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
      have hb_le : b.1 ≤ b.2 := h.1 b (by simp)
      have hlt : b.2 < c.1 := hpb.1 c hc
      omega

/-- On a `StrictlyOrdered` list `Is` with `InIntervals kMax Is`,
`t := bucketOf (Is.tail.map (·.1)) kMax` locates the unique interval `Is[t]` containing `kMax`. -/
theorem bucketOf_tail_intervals {Is : List Interval} (hso : StrictlyOrdered Is)
    {kMax : Nat} (hin : InIntervals kMax Is) :
    let t := bucketOf (Is.tail.map (·.1)) kMax
    t < Is.length ∧ Is[t]!.1 ≤ kMax ∧ kMax ≤ Is[t]!.2 := by
  rcases hin with ⟨iv, hiv, hlo, hhi⟩
  rcases List.mem_iff_getElem.mp hiv with ⟨idx, hidx, rfl⟩
  have hpts_pw := tail_fst_pairwise_lt hso
  let pts := Is.tail.map (·.1)
  have hpts_len : pts.length = Is.length - 1 := by simp [pts]
  have ht_eq : bucketOf pts kMax = idx := by
    apply Nat.le_antisymm
    · by_cases htop : idx = Is.length - 1
      · rw [htop, ← hpts_len]; exact bucketOf_le pts kMax
      · have hidx_lt : idx < pts.length := by omega
        have hlt_iv : Is[idx].2 < Is[idx + 1].1 :=
          List.pairwise_iff_getElem.mp hso.2 idx (idx + 1) hidx (by omega) (by omega)
        have hget : pts[idx] = Is[idx + 1].1 := by
          cases Is with
          | nil => simp at hidx
          | cons a rest => simp [pts]
        exact (bucketOf_le_iff hpts_pw hidx_lt).mpr (by rw [hget]; omega)
    · cases idx with
      | zero => exact Nat.zero_le _
      | succ j =>
          have hj_lt : j < pts.length := by omega
          have hget : pts[j] = Is[j + 1].1 := by
            cases Is with
            | nil => simp at hidx
            | cons a rest => simp [pts]
          exact (succ_le_bucketOf_iff hpts_pw hj_lt).mpr (by rw [hget]; exact hlo)
  change bucketOf pts kMax < Is.length ∧
    Is[bucketOf pts kMax]!.1 ≤ kMax ∧ kMax ≤ Is[bucketOf pts kMax]!.2
  rw [ht_eq, getElem!_pos Is idx hidx]
  exact ⟨hidx, hlo, hhi⟩

/-- Taking `surv.tail.map (fun t => pts[t - 1]!)` preserves `Pairwise (· < ·)` when `surv`
is strictly increasing inside `[0 .. pts.length]`. -/
theorem subPts_pairwise_lt {pts surv : List Nat} (hpts : pts.Pairwise (· < ·))
    (hsurv : surv.Pairwise (· < ·)) (hbd : ∀ t ∈ surv, t ≤ pts.length) :
    (surv.tail.map fun t => pts[t - 1]!).Pairwise (· < ·) := by
  cases surv with
  | nil => simp
  | cons t₀ ts =>
      have hpc := List.pairwise_cons.mp hsurv
      rw [List.tail_cons, List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hpc.2
      have hpa := hpc.1 a ha
      have hpb := hpc.1 b hb
      have ha_bd := hbd a (by simp [ha])
      have hb_bd := hbd b (by simp [hb])
      rw [getElem!_pos pts (a - 1) (by omega), getElem!_pos pts (b - 1) (by omega)]
      exact pairwise_lt_getElem hpts (by omega) (by omega) (by omega)

/-- Subsampling `pts` along strictly increasing `surv` preserves `bucketOf` under `surv[·]`. -/
theorem bucketOf_subPts {pts surv : List Nat} (hpts : pts.Pairwise (· < ·))
    (hsurv : surv.Pairwise (· < ·)) (hbd : ∀ t ∈ surv, t ≤ pts.length)
    {kMax pos : Nat} (hpos : pos < surv.length)
    (heq : surv[pos] = bucketOf pts kMax) :
    surv[bucketOf (surv.tail.map fun t => pts[t - 1]!) kMax]! = bucketOf pts kMax := by
  let subPts := surv.tail.map fun t => pts[t - 1]!
  have hsub_pw : subPts.Pairwise (· < ·) := subPts_pairwise_lt hpts hsurv hbd
  have hsub_len : subPts.length = surv.length - 1 := by simp [subPts]
  have hget_sub : ∀ j (hj : j < subPts.length), subPts[j] = pts[surv[j + 1]! - 1]! := by
    intro j hj
    cases surv with
    | nil => simp [subPts] at hj
    | cons t₀ ts =>
        simp only [subPts, List.tail_cons, List.getElem_map]
        rw [getElem!_pos (t₀ :: ts) (j + 1) (by simpa [subPts] using hj)]
        rfl
  have hbucket_eq : bucketOf subPts kMax = pos := by
    apply Nat.le_antisymm
    · by_cases htop : pos = surv.length - 1
      · rw [htop, ← hsub_len]; exact bucketOf_le subPts kMax
      · have hpos_lt : pos < subPts.length := by omega
        have hlt_surv : surv[pos] < surv[pos + 1] :=
          pairwise_lt_getElem hsurv hpos (by omega) (by omega)
        have hsurv1_le : surv[pos + 1] ≤ pts.length := hbd _ (List.getElem_mem _)
        have hgt_pts : kMax < pts[surv[pos + 1] - 1] :=
          (bucketOf_le_iff hpts (by omega : surv[pos + 1] - 1 < pts.length) (kMax := kMax)).mp
            (by rw [← heq]; omega)
        apply (bucketOf_le_iff hsub_pw hpos_lt).mpr
        rw [hget_sub pos hpos_lt, getElem!_pos surv (pos + 1) (by omega),
          getElem!_pos pts (surv[pos + 1] - 1) (by omega)]
        exact hgt_pts
    · cases pos with
      | zero => exact Nat.zero_le _
      | succ j =>
          have hj_lt : j < subPts.length := by omega
          have hsurv_le : surv[j + 1] ≤ pts.length := hbd _ (List.getElem_mem _)
          have hsurv_pos : 1 ≤ surv[j + 1] := by
            have h0lt : surv[0] < surv[j + 1] :=
              pairwise_lt_getElem hsurv (by omega : 0 < surv.length) (by omega : j + 1 < surv.length)
                (Nat.zero_lt_succ j)
            omega
          have hle_pts : pts[surv[j + 1] - 1] ≤ kMax :=
            (succ_le_bucketOf_iff hpts (by omega : surv[j + 1] - 1 < pts.length) (kMax := kMax)).mp
              (by rw [← heq]; omega)
          apply (succ_le_bucketOf_iff hsub_pw hj_lt).mpr
          rw [hget_sub j hj_lt, getElem!_pos surv (j + 1) (by omega),
            getElem!_pos pts (surv[j + 1] - 1) (by omega)]
          exact hle_pts
  change surv[bucketOf subPts kMax]! = bucketOf pts kMax
  rw [hbucket_eq, getElem!_pos surv pos hpos, heq]

/-! ## Section 3: Greedy Query Disjointness and Heavy-Query Pigeonhole -/

/-- Recursive Ogiwara–Watanabe tree-pruning survivor bound `M(k, s)`:
`owBound 0 s = 1` and `owBound (k + 1) s = 4 * (k + 1) * (s + 1) * owBound k s`. -/
def owBound : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, s => 4 * (k + 1) * (s + 1) * owBound k s

/-- `owBound k s` is always strictly positive. -/
theorem owBound_pos (k s : Nat) : 1 ≤ owBound k s := by
  induction k with
  | zero => simp [owBound]
  | succ k ih =>
      simp only [owBound]
      have h1 : 1 ≤ 4 * (k + 1) := by omega
      have h2 : 1 ≤ s + 1 := by omega
      have h12 : 1 ≤ 4 * (k + 1) * (s + 1) := Nat.mul_pos h1 h2
      exact Nat.mul_pos h12 ih

/-- Greedy pairwise query-disjoint extraction over candidate spec indices `U`:
returns `(D, seenQ)` where `D ⊆ U` is strictly increasing, pairwise query-disjoint,
and `seenQ` records all queries seen across `D`. -/
def greedyDisjoint (specs : List QuerySpec) (U : List Nat) : List Nat × List Word :=
  U.foldl (fun st j =>
    let qs := (specs[j]!).qs
    if qs.any (fun q => st.2.contains q) then st
    else (st.1 ++ [j], st.2 ++ qs)) ([], [])

private theorem greedyDisjoint_foldl_props (specs : List QuerySpec)
    (kMaxQ : Nat) (U0 : List Nat) :
    ∀ (U : List Nat) (accD : List Nat) (seenQ : List Word),
      U.Pairwise (· < ·) →
      accD.Pairwise (· < ·) →
      (∀ a ∈ accD, ∀ u ∈ U, a < u) →
      (∀ a ∈ accD, a ∈ U0) →
      (∀ u ∈ U, u ∈ U0) →
      (∀ u ∈ U, (specs[u]!).qs.length ≤ kMaxQ) →
      (∀ a ∈ accD, ∀ q ∈ (specs[a]!).qs, q ∈ seenQ) →
      (∀ a ∈ accD, ∀ b ∈ accD, a ≠ b → ∀ q ∈ (specs[a]!).qs, q ∉ (specs[b]!).qs) →
      seenQ.length ≤ kMaxQ * accD.length →
      let res := U.foldl (fun st j =>
        let qs := (specs[j]!).qs
        if qs.any (fun q => st.2.contains q) then st
        else (st.1 ++ [j], st.2 ++ qs)) (accD, seenQ)
      res.1.Pairwise (· < ·) ∧
      (∀ a ∈ res.1, a ∈ U0) ∧
      (∀ a ∈ res.1, ∀ b ∈ res.1, a ≠ b → ∀ q ∈ (specs[a]!).qs, q ∉ (specs[b]!).qs) ∧
      res.2.length ≤ kMaxQ * res.1.length ∧
      (∀ q ∈ seenQ, q ∈ res.2) ∧
      ((∀ u ∈ U, (specs[u]!).qs ≠ []) →
        ∀ u ∈ U, ∃ q ∈ res.2, q ∈ (specs[u]!).qs) := by
  intro U
  induction U with
  | nil =>
      intro accD seenQ _ hacc_pw _ hacc_mem _ _ _ hdisj hseen
      exact ⟨hacc_pw, hacc_mem, hdisj, hseen, fun _ hq => hq, fun _ u hu => by simp at hu⟩
  | cons j js ih =>
      intro accD seenQ hU_pw hacc_pw hlt hacc_mem hU_mem hqlen hacc_seen hdisj hseen
      have hU_pc := List.pairwise_cons.mp hU_pw
      have hj_mem : j ∈ U0 := hU_mem j (by simp)
      have hjs_mem : ∀ u ∈ js, u ∈ U0 := fun u hu => hU_mem u (by simp [hu])
      have hjs_qlen : ∀ u ∈ js, (specs[u]!).qs.length ≤ kMaxQ :=
        fun u hu => hqlen u (by simp [hu])
      have hj_qlen : (specs[j]!).qs.length ≤ kMaxQ := hqlen j (by simp)
      simp only [List.foldl_cons]
      by_cases hany : (specs[j]!).qs.any (fun q => seenQ.contains q) = true
      · simp only [hany, ↓reduceIte]
        have hlt' : ∀ a ∈ accD, ∀ u ∈ js, a < u :=
          fun a ha u hu => hlt a ha u (by simp [hu])
        have hih := ih accD seenQ hU_pc.2 hacc_pw hlt' hacc_mem hjs_mem hjs_qlen
          hacc_seen hdisj hseen
        rcases hih with ⟨hpw, hmem, hd, hlen, hsub, hcov⟩
        refine ⟨hpw, hmem, hd, hlen, hsub, ?_⟩
        intro hne u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · obtain ⟨q, hq_qs, hq_seen⟩ := List.any_eq_true.mp hany
          exact ⟨q, hsub q (by simpa using hq_seen), hq_qs⟩
        · exact hcov (fun v hv => hne v (by simp [hv])) u hu'
      · have hany_f : (specs[j]!).qs.any (fun q => seenQ.contains q) = false :=
          Bool.eq_false_iff.mpr hany
        rw [ite_eq_right_iff.mpr (fun hc => by rw [hany_f] at hc; contradiction)]
        have hnot_in_seen : ∀ q ∈ (specs[j]!).qs, q ∉ seenQ := by
          intro q hq hqs
          have : (specs[j]!).qs.any (fun q => seenQ.contains q) = true :=
            List.any_eq_true.mpr ⟨q, hq, by simpa using hqs⟩
          rw [hany_f] at this
          simp at this
        have hacc_pw' : (accD ++ [j]).Pairwise (· < ·) := by
          rw [List.pairwise_append]
          refine ⟨hacc_pw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          have hb_eq : b = j := List.mem_singleton.mp hb
          rw [hb_eq]
          exact hlt a ha j (by simp)
        have hlt' : ∀ a ∈ accD ++ [j], ∀ u ∈ js, a < u := by
          intro a ha u hu
          rcases List.mem_append.mp ha with ha' | ha'
          · exact hlt a ha' u (by simp [hu])
          · have ha_eq : a = j := List.mem_singleton.mp ha'
            rw [ha_eq]
            exact hU_pc.1 u hu
        have hacc_mem' : ∀ a ∈ accD ++ [j], a ∈ U0 := by
          intro a ha
          rcases List.mem_append.mp ha with ha' | ha'
          · exact hacc_mem a ha'
          · have ha_eq : a = j := List.mem_singleton.mp ha'
            rw [ha_eq]
            exact hj_mem
        have hacc_seen' : ∀ a ∈ accD ++ [j], ∀ q ∈ (specs[a]!).qs, q ∈ seenQ ++ (specs[j]!).qs := by
          intro a ha q hq
          rcases List.mem_append.mp ha with ha' | ha'
          · exact List.mem_append_left _ (hacc_seen a ha' q hq)
          · have ha_eq : a = j := List.mem_singleton.mp ha'
            rw [ha_eq] at hq
            exact List.mem_append_right _ hq
        have hdisj' : ∀ a ∈ accD ++ [j], ∀ b ∈ accD ++ [j],
            a ≠ b → ∀ q ∈ (specs[a]!).qs, q ∉ (specs[b]!).qs := by
          intro a ha b hb hne q hqa hqb
          rcases List.mem_append.mp ha with ha' | ha' <;>
          rcases List.mem_append.mp hb with hb' | hb'
          · exact hdisj a ha' b hb' hne q hqa hqb
          · have hb_eq : b = j := List.mem_singleton.mp hb'
            rw [hb_eq] at hqb
            exact hnot_in_seen q hqb (hacc_seen a ha' q hqa)
          · have ha_eq : a = j := List.mem_singleton.mp ha'
            rw [ha_eq] at hqa
            exact hnot_in_seen q hqa (hacc_seen b hb' q hqb)
          · have ha_eq : a = j := List.mem_singleton.mp ha'
            have hb_eq : b = j := List.mem_singleton.mp hb'
            exact hne (ha_eq.trans hb_eq.symm)
        have hseen' : (seenQ ++ (specs[j]!).qs).length ≤ kMaxQ * (accD ++ [j]).length := by
          rw [List.length_append, List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]
          omega
        have hih := ih (accD ++ [j]) (seenQ ++ (specs[j]!).qs) hU_pc.2 hacc_pw' hlt'
          hacc_mem' hjs_mem hjs_qlen hacc_seen' hdisj' hseen'
        rcases hih with ⟨hpw, hmem, hd, hlen, hsub, hcov⟩
        refine ⟨hpw, hmem, hd, hlen, fun q hq => hsub q (List.mem_append_left _ hq), ?_⟩
        intro hne u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · have hq_ne : (specs[u]!).qs ≠ [] := hne u (by simp)
          let q0 := (specs[u]!).qs.head hq_ne
          have hq0_qs : q0 ∈ (specs[u]!).qs := List.head_mem hq_ne
          exact ⟨q0, hsub q0 (List.mem_append_right _ hq0_qs), hq0_qs⟩
        · exact hcov (fun v hv => hne v (by simp [hv])) u hu'

/-- Consolidated specification for `greedyDisjoint`. -/
theorem greedyDisjoint_spec {specs : List QuerySpec} {U : List Nat} {kMaxQ : Nat}
    (hU : U.Pairwise (· < ·)) (hqlen : ∀ u ∈ U, (specs[u]!).qs.length ≤ kMaxQ) :
    let res := greedyDisjoint specs U
    res.1.Pairwise (· < ·) ∧
    (∀ a ∈ res.1, a ∈ U) ∧
    (∀ a ∈ res.1, ∀ b ∈ res.1, a ≠ b → ∀ q ∈ (specs[a]!).qs, q ∉ (specs[b]!).qs) ∧
    res.2.length ≤ kMaxQ * res.1.length ∧
    ((∀ u ∈ U, (specs[u]!).qs ≠ []) →
      ∀ u ∈ U, ∃ q ∈ res.2, q ∈ (specs[u]!).qs) := by
  have h := greedyDisjoint_foldl_props specs kMaxQ U U [] [] hU List.Pairwise.nil
    (fun _ ha => by simp at ha) (fun _ ha => by simp at ha) (fun _ hu => hu) hqlen
    (fun _ ha => by simp at ha) (fun _ ha => by simp at ha) (by simp)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- Under `SparseWitness S cs ks`, if `D` is duplicate-free, pairwise query-disjoint,
bounded by `qLenMax`, and has `cs * (qLenMax + 1) ^ ks + 1 ≤ D.length`, then at least
one `j ∈ D` has all queries evaluating to `false` under `S`, forcing
`specs[j]!.eval S = specs[j]!.tt.headD false`. -/
theorem sparse_disjoint_all_false {specs : List QuerySpec} {D : List Nat}
    {S : Word → Bool} {cs ks qLenMax : Nat}
    (hS : SparseWitness S cs ks)
    (hD_nodup : D.Nodup)
    (hD_valid : ∀ j ∈ D, (specs[j]!).valid ∧ ∀ q ∈ (specs[j]!).qs, q.length ≤ qLenMax)
    (hdisj : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ∀ q ∈ (specs[a]!).qs, q ∉ (specs[b]!).qs)
    (hbig : cs * (qLenMax + 1) ^ ks + 1 ≤ D.length) :
    ∃ j ∈ D, (specs[j]!).eval S = (specs[j]!).tt.headD false := by
  by_contra hnone
  have hactive : ∀ j ∈ D, ∃ q ∈ (specs[j]!).qs, S q = true := by
    intro j hj
    by_contra hall_f
    have hq_false : ∀ q ∈ (specs[j]!).qs, S q = false := by
      intro q hq
      cases hSq : S q
      · rfl
      · exact False.elim (hall_f ⟨q, hq, hSq⟩)
    exact hnone ⟨j, hj, evalTT_eq_headD_of_all_false _ _ S (hD_valid j hj).1 hq_false⟩
  let actQs : List Word := D.filterMap fun j => (specs[j]!).qs.find? S
  have hact_len : actQs.length = D.length := by
    clear hnone hbig hS hdisj hD_valid hD_nodup
    induction D with
    | nil => simp [actQs]
    | cons j js ih =>
        obtain ⟨q0, hq0, hSq0⟩ := hactive j (by simp)
        have hfind : ∃ q, (specs[j]!).qs.find? S = some q := by
          cases hf : (specs[j]!).qs.find? S with
          | none =>
              have := List.find?_eq_none.mp hf q0 hq0
              simp [hSq0] at this
          | some q => exact ⟨q, rfl⟩
        rcases hfind with ⟨q, hq⟩
        have hih := ih (fun u hu => hactive u (by simp [hu]))
        simp only [actQs, List.filterMap_cons, hq, List.length_cons]
        dsimp only [actQs] at hih
        omega
  have hact_nodup : actQs.Nodup := by
    clear hnone hbig hS hact_len hactive hD_valid
    induction D with
    | nil => simp [actQs]
    | cons j js ih =>
        have hpc := List.nodup_cons.mp hD_nodup
        have hih := ih hpc.2
          (fun a ha b hb hab q hqa => hdisj a (by simp [ha]) b (by simp [hb]) hab q hqa)
        simp only [actQs, List.filterMap_cons]
        cases hf : (specs[j]!).qs.find? S with
        | none => exact hih
        | some q =>
            rw [List.nodup_cons]
            refine ⟨?_, hih⟩
            intro hmem
            rcases List.mem_filterMap.mp hmem with ⟨j', hj', hfj'⟩
            have hne : j ≠ j' := fun heq => hpc.1 (heq ▸ hj')
            have hq1 : q ∈ (specs[j]!).qs := List.mem_of_find?_eq_some hf
            have hq2 : q ∈ (specs[j']!).qs := List.mem_of_find?_eq_some hfj'
            exact hdisj j (by simp) j' (by simp [hj']) hne q hq1 hq2
  have hact_mem : ∀ q ∈ actQs, q.length ≤ qLenMax ∧ S q = true := by
    intro q hq
    rcases List.mem_filterMap.mp hq with ⟨j, hj, hfj⟩
    have hq_mem : q ∈ (specs[j]!).qs := List.mem_of_find?_eq_some hfj
    have hSq : S q = true := List.find?_some hfj
    exact ⟨(hD_valid j hj).2 q hq_mem, hSq⟩
  have hle_census := sparseWitness_nodup_length_le hS hact_nodup hact_mem
  omega

private theorem sum_map_lt_of_all_lt {α : Type} (f : α → Nat) (t : Nat) :
    ∀ (L : List α), L ≠ [] → (∀ x ∈ L, f x < t) →
      (L.map f).sum < t * L.length
  | [], hne, _ => False.elim (hne rfl)
  | [x], _, hall => by
      have hx := hall x (by simp)
      simpa using hx
  | x :: y :: rest, _, hall => by
      have hx := hall x (by simp)
      have hih := sum_map_lt_of_all_lt f t (y :: rest) (by simp)
        (fun z hz => hall z (by simp [hz]))
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hih ⊢
      rw [Nat.mul_add, Nat.mul_one]
      omega

private theorem filter_length_le_sum_seen (specs : List QuerySpec) (seenQ : List Word) :
    ∀ U : List Nat,
      (∀ j ∈ U, ∃ q ∈ seenQ, q ∈ (specs[j]!).qs) →
      U.length ≤ (seenQ.map fun q =>
        (U.filter fun j => (specs[j]!).qs.contains q).length).sum
  | [], _ => by simp
  | j :: js, hcov => by
      obtain ⟨q0, hq0_seen, hq0_qs⟩ := hcov j (by simp)
      have hih := filter_length_le_sum_seen specs seenQ js
        (fun u hu => hcov u (by simp [hu]))
      have hpoint : ∀ q ∈ seenQ,
          (js.filter fun u => (specs[u]!).qs.contains q).length ≤
          ((j :: js).filter fun u => (specs[u]!).qs.contains q).length := by
        intro q _
        simp only [List.filter_cons]
        split <;> simp
      have hstrict :
          (js.filter fun u => (specs[u]!).qs.contains q0).length + 1 =
          ((j :: js).filter fun u => (specs[u]!).qs.contains q0).length := by
        simp only [List.filter_cons]
        have hc : (specs[j]!).qs.contains q0 = true := by simpa using hq0_qs
        simp only [hc, ↓reduceIte, List.length_cons]
      have hsum_step :
          (seenQ.map fun q => (js.filter fun u => (specs[u]!).qs.contains q).length).sum + 1 ≤
          (seenQ.map fun q => ((j :: js).filter fun u => (specs[u]!).qs.contains q).length).sum := by
        clear hih hcov hq0_qs
        induction seenQ with
        | nil => simp at hq0_seen
        | cons a as iha =>
            simp only [List.map_cons, List.sum_cons]
            by_cases ha : q0 = a
            · subst ha
              have htail :
                  (as.map fun q => (js.filter fun u => (specs[u]!).qs.contains q).length).sum ≤
                  (as.map fun q =>
                    ((j :: js).filter fun u => (specs[u]!).qs.contains q).length).sum := by
                apply List.sum_le_sum
                intro q hq
                exact hpoint q (by simp [hq])
              omega
            · rcases List.mem_cons.mp hq0_seen with rfl | hq0_as
              · exact False.elim (ha rfl)
              · have h1 := hpoint a (by simp)
                have h2 := iha hq0_as (fun q hq => hpoint q (by simp [hq]))
                omega
      simp only [List.length_cons]
      omega

/-- Choice-free heavy-query pigeonhole principle: if every `j ∈ U` uses at least one query
from `seenQ ≠ []` and `thr * seenQ.length ≤ U.length`, then `seenQ.find?` finds a heavy query
hitting at least `thr` indices in `U`. -/
theorem heavy_query_pigeonhole {specs : List QuerySpec} {U : List Nat}
    {seenQ : List Word} {thr : Nat}
    (hne : seenQ ≠ [])
    (hcov : ∀ j ∈ U, ∃ q ∈ seenQ, q ∈ (specs[j]!).qs)
    (hsize : thr * seenQ.length ≤ U.length) :
    ∃ qStar ∈ seenQ, thr ≤ (U.filter fun j => (specs[j]!).qs.contains qStar).length := by
  by_contra hnone
  have hall_lt : ∀ q ∈ seenQ, (U.filter fun j => (specs[j]!).qs.contains q).length < thr := by
    intro q hq
    by_contra hge
    exact hnone ⟨q, hq, Nat.le_of_not_lt hge⟩
  have hlt := sum_map_lt_of_all_lt
    (fun q => (U.filter fun j => (specs[j]!).qs.contains q).length) thr seenQ hne hall_lt
  have hge := filter_length_le_sum_seen specs seenQ U hcov
  omega

/-! ## Section 4: The Recursive Tree-Pruning Engine -/

/-- Structural invariants of a `QuerySpec` list at recursion level `k` and query length bound
`qLenMax`. -/
def SpecsWF (specs : List QuerySpec) (k qLenMax : Nat) : Prop :=
  ∀ sp ∈ specs, sp.valid ∧ sp.qs.length ≤ k ∧ ∀ q ∈ sp.qs, q.length ≤ qLenMax

/-- Oracle alignment between strictly increasing boundary points `pts` and `specs` relative
to maximum witness `kMax`. -/
def OracleAligned (pts : List Nat) (specs : List QuerySpec)
    (kMax : Nat) (S : Word → Bool) : Prop :=
  pts.length = specs.length ∧ pts.Pairwise (· < ·) ∧
  ∀ j, (hj : j < specs.length) →
    (specs[j]).eval S = decide (pts[j]! ≤ kMax)

private theorem range_pairwise_lt : ∀ n : Nat, (List.range n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
      rw [List.range_succ, List.pairwise_append]
      refine ⟨range_pairwise_lt n, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rcases List.mem_singleton.mp hb with rfl
      exact List.mem_range.mp ha

private theorem exists_not_mem_of_length_lt {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.length < l₁.length → ∃ x ∈ l₁, x ∉ l₂
  | [], _, _, hlt => by simp at hlt
  | x :: xs, l₂, hn, hlt => by
      by_cases hx : x ∈ l₂
      · have hpc := List.nodup_cons.mp hn
        have hpos : 0 < l₂.length := List.length_pos_of_mem hx
        have hlen : (l₂.erase x).length < xs.length := by
          have heq := List.length_erase_of_mem hx
          simp only [List.length_cons] at hlt
          omega
        obtain ⟨y, hy_xs, hy_not⟩ := exists_not_mem_of_length_lt hpc.2 hlen
        have hne : y ≠ x := fun h => hpc.1 (h ▸ hy_xs)
        have hy_not2 : y ∉ l₂ := by
          intro hmem
          exact hy_not ((List.mem_erase_of_ne hne).mpr hmem)
        exact ⟨y, by simp [hy_xs], hy_not2⟩
      · exact ⟨x, by simp, hx⟩

private theorem filter_range_length_lt (M : Nat) (p : Nat → Bool) {x : Nat}
    (hx : x < M + 1) (hpf : p x = false) :
    ((List.range (M + 1)).filter p).length < M + 1 := by
  have hsub : ((List.range (M + 1)).filter p).Sublist (List.range (M + 1)) :=
    List.filter_sublist
  have hle : ((List.range (M + 1)).filter p).length ≤ M + 1 := by
    simpa [List.length_range] using hsub.length_le
  by_contra hnot
  have heq : ((List.range (M + 1)).filter p).length = M + 1 := by omega
  have hfull := hsub.eq_of_length (by simpa [List.length_range] using heq)
  have hmem : x ∈ (List.range (M + 1)).filter p := by
    rw [hfull]; exact List.mem_range.mpr hx
  have hpt : p x = true := (List.mem_filter.mp hmem).2
  rw [hpf] at hpt
  simp at hpt

/-- Base-case tree pruning at depth `k = 0`: every `QuerySpec` has `qs = []`, so a single
pass resolves `[0 .. specs.length]` to one surviving interval index (`length = 1`). -/
def pruneZero (specs : List QuerySpec) : List Nat :=
  let idxs := (List.range specs.length).filter fun j => (specs[j]!).tt.headD false
  match idxs.getLast? with
  | none => [0]
  | some j => [j + 1]

/-- Correctness and size bound for `pruneZero` (`owBound 0 s = 1`). -/
theorem pruneZero_spec (s : Nat) {specs : List QuerySpec} {qLenMax : Nat}
    (hwf : SpecsWF specs 0 qLenMax) :
    let surv := pruneZero specs
    surv.Pairwise (· < ·) ∧ (∀ t ∈ surv, t ≤ specs.length) ∧ surv.length ≤ owBound 0 s ∧
    (∀ {pts : List Nat} {kMax : Nat} {S : Word → Bool},
      OracleAligned pts specs kMax S → bucketOf pts kMax ∈ surv) := by
  let idxs := (List.range specs.length).filter fun j => (specs[j]!).tt.headD false
  have hidxs_mem : ∀ j ∈ idxs, j < specs.length ∧ (specs[j]!).tt.headD false = true := by
    intro j hj
    have hf := List.mem_filter.mp hj
    exact ⟨List.mem_range.mp hf.1, hf.2⟩
  cases hlast : idxs.getLast? with
  | none =>
      have hnil : idxs = [] := List.getLast?_eq_none_iff.mp hlast
      have hres : pruneZero specs = [0] := by
        dsimp only [pruneZero]
        change (match idxs.getLast? with | none => [0] | some j => [j + 1]) = [0]
        rw [hlast]
      rw [hres]
      refine ⟨List.pairwise_singleton _ _, fun t ht => by
        simp only [List.mem_singleton] at ht; subst ht; exact Nat.zero_le _,
        by simp [owBound], ?_⟩
      intro pts kMax S halign
      have hplen : pts.length = specs.length := halign.1
      have hzero : bucketOf pts kMax = 0 := by
        cases hlen : specs.length with
        | zero =>
            have hp0 : pts = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [bucketOf, hp0]
        | succ m =>
            have h0_lt : 0 < specs.length := by omega
            have h0_pts : 0 < pts.length := by omega
            have hqs0 : specs[0].qs = [] := by
              have hlen0 := (hwf specs[0] (List.getElem_mem _)).2.1
              exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen0)
            have heval0 : specs[0].eval S = specs[0].tt.headD false := by
              simp [QuerySpec.eval, evalTT, hqs0]
            have hhead0 : specs[0].tt.headD false = false := by
              by_contra ht
              have h0_in : 0 ∈ idxs := by
                simp only [idxs, List.mem_filter, List.mem_range, h0_lt, true_and]
                cases hb : (specs[0]!).tt.headD false
                · rw [getElem!_pos specs 0 h0_lt] at hb; contradiction
                · rfl
              rw [hnil] at h0_in
              simp at h0_in
            have hal := halign.2.2 0 h0_lt
            rw [heval0, hhead0, getElem!_pos pts 0 h0_pts] at hal
            have hk : kMax < pts[0] := by
              by_contra hle
              have hle' : pts[0] ≤ kMax := Nat.le_of_not_lt hle
              simp [hle'] at hal
            exact Nat.eq_zero_of_le_zero ((bucketOf_le_iff halign.2.1 h0_pts).mpr hk)
      simp [hzero]
  | some j =>
      have hj_in : j ∈ idxs := by
        obtain ⟨xs, hxs⟩ := List.getLast?_eq_some_iff.mp hlast
        rw [hxs]; simp
      have hj_lt : j < specs.length := (hidxs_mem j hj_in).1
      have hj_tt : (specs[j]!).tt.headD false = true := (hidxs_mem j hj_in).2
      have hres : pruneZero specs = [j + 1] := by
        dsimp only [pruneZero]
        change (match idxs.getLast? with | none => [0] | some j => [j + 1]) = [j + 1]
        rw [hlast]
      rw [hres]
      refine ⟨List.pairwise_singleton _ _, fun t ht => by
        simp only [List.mem_singleton] at ht; subst ht; omega,
        by simp [owBound], ?_⟩
      intro pts kMax S halign
      have hplen : pts.length = specs.length := halign.1
      have hj_pts : j < pts.length := by omega
      have hqsj : specs[j].qs = [] :=
        List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
          (hwf specs[j] (List.getElem_mem _)).2.1)
      have hevalj : specs[j].eval S = true := by
        simpa [QuerySpec.eval, evalTT, hqsj, getElem!_pos specs j hj_lt] using hj_tt
      have halj := halign.2.2 j hj_lt
      rw [hevalj, getElem!_pos pts j hj_pts] at halj
      have hptsj : pts[j] ≤ kMax := by simpa using halj.symm
      have hlo : j + 1 ≤ bucketOf pts kMax :=
        (succ_le_bucketOf_iff halign.2.1 hj_pts).mpr hptsj
      have hhi : bucketOf pts kMax ≤ j + 1 := by
        by_cases htop : j + 1 = specs.length
        · have := bucketOf_le pts kMax; omega
        · have hj1_lt : j + 1 < specs.length := by omega
          have hj1_pts : j + 1 < pts.length := by omega
          have hj1_not : j + 1 ∉ idxs := by
            intro hmem
            have : ∀ u ∈ idxs, u ≤ j := by
              intro u hu
              have hsub := List.getLast?_eq_some_iff.mp hlast
              rcases hsub with ⟨xs, hxs⟩
              rw [hxs] at hu
              rcases List.mem_append.mp hu with hu' | hu'
              · have hp : idxs.Pairwise (· < ·) :=
                  (range_pairwise_lt specs.length).filter _
                rw [hxs, List.pairwise_append] at hp
                exact Nat.le_of_lt (hp.2.2 u hu' j (by simp))
              · rcases List.mem_singleton.mp hu' with rfl
                exact Nat.le_refl _
            have := this (j + 1) hmem
            omega
          have hhead1 : (specs[j + 1]!).tt.headD false = false := by
            cases hb : (specs[j + 1]!).tt.headD false with
            | false => rfl
            | true =>
                exact False.elim (hj1_not (List.mem_filter.mpr
                  ⟨List.mem_range.mpr hj1_lt, hb⟩))
          have hqs1 : specs[j + 1].qs = [] :=
            List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
              (hwf specs[j + 1] (List.getElem_mem _)).2.1)
          have heval1 : specs[j + 1].eval S = false := by
            simpa [QuerySpec.eval, evalTT, hqs1, getElem!_pos specs (j + 1) hj1_lt] using hhead1
          have hal1 := halign.2.2 (j + 1) hj1_lt
          rw [heval1, getElem!_pos pts (j + 1) hj1_pts] at hal1
          have hk1 : kMax < pts[j + 1] := by
            by_contra hle
            have hle' : pts[j + 1] ≤ kMax := Nat.le_of_not_lt hle
            simp [hle'] at hal1
          exact (bucketOf_le_iff halign.2.1 hj1_pts).mpr hk1
      have hbe : bucketOf pts kMax = j + 1 := Nat.le_antisymm hhi hlo
      simp [hbe]

/-- Inner branching body of `owPruneOne`, applying greedy disjoint elimination or
splitting on a heavy query at depth `k + 1`. -/
def owPruneOneBody (k s : Nat) (recToBound : List QuerySpec → List Nat)
    (specs : List QuerySpec) (U : List Nat) (headVal : Bool) : List Nat :=
  let m := specs.length
  let res := greedyDisjoint specs U
  let D := res.1
  let seenQ := res.2
  if s + 1 ≤ D.length then
    if headVal then
      (List.range (m + 1)).filter fun t => decide (D.head! + 1 ≤ t)
    else
      (List.range (m + 1)).filter fun t => decide (t ≤ D.getLast!)
  else
    let thr := 2 * owBound k s
    match seenQ.find? fun q =>
        decide (thr ≤ (U.filter fun j => (specs[j]!).qs.contains q).length) with
    | none => List.range (m + 1)
    | some qStar =>
        let B := (U.filter fun j => (specs[j]!).qs.contains qStar).take thr
        let survF := recToBound (B.map fun j => restrictSpec qStar false (specs[j]!))
        let survT := recToBound (B.map fun j => restrictSpec qStar true (specs[j]!))
        let survM := survF ++ survT
        (List.range (m + 1)).filter fun t => survM.contains (macroOf B t)

/-- One elimination round reducing `specs.length + 1 ≥ owBound (k + 1) s + 1` candidate
intervals by at least one candidate interval, given recursive level-`k` solver `recToBound`. -/
def owPruneOne (k s : Nat) (recToBound : List QuerySpec → List Nat)
    (specs : List QuerySpec) : List Nat :=
  let m := specs.length
  match (List.range m).find? fun j => (specs[j]!).qs.isEmpty with
  | some j =>
      if (specs[j]!).tt.headD false then
        (List.range (m + 1)).filter fun t => decide (j + 1 ≤ t)
      else
        (List.range (m + 1)).filter fun t => decide (t ≤ j)
  | none =>
      let U1 := (List.range m).filter fun j => (specs[j]!).tt.headD false
      let U0 := (List.range m).filter fun j => !(specs[j]!).tt.headD false
      let headVal := decide (U0.length ≤ U1.length)
      let U := if headVal then U1 else U0
      owPruneOneBody k s recToBound specs U headVal

private theorem owPruneOneBody_spec {k s qLenMax : Nat}
    {recToBound : List QuerySpec → List Nat} {S : Word → Bool} {cs ks : Nat}
    (hS : SparseWitness S cs ks) (hs : cs * (qLenMax + 1) ^ ks ≤ s)
    (hrec : ∀ specs' : List QuerySpec, SpecsWF specs' k qLenMax →
      let surv' := recToBound specs'
      surv'.Pairwise (· < ·) ∧ (∀ t ∈ surv', t ≤ specs'.length) ∧ surv'.length ≤ owBound k s ∧
      (∀ {pts' : List Nat} {kMax : Nat},
        OracleAligned pts' specs' kMax S → bucketOf pts' kMax ∈ surv'))
    {specs : List QuerySpec} (hwf : SpecsWF specs (k + 1) qLenMax)
    (hbig : owBound (k + 1) s ≤ specs.length)
    {U : List Nat} {headVal : Bool}
    (hU_len : specs.length ≤ 2 * U.length) (hU_pw : U.Pairwise (· < ·))
    (hU_mem : ∀ j ∈ U, j < specs.length ∧ (specs[j]!).tt.headD false = headVal)
    (hU_ne_qs : ∀ j ∈ U, (specs[j]!).qs ≠ []) :
    let surv := owPruneOneBody k s recToBound specs U headVal
    surv.Pairwise (· < ·) ∧ (∀ t ∈ surv, t ≤ specs.length) ∧ surv.length < specs.length + 1 ∧
    (∀ {pts : List Nat} {kMax : Nat},
      OracleAligned pts specs kMax S → bucketOf pts kMax ∈ surv) := by
  let m := specs.length
  have hrange_pw : (List.range (m + 1)).Pairwise (· < ·) := range_pairwise_lt (m + 1)
  have hU_qlen : ∀ j ∈ U, (specs[j]!).qs.length ≤ k + 1 := fun j hj => by
    have hjlt := (hU_mem j hj).1
    rw [getElem!_pos specs j hjlt]
    exact (hwf specs[j] (List.getElem_mem _)).2.1
  have hgd := greedyDisjoint_spec hU_pw hU_qlen
  let res := greedyDisjoint specs U
  let D := res.1
  let seenQ := res.2
  have hD_pw : D.Pairwise (· < ·) := hgd.1
  have hD_nodup : D.Nodup := hD_pw.imp Nat.ne_of_lt
  have hD_mem_U : ∀ j ∈ D, j ∈ U := hgd.2.1
  have hD_valid : ∀ j ∈ D, (specs[j]!).valid ∧ ∀ q ∈ (specs[j]!).qs, q.length ≤ qLenMax := by
    intro j hj
    have hjlt := (hU_mem j (hD_mem_U j hj)).1
    rw [getElem!_pos specs j hjlt]
    have hsp := hwf specs[j] (List.getElem_mem _)
    exact ⟨hsp.1, hsp.2.2⟩
  dsimp only [owPruneOneBody]
  by_cases hD_big : s + 1 ≤ D.length
  · have hD_ne : D ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hgetLast_eq : ∀ {L : List Nat} (hne : L ≠ []), L.getLast! = L.getLast hne := by
      intro L hne; cases L with
      | nil => exact False.elim (hne rfl)
      | cons _ _ => rfl
    have hlast_in_D : D.getLast! ∈ D := by
      rw [hgetLast_eq hD_ne]
      exact List.getLast_mem hD_ne
    obtain ⟨jStar, hjStar_D, hjStar_eval⟩ := sparse_disjoint_all_false hS hD_nodup hD_valid
      hgd.2.2.1 (by omega)
    have hjStar_U : jStar ∈ U := hD_mem_U jStar hjStar_D
    have hjStar_lt : jStar < m := (hU_mem jStar hjStar_U).1
    have hjStar_head : (specs[jStar]!).tt.headD false = headVal := (hU_mem jStar hjStar_U).2
    have hD_bounds : D.head! ≤ jStar ∧ jStar ≤ D.getLast! := by
      constructor
      · cases hD_eq : D with
        | nil => contradiction
        | cons d ds =>
            rw [hD_eq] at hD_pw hjStar_D
            rcases List.mem_cons.mp hjStar_D with rfl | hj'
            · simp
            · have := (List.pairwise_cons.mp hD_pw).1 jStar hj'
              change d ≤ jStar
              omega
      · rcases List.mem_iff_getElem.mp hjStar_D with ⟨idx, hidx, rfl⟩
        have hgetLast : D.getLast! = D[D.length - 1] := by
          rw [hgetLast_eq hD_ne, List.getLast_eq_getElem]
        rw [hgetLast]
        exact pairwise_lt_le_iff hD_pw hidx (by omega) |>.mpr (by omega)
    rw [ite_eq_left_iff.mpr (fun h => False.elim (h hD_big))]
    cases hhv : headVal
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlast_lt : D.getLast! < m := (hU_mem D.getLast! (hD_mem_U _ hlast_in_D)).1
      refine ⟨hrange_pw.filter _, fun t ht => by
        have := List.mem_range.mp (List.mem_filter.mp ht).1; omega,
        filter_range_length_lt m (fun t => decide (t ≤ D.getLast!))
          (Nat.lt_succ_self m) (decide_eq_false (by omega : ¬m ≤ D.getLast!)), ?_⟩
      intro pts kMax halign
      have hplen := halign.1
      have hj_pts : jStar < pts.length := by omega
      have halj := halign.2.2 jStar hjStar_lt
      rw [← getElem!_pos specs jStar hjStar_lt, hjStar_eval, hjStar_head, hhv,
        getElem!_pos pts jStar hj_pts] at halj
      have hk_lt : kMax < pts[jStar] := by
        by_contra hle
        have hle' : pts[jStar] ≤ kMax := Nat.le_of_not_lt hle
        simp [hle'] at halj
      have hle_b := (bucketOf_le_iff halign.2.1 hj_pts).mpr hk_lt
      have hle_D : bucketOf pts kMax ≤ D.getLast! := Nat.le_trans hle_b hD_bounds.2
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (by have := bucketOf_le pts kMax; omega),
        decide_eq_true hle_D⟩
    · simp only [↓reduceIte]
      refine ⟨hrange_pw.filter _, fun t ht => by
        have := List.mem_range.mp (List.mem_filter.mp ht).1; omega,
        filter_range_length_lt m (fun t => decide (D.head! + 1 ≤ t))
          (Nat.zero_lt_succ m) (by simp), ?_⟩
      intro pts kMax halign
      have hplen := halign.1
      have hj_pts : jStar < pts.length := by omega
      have halj := halign.2.2 jStar hjStar_lt
      rw [← getElem!_pos specs jStar hjStar_lt, hjStar_eval, hjStar_head, hhv,
        getElem!_pos pts jStar hj_pts] at halj
      have hpts_le : pts[jStar] ≤ kMax := by simpa using halj.symm
      have hle_b := (succ_le_bucketOf_iff halign.2.1 hj_pts).mpr hpts_le
      have hle_D : D.head! + 1 ≤ bucketOf pts kMax :=
        Nat.le_trans (Nat.succ_le_succ hD_bounds.1) hle_b
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (by have := bucketOf_le pts kMax; omega),
        decide_eq_true hle_D⟩
  · have hD_le : D.length ≤ s := Nat.le_of_not_lt (by omega)
    have hseen_le : seenQ.length ≤ (k + 1) * s :=
      Nat.le_trans hgd.2.2.2.1 (Nat.mul_le_mul_left (k + 1) hD_le)
    have hbow_pos : 1 ≤ owBound k s := owBound_pos k s
    have hU_big : 2 * (k + 1) * (s + 1) * owBound k s ≤ U.length := by
      have hm_big : 4 * (k + 1) * (s + 1) * owBound k s ≤ m := by
        simpa [owBound, m] using hbig
      have h4 : 2 * (2 * (k + 1) * (s + 1) * owBound k s) =
          4 * (k + 1) * (s + 1) * owBound k s := by ring
      omega
    have hU_pos : 0 < U.length := by
      have h1 : 1 ≤ 2 * (k + 1) * (s + 1) * owBound k s := by
        have ha : 1 ≤ 2 * (k + 1) := by omega
        have hb : 1 ≤ s + 1 := by omega
        exact Nat.mul_pos (Nat.mul_pos ha hb) hbow_pos
      omega
    have hU_ne : U ≠ [] := List.ne_nil_of_length_pos hU_pos
    have hseen_ne : seenQ ≠ [] := by
      obtain ⟨j0, hj0⟩ := List.exists_mem_of_ne_nil U hU_ne
      obtain ⟨q0, hq0_seen, _⟩ := hgd.2.2.2.2 hU_ne_qs j0 hj0
      exact List.ne_nil_of_mem hq0_seen
    let thr := 2 * owBound k s
    have hthr_mul : thr * seenQ.length ≤ U.length := by
      have h1 : thr * seenQ.length ≤ thr * ((k + 1) * s) :=
        Nat.mul_le_mul_left thr hseen_le
      have h2 : thr * ((k + 1) * s) = 2 * (k + 1) * s * owBound k s := by
        dsimp only [thr]; ring
      have h3 : 2 * (k + 1) * s * owBound k s ≤ 2 * (k + 1) * (s + 1) * owBound k s := by
        have hs_le : s ≤ s + 1 := Nat.le_succ s
        have ha := Nat.mul_le_mul_left (2 * (k + 1)) hs_le
        exact Nat.mul_le_mul_right (owBound k s) ha
      exact Nat.le_trans h1 (Nat.le_trans (by rw [h2]; exact h3) hU_big)
    obtain ⟨qHex, hqHex_seen, hqHex_cnt⟩ := heavy_query_pigeonhole hseen_ne
      (hgd.2.2.2.2 hU_ne_qs) hthr_mul
    have hfindQ : ∃ qStar ∈ seenQ,
        seenQ.find? (fun q => decide (thr ≤ (U.filter fun j => (specs[j]!).qs.contains q).length)) =
          some qStar := by
      cases hf : seenQ.find? (fun q =>
          decide (thr ≤ (U.filter fun j => (specs[j]!).qs.contains q).length)) with
      | none =>
          have hbad := List.find?_eq_none.mp hf qHex hqHex_seen
          simp only [decide_eq_true_eq] at hbad
          have hbad' : ¬thr ≤ (U.filter fun j => (specs[j]!).qs.contains qHex).length := by
            simpa only [← List.contains_iff_mem] using hbad
          exact False.elim (hbad' hqHex_cnt)
      | some qStar => exact ⟨qStar, List.mem_of_find?_eq_some hf, rfl⟩
    rcases hfindQ with ⟨qStar, _, hqStar_find⟩
    have hqStar_cnt : thr ≤ (U.filter fun j => (specs[j]!).qs.contains qStar).length := by
      have := (List.find?_eq_some_iff_append.mp hqStar_find).1
      have : decide (thr ≤ (U.filter fun j => (specs[j]!).qs.contains qStar).length) = true := by
        simpa using this
      exact of_decide_eq_true this
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hD_big h))]
    rw [show (seenQ.find? fun q =>
        decide (thr ≤ (U.filter fun j => (specs[j]!).qs.contains q).length)) = some qStar from hqStar_find]
    dsimp only
    let Uq := U.filter fun j => (specs[j]!).qs.contains qStar
    let B := Uq.take thr
    have hB_len : B.length = thr := by
      rw [List.length_take, Nat.min_eq_left hqStar_cnt]
    have hB_pw : B.Pairwise (· < ·) := (hU_pw.filter _).take
    have hB_mem : ∀ j ∈ B, j < m ∧ qStar ∈ (specs[j]!).qs := by
      intro j hj
      have hj_Uq : j ∈ Uq := List.mem_of_mem_take hj
      have hf := List.mem_filter.mp hj_Uq
      exact ⟨(hU_mem j hf.1).1, by simpa using hf.2⟩
    let specsF := B.map fun j => restrictSpec qStar false (specs[j]!)
    let specsT := B.map fun j => restrictSpec qStar true (specs[j]!)
    have hwf_branch : ∀ b : Bool, SpecsWF (B.map fun j => restrictSpec qStar b (specs[j]!)) k qLenMax := by
      intro b sp hsp
      rcases List.mem_map.mp hsp with ⟨j, hjB, rfl⟩
      have hj_info := hB_mem j hjB
      have hsp_wf := hwf specs[j] (List.getElem_mem _)
      rw [← getElem!_pos specs j hj_info.1] at hsp_wf
      have hlt_q : (restrictQS qStar (specs[j]!).qs).length < (specs[j]!).qs.length :=
        restrictQS_length_lt_of_mem hj_info.2
      refine ⟨restrictSpec_valid qStar b hsp_wf.1, ?_, fun q hq =>
        hsp_wf.2.2 q (restrictQS_mem hq)⟩
      change (restrictQS qStar (specs[j]!).qs).length ≤ k
      have := hsp_wf.2.1
      omega
    have hrecF := hrec specsF (hwf_branch false)
    have hrecT := hrec specsT (hwf_branch true)
    let survF := recToBound specsF
    let survT := recToBound specsT
    let survM := survF ++ survT
    have hsurvM_lt : survM.length < B.length + 1 := by
      have h1 : survF.length ≤ owBound k s := hrecF.2.2.1
      have h2 : survT.length ≤ owBound k s := hrecT.2.2.1
      have hsum : survM.length = survF.length + survT.length := List.length_append
      rw [hB_len]
      dsimp only [thr]
      omega
    obtain ⟨rStar, hrStar_range, hrStar_not⟩ :=
      exists_not_mem_of_length_lt (range_pairwise_lt (B.length + 1) |>.imp Nat.ne_of_lt)
        (by simpa [List.length_range] using hsurvM_lt)
    let tStar := if rStar = 0 then 0 else B[rStar - 1]! + 1
    have htStar_lt : tStar < m + 1 := by
      dsimp only [tStar]
      split
      · exact Nat.zero_lt_succ m
      · have hrStar_le : rStar ≤ B.length := by
          have := List.mem_range.mp hrStar_range; omega
        have hidx : rStar - 1 < B.length := by omega
        have hmem := (hB_mem B[rStar - 1] (List.getElem_mem _)).1
        rw [getElem!_pos B (rStar - 1) hidx]
        omega
    have htStar_macro : macroOf B tStar = rStar := by
      dsimp only [tStar]
      cases rStar with
      | zero => simp [macroOf_zero]
      | succ idx =>
          have hrStar_le : idx + 1 ≤ B.length := by
            have := List.mem_range.mp hrStar_range; omega
          have hidx : idx < B.length := by omega
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, getElem!_pos B idx hidx]
          exact macroOf_succ_getElem hB_pw hidx
    have htStar_drop : survM.contains (macroOf B tStar) = false := by
      rw [htStar_macro]
      by_contra hc
      exact hrStar_not (by simpa using hc)
    refine ⟨hrange_pw.filter _, fun t ht => by
      have := List.mem_range.mp (List.mem_filter.mp ht).1; omega,
      filter_range_length_lt m (fun t => survM.contains (macroOf B t)) htStar_lt htStar_drop,
      ?_⟩
    intro pts kMax halign
    have hplen := halign.1
    let ptsB := B.map fun j => pts[j]!
    have hB_pts_bd : ∀ j ∈ B, j < pts.length := fun j hj => by
      have := (hB_mem j hj).1; omega
    have hptsB_pw : ptsB.Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hB_pw
      have ha_bd := hB_pts_bd a ha
      have hb_bd := hB_pts_bd b hb
      rw [getElem!_pos pts a ha_bd, getElem!_pos pts b hb_bd]
      exact pairwise_lt_getElem halign.2.1 ha_bd hb_bd hab
    have hmem_branch : bucketOf ptsB kMax ∈ survM := by
      cases hSq : S qStar with
      | false =>
          have halignF : OracleAligned ptsB specsF kMax S := by
            refine ⟨by simp [ptsB, specsF], hptsB_pw, fun i hi => ?_⟩
            have hiB : i < B.length := by simpa [specsF] using hi
            have hjlt : B[i] < m := (hB_mem B[i] (List.getElem_mem _)).1
            have hvalid_sp : (specs[B[i]]!).valid := by
              rw [getElem!_pos specs B[i] hjlt]
              exact (hwf specs[B[i]] (List.getElem_mem _)).1
            have heq_sp : specsF[i] = restrictSpec qStar false (specs[B[i]]!) := by
              simp [specsF]
            rw [heq_sp, restrictSpec_eval hvalid_sp hSq, getElem!_pos specs B[i] hjlt]
            have hal := halign.2.2 B[i] hjlt
            have hpt_eq : ptsB[i]! = pts[B[i]]! := by
              rw [getElem!_pos ptsB i (by simpa [ptsB] using hiB)]
              simp [ptsB]
            rw [hpt_eq]
            exact hal
          exact List.mem_append_left _ (hrecF.2.2.2 halignF)
      | true =>
          have halignT : OracleAligned ptsB specsT kMax S := by
            refine ⟨by simp [ptsB, specsT], hptsB_pw, fun i hi => ?_⟩
            have hiB : i < B.length := by simpa [specsT] using hi
            have hjlt : B[i] < m := (hB_mem B[i] (List.getElem_mem _)).1
            have hvalid_sp : (specs[B[i]]!).valid := by
              rw [getElem!_pos specs B[i] hjlt]
              exact (hwf specs[B[i]] (List.getElem_mem _)).1
            have heq_sp : specsT[i] = restrictSpec qStar true (specs[B[i]]!) := by
              simp [specsT]
            rw [heq_sp, restrictSpec_eval hvalid_sp hSq, getElem!_pos specs B[i] hjlt]
            have hal := halign.2.2 B[i] hjlt
            have hpt_eq : ptsB[i]! = pts[B[i]]! := by
              rw [getElem!_pos ptsB i (by simpa [ptsB] using hiB)]
              simp [ptsB]
            rw [hpt_eq]
            exact hal
          exact List.mem_append_right _ (hrecT.2.2.2 halignT)
    have hbucket_eq : bucketOf ptsB kMax = macroOf B (bucketOf pts kMax) :=
      bucketOf_map_eq_macroOf halign.2.1 hB_pts_bd kMax
    rw [hbucket_eq] at hmem_branch
    exact List.mem_filter.mpr
      ⟨List.mem_range.mpr (by have := bucketOf_le pts kMax; omega),
        List.contains_iff_mem.mpr hmem_branch⟩

/-- Correctness and strict length contraction for `owPruneOne` whenever
`owBound (k + 1) s ≤ specs.length`. -/
theorem owPruneOne_spec {k s qLenMax : Nat} {recToBound : List QuerySpec → List Nat}
    {S : Word → Bool} {cs ks : Nat} (hS : SparseWitness S cs ks)
    (hs : cs * (qLenMax + 1) ^ ks ≤ s)
    (hrec : ∀ specs' : List QuerySpec, SpecsWF specs' k qLenMax →
      let surv' := recToBound specs'
      surv'.Pairwise (· < ·) ∧ (∀ t ∈ surv', t ≤ specs'.length) ∧ surv'.length ≤ owBound k s ∧
      (∀ {pts' : List Nat} {kMax : Nat},
        OracleAligned pts' specs' kMax S → bucketOf pts' kMax ∈ surv'))
    {specs : List QuerySpec} (hwf : SpecsWF specs (k + 1) qLenMax)
    (hbig : owBound (k + 1) s ≤ specs.length) :
    let surv := owPruneOne k s recToBound specs
    surv.Pairwise (· < ·) ∧ (∀ t ∈ surv, t ≤ specs.length) ∧ surv.length < specs.length + 1 ∧
    (∀ {pts : List Nat} {kMax : Nat},
      OracleAligned pts specs kMax S → bucketOf pts kMax ∈ surv) := by
  let m := specs.length
  have hrange_pw : (List.range (m + 1)).Pairwise (· < ·) := range_pairwise_lt (m + 1)
  dsimp only [owPruneOne]
  cases hfind0 : (List.range m).find? (fun j => (specs[j]!).qs.isEmpty) with
  | some j =>
      have hj_mem : j ∈ List.range m := List.mem_of_find?_eq_some hfind0
      have hj_lt : j < m := List.mem_range.mp hj_mem
      have hj_empty : (specs[j]!).qs.isEmpty = true := by
        have := (List.find?_eq_some_iff_append.mp hfind0).1
        simpa using this
      have hqsj : specs[j].qs = [] := by
        rw [getElem!_pos specs j hj_lt] at hj_empty
        exact List.isEmpty_iff.mp hj_empty
      have hevalj : specs[j].eval S = (specs[j]!).tt.headD false := by
        simp [QuerySpec.eval, evalTT, hqsj, getElem!_pos specs j hj_lt]
      cases htt : (specs[j]!).tt.headD false
      · simp only [m, hfind0, htt, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hrange_pw.filter _, fun t ht => by
          have := List.mem_range.mp (List.mem_filter.mp ht).1; omega,
          filter_range_length_lt m (fun t => decide (t ≤ j)) (Nat.lt_succ_self m)
            (by simp; omega), ?_⟩
        intro pts kMax halign
        have hplen := halign.1
        have hj_pts : j < pts.length := by omega
        have halj := halign.2.2 j hj_lt
        rw [hevalj, htt, getElem!_pos pts j hj_pts] at halj
        have hk_lt : kMax < pts[j] := by
          by_contra hle
          have hle' : pts[j] ≤ kMax := Nat.le_of_not_lt hle
          simp [hle'] at halj
        have hle_b := (bucketOf_le_iff halign.2.1 hj_pts).mpr hk_lt
        exact List.mem_filter.mpr
          ⟨List.mem_range.mpr (by have := bucketOf_le pts kMax; omega), by simpa using hle_b⟩
      · simp only [m, hfind0, htt, ↓reduceIte]
        refine ⟨hrange_pw.filter _, fun t ht => by
          have := List.mem_range.mp (List.mem_filter.mp ht).1; omega,
          filter_range_length_lt m (fun t => decide (j + 1 ≤ t)) (Nat.zero_lt_succ m)
            (by simp), ?_⟩
        intro pts kMax halign
        have hplen := halign.1
        have hj_pts : j < pts.length := by omega
        have halj := halign.2.2 j hj_lt
        rw [hevalj, htt, getElem!_pos pts j hj_pts] at halj
        have hle_pts : pts[j] ≤ kMax := by simpa using halj.symm
        have hle_b := (succ_le_bucketOf_iff halign.2.1 hj_pts).mpr hle_pts
        exact List.mem_filter.mpr
          ⟨List.mem_range.mpr (by have := bucketOf_le pts kMax; omega), by simpa using hle_b⟩
  | none =>
      have hno_empty : ∀ j < m, (specs[j]!).qs ≠ [] := by
        intro j hj hnil
        have hf := List.find?_eq_none.mp hfind0 j (List.mem_range.mpr hj)
        rw [hnil] at hf
        simp at hf
      let headPred : Nat → Bool := fun j => (specs[j]!).tt.headD false
      let U1 := (List.range m).filter headPred
      let U0 := (List.range m).filter fun j => !headPred j
      let headVal := decide (U0.length ≤ U1.length)
      let U := if headVal then U1 else U0
      have hU_part : U1.length + U0.length = m := by
        have hsum : ∀ L : List Nat,
            (L.filter headPred).length + (L.filter fun j => !headPred j).length = L.length := by
          intro L
          induction L with
          | nil => simp
          | cons a as ih =>
              simp only [List.filter_cons, List.length_cons]
              cases headPred a <;> simp <;> omega
        simpa [U1, U0, List.length_range] using hsum (List.range m)
      have hU_len : m ≤ 2 * U.length := by
        dsimp only [U, headVal]
        by_cases hle : U0.length ≤ U1.length <;> simp [hle] <;> omega
      have hU_pw : U.Pairwise (· < ·) := by
        dsimp only [U]
        split <;> exact (range_pairwise_lt m).filter _
      have hU_mem : ∀ j ∈ U, j < m ∧ (specs[j]!).tt.headD false = headVal := by
        intro j hj
        dsimp only [U] at hj
        by_cases hv : headVal = true
        · have hj1 : j ∈ U1 := by simpa [hv] using hj
          have hf := List.mem_filter.mp hj1
          exact ⟨List.mem_range.mp hf.1, by simpa [hv, headPred] using hf.2⟩
        · have hvf : headVal = false := Bool.eq_false_iff.mpr hv
          have hj0 : j ∈ U0 := by simpa [hvf] using hj
          have hf := List.mem_filter.mp hj0
          have hfalse : headPred j = false := Bool.eq_false_of_not_eq_true (by simpa using hf.2)
          exact ⟨List.mem_range.mp hf.1, by simpa [hvf, headPred] using hfalse⟩
      have hU_ne_qs : ∀ j ∈ U, (specs[j]!).qs ≠ [] := fun j hj => hno_empty j (hU_mem j hj).1
      simpa only [m, hfind0] using
        owPruneOneBody_spec hS hs hrec hwf hbig hU_len hU_pw hU_mem hU_ne_qs

/-- Bounded elimination loop iterating `owPruneOne` up to `fuel` times until
`specs.length < owBound (k + 1) s`. -/
def owPruneLoop (k s : Nat) (recToBound : List QuerySpec → List Nat) :
    Nat → List QuerySpec → List Nat
  | 0, specs => List.range (specs.length + 1)
  | fuel + 1, specs =>
      if specs.length < owBound (k + 1) s then
        List.range (specs.length + 1)
      else
        let surv := owPruneOne k s recToBound specs
        if surv.isEmpty then []
        else
          let subSpecs := surv.tail.map fun t => specs[t - 1]!
          let subSurv := owPruneLoop k s recToBound fuel subSpecs
          subSurv.map fun idx => surv[idx]!

/-- Recursive Ogiwara–Watanabe pruning engine reducing `specs` (`SpecsWF specs k qLenMax`)
to at most `owBound k s` surviving interval indices in `[0 .. specs.length]`. -/
def owPruneToBound : Nat → Nat → List QuerySpec → List Nat
  | 0, _, specs => pruneZero specs
  | k + 1, s, specs =>
      owPruneLoop k s (owPruneToBound k s) specs.length specs

private theorem owPruneLoop_spec {k s qLenMax : Nat} {recToBound : List QuerySpec → List Nat}
    {S : Word → Bool} {cs ks : Nat} (hS : SparseWitness S cs ks)
    (hs : cs * (qLenMax + 1) ^ ks ≤ s)
    (hrec : ∀ specs' : List QuerySpec, SpecsWF specs' k qLenMax →
      let surv' := recToBound specs'
      surv'.Pairwise (· < ·) ∧ (∀ t ∈ surv', t ≤ specs'.length) ∧ surv'.length ≤ owBound k s ∧
      (∀ {pts' : List Nat} {kMax : Nat},
        OracleAligned pts' specs' kMax S → bucketOf pts' kMax ∈ surv')) :
    ∀ (fuel : Nat) (specs : List QuerySpec),
      specs.length ≤ fuel →
      SpecsWF specs (k + 1) qLenMax →
      let res := owPruneLoop k s recToBound fuel specs
      res.Pairwise (· < ·) ∧ (∀ t ∈ res, t ≤ specs.length) ∧
      res.length ≤ owBound (k + 1) s ∧
      (∀ {pts : List Nat} {kMax : Nat},
        OracleAligned pts specs kMax S → bucketOf pts kMax ∈ res)
  | 0, specs, hlen, _ => by
      have h0 : specs.length = 0 := by omega
      have hbow : 1 ≤ owBound (k + 1) s := owBound_pos (k + 1) s
      refine ⟨range_pairwise_lt (specs.length + 1), fun t ht => by
        have := List.mem_range.mp ht; omega,
        by simp [owPruneLoop, List.length_range, h0, hbow], ?_⟩
      intro pts kMax halign
      have := bucketOf_le pts kMax
      have := halign.1
      simp only [owPruneLoop, List.mem_range]
      omega
  | fuel + 1, specs, hlen, hwf => by
      by_cases hlt : specs.length < owBound (k + 1) s
      · refine ⟨by simp [owPruneLoop, hlt, range_pairwise_lt],
          fun t ht => by
            simp only [owPruneLoop, hlt, ↓reduceIte, List.mem_range] at ht
            omega,
          by simp [owPruneLoop, hlt, List.length_range], ?_⟩
        intro pts kMax halign
        have := bucketOf_le pts kMax
        have := halign.1
        simp only [owPruneLoop, hlt, ↓reduceIte, List.mem_range]
        omega
      · have hbig : owBound (k + 1) s ≤ specs.length := Nat.le_of_not_lt hlt
        have hone := owPruneOne_spec hS hs hrec hwf hbig
        let surv := owPruneOne k s recToBound specs
        rcases hone with ⟨hsurv_pw, hsurv_bd, hsurv_lt, hsurv_hit⟩
        by_cases hempty : surv.isEmpty = true
        · have hnil : surv = [] := List.isEmpty_iff.mp hempty
          refine ⟨by simp [owPruneLoop, hlt, surv, hempty],
            fun t ht => by simp [owPruneLoop, hlt, surv, hempty] at ht,
            by simp [owPruneLoop, hlt, surv, hempty], ?_⟩
          intro pts kMax halign
          have hmem := hsurv_hit halign
          rw [show owPruneOne k s recToBound specs = [] from hnil] at hmem
          simp at hmem
        · have hempty_f : surv.isEmpty = false := Bool.eq_false_iff.mpr hempty
          let subSpecs := surv.tail.map fun t => specs[t - 1]!
          have hsurv_pos : 1 ≤ surv.length := by
            cases hsq : surv with
            | nil => simp [hsq] at hempty_f
            | cons _ _ => simp
          have hsub_len : subSpecs.length ≤ fuel := by
            have hsurv_lt' : surv.length < specs.length + 1 := hsurv_lt
            have hsub_eq : subSpecs.length = surv.length - 1 := by simp [subSpecs]
            omega
          have hsurv_tail_bd : ∀ t ∈ surv.tail, 1 ≤ t ∧ t ≤ specs.length := by
            cases hsq : surv with
            | nil => simp [hsq] at hempty_f
            | cons t₀ ts =>
                intro t ht
                change surv.Pairwise (· < ·) at hsurv_pw
                change ∀ x ∈ surv, x ≤ specs.length at hsurv_bd
                rw [hsq] at hsurv_pw hsurv_bd
                have hpc := List.pairwise_cons.mp hsurv_pw
                rw [List.tail_cons] at ht
                exact ⟨by have := hpc.1 t ht; omega, hsurv_bd t (by simp [ht])⟩
          have hsub_wf : SpecsWF subSpecs (k + 1) qLenMax := by
            intro sp hsp
            rcases List.mem_map.mp hsp with ⟨t, ht, rfl⟩
            have ht_bd := hsurv_tail_bd t ht
            rw [getElem!_pos specs (t - 1) (by omega)]
            exact hwf specs[t - 1] (List.getElem_mem _)
          have hih := owPruneLoop_spec hS hs hrec fuel subSpecs hsub_len hsub_wf
          rcases hih with ⟨hsub_pw, hsub_bd, hsub_len_bd, hsub_hit⟩
          let subSurv := owPruneLoop k s recToBound fuel subSpecs
          have hidx_lt : ∀ idx ∈ subSurv, idx < surv.length := by
            intro idx hidx
            have := hsub_bd idx hidx
            have hsl : subSpecs.length = surv.length - 1 := by simp [subSpecs]
            omega
          simp only [owPruneLoop, hlt, ↓reduceIte]
          change (if surv.isEmpty then [] else subSurv.map fun idx => surv[idx]!) |> fun res =>
            res.Pairwise (· < ·) ∧ (∀ t ∈ res, t ≤ specs.length) ∧
            res.length ≤ owBound (k + 1) s ∧
            (∀ {pts : List Nat} {kMax : Nat},
              OracleAligned pts specs kMax S → bucketOf pts kMax ∈ res)
          simp only [hempty_f, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [List.pairwise_map]
            refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hsub_pw
            have ha_lt := hidx_lt a ha
            have hb_lt := hidx_lt b hb
            rw [getElem!_pos surv a ha_lt, getElem!_pos surv b hb_lt]
            exact pairwise_lt_getElem hsurv_pw ha_lt hb_lt hab
          · intro t ht
            rcases List.mem_map.mp ht with ⟨idx, hidx, rfl⟩
            have hi := hidx_lt idx hidx
            rw [getElem!_pos surv idx hi]
            exact hsurv_bd surv[idx] (List.getElem_mem _)
          · simpa [List.length_map] using hsub_len_bd
          · intro pts kMax halign
            have hb_in : bucketOf pts kMax ∈ surv := hsurv_hit halign
            rcases List.mem_iff_getElem.mp hb_in with ⟨pos, hpos, heq_pos⟩
            let subPts := surv.tail.map fun t => pts[t - 1]!
            have hsurv_pts_bd : ∀ t ∈ surv, t ≤ pts.length := fun t ht => by
              have h1 := hsurv_bd t ht
              have h2 := halign.1
              omega
            have hsubPts_pw : subPts.Pairwise (· < ·) :=
              subPts_pairwise_lt halign.2.1 hsurv_pw hsurv_pts_bd
            have hsubAlign : OracleAligned subPts subSpecs kMax S := by
              refine ⟨by simp [subPts, subSpecs], hsubPts_pw, fun j hj => ?_⟩
              have hj_lt : j < surv.tail.length := by simpa [subSpecs] using hj
              let t := surv.tail[j]
              have ht_mem : t ∈ surv.tail := List.getElem_mem _
              have ht_bd := hsurv_tail_bd t ht_mem
              have hpts_len := halign.1
              have hsp_eq : subSpecs[j] = specs[t - 1]! := by simp [subSpecs, t]
              have hpt_eq : subPts[j]! = pts[t - 1]! := by
                rw [getElem!_pos subPts j (by simpa [subPts] using hj_lt)]
                simp [subPts, t]
              rw [hsp_eq, hpt_eq, getElem!_pos specs (t - 1) (by omega),
                getElem!_pos pts (t - 1) (by omega)]
              simpa [getElem!_pos pts (t - 1) (by omega)] using halign.2.2 (t - 1) (by omega)
            have hmem_sub : bucketOf subPts kMax ∈ subSurv := hsub_hit hsubAlign
            have hsurv_get : surv[bucketOf subPts kMax]! = bucketOf pts kMax :=
              bucketOf_subPts halign.2.1 hsurv_pw hsurv_pts_bd hpos heq_pos
            rw [← hsurv_get]
            exact List.mem_map.mpr ⟨bucketOf subPts kMax, hmem_sub, rfl⟩

/-- Main tree-pruning theorem: for any `k s qLenMax : Nat`, sparse oracle `S` with
`cs * (qLenMax + 1) ^ ks ≤ s`, and well-formed `SpecsWF specs k qLenMax`,
`owPruneToBound k s specs` returns a strictly increasing index list of length `≤ owBound k s`
preserving `bucketOf pts kMax` under any `OracleAligned pts specs kMax S`. -/
theorem owPruneToBound_spec : ∀ (k : Nat) {s qLenMax : Nat} {S : Word → Bool} {cs ks : Nat},
    SparseWitness S cs ks →
    cs * (qLenMax + 1) ^ ks ≤ s →
    ∀ {specs : List QuerySpec}, SpecsWF specs k qLenMax →
      let surv := owPruneToBound k s specs
      surv.Pairwise (· < ·) ∧ (∀ t ∈ surv, t ≤ specs.length) ∧ surv.length ≤ owBound k s ∧
      (∀ {pts : List Nat} {kMax : Nat},
        OracleAligned pts specs kMax S → bucketOf pts kMax ∈ surv)
  | 0, s, qLenMax, S, cs, ks, _, _, specs, hwf => by
      rcases pruneZero_spec s hwf with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, fun h => h4 h⟩
  | k + 1, s, qLenMax, S, cs, ks, hS, hs, specs, hwf =>
      owPruneLoop_spec hS hs
        (fun specs' hwf' => owPruneToBound_spec k hS hs hwf')
        specs.length specs (Nat.le_refl _) hwf

/-- Prune a `StrictlyOrdered` candidate interval list `Is` (`Is.length = specs.length + 1`)
down to at most `owBound k s` surviving intervals. -/
def owPruneIntervals (k s : Nat) (Is : List Interval) (specs : List QuerySpec) :
    List Interval :=
  (owPruneToBound k s specs).map fun idx => Is[idx]!

/-- Interval-level invariant preservation for `owPruneIntervals`: preserves strict ordering,
upper bounds `< N`, `maxWidth`, length bound `≤ owBound k s`, and membership of `kMax`. -/
theorem owPruneIntervals_spec {k s qLenMax N : Nat} {S : Word → Bool} {cs ks : Nat}
    (hS : SparseWitness S cs ks) (hs : cs * (qLenMax + 1) ^ ks ≤ s)
    {Is : List Interval} {specs : List QuerySpec}
    (hso : StrictlyOrdered Is) (hupper : ∀ iv ∈ Is, iv.2 < N)
    (hlen : Is.length = specs.length + 1) (hwf : SpecsWF specs k qLenMax) :
    let Is' := owPruneIntervals k s Is specs
    StrictlyOrdered Is' ∧ (∀ iv ∈ Is', iv.2 < N) ∧
    Is'.length ≤ owBound k s ∧ maxWidth Is' ≤ maxWidth Is ∧
    (∀ {kMax : Nat}, InIntervals kMax Is →
      (∀ j (hj : j < specs.length), (specs[j]).eval S = decide (Is[j + 1]!.1 ≤ kMax)) →
      InIntervals kMax Is') := by
  have hmain := owPruneToBound_spec k hS hs hwf
  rcases hmain with ⟨hsurv_pw, hsurv_bd, hsurv_len, hsurv_hit⟩
  let surv := owPruneToBound k s specs
  have hidx_lt : ∀ idx ∈ surv, idx < Is.length := fun idx hidx => by
    have := hsurv_bd idx hidx; omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro iv hiv
    rcases List.mem_map.mp hiv with ⟨idx, hidx, rfl⟩
    have hi := hidx_lt idx hidx
    rw [getElem!_pos Is idx hi]
    exact hso.1 Is[idx] (List.getElem_mem _)
  · dsimp only [owPruneIntervals]
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hsurv_pw
    have ha_lt := hidx_lt a ha
    have hb_lt := hidx_lt b hb
    rw [getElem!_pos Is a ha_lt, getElem!_pos Is b hb_lt]
    exact List.pairwise_iff_getElem.mp hso.2 a b ha_lt hb_lt hab
  · intro iv hiv
    rcases List.mem_map.mp hiv with ⟨idx, hidx, rfl⟩
    have hi := hidx_lt idx hidx
    rw [getElem!_pos Is idx hi]
    exact hupper Is[idx] (List.getElem_mem _)
  · simpa [owPruneIntervals, List.length_map] using hsurv_len
  · apply foldl_max_le _ 0 _ (Nat.zero_le _)
    intro iv hiv
    rcases List.mem_map.mp hiv with ⟨idx, hidx, rfl⟩
    have hi := hidx_lt idx hidx
    rw [getElem!_pos Is idx hi]
    exact width_le_maxWidth (List.getElem_mem _)
  · intro kMax hin hevals
    let pts := Is.tail.map (·.1)
    have hpts_pw := tail_fst_pairwise_lt hso
    have hpts_len : pts.length = specs.length := by simp [pts, hlen]
    have hget_pts : ∀ j (hj : j < pts.length), pts[j] = Is[j + 1]!.1 := by
      intro j hj
      cases hIs : Is with
      | nil => simp [pts, hIs] at hj
      | cons a rest =>
          simp only [pts, hIs, List.tail_cons, List.getElem_map]
          rw [getElem!_pos (a :: rest) (j + 1) (by simpa [pts, hIs] using hj)]
          rfl
    have halign : OracleAligned pts specs kMax S := by
      refine ⟨hpts_len, hpts_pw, fun j hj => ?_⟩
      rw [getElem!_pos pts j (by omega), hget_pts j (by omega)]
      exact hevals j hj
    have ht_in : bucketOf pts kMax ∈ surv := hsurv_hit halign
    obtain ⟨ht_lt, hlo, hhi⟩ := bucketOf_tail_intervals hso hin
    refine ⟨Is[bucketOf pts kMax]!, List.mem_map.mpr ⟨bucketOf pts kMax, ht_in, rfl⟩, hlo, hhi⟩

end PNP.OgiwaraWatanabeTreePruningCore

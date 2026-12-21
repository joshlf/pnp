/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Self-Overlapping LZ77 Parsing and Substring Sampling Core

This module provides a self-contained, standalone Lean 4 stdlib foundation for:
- Philip Bille, Christian Mikkelsen Fuglsang, and Inge Li Gortz,
  *"Tight Bounds for Compressing Substring Samples"*,
  *35th Annual Symposium on Combinatorial Pattern Matching (CPM 2024)*,
  LIPIcs Vol. 296, Article 9, pp. 9:1-9:14 (`doi:10.4230/LIPIcs.CPM.2024.9`).

## Contents

1. **String Slices and Previous Occurrences (Section 1):**
   - `slice`, length/indexing/composition lemmas, `SubstringEq`, and self-overlapping
     `HasPrevOcc` with computable Boolean decision `hasPrevOccBool`.
2. **Storer-Szymanski Self-Overlapping Greedy LZ77 Parsing (Section 2):**
   - `Phrase`, `IsGreedyPhrase`, computable `lz77PhraseLen`, `lz77ParseFrom`, `lz77Parse`,
     `lz77Size`, declarative `IsLZ77ParseFrom`, and uniqueness (`isLZ77ParseFrom_unique`).
3. **Phrase Boundary Geometry, Starts Counting, and Prefix Monotonicity (Section 3):**
   - Contiguity, disjointness, unique position coverage, `startsIn` interval counting,
     additivity and cover subadditivity, exact prefix phrase-start invariance
     (`startsIn_prefix_eq`), and inline prefix monotonicity (`lz77Size_take_le`).
4. **Lemma 5 (Exact 0-Indexed and 1-Indexed Start Positions) (Section 4):**
   - `lemma5_phrase_sub_prev_occ` and 1-indexed `lemma5_oneIndexed` with the exact
     `p1 + v - 1` start position and `(p1 - r) + v - 1 < p1 + v - 1` previous occurrence.
5. **Regular Substring Sampling `SCS(S, m, d)` (Section 5):**
   - `numSamples`, `sample`, `scs`, length and slice-indexing identities, and
     aligned-prefix truncation invariance (`scs_take_aligned`).
-/

set_option autoImplicit false

namespace PNP.BilleFG24LZ77AndSamplingCore

/-! ## Section 1: String Slices and Previous Occurrences -/

/-- Extract the substring of `T` starting at 0-indexed position `start` with length `len`. -/
def slice {alpha : Type} (T : List alpha) (start len : Nat) : List alpha :=
  (T.drop start).take len

/-- Length of `slice T start len` when `start + len <= T.length`. -/
theorem slice_length {alpha : Type} (T : List alpha) (start len : Nat)
    (h : start + len <= T.length) :
    (slice T start len).length = len := by
  unfold slice
  rw [List.length_take, List.length_drop]
  omega

/-- Element access into `slice T start len`. -/
theorem slice_getElem {alpha : Type} (T : List alpha) (start len k : Nat)
    (hk : k < (slice T start len).length) :
    (slice T start len)[k]'hk =
      T[start + k]'(by
        unfold slice at hk
        rw [List.length_take, List.length_drop] at hk
        omega) := by
  simp only [slice, List.getElem_take, List.getElem_drop]

/-- Extensionality for two in-bounds slices of the same length. -/
theorem slice_eq_iff {alpha : Type} (T U : List alpha) (i j len : Nat)
    (hi : i + len <= T.length) (hj : j + len <= U.length) :
    slice T i len = slice U j len <->
      forall k (hk : k < len),
        T[i + k]'(by omega) = U[j + k]'(by omega) := by
  constructor
  . intro heq k hk
    have hli : (slice T i len).length = len := slice_length T i len hi
    have hlj : (slice U j len).length = len := slice_length U j len hj
    have hki : k < (slice T i len).length := by omega
    have hkj : k < (slice U j len).length := by omega
    have h1 := slice_getElem T i len k hki
    have h2 := slice_getElem U j len k hkj
    rw [<- h1, <- h2]
    exact congrArg (fun l => l[k]?) heq |> fun hq => by
      simp [hki, hkj] at hq
      exact hq
  . intro hall
    apply List.ext_getElem
    . rw [slice_length T i len hi, slice_length U j len hj]
    . intro k h1 h2
      rw [slice_getElem T i len k h1, slice_getElem U j len k h2]
      have hli : (slice T i len).length = len := slice_length T i len hi
      exact hall k (by omega)

/-- Sub-slice of a slice equals a single shifted slice. -/
theorem slice_sub {alpha : Type} (T : List alpha) (start len u subLen : Nat)
    (hsub : u + subLen <= len) :
    slice (slice T start len) u subLen = slice T (start + u) subLen := by
  unfold slice
  rw [List.drop_take, List.take_take, List.drop_drop]
  have hmin : min subLen (len - u) = subLen := by omega
  rw [hmin]

/-- Slice of length 0 is empty. -/
theorem slice_zero {alpha : Type} (T : List alpha) (start : Nat) :
    slice T start 0 = [] := by
  simp [slice]

/-- Slice of a prefix `T.take M` agrees with `slice T` when contained within `M`. -/
theorem slice_take_eq {alpha : Type} (T : List alpha) (M start len : Nat)
    (h : start + len <= M) :
    slice (T.take M) start len = slice T start len := by
  unfold slice
  rw [List.drop_take, List.take_take]
  have hmin : min len (M - start) = len := by omega
  rw [hmin]

/-- Slice starting at 0 equals `List.take`. -/
theorem slice_start_zero {alpha : Type} (T : List alpha) (len : Nat) :
    slice T 0 len = T.take len := by
  simp [slice]

/-- Equality of two length-`len` substrings in `T` at 0-indexed positions `i` and `j`. -/
def SubstringEq {alpha : Type} (T : List alpha) (i j len : Nat) : Prop :=
  i + len <= T.length /\ j + len <= T.length /\ slice T i len = slice T j len

/-- Two equal substrings have equal sub-substrings at any offset `u` and length `subLen`. -/
theorem substringEq_sub {alpha : Type} {T : List alpha} {i j len u subLen : Nat}
    (h : SubstringEq T i j len) (hsub : u + subLen <= len) :
    SubstringEq T (i + u) (j + u) subLen := by
  have hi : i + len <= T.length := h.1
  have hj : j + len <= T.length := h.2.1
  refine And.intro (by omega) (And.intro (by omega) ?_)
  rw [<- slice_sub T i len u subLen hsub, <- slice_sub T j len u subLen hsub, h.2.2]

/-- Downward closure of `SubstringEq` on prefixes of length `len' <= len`. -/
theorem substringEq_prefix {alpha : Type} {T : List alpha} {i j len len' : Nat}
    (h : SubstringEq T i j len) (hle : len' <= len) :
    SubstringEq T i j len' := by
  have h0 := substringEq_sub h (u := 0) (subLen := len') (by omega)
  simpa using h0

/-- Self-overlapping previous occurrence: `T[pos .. pos + len)` occurs at some `prev < pos`. -/
def HasPrevOcc {alpha : Type} (T : List alpha) (pos len : Nat) : Prop :=
  exists prev : Nat, prev < pos /\ SubstringEq T prev pos len

/-- Downward closure of `HasPrevOcc` for shorter prefixes. -/
theorem hasPrevOcc_prefix {alpha : Type} {T : List alpha} {pos len len' : Nat}
    (h : HasPrevOcc T pos len) (hle : len' <= len) :
    HasPrevOcc T pos len' := by
  match h with
  | Exists.intro prev (And.intro hlt hsub) =>
    exact Exists.intro prev (And.intro hlt (substringEq_prefix hsub hle))

/-- Sub-substring shift of `HasPrevOcc`: a substring of a previous-occurrence factor also has one. -/
theorem hasPrevOcc_sub {alpha : Type} {T : List alpha} {pos len u subLen : Nat}
    (h : HasPrevOcc T pos len) (hsub : u + subLen <= len) :
    HasPrevOcc T (pos + u) subLen := by
  match h with
  | Exists.intro prev (And.intro hlt heq) =>
    exact Exists.intro (prev + u) (And.intro (by omega) (substringEq_sub heq hsub))

/-- `HasPrevOcc` requires the target substring to fit inside `T`. -/
theorem hasPrevOcc_le_length {alpha : Type} {T : List alpha} {pos len : Nat}
    (h : HasPrevOcc T pos len) : pos + len <= T.length := by
  match h with
  | Exists.intro _ (And.intro _ heq) => exact heq.2.1

/-- Agreement of `HasPrevOcc` on two strings sharing a length-`M` prefix. -/
theorem hasPrevOcc_prefix_iff {alpha : Type} {S T : List alpha} {M pos len : Nat}
    (hS : M <= S.length) (hT : M <= T.length) (hpref : S.take M = T.take M)
    (hbound : pos + len <= M) :
    HasPrevOcc S pos len <-> HasPrevOcc T pos len := by
  constructor
  . intro h
    match h with
    | Exists.intro prev (And.intro hlt heq) =>
      refine Exists.intro prev (And.intro hlt (And.intro (by omega) (And.intro (by omega) ?_)))
      have h1 : slice S prev len = slice T prev len := by
        rw [<- slice_take_eq S M prev len (by omega), hpref, slice_take_eq T M prev len (by omega)]
      have h2 : slice S pos len = slice T pos len := by
        rw [<- slice_take_eq S M pos len hbound, hpref, slice_take_eq T M pos len hbound]
      rw [<- h1, <- h2, heq.2.2]
  . intro h
    match h with
    | Exists.intro prev (And.intro hlt heq) =>
      refine Exists.intro prev (And.intro hlt (And.intro (by omega) (And.intro (by omega) ?_)))
      have h1 : slice S prev len = slice T prev len := by
        rw [<- slice_take_eq S M prev len (by omega), hpref, slice_take_eq T M prev len (by omega)]
      have h2 : slice S pos len = slice T pos len := by
        rw [<- slice_take_eq S M pos len hbound, hpref, slice_take_eq T M pos len hbound]
      rw [h1, h2, heq.2.2]

/-- Computable Boolean check for `HasPrevOcc T pos len`. -/
def hasPrevOccBool {alpha : Type} [DecidableEq alpha] (T : List alpha) (pos len : Nat) : Bool :=
  decide (pos + len <= T.length) &&
    (List.range pos).any (fun prev => decide (slice T prev len = slice T pos len))

/-- Soundness and completeness of `hasPrevOccBool`. -/
theorem hasPrevOccBool_eq_true_iff {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos len : Nat) :
    hasPrevOccBool T pos len = true <-> HasPrevOcc T pos len := by
  unfold hasPrevOccBool HasPrevOcc SubstringEq
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  constructor
  . intro h
    match h with
    | And.intro hle (Exists.intro prev (And.intro hlt heq)) =>
      exact Exists.intro prev (And.intro hlt (And.intro (by omega) (And.intro hle heq)))
  . intro h
    match h with
    | Exists.intro prev (And.intro hlt (And.intro _ (And.intro hle heq))) =>
      exact And.intro hle (Exists.intro prev (And.intro hlt heq))

/-- Decidability of `HasPrevOcc`. -/
instance instDecidableHasPrevOcc {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos len : Nat) : Decidable (HasPrevOcc T pos len) :=
  decidable_of_iff (hasPrevOccBool T pos len = true) (hasPrevOccBool_eq_true_iff T pos len)

/-! ## Section 2: Storer-Szymanski Self-Overlapping Greedy LZ77 Parsing -/

/-- A phrase in an LZ77 parsing, given by its 0-indexed start position and positive length. -/
structure Phrase where
  -- 0-indexed start position of the phrase in the string.
  start : Nat
  -- Length of the phrase (always at least 1 in valid parses).
  len : Nat
  deriving DecidableEq, Repr

/-- Greedy Storer-Szymanski self-overlapping LZ77 phrase condition at position `pos`. -/
def IsGreedyPhrase {alpha : Type} (T : List alpha) (pos len : Nat) : Prop :=
  1 <= len /\
  pos + len <= T.length /\
  (len = 1 \/ HasPrevOcc T pos len) /\
  (forall l', len < l' -> Not (HasPrevOcc T pos l'))

/-- Equivalent check for `IsGreedyPhrase` using only `len + 1` maximality. -/
theorem isGreedyPhrase_of_succ_not {alpha : Type} {T : List alpha} {pos len : Nat}
    (h1 : 1 <= len) (hbound : pos + len <= T.length)
    (hocc : len = 1 \/ HasPrevOcc T pos len)
    (hmax : Not (HasPrevOcc T pos (len + 1))) :
    IsGreedyPhrase T pos len := by
  refine And.intro h1 (And.intro hbound (And.intro hocc ?_))
  intro l' hlt hprev
  exact hmax (hasPrevOcc_prefix hprev (by omega))

/-- Uniqueness of the greedy LZ77 phrase length at a given position. -/
theorem isGreedyPhrase_unique {alpha : Type} {T : List alpha} {pos l1 l2 : Nat}
    (h1 : IsGreedyPhrase T pos l1) (h2 : IsGreedyPhrase T pos l2) :
    l1 = l2 := by
  have hl1 : 1 <= l1 := h1.1
  have hl2 : 1 <= l2 := h2.1
  by_cases hlt : l1 < l2
  . have hocc2 : HasPrevOcc T pos l2 := by
      match h2.2.2.1 with
      | Or.inl heq => omega
      | Or.inr hp => exact hp
    exact False.elim (h1.2.2.2 l2 hlt hocc2)
  . by_cases hgt : l2 < l1
    . have hocc1 : HasPrevOcc T pos l1 := by
        match h1.2.2.1 with
        | Or.inl heq => omega
        | Or.inr hp => exact hp
      exact False.elim (h2.2.2.2 l1 hgt hocc1)
    . omega

/-- Helper scanning downward from `cand` to find the longest length `<= cand` with `HasPrevOcc`. -/
def longestPrevOccAux {alpha : Type} [DecidableEq alpha] (T : List alpha) (pos : Nat) :
    Nat -> Nat
  | 0 => 0
  | cand + 1 =>
    if hasPrevOccBool T pos (cand + 1) then cand + 1
    else longestPrevOccAux T pos cand

/-- Upper bound on the value returned by `longestPrevOccAux`. -/
theorem longestPrevOccAux_le {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos cand : Nat) :
    longestPrevOccAux T pos cand <= cand := by
  induction cand with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold longestPrevOccAux
    split
    . exact Nat.le_refl (k + 1)
    . omega

/-- If `longestPrevOccAux` returns a positive length, it has a previous occurrence. -/
theorem longestPrevOccAux_hasPrevOcc {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos cand : Nat) (hpos : 0 < longestPrevOccAux T pos cand) :
    HasPrevOcc T pos (longestPrevOccAux T pos cand) := by
  induction cand with
  | zero => simp [longestPrevOccAux] at hpos
  | succ k ih =>
    unfold longestPrevOccAux at hpos |-
    split at hpos
    . rename_i htrue
      simp only [htrue, ite_true]
      exact (hasPrevOccBool_eq_true_iff T pos (k + 1)).mp htrue
    . rename_i hfalse
      simp only [hfalse]
      exact ih hpos

/-- Maximality of `longestPrevOccAux` over all candidate lengths `<= cand`. -/
theorem longestPrevOccAux_max {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos cand l' : Nat)
    (hle : l' <= cand) (hgt : longestPrevOccAux T pos cand < l') :
    Not (HasPrevOcc T pos l') := by
  induction cand with
  | zero => omega
  | succ k ih =>
    unfold longestPrevOccAux at hgt
    split at hgt
    . omega
    . rename_i hfalse
      by_cases heq : l' = k + 1
      . subst heq
        intro hp
        have ht := (hasPrevOccBool_eq_true_iff T pos (k + 1)).mpr hp
        rw [ht] at hfalse
        exact hfalse rfl
      . exact ih (by omega) hgt

/-- Computable greedy LZ77 phrase length at 0-indexed position `pos`. -/
def lz77PhraseLen {alpha : Type} [DecidableEq alpha] (T : List alpha) (pos : Nat) : Nat :=
  let m := longestPrevOccAux T pos (T.length - pos)
  if m = 0 then 1 else m

/-- `lz77PhraseLen` satisfies `IsGreedyPhrase` whenever `pos < T.length`. -/
theorem lz77PhraseLen_spec {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos : Nat) (hpos : pos < T.length) :
    IsGreedyPhrase T pos (lz77PhraseLen T pos) := by
  unfold lz77PhraseLen
  dsimp only
  have hle : longestPrevOccAux T pos (T.length - pos) <= T.length - pos :=
    longestPrevOccAux_le T pos (T.length - pos)
  split
  . rename_i hm0
    refine And.intro (by omega) (And.intro (by omega) (And.intro (Or.inl rfl) ?_))
    intro l' hlt hp
    have hbound : l' <= T.length - pos := by
      have := hasPrevOcc_le_length hp; omega
    exact longestPrevOccAux_max T pos (T.length - pos) l' hbound (by omega) hp
  . rename_i hmne
    have hposm : 0 < longestPrevOccAux T pos (T.length - pos) := by omega
    refine And.intro (by omega) (And.intro (by omega)
      (And.intro (Or.inr (longestPrevOccAux_hasPrevOcc T pos (T.length - pos) hposm)) ?_))
    intro l' hlt hp
    have hbound : l' <= T.length - pos := by
      have := hasPrevOcc_le_length hp; omega
    exact longestPrevOccAux_max T pos (T.length - pos) l' hbound hlt hp

/-- Fuel-indexed computable greedy LZ77 parser starting at `pos`. -/
def lz77ParseAux {alpha : Type} [DecidableEq alpha] (T : List alpha) :
    Nat -> Nat -> List Phrase
  | _, 0 => []
  | pos, fuel + 1 =>
    if pos < T.length then
      let l := lz77PhraseLen T pos
      { start := pos, len := l } :: lz77ParseAux T (pos + l) fuel
    else []

/-- Fuel irrelevance for `lz77ParseAux` whenever `T.length - pos <= fuel`. -/
theorem lz77ParseAux_fuel_irrel {alpha : Type} [DecidableEq alpha] (T : List alpha) :
    forall (f1 f2 pos : Nat),
      T.length - pos <= f1 -> T.length - pos <= f2 ->
      lz77ParseAux T pos f1 = lz77ParseAux T pos f2
  | 0, 0, _, _, _ => rfl
  | 0, f2 + 1, pos, h1, _ => by
    have hge : Not (pos < T.length) := by omega
    simp [lz77ParseAux, hge]
  | f1 + 1, 0, pos, _, h2 => by
    have hge : Not (pos < T.length) := by omega
    simp [lz77ParseAux, hge]
  | f1 + 1, f2 + 1, pos, h1, h2 => by
    unfold lz77ParseAux
    by_cases hlt : pos < T.length
    . simp only [hlt, ite_true]
      have hspec := lz77PhraseLen_spec T pos hlt
      have hl1 : 1 <= lz77PhraseLen T pos := hspec.1
      exact congrArg (List.cons { start := pos, len := lz77PhraseLen T pos })
        (lz77ParseAux_fuel_irrel T f1 f2 (pos + lz77PhraseLen T pos) (by omega) (by omega))
    . simp only [hlt, ite_false]

/-- Computable greedy LZ77 parse of the suffix starting at `pos`. -/
def lz77ParseFrom {alpha : Type} [DecidableEq alpha] (T : List alpha) (pos : Nat) : List Phrase :=
  lz77ParseAux T pos (T.length - pos)

/-- Computable self-overlapping Storer-Szymanski greedy LZ77 parse of `T`. -/
def lz77Parse {alpha : Type} [DecidableEq alpha] (T : List alpha) : List Phrase :=
  lz77ParseFrom T 0

/-- Size `|LZ77(T)|` (number of phrases in the greedy LZ77 parsing of `T`). -/
def lz77Size {alpha : Type} [DecidableEq alpha] (T : List alpha) : Nat :=
  (lz77Parse T).length

/-- Unfolding equation for `lz77ParseFrom` at `pos = T.length` (or beyond). -/
theorem lz77ParseFrom_eq_nil {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos : Nat) (h : T.length <= pos) :
    lz77ParseFrom T pos = [] := by
  unfold lz77ParseFrom
  have hsub : T.length - pos = 0 := by omega
  rw [hsub]
  rfl

/-- Unfolding equation for `lz77ParseFrom` at `pos < T.length`. -/
theorem lz77ParseFrom_eq_cons {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos : Nat) (h : pos < T.length) :
    lz77ParseFrom T pos =
      { start := pos, len := lz77PhraseLen T pos } ::
        lz77ParseFrom T (pos + lz77PhraseLen T pos) := by
  have hsub : T.length - pos = (T.length - pos - 1) + 1 := by omega
  have hspec := lz77PhraseLen_spec T pos h
  have hl1 : 1 <= lz77PhraseLen T pos := hspec.1
  calc
    lz77ParseFrom T pos = lz77ParseAux T pos ((T.length - pos - 1) + 1) :=
      congrArg (lz77ParseAux T pos) hsub
    _ = { start := pos, len := lz77PhraseLen T pos } ::
          lz77ParseAux T (pos + lz77PhraseLen T pos) (T.length - pos - 1) := by
      simp only [lz77ParseAux, h, ite_true]
    _ = { start := pos, len := lz77PhraseLen T pos } ::
          lz77ParseFrom T (pos + lz77PhraseLen T pos) := by
      exact congrArg (List.cons { start := pos, len := lz77PhraseLen T pos })
        (lz77ParseAux_fuel_irrel T (T.length - pos - 1)
          (T.length - (pos + lz77PhraseLen T pos)) (pos + lz77PhraseLen T pos)
          (by omega) (Nat.le_refl _))

/-- Declarative specification of the greedy LZ77 parse of `T` starting at `pos`. -/
inductive IsLZ77ParseFrom {alpha : Type} (T : List alpha) : Nat -> List Phrase -> Prop
  -- Base case: reached the end of `T`.
  | done : IsLZ77ParseFrom T T.length []
  -- Step case: emit the unique greedy phrase at `pos` and parse the remaining suffix.
  | step (pos len : Nat) (rest : List Phrase) :
      pos < T.length ->
      IsGreedyPhrase T pos len ->
      IsLZ77ParseFrom T (pos + len) rest ->
      IsLZ77ParseFrom T pos ({ start := pos, len := len } :: rest)

/-- Declarative specification of the full greedy LZ77 parse of `T`. -/
def IsLZ77Parse {alpha : Type} (T : List alpha) (ps : List Phrase) : Prop :=
  IsLZ77ParseFrom T 0 ps

/-- `lz77ParseFrom` satisfies `IsLZ77ParseFrom` for every `pos <= T.length`. -/
theorem lz77ParseFrom_spec {alpha : Type} [DecidableEq alpha] (T : List alpha) :
    forall (rem pos : Nat), T.length - pos = rem -> pos <= T.length ->
      IsLZ77ParseFrom T pos (lz77ParseFrom T pos) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pos hrem hle
    by_cases hlt : pos < T.length
    . rw [lz77ParseFrom_eq_cons T pos hlt]
      have hspec := lz77PhraseLen_spec T pos hlt
      have hnext : T.length - (pos + lz77PhraseLen T pos) < rem := by
        have := hspec.1; omega
      exact IsLZ77ParseFrom.step pos (lz77PhraseLen T pos)
        (lz77ParseFrom T (pos + lz77PhraseLen T pos)) hlt hspec
        (ih (T.length - (pos + lz77PhraseLen T pos)) hnext (pos + lz77PhraseLen T pos) rfl hspec.2.1)
    . have heq : pos = T.length := by omega
      subst heq
      rw [lz77ParseFrom_eq_nil T T.length (Nat.le_refl _)]
      exact IsLZ77ParseFrom.done

/-- `lz77Parse T` satisfies `IsLZ77Parse T (lz77Parse T)`. -/
theorem lz77Parse_spec {alpha : Type} [DecidableEq alpha] (T : List alpha) :
    IsLZ77Parse T (lz77Parse T) :=
  lz77ParseFrom_spec T T.length 0 (by simp) (Nat.zero_le _)

/-- Uniqueness of the declarative greedy LZ77 parse from any starting position. -/
theorem isLZ77ParseFrom_unique {alpha : Type} {T : List alpha} {pos : Nat}
    {ps1 ps2 : List Phrase}
    (h1 : IsLZ77ParseFrom T pos ps1) (h2 : IsLZ77ParseFrom T pos ps2) :
    ps1 = ps2 := by
  induction h1 generalizing ps2 with
  | done =>
    cases h2 with
    | done => rfl
    | step _ _ _ hlt _ _ => omega
  | step p l rest hlt hg hrest ih =>
    cases h2 with
    | done => omega
    | step _ l2 rest2 _ hg2 hrest2 =>
      have hl : l = l2 := isGreedyPhrase_unique hg hg2
      subst hl
      exact congrArg (List.cons { start := p, len := l }) (ih hrest2)

/-- Any declarative greedy LZ77 parse equals the computable `lz77Parse`. -/
theorem isLZ77Parse_eq {alpha : Type} [DecidableEq alpha] {T : List alpha} {ps : List Phrase}
    (h : IsLZ77Parse T ps) : ps = lz77Parse T :=
  isLZ77ParseFrom_unique h (lz77Parse_spec T)

/-- Any declarative greedy LZ77 parse determines `lz77Size T`. -/
theorem isLZ77Parse_size {alpha : Type} [DecidableEq alpha] {T : List alpha} {ps : List Phrase}
    (h : IsLZ77Parse T ps) : lz77Size T = ps.length := by
  unfold lz77Size
  rw [<- isLZ77Parse_eq h]

/-! ## Section 3: Phrase Boundary Geometry, Starts Counting, and Prefix Monotonicity -/

/-- Every phrase in `IsLZ77ParseFrom T pos ps` starts at `>= pos` and is greedy. -/
theorem isLZ77ParseFrom_mem {alpha : Type} {T : List alpha} {pos : Nat} {ps : List Phrase}
    (h : IsLZ77ParseFrom T pos ps) :
    forall f, Membership.mem ps f -> pos <= f.start /\ f.start < T.length /\ IsGreedyPhrase T f.start f.len := by
  induction h with
  | done =>
    intro f hf
    cases hf
  | step p l rest hlt hg hrest ih =>
    intro f hf
    cases List.mem_cons.mp hf with
    | inl heq =>
      subst heq
      exact And.intro (Nat.le_refl p) (And.intro hlt hg)
    | inr hmem =>
      have hres := ih f hmem
      exact And.intro (by have := hg.1; omega) hres.2

/-- Every position `x` in `[pos, T.length)` is covered by a phrase in `IsLZ77ParseFrom T pos ps`. -/
theorem isLZ77ParseFrom_covers {alpha : Type} {T : List alpha} {pos : Nat} {ps : List Phrase}
    (h : IsLZ77ParseFrom T pos ps) :
    forall x, pos <= x -> x < T.length ->
      exists f, Membership.mem ps f /\ f.start <= x /\ x < f.start + f.len := by
  induction h with
  | done =>
    intro x hge hlt
    omega
  | step p l rest hlt hg hrest ih =>
    intro x hge hxl
    by_cases hinside : x < p + l
    . exact Exists.intro { start := p, len := l }
        (And.intro (List.mem_cons_self ..) (And.intro hge hinside))
    . match ih x (by omega) hxl with
      | Exists.intro f (And.intro hmem hcov) =>
        exact Exists.intro f (And.intro (List.mem_cons_of_mem _ hmem) hcov)

/-- Pairwise disjointness and ordering of phrases in `IsLZ77ParseFrom T pos ps`. -/
theorem isLZ77ParseFrom_pairwise {alpha : Type} {T : List alpha} {pos : Nat} {ps : List Phrase}
    (h : IsLZ77ParseFrom T pos ps) :
    ps.Pairwise (fun f1 f2 => f1.start + f1.len <= f2.start) := by
  induction h with
  | done => exact List.Pairwise.nil
  | step p l rest hlt hg hrest ih =>
    apply List.Pairwise.cons
    . intro f2 hf2
      exact (isLZ77ParseFrom_mem hrest f2 hf2).1
    . exact ih

/-- Two phrases in `IsLZ77ParseFrom` that overlap at some position must be identical. -/
theorem isLZ77ParseFrom_disjoint {alpha : Type} {T : List alpha} {pos : Nat} {ps : List Phrase}
    (h : IsLZ77ParseFrom T pos ps) {f1 f2 : Phrase}
    (hf1 : Membership.mem ps f1) (hf2 : Membership.mem ps f2)
    {x : Nat} (hx1 : f1.start <= x /\ x < f1.start + f1.len)
    (hx2 : f2.start <= x /\ x < f2.start + f2.len) :
    f1 = f2 := by
  have hpw := isLZ77ParseFrom_pairwise h
  have helper : forall (l : List Phrase),
      l.Pairwise (fun a b => a.start + a.len <= b.start) ->
      Membership.mem l f1 -> Membership.mem l f2 -> f1 = f2 := by
    intro l
    induction l with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
      intro hpw' hm1 hm2
      have hcons := List.pairwise_cons.mp hpw'
      cases List.mem_cons.mp hm1 with
      | inl heq1 =>
        cases List.mem_cons.mp hm2 with
        | inl heq2 => rw [heq1, heq2]
        | inr htl2 =>
          have hle := hcons.1 f2 htl2
          rw [<- heq1] at hle
          omega
      | inr htl1 =>
        cases List.mem_cons.mp hm2 with
        | inl heq2 =>
          have hle := hcons.1 f1 htl1
          rw [<- heq2] at hle
          omega
        | inr htl2 =>
          exact ih hcons.2 htl1 htl2
  exact helper ps hpw hf1 hf2

/-- Phrase starts in `IsLZ77ParseFrom` are strictly increasing (hence `Nodup`). -/
theorem isLZ77ParseFrom_starts_pairwise_lt {alpha : Type} {T : List alpha} {pos : Nat}
    {ps : List Phrase} (h : IsLZ77ParseFrom T pos ps) :
    ps.Pairwise (fun f1 f2 => f1.start < f2.start) := by
  induction h with
  | done => exact List.Pairwise.nil
  | step p l rest hlt hg hrest ih =>
    apply List.Pairwise.cons
    . intro f2 hf2
      have hge := (isLZ77ParseFrom_mem hrest f2 hf2).1
      have hl1 := hg.1
      dsimp only
      omega
    . exact ih

/-- Number of phrases in `ps` whose start position lies in the half-open interval `[a, b)`. -/
def startsInList (ps : List Phrase) (a b : Nat) : Nat :=
  (ps.filter (fun f => decide (a <= f.start /\ f.start < b))).length

/-- Number of phrases in `lz77Parse T` whose start position lies in `[a, b)`. -/
def startsIn {alpha : Type} [DecidableEq alpha] (T : List alpha) (a b : Nat) : Nat :=
  startsInList (lz77Parse T) a b

/-- `startsIn T 0 T.length` equals `lz77Size T`. -/
theorem startsIn_full {alpha : Type} [DecidableEq alpha] (T : List alpha) :
    startsIn T 0 T.length = lz77Size T := by
  unfold startsIn startsInList lz77Size
  have hfilt :
      (lz77Parse T).filter (fun f => decide (0 <= f.start /\ f.start < T.length)) = lz77Parse T := by
    apply List.filter_eq_self.mpr
    intro f hf
    have hmem := isLZ77ParseFrom_mem (lz77Parse_spec T) f hf
    simp [hmem.2.1]
  rw [hfilt]

/-- `startsInList` on an empty interval `[a, b)` with `b <= a` is 0. -/
theorem startsInList_empty (ps : List Phrase) (a b : Nat) (h : b <= a) :
    startsInList ps a b = 0 := by
  unfold startsInList
  have hfilt : ps.filter (fun f => decide (a <= f.start /\ f.start < b)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro f _
    simp; omega
  rw [hfilt]
  rfl

/-- Cons-unfolding equation for `startsInList`. -/
theorem startsInList_cons (f : Phrase) (rest : List Phrase) (a b : Nat) :
    startsInList (f :: rest) a b =
      (if a <= f.start /\ f.start < b then 1 else 0) + startsInList rest a b := by
  unfold startsInList
  rw [List.filter_cons]
  by_cases h : a <= f.start /\ f.start < b
  . rw [decide_eq_true h]
    simp only [eq_true h, ite_true, List.length_cons]
    omega
  . rw [decide_eq_false h]
    simp only [eq_false h, ite_false, Bool.false_eq_true]
    omega

/-- Interval additivity for `startsInList` when `a <= b <= c`. -/
theorem startsInList_add (ps : List Phrase) (a b c : Nat) (hab : a <= b) (hbc : b <= c) :
    startsInList ps a c = startsInList ps a b + startsInList ps b c := by
  induction ps with
  | nil => simp [startsInList]
  | cons f rest ih =>
    rw [startsInList_cons, startsInList_cons, startsInList_cons, ih]
    by_cases h1 : a <= f.start /\ f.start < b
    . have h2 : a <= f.start /\ f.start < c := And.intro h1.1 (by omega)
      have h3 : Not (b <= f.start /\ f.start < c) := by omega
      simp only [eq_true h1, eq_true h2, eq_false h3, ite_true, ite_false]
      omega
    . by_cases h3 : b <= f.start /\ f.start < c
      . have h2 : a <= f.start /\ f.start < c := And.intro (by omega) h3.2
        simp only [eq_false h1, eq_true h2, eq_true h3, ite_true, ite_false]
        omega
      . have h2 : Not (a <= f.start /\ f.start < c) := by omega
        simp only [eq_false h1, eq_false h2, eq_false h3, ite_false]
        omega

/-- Interval additivity for `startsIn` when `a <= b <= c`. -/
theorem startsIn_add {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (a b c : Nat) (hab : a <= b) (hbc : b <= c) :
    startsIn T a c = startsIn T a b + startsIn T b c :=
  startsInList_add (lz77Parse T) a b c hab hbc

/-- Monotonicity of `startsInList` under interval containment. -/
theorem startsInList_mono (ps : List Phrase) (a' a b b' : Nat) (ha : a' <= a) (hb : b <= b') :
    startsInList ps a b <= startsInList ps a' b' := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons f rest ih =>
    rw [startsInList_cons, startsInList_cons]
    by_cases h1 : a <= f.start /\ f.start < b
    . have h2 : a' <= f.start /\ f.start < b' := And.intro (by omega) (by omega)
      simp only [eq_true h1, eq_true h2, ite_true]
      omega
    . by_cases h2 : a' <= f.start /\ f.start < b'
      . simp only [eq_false h1, eq_true h2, ite_false, ite_true]
        omega
      . simp only [eq_false h1, eq_false h2, ite_false]
        omega

/-- Monotonicity of `startsIn` under interval containment. -/
theorem startsIn_mono {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (a' a b b' : Nat) (ha : a' <= a) (hb : b <= b') :
    startsIn T a b <= startsIn T a' b' :=
  startsInList_mono (lz77Parse T) a' a b b' ha hb

/-- Subadditivity of `startsInList` over any finite list of intervals covering `[a, b)`. -/
theorem startsInList_cover_le (ps : List Phrase) (a b : Nat) (ivs : List (Prod Nat Nat))
    (hcov : forall f, Membership.mem ps f -> a <= f.start -> f.start < b ->
      exists iv, Membership.mem ivs iv /\ iv.1 <= f.start /\ f.start < iv.2) :
    startsInList ps a b <= (ivs.map (fun iv => startsInList ps iv.1 iv.2)).sum := by
  induction ps with
  | nil => simp [startsInList]
  | cons f rest ih =>
    have ih' := ih (fun g hg => hcov g (List.mem_cons_of_mem f hg))
    have hsum_step : forall (l : List (Prod Nat Nat)),
        (l.map (fun iv => startsInList (f :: rest) iv.1 iv.2)).sum =
          (l.map (fun iv => if iv.1 <= f.start /\ f.start < iv.2 then 1 else 0)).sum +
          (l.map (fun iv => startsInList rest iv.1 iv.2)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons iv tl ihl =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons, startsInList_cons, ihl]
        omega
    rw [startsInList_cons, hsum_step ivs]
    by_cases hfb : a <= f.start /\ f.start < b
    . simp only [eq_true hfb, ite_true]
      have hpos : 1 <= (ivs.map (fun iv => if iv.1 <= f.start /\ f.start < iv.2 then 1 else 0)).sum := by
        match hcov f (List.mem_cons_self ..) hfb.1 hfb.2 with
        | Exists.intro iv (And.intro hmem hcond) =>
          have hmem_sum : forall (l : List (Prod Nat Nat)),
              Membership.mem l iv -> iv.1 <= f.start /\ f.start < iv.2 ->
              1 <= (l.map (fun iv' => if iv'.1 <= f.start /\ f.start < iv'.2 then 1 else 0)).sum := by
            intro l
            induction l with
            | nil => intro hm; cases hm
            | cons hd tl ihtl =>
              intro hm hc
              simp only [List.map_cons, List.sum_cons]
              cases List.mem_cons.mp hm with
              | inl heq =>
                subst heq
                simp only [eq_true hc, ite_true]
                omega
              | inr htl =>
                have := ihtl htl hc
                omega
          exact hmem_sum ivs hmem hcond
      omega
    . simp only [eq_false hfb, ite_false]
      omega

/-- Any length-at-most-1 interval contains at most one phrase start in `lz77Parse T`. -/
theorem startsIn_len_le_one {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (a b : Nat) (hlen : b <= a + 1) :
    startsIn T a b <= 1 := by
  unfold startsIn startsInList
  have hpw := isLZ77ParseFrom_starts_pairwise_lt (lz77Parse_spec T)
  have hfilt : ((lz77Parse T).filter (fun f => decide (a <= f.start /\ f.start < b))).Pairwise
      (fun f1 f2 => f1.start < f2.start) := List.Pairwise.filter _ hpw
  match hfl : (lz77Parse T).filter (fun f => decide (a <= f.start /\ f.start < b)) with
  | [] => rw [hfl]; exact Nat.zero_le 1
  | [_] => rw [hfl]; exact Nat.le_refl 1
  | f1 :: f2 :: rest =>
    rw [hfl] at hfilt
    have hlt : f1.start < f2.start := (List.pairwise_cons.mp hfilt).1 f2 (List.mem_cons_self ..)
    have hf1 : a <= f1.start /\ f1.start < b := by
      have hm : Membership.mem ((lz77Parse T).filter (fun f => decide (a <= f.start /\ f.start < b))) f1 := by
        rw [hfl]; exact List.mem_cons_self ..
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    have hf2 : a <= f2.start /\ f2.start < b := by
      have hm : Membership.mem ((lz77Parse T).filter (fun f => decide (a <= f.start /\ f.start < b))) f2 := by
        rw [hfl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    omega

/-- Helper: `startsInList` on `lz77ParseFrom T pos` equals 0 on `[0, pos)`. -/
private theorem startsInList_parseFrom_before {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos M : Nat) (hpos : pos <= T.length) (hM : M <= pos) :
    startsInList (lz77ParseFrom T pos) 0 M = 0 := by
  unfold startsInList
  have hnil : (lz77ParseFrom T pos).filter (fun f => decide (0 <= f.start /\ f.start < M)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro f hf
    have hge := (isLZ77ParseFrom_mem (lz77ParseFrom_spec T (T.length - pos) pos rfl hpos) f hf).1
    simp; omega
  rw [hnil]; rfl

/-- Helper: exact prefix start-count equality from any shared position `pos <= M`. -/
private theorem startsInList_prefix_eq_from {alpha : Type} [DecidableEq alpha]
    (S T : List alpha) (M : Nat)
    (hS : M <= S.length) (hT : M <= T.length) (hpref : S.take M = T.take M) :
    forall (rem pos : Nat), M - pos = rem -> pos <= M ->
      startsInList (lz77ParseFrom S pos) 0 M = startsInList (lz77ParseFrom T pos) 0 M := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pos hrem hle
    by_cases hlt : pos < M
    . have hltS : pos < S.length := by omega
      have hltT : pos < T.length := by omega
      rw [lz77ParseFrom_eq_cons S pos hltS, lz77ParseFrom_eq_cons T pos hltT]
      have hspecS := lz77PhraseLen_spec S pos hltS
      have hspecT := lz77PhraseLen_spec T pos hltT
      let lS := lz77PhraseLen S pos
      let lT := lz77PhraseLen T pos
      have hstepS :
          startsInList ({ start := pos, len := lS } :: lz77ParseFrom S (pos + lS)) 0 M =
            1 + startsInList (lz77ParseFrom S (pos + lS)) 0 M := by
        unfold startsInList
        simp [hlt]; omega
      have hstepT :
          startsInList ({ start := pos, len := lT } :: lz77ParseFrom T (pos + lT)) 0 M =
            1 + startsInList (lz77ParseFrom T (pos + lT)) 0 M := by
        unfold startsInList
        simp [hlt]; omega
      rw [hstepS, hstepT]
      by_cases hstrict : pos + lS < M
      . -- Both `S` and `T` agree up to `pos + lS + 1 <= M`, so `lS = lT`.
        have hlT_eq : lT = lS := by
          apply isGreedyPhrase_unique hspecT
          apply isGreedyPhrase_of_succ_not hspecS.1 (by omega)
          . match hspecS.2.2.1 with
            | Or.inl h1 => exact Or.inl h1
            | Or.inr hp =>
              exact Or.inr ((hasPrevOcc_prefix_iff hS hT hpref (by omega)).mp hp)
          . intro hpT
            have hpS := (hasPrevOcc_prefix_iff hS hT hpref (by omega)).mpr hpT
            exact hspecS.2.2.2 (lS + 1) (by omega) hpS
        have hlt_rem : M - (pos + lS) < rem := by have := hspecS.1; omega
        rw [hlT_eq]
        exact congrArg (Nat.add 1) (ih (M - (pos + lS)) hlt_rem (pos + lS) rfl (by omega))
      . -- `pos + lS >= M`: this phrase covers `[pos, M)` in both `S` and `T`.
        have hlT_ge : M <= pos + lT := by
          by_cases hlS1 : lS = 1
          . have := hspecT.1; omega
          . have hpS : HasPrevOcc S pos lS := by
              match hspecS.2.2.1 with
              | Or.inl h1 => exact False.elim (hlS1 h1)
              | Or.inr hp => exact hp
            have hpSM : HasPrevOcc S pos (M - pos) := hasPrevOcc_prefix hpS (by omega)
            have hpTM : HasPrevOcc T pos (M - pos) :=
              (hasPrevOcc_prefix_iff hS hT hpref (by omega)).mp hpSM
            by_cases hltM : lT < M - pos
            . exact False.elim (hspecT.2.2.2 (M - pos) hltM hpTM)
            . omega
        rw [startsInList_parseFrom_before S (pos + lS) M hspecS.2.1 (by omega)]
        rw [startsInList_parseFrom_before T (pos + lT) M hspecT.2.1 hlT_ge]
    . have heq : pos = M := by omega
      rw [heq]
      rw [startsInList_parseFrom_before S M M hS (Nat.le_refl M)]
      rw [startsInList_parseFrom_before T M M hT (Nat.le_refl M)]

/-- Exact prefix phrase-start invariance: if `S` and `T` share their first `M` letters,
they have the exact same number of LZ77 phrase starts in `[0, M)`. -/
theorem startsIn_prefix_eq {alpha : Type} [DecidableEq alpha]
    (S T : List alpha) (M : Nat)
    (hS : M <= S.length) (hT : M <= T.length) (hpref : S.take M = T.take M) :
    startsIn T 0 M = startsIn S 0 M :=
  (startsInList_prefix_eq_from S T M hS hT hpref M 0 (by simp) (Nat.zero_le M)).symm

/-- Inline prefix monotonicity of self-overlapping LZ77: `|LZ77(S[0..N))| <= |LZ77(S)|`. -/
theorem lz77Size_take_le {alpha : Type} [DecidableEq alpha] (S : List alpha) (N : Nat) :
    lz77Size (S.take N) <= lz77Size S := by
  by_cases hN : N <= S.length
  . have hlen : (S.take N).length = N := by rw [List.length_take]; omega
    have hpref : S.take N = (S.take N).take N := by rw [List.take_take, Nat.min_self]
    have heq := startsIn_prefix_eq S (S.take N) N hN (by omega) hpref
    rw [<- startsIn_full (S.take N), hlen, heq, <- startsIn_full S]
    exact startsIn_mono S 0 0 N S.length (Nat.le_refl 0) hN
  . have htake : S.take N = S := List.take_of_length_le (by omega)
    rw [htake]
    exact Nat.le_refl _

/-! ## Section 4: Lemma 5 (Exact 0-Indexed and 1-Indexed Start Positions) -/

/-- Lemma 5 (Bille et al. CPM 2024, 0-indexed): every sub-substring `f[u .. u + len)` of a
non-fresh LZ77 phrase `f` has a previous occurrence in `T` before `f.start + u`. -/
theorem lemma5_phrase_sub_prev_occ {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (f : Phrase) (_hf : Membership.mem (lz77Parse T) f)
    (hprev : HasPrevOcc T f.start f.len)
    (u len : Nat) (hsub : u + len <= f.len) :
    HasPrevOcc T (f.start + u) len :=
  hasPrevOcc_sub hprev hsub

/-- Lemma 5 (exact 1-indexed formulation): for a non-fresh phrase `f` with 1-indexed start
`p1 = f.start + 1`, previous-occurrence distance `r > 0`, and `1 <= v <= w <= f.len`, the
substring `f[v..w]` starts at 1-indexed position `p1 + v - 1` and has an earlier occurrence
starting at 1-indexed position `p1 - r + v - 1 < p1 + v - 1`. -/
theorem lemma5_oneIndexed {alpha : Type} (T : List alpha) (f : Phrase)
    (r : Nat) (hr : 0 < r) (hrle : r <= f.start)
    (hocc : SubstringEq T (f.start - r) f.start f.len)
    (v w : Nat) (hv : 1 <= v) (hvw : v <= w) (hw : w <= f.len) :
    let p1 := f.start + 1
    let start1 := p1 + v - 1
    let prev1 := p1 - r + v - 1
    prev1 < start1 /\
    SubstringEq T (prev1 - 1) (start1 - 1) (w - v + 1) := by
  dsimp only
  have hsub : (v - 1) + (w - v + 1) <= f.len := by omega
  have hshift := substringEq_sub hocc hsub
  have h1 : f.start - r + (v - 1) = f.start + 1 - r + v - 1 - 1 := by omega
  have h2 : f.start + (v - 1) = f.start + 1 + v - 1 - 1 := by omega
  rw [h1, h2] at hshift
  exact And.intro (by omega) hshift

/-! ## Section 5: Regular Substring Sampling `SCS(S, m, d)` -/

/-- Number of regular length-`m` samples at stride `d` in a string of length `n`:
`k = 1 + (n - m) / d`. -/
def numSamples (n m d : Nat) : Nat :=
  1 + (n - m) / d

/-- The 0-indexed `j`-th length-`m` sample `s'_j = S[j*d .. j*d + m)`. -/
def sample {alpha : Type} (S : List alpha) (m d j : Nat) : List alpha :=
  slice S (j * d) m

/-- Sequentially concatenated substring sample `SCS(S, m, d) = s'_0 s'_1 ... s'_{k-1}`. -/
def scs {alpha : Type} (S : List alpha) (m d : Nat) : List alpha :=
  if d = 0 \/ S.length < m then []
  else (List.range (numSamples S.length m d)).flatMap (fun j => sample S m d j)

/-- Helper: length of `flatMap` when every mapped block has fixed length `m`. -/
theorem length_flatMap_const {alpha beta : Type} (l : List alpha) (g : alpha -> List beta) (m : Nat)
    (hlen : forall a, Membership.mem l a -> (g a).length = m) :
    (l.flatMap g).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.flatMap_cons, List.length_append, hlen a (List.mem_cons_self ..),
      ih (fun x hx => hlen x (List.mem_cons_of_mem a hx)), List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Helper: element access into `flatMap` of fixed-length `m` blocks over `List.range k`. -/
theorem getElem_flatMap_range_const {alpha : Type} (k m : Nat) (g : Nat -> List alpha)
    (hlen : forall j, j < k -> (g j).length = m)
    (j r : Nat) (hj : j < k) (hr : r < m)
    (hidx : j * m + r < ((List.range k).flatMap g).length) :
    ((List.range k).flatMap g)[j * m + r]'hidx = (g j)[r]'(by rw [hlen j hj]; exact hr) := by
  induction k generalizing j g with
  | zero => omega
  | succ k' ih =>
    have hprelen : ((List.range k').flatMap g).length = k' * m := by
      rw [length_flatMap_const (List.range k') g m
        (fun x hx => hlen x (Nat.lt_succ_of_lt (List.mem_range.mp hx))), List.length_range]
    have hstep_eq : (List.range (k' + 1)).flatMap g = (List.range k').flatMap g ++ g k' := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hidx' : j * m + r < ((List.range k').flatMap g ++ g k').length := by
      rw [<- hstep_eq]; exact hidx
    have hget : ((List.range (k' + 1)).flatMap g)[j * m + r]'hidx =
        ((List.range k').flatMap g ++ g k')[j * m + r]'hidx' := by
      congr 1
    rw [hget]
    by_cases hjk : j < k'
    . have hlt : j * m + r < ((List.range k').flatMap g).length := by
        rw [hprelen]
        have h1 : (j + 1) * m <= k' * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      rw [List.getElem_append_left hlt]
      exact ih g (fun x hx => hlen x (Nat.lt_succ_of_lt hx)) j hjk hlt
    . have heq : j = k' := by omega
      subst heq
      have hge : ((List.range j).flatMap g).length <= j * m + r := by
        rw [hprelen]; omega
      rw [List.getElem_append_right hge]
      have hsub : j * m + r - ((List.range j).flatMap g).length = r := by
        rw [hprelen]; omega
      simp only [hsub]

/-- Every sample `j < numSamples S.length m d` lies within `S`. -/
theorem sample_bound {alpha : Type} (S : List alpha) (m d j : Nat)
    (_hd : 0 < d) (hm : m <= S.length) (hj : j < numSamples S.length m d) :
    j * d + m <= S.length := by
  unfold numSamples at hj
  have hjle : j <= (S.length - m) / d := by omega
  have hmul : j * d <= ((S.length - m) / d) * d := Nat.mul_le_mul_right d hjle
  have hdiv : ((S.length - m) / d) * d <= S.length - m := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le (S.length - m) d
  omega

/-- Length of each sample `sample S m d j` is `m`. -/
theorem sample_length {alpha : Type} (S : List alpha) (m d j : Nat)
    (hd : 0 < d) (hm : m <= S.length) (hj : j < numSamples S.length m d) :
    (sample S m d j).length = m :=
  slice_length S (j * d) m (sample_bound S m d j hd hm hj)

/-- Length of `scs S m d` is `numSamples S.length m d * m`. -/
theorem scs_length {alpha : Type} (S : List alpha) (m d : Nat)
    (hd : 0 < d) (hm : m <= S.length) :
    (scs S m d).length = numSamples S.length m d * m := by
  unfold scs
  have hcond : Not (d = 0 \/ S.length < m) := by omega
  simp only [hcond, ite_false]
  rw [length_flatMap_const (List.range (numSamples S.length m d)) (fun j => sample S m d j) m
    (fun j hj => sample_length S m d j hd hm (List.mem_range.mp hj)), List.length_range]

/-- Element indexing into `scs S m d`: position `j * m + r` equals `S[j * d + r]`. -/
theorem scs_getElem {alpha : Type} (S : List alpha) (m d j r : Nat)
    (hd : 0 < d) (hm : m <= S.length)
    (hj : j < numSamples S.length m d) (hr : r < m)
    (hidx : j * m + r < (scs S m d).length) :
    (scs S m d)[j * m + r]'hidx =
      S[j * d + r]'(by have := sample_bound S m d j hd hm hj; omega) := by
  have hcond : Not (d = 0 \/ S.length < m) := by omega
  have heq_scs : scs S m d = (List.range (numSamples S.length m d)).flatMap (fun j => sample S m d j) := by
    unfold scs; simp [hcond]
  have hidx' : j * m + r <
      ((List.range (numSamples S.length m d)).flatMap (fun j => sample S m d j)).length := by
    rw [<- heq_scs]; exact hidx
  have hstep := getElem_flatMap_range_const (numSamples S.length m d) m
    (fun j => sample S m d j) (fun j' hj' => sample_length S m d j' hd hm hj') j r hj hr hidx'
  have hget : (scs S m d)[j * m + r]'hidx =
      ((List.range (numSamples S.length m d)).flatMap (fun j => sample S m d j))[j * m + r]'hidx' := by
    congr 1
  rw [hget, hstep]
  unfold sample
  exact slice_getElem S (j * d) m r (by rw [slice_length S (j * d) m (sample_bound S m d j hd hm hj)]; exact hr)

/-- Slice indexing into `scs S m d`: any slice inside sample `j` equals the corresponding slice of `S`. -/
theorem scs_slice_eq {alpha : Type} (S : List alpha) (m d j r len : Nat)
    (hd : 0 < d) (hm : m <= S.length)
    (hj : j < numSamples S.length m d) (hrlen : r + len <= m) :
    slice (scs S m d) (j * m + r) len = slice S (j * d + r) len := by
  have hlen_scs := scs_length S m d hd hm
  have hb1 : j * m + r + len <= (scs S m d).length := by
    rw [hlen_scs]
    have h1 : (j + 1) * m <= numSamples S.length m d * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hb2 : j * d + r + len <= S.length := by
    have := sample_bound S m d j hd hm hj; omega
  rw [slice_eq_iff (scs S m d) S (j * m + r) (j * d + r) len hb1 hb2]
  intro k hk
  have hassoc1 : j * m + r + k = j * m + (r + k) := by omega
  have hassoc2 : j * d + r + k = j * d + (r + k) := by omega
  simp only [hassoc1, hassoc2]
  exact scs_getElem S m d j (r + k) hd hm hj (by omega) (by omega)

/-- The first `m` letters of `scs S m d` equal `S.take m`. -/
theorem scs_take_first_sample {alpha : Type} (S : List alpha) (m d : Nat)
    (hd : 0 < d) (hm : m <= S.length) :
    (scs S m d).take m = S.take m := by
  have h0 : 0 < numSamples S.length m d := by
    unfold numSamples
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _)
  have h := scs_slice_eq S m d 0 0 m hd hm h0 (by omega)
  simpa [slice_start_zero] using h

/-- Helper: extensional congruence for `List.flatMap`. -/
private theorem list_flatMap_congr {alpha beta : Type} (l : List alpha) (f g : alpha -> List beta)
    (h : forall a, Membership.mem l a -> f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Truncating `S` to the aligned length `N = m + ((n - m) / d) * d` leaves `scs` unchanged. -/
theorem scs_take_aligned {alpha : Type} (S : List alpha) (m d : Nat)
    (hd : 0 < d) (hm : m <= S.length) :
    scs (S.take (m + ((S.length - m) / d) * d)) m d = scs S m d := by
  let q := (S.length - m) / d
  let N := m + q * d
  change scs (S.take N) m d = scs S m d
  have hNle : N <= S.length := by
    have hdiv : q * d <= S.length - m := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (S.length - m) d
    omega
  have hlenT : (S.take N).length = N := by rw [List.length_take]; omega
  have hnum : numSamples (S.take N).length m d = numSamples S.length m d := by
    unfold numSamples
    rw [hlenT]
    have hsub : N - m = q * d := by omega
    rw [hsub, Nat.mul_div_cancel q hd]
  unfold scs
  have hc1 : Not (d = 0 \/ (S.take N).length < m) := by omega
  have hc2 : Not (d = 0 \/ S.length < m) := by omega
  simp only [hc1, hc2, ite_false, hnum]
  apply list_flatMap_congr
  intro j hj
  have hjlt : j < numSamples S.length m d := List.mem_range.mp hj
  unfold sample
  apply slice_take_eq S N (j * d) m
  unfold numSamples at hjlt
  have hjm : j * d <= q * d := Nat.mul_le_mul_right d (by omega)
  omega

end PNP.BilleFG24LZ77AndSamplingCore

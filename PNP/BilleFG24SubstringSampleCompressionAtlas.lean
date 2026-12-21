/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BilleFG24UpperAndTightBoundsTheorem

/-!
# Tight Bounds for Compressing Substring Samples: Witnesses, Controls, and Atlas

This module completes the standalone Lean 4 stdlib formalization of Philip Bille, Christian
Mikkelsen Fuglsang, and Inge Li Gortz, *"Tight Bounds for Compressing Substring Samples"*
(*CPM 2024*, LIPIcs Vol. 296, Art. 9, pp. 9:1-9:14, `doi:10.4230/LIPIcs.CPM.2024.9`), importing
only `PNP.BilleFG24UpperAndTightBoundsTheorem`:

1. **Concrete and Symbolic Witnesses (Section 1):**
   - Minimal Theorem 3 `-1` binary witness (`m = 4, d = 2`: `[0, 0, 0, 1, 0, 1, 1, 0, 1, 0]`,
     `6 -> 5`) and higher-parameter Theorem 3 witnesses `(d = 2, m = 6)` and `(d = 3, m = 6)`
     (`7 -> 6`).
   - Fresh-letter Case-1 boundary witness (`[0, 0, 0, 1, 0, 0]`, `m = 4, d = 2`), where the phrase
     overlapping position `m - 1` is a fresh single letter with no previous occurrence.
   - Concrete Theorem 2 witnesses at `(d = 3, m = 6)` for `n = 6`, `n = 9`, and unaligned padded
     `n = 10`.
   - Symbolic unaligned truncation witness `0^m 1` (`m >= 2, d >= 2`), showing `|LZ77(S)| = 3` vs.
     `|LZ77(SCS(S, m, d))| = 2 = 3 - 1` and demonstrating why `n % d = m % d` is essential in
     Theorem 3.
2. **Non-Overlapping LZ77 Negative Control (Section 2):**
   - Computable greedy non-overlapping LZ77 parser (`HasNonOverlapPrevOcc`, `lz77NoParse`,
     `lz77NoSize`) with soundness/completeness and greedy-phrase specification.
   - Refutes both Theorem 2 tightness at `(3, 6, 9)` (`9 != 8 + 2`) and Theorem 3 improvement at
     `(2, 4)` (`7 != 7 - 1`, `7 <= 7`) under non-overlapping parsing.
3. **Stride `d = 2` Theorem 2 Negative Control (Section 3):**
   - Exact symbolic parse sizes for `S = thm2Word 2 m (m + (k - 1) * 2)` (`2 * k + 1` vs. `3 * k`
     for all `m >= 4, k >= 1`), proving the construction falls short of the Theorem 1 upper bound
     by exactly `k - 1` for every `k >= 2, m >= 4`.
4. **Unified Capstone Atlas (Section 4):**
   - `BilleFG24Atlas` and `billeFG24_atlas` bundling all core lemmas, Cases 1-3, Theorems 1-3,
     concrete and symbolic witnesses, and both negative controls.
-/

set_option autoImplicit false

namespace PNP.BilleFG24SubstringSampleCompressionAtlas

open PNP.BilleFG24LZ77AndSamplingCore
open PNP.BilleFG24UpperAndTightBoundsTheorem

/-! ## Section 1: Concrete Computational and Symbolic Witnesses -/

/-- Minimal `(m = 4, d = 2)` binary witness achieving `|LZ77(SCS(S, 4, 2))| = |LZ77(S)| - 1`. -/
def thm3MinWitness : List Nat := [0, 0, 0, 1, 0, 1, 1, 0, 1, 0]

/-- Computational verification of the minimal Theorem 3 `-1` witness (`m = 4, d = 2`: `6 -> 5`). -/
theorem witness_thm3_min :
    thm3Word 2 4 = thm3MinWitness /\
    lz77Size thm3MinWitness = 6 /\
    lz77Size (scs thm3MinWitness 4 2) = 5 /\
    lz77Size (scs thm3MinWitness 4 2) = lz77Size thm3MinWitness - 1 := by
  decide

/-- Computational verification of additional Theorem 3 witnesses `(d = 2, m = 6)` and
`(d = 3, m = 6)`, both compressing from `7` phrases to `6` phrases. -/
theorem witness_thm3_additional :
    (lz77Size (thm3Word 2 6) = 7 /\
     lz77Size (scs (thm3Word 2 6) 6 2) = 6 /\
     lz77Size (scs (thm3Word 2 6) 6 2) = lz77Size (thm3Word 2 6) - 1) /\
    (lz77Size (thm3Word 3 6) = 7 /\
     lz77Size (scs (thm3Word 3 6) 6 3) = 6 /\
     lz77Size (scs (thm3Word 3 6) 6 3) = lz77Size (thm3Word 3 6) - 1) := by
  decide

/-- Fresh-letter Case-1 boundary witness `[0, 0, 0, 1, 0, 0]` (`m = 4, d = 2`). -/
def case1FreshBoundaryWitness : List Nat := [0, 0, 0, 1, 0, 0]

/-- Computational verification of the fresh-letter Case-1 boundary witness: the phrase
overlapping `m - 1 = 3` is `{ start := 3, len := 1 }`, has no previous occurrence, and both
`S` and `SCS(S, 4, 2)` have exactly `3` phrase starts in `[0, 4)`. -/
theorem witness_case1_fresh_boundary :
    Membership.mem (lz77Parse case1FreshBoundaryWitness) { start := 3, len := 1 } /\
    Not (HasPrevOcc case1FreshBoundaryWitness 3 1) /\
    startsIn case1FreshBoundaryWitness 0 4 = 3 /\
    startsIn (scs case1FreshBoundaryWitness 4 2) 0 4 = 3 /\
    startsIn (scs case1FreshBoundaryWitness 4 2) 3 4 = 1 := by
  decide

/-- Concrete computational Theorem 2 tightness witnesses at `d = 3, m = 6` for `n = 6` (`k = 1`),
`n = 9` (`k = 2`), and padded unaligned `n = 10` (`(10 - 6) % 3 = 1`). -/
theorem witness_thm2_concrete :
    (numSamples 6 6 3 = 1 /\
     lz77Size (thm2Word 3 6 6) = 4 /\
     lz77Size (scs (thm2Word 3 6 6) 6 3) = 4 /\
     lz77Size (scs (thm2Word 3 6 6) 6 3) = lz77Size (thm2Word 3 6 6) + 2 * ((6 - 6) / 3)) /\
    (numSamples 9 6 3 = 2 /\
     lz77Size (thm2Word 3 6 9) = 6 /\
     lz77Size (scs (thm2Word 3 6 9) 6 3) = 8 /\
     lz77Size (scs (thm2Word 3 6 9) 6 3) = lz77Size (thm2Word 3 6 9) + 2 * ((9 - 6) / 3)) /\
    (numSamples 10 6 3 = 2 /\
     (10 - 6) % 3 = 1 /\
     lz77Size (thm2Word 3 6 10) = 6 /\
     lz77Size (scs (thm2Word 3 6 10) 6 3) = 8 /\
     lz77Size (scs (thm2Word 3 6 10) 6 3) = lz77Size (thm2Word 3 6 10) + 2 * ((10 - 6) / 3)) := by
  decide

/-- Exact LZ77 parse size of a unary string `List.replicate m 0` for `m >= 2`. -/
theorem lz77Size_replicate_zero (m : Nat) (hm : 2 <= m) :
    lz77Size (List.replicate m 0) = 2 := by
  have hdone : IsLZ77ParseFrom (List.replicate m 0) m [] := by
    have h := IsLZ77ParseFrom.done (T := List.replicate m 0); rw [List.length_replicate] at h; exact h
  have hparse : IsLZ77Parse (List.replicate m 0)
      [{ start := 0, len := 1 }, { start := 1, len := m - 1 }] := by
    have hrun := isLZ77ParseFrom_fresh_run (List.replicate m 0) 0 0 m [] (by omega)
      (by rw [List.length_replicate]; exact Nat.le_refl m)
      (by intro y hy; omega) (by intro y _ hy2; simp)
      (by intro hlt; rw [List.length_replicate] at hlt; omega) hdone
    simpa [IsLZ77Parse] using hrun
  rw [isLZ77Parse_size hparse]; rfl

/-- Exact LZ77 parse size of `List.replicate m 0 ++ [1]` for `m >= 2` is `3`. -/
theorem lz77Size_replicate_zero_append_one (m : Nat) (hm : 2 <= m) :
    lz77Size (List.replicate m 0 ++ [1]) = 3 := by
  let S := List.replicate m 0 ++ [1]
  have hlen : S.length = m + 1 := by simp [S]
  have hget_lt : forall y (hy : y < m), S[y]'(by rw [hlen]; omega) = 0 := by
    intro y hy; simp [S, List.getElem_append_left (by simp; omega : y < (List.replicate m 0).length)]
  have hget_m : S[m]'(by rw [hlen]; omega) = 1 := by
    simp [S, List.getElem_append_right (by simp : (List.replicate m 0).length <= m)]
  have hg_last : IsGreedyPhrase S m 1 := by
    apply isGreedyPhrase_of_succ_not (Nat.le_refl 1) (by rw [hlen]; omega) (Or.inl rfl)
    intro hocc; have := hasPrevOcc_le_length hocc; omega
  have htail : IsLZ77ParseFrom S m [{ start := m, len := 1 }] := by
    apply IsLZ77ParseFrom.step m 1 [] (by rw [hlen]; omega) hg_last
    have hdone := IsLZ77ParseFrom.done (T := S); rw [hlen] at hdone; exact hdone
  have hparse : IsLZ77Parse S
      [{ start := 0, len := 1 }, { start := 1, len := m - 1 }, { start := m, len := 1 }] := by
    have hrun := isLZ77ParseFrom_fresh_run S 0 0 m [{ start := m, len := 1 }] (by omega)
      (by rw [hlen]; omega) (by intro y hy; omega) (by intro y _ hy2; exact hget_lt y hy2)
      (by intro _hlt y hy; rw [hget_lt y hy, hget_m]; decide) htail
    simpa [IsLZ77Parse] using hrun
  rw [isLZ77Parse_size hparse]; rfl

/-- Symbolic unaligned truncation witness (Bille et al., CPM 2024, p. 9:4): for all `m >= 2` and
`d >= 2`, sampling `S = 0^m 1` drops the final `1`, yielding `SCS(S, m, d) = 0^m`,
`|LZ77(S)| = 3`, and `|LZ77(SCS(S, m, d))| = 2 = |LZ77(S)| - 1`. This shows why the alignment
hypothesis `n % d = m % d` is essential for Theorem 3 to be nontrivial. -/
theorem witness_unaligned_truncation (m d : Nat) (hm : 2 <= m) (hd : 2 <= d) :
    let S := List.replicate m 0 ++ [1]
    S.length % d != m % d /\
    scs S m d = List.replicate m 0 /\
    lz77Size S = 3 /\
    lz77Size (scs S m d) = 2 /\
    lz77Size (scs S m d) = lz77Size S - 1 := by
  dsimp only
  let S := List.replicate m 0 ++ [1]
  have hlen : S.length = m + 1 := by simp [S]
  have hmod_ne : S.length % d != m % d := by
    rw [hlen, Nat.add_mod m 1 d, Nat.mod_eq_of_lt (by omega : 1 < d)]
    have hmd : m % d < d := Nat.mod_lt m (by omega)
    by_cases hlt : m % d + 1 < d
    . rw [Nat.mod_eq_of_lt hlt]; simp
    . have heq : m % d + 1 = d := (by omega); rw [heq, Nat.mod_self]; simp; omega
  have hnum : numSamples S.length m d = 1 := by
    unfold numSamples; rw [hlen]
    have hsub : m + 1 - m = 1 := (by omega); rw [hsub, Nat.div_eq_of_lt (by omega)]
  have hscs : scs S m d = List.replicate m 0 := by
    unfold scs
    have hcond : Not (d = 0 \/ S.length < m) := (by omega)
    simp only [hcond, ite_false, hnum]
    have hr1 : List.range 1 = [0] := rfl
    rw [hr1, List.flatMap_singleton]; unfold sample; simp only [Nat.zero_mul, slice_start_zero]
    simp [S]
  have hszS : lz77Size S = 3 := lz77Size_replicate_zero_append_one m hm
  have hszScs : lz77Size (scs S m d) = 2 := by rw [hscs]; exact lz77Size_replicate_zero m hm
  exact And.intro hmod_ne (And.intro hscs (And.intro hszS (And.intro hszScs (by rw [hszS, hszScs]))))

/-! ## Section 2: Negative Control 1 (Non-Overlapping LZ77) -/

/-- Non-overlapping previous occurrence: `T[pos .. pos + len)` occurs at some `prev < pos`
whose range `[prev, prev + len)` does not overlap `[pos, pos + len)` (`prev + len <= pos`). -/
def HasNonOverlapPrevOcc {alpha : Type} (T : List alpha) (pos len : Nat) : Prop :=
  exists prev : Nat, prev < pos /\ prev + len <= pos /\ SubstringEq T prev pos len
/-- Downward closure of `HasNonOverlapPrevOcc` for shorter prefixes. -/
theorem hasNonOverlapPrevOcc_prefix {alpha : Type} {T : List alpha} {pos len len' : Nat}
    (h : HasNonOverlapPrevOcc T pos len) (hle : len' <= len) :
    HasNonOverlapPrevOcc T pos len' := by
  match h with
  | Exists.intro prev (And.intro hlt (And.intro hno hsub)) =>
    exact Exists.intro prev (And.intro hlt (And.intro (by omega) (substringEq_prefix hsub hle)))
/-- `HasNonOverlapPrevOcc` requires the target substring to fit inside `T`. -/
theorem hasNonOverlapPrevOcc_le_length {alpha : Type} {T : List alpha} {pos len : Nat}
    (h : HasNonOverlapPrevOcc T pos len) : pos + len <= T.length := by
  match h with
  | Exists.intro _ (And.intro _ (And.intro _ heq)) => exact heq.2.1

/-- Computable Boolean decision procedure for `HasNonOverlapPrevOcc`. -/
def hasNonOverlapPrevOccBool {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos len : Nat) : Bool :=
  decide (pos + len <= T.length) &&
    (List.range pos).any
      (fun prev => decide (prev + len <= pos /\ slice T prev len = slice T pos len))
/-- Soundness and completeness of `hasNonOverlapPrevOccBool`. -/
theorem hasNonOverlapPrevOccBool_eq_true_iff {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos len : Nat) :
    hasNonOverlapPrevOccBool T pos len = true <-> HasNonOverlapPrevOcc T pos len := by
  unfold hasNonOverlapPrevOccBool HasNonOverlapPrevOcc SubstringEq
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  constructor
  . intro h; match h with
    | And.intro hle (Exists.intro prev (And.intro hlt (And.intro hno heq))) =>
      exact Exists.intro prev (And.intro hlt (And.intro hno (And.intro (by omega) (And.intro hle heq))))
  . intro h; match h with
    | Exists.intro prev (And.intro hlt (And.intro hno (And.intro _ (And.intro hle heq)))) =>
      exact And.intro hle (Exists.intro prev (And.intro hlt (And.intro hno heq)))
/-- Greedy non-overlapping LZ77 phrase condition at position `pos`. -/
def IsNonOverlapGreedyPhrase {alpha : Type} (T : List alpha) (pos len : Nat) : Prop :=
  1 <= len /\ pos + len <= T.length /\
  (len = 1 \/ HasNonOverlapPrevOcc T pos len) /\
  (forall l', len < l' -> Not (HasNonOverlapPrevOcc T pos l'))
/-- Downward scan helper finding the longest non-overlapping previous occurrence `<= cand`. -/
def longestNonOverlapAux {alpha : Type} [DecidableEq alpha] (T : List alpha) (pos : Nat) :
    Nat -> Nat
  | 0 => 0
  | cand + 1 =>
    if hasNonOverlapPrevOccBool T pos (cand + 1) then cand + 1
    else longestNonOverlapAux T pos cand
/-- Upper bound on `longestNonOverlapAux`. -/
private theorem longestNonOverlapAux_le {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos cand : Nat) : longestNonOverlapAux T pos cand <= cand := by
  induction cand with
  | zero => exact Nat.le_refl 0
  | succ k ih => unfold longestNonOverlapAux; split; exact Nat.le_refl (k + 1); omega
/-- Positive outputs of `longestNonOverlapAux` satisfy `HasNonOverlapPrevOcc`. -/
private theorem longestNonOverlapAux_hasOcc {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos cand : Nat) (hpos : 0 < longestNonOverlapAux T pos cand) :
    HasNonOverlapPrevOcc T pos (longestNonOverlapAux T pos cand) := by
  induction cand with
  | zero => simp [longestNonOverlapAux] at hpos
  | succ k ih =>
    unfold longestNonOverlapAux at hpos |-
    split at hpos
    . rename_i htrue; simp only [htrue, ite_true]
      exact (hasNonOverlapPrevOccBool_eq_true_iff T pos (k + 1)).mp htrue
    . rename_i hfalse; simp only [hfalse]; exact ih hpos
/-- Maximality of `longestNonOverlapAux` over all candidate lengths `<= cand`. -/
private theorem longestNonOverlapAux_max {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos cand l' : Nat)
    (hle : l' <= cand) (hgt : longestNonOverlapAux T pos cand < l') :
    Not (HasNonOverlapPrevOcc T pos l') := by
  induction cand with
  | zero => omega
  | succ k ih =>
    unfold longestNonOverlapAux at hgt
    split at hgt
    . omega
    . rename_i hfalse
      by_cases heq : l' = k + 1
      . subst heq; intro hp
        have ht := (hasNonOverlapPrevOccBool_eq_true_iff T pos (k + 1)).mpr hp
        rw [ht] at hfalse; exact hfalse rfl
      . exact ih (by omega) hgt
/-- Computable greedy non-overlapping LZ77 phrase length at position `pos`. -/
def lz77NoPhraseLen {alpha : Type} [DecidableEq alpha] (T : List alpha) (pos : Nat) : Nat :=
  let m := longestNonOverlapAux T pos (T.length - pos)
  if m = 0 then 1 else m
/-- `lz77NoPhraseLen` satisfies `IsNonOverlapGreedyPhrase` whenever `pos < T.length`. -/
theorem lz77NoPhraseLen_spec {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (pos : Nat) (hpos : pos < T.length) :
    IsNonOverlapGreedyPhrase T pos (lz77NoPhraseLen T pos) := by
  unfold lz77NoPhraseLen; dsimp only
  have hle := longestNonOverlapAux_le T pos (T.length - pos)
  split
  . rename_i hm0
    refine And.intro (by omega) (And.intro (by omega) (And.intro (Or.inl rfl) ?_))
    intro l' hlt hp
    have hbound : l' <= T.length - pos := by have := hasNonOverlapPrevOcc_le_length hp; omega
    exact longestNonOverlapAux_max T pos (T.length - pos) l' hbound (by omega) hp
  . rename_i hmne
    have hposm : 0 < longestNonOverlapAux T pos (T.length - pos) := by omega
    refine And.intro (by omega) (And.intro (by omega)
      (And.intro (Or.inr (longestNonOverlapAux_hasOcc T pos (T.length - pos) hposm)) ?_))
    intro l' hlt hp
    have hbound : l' <= T.length - pos := by have := hasNonOverlapPrevOcc_le_length hp; omega
    exact longestNonOverlapAux_max T pos (T.length - pos) l' hbound hlt hp
/-- Fuel-indexed computable greedy non-overlapping LZ77 parser starting at `pos`. -/
def lz77NoParseAux {alpha : Type} [DecidableEq alpha] (T : List alpha) :
    Nat -> Nat -> List Phrase
  | _, 0 => []
  | pos, fuel + 1 =>
    if pos < T.length then
      let l := lz77NoPhraseLen T pos
      { start := pos, len := l } :: lz77NoParseAux T (pos + l) fuel
    else []
/-- Computable greedy non-overlapping LZ77 parse of `T`. -/
def lz77NoParse {alpha : Type} [DecidableEq alpha] (T : List alpha) : List Phrase :=
  lz77NoParseAux T 0 T.length
/-- Number of phrases in the greedy non-overlapping LZ77 parse of `T`. -/
def lz77NoSize {alpha : Type} [DecidableEq alpha] (T : List alpha) : Nat :=
  (lz77NoParse T).length

/-- Negative control 1a: non-overlapping LZ77 fails the Theorem 2 tightness construction at
`(d = 3, m = 6, n = 9)` (`|LZ77_no(S)| = 8` and `|LZ77_no(SCS(S, 6, 3))| = 9 != 8 + 2`). -/
theorem neg_control_non_overlap_thm2 :
    let S := thm2Word 3 6 9
    lz77NoSize S = 8 /\
    lz77NoSize (scs S 6 3) = 9 /\
    lz77NoSize (scs S 6 3) != lz77NoSize S + 2 * ((9 - 6) / 3) := by
  decide

/-- Negative control 1b: non-overlapping LZ77 fails the Theorem 3 `-1` improvement construction at
`(d = 2, m = 4)` (`|LZ77_no(S)| = 7` and `|LZ77_no(SCS(S, 4, 2))| = 7 != 7 - 1`). -/
theorem neg_control_non_overlap_thm3 :
    lz77NoSize thm3MinWitness = 7 /\
    lz77NoSize (scs thm3MinWitness 4 2) = 7 /\
    lz77NoSize (scs thm3MinWitness 4 2) != lz77NoSize thm3MinWitness - 1 /\
    lz77NoSize thm3MinWitness <= lz77NoSize (scs thm3MinWitness 4 2) := by
  decide

/-! ## Section 3: Negative Control 2 (Stride `d = 2` Shortfall in Theorem 2) -/

/-- Elementary arithmetic helper: `(j + 1) * c = j * c + c`. -/
private theorem succ_mul_eq_d2 (j c : Nat) : (j + 1) * c = j * c + c := by rw [Nat.add_mul, Nat.one_mul]
/-- Elementary arithmetic helper: `(j - 1) * c + c = j * c` for `1 <= j`. -/
private theorem mul_sub_one_add_d2 (j c : Nat) (hj : 1 <= j) : (j - 1) * c + c = j * c := by
  have h1 : (j - 1 + 1) * c = j * c := congrArg (fun z => z * c) (Nat.sub_add_cancel hj)
  rw [succ_mul_eq_d2] at h1; exact h1
/-- Sample count for `n = m + (k - 1) * 2` at stride `d = 2` is `k` (for `1 <= k`). -/
private theorem d2_numSamples (m k : Nat) (hk : 1 <= k) :
    numSamples (m + (k - 1) * 2) m 2 = k := by
  unfold numSamples
  have hsub : m + (k - 1) * 2 - m = (k - 1) * 2 := (by omega)
  rw [hsub, Nat.mul_div_cancel (k - 1) (by omega)]; omega
/-- Unified character lookup for `thm2Char 2 m k x` on run `c` (`1 <= c <= k`). -/
private theorem d2_thm2Char_run_or_last (m k c x : Nat)
    (hc1 : 1 <= c) (hck : c <= k)
    (hlo : m - 2 + 1 + (c - 1) * 2 <= x) (hhi : x < m - 2 + 1 + c * 2) :
    thm2Char 2 m k x = c := by
  by_cases hlt : c < k
  . exact thm2Char_run 2 m k c x (by omega) hc1 hlt hlo hhi
  . have heq : c = k := (by omega); rw [heq] at hlo |-; exact thm2Char_last 2 m k x (by omega) (by omega) hlo
/-- Explicit LZ77 phrase list for runs `k - r .. k` of `thm2Word 2 m (m + (k - 1) * 2)`. -/
private def d2TailPhrases (m k : Nat) : Nat -> List Phrase
  | 0 => [{ start := m - 1 + (k - 1) * 2, len := 1 }]
  | r + 1 =>
    let c := k - (r + 1); let s := m - 1 + (c - 1) * 2
    { start := s, len := 1 } :: { start := s + 1, len := 1 } :: d2TailPhrases m k r
/-- Length of `d2TailPhrases m k r` is `2 * r + 1`. -/
private theorem d2TailPhrases_length (m k r : Nat) : (d2TailPhrases m k r).length = 2 * r + 1 := by
  induction r with
  | zero => rfl
  | succ r' ih => unfold d2TailPhrases; dsimp only; rw [List.length_cons, List.length_cons, ih]; omega

/-- `d2TailPhrases` is the exact greedy LZ77 parse of runs `k - r .. k` when `d = 2`. -/
private theorem d2TailPhrases_parse (m k : Nat) (hm : 4 <= m) (hk : 1 <= k) :
    forall r, r <= k - 1 ->
      IsLZ77ParseFrom (thm2Word 2 m (m + (k - 1) * 2)) (m - 1 + (k - 1 - r) * 2)
        (d2TailPhrases m k r) := by
  let n := m + (k - 1) * 2
  have hnum : numSamples n m 2 = k := d2_numSamples m k hk
  have hlen : (thm2Word 2 m n).length = n := thm2Word_length 2 m n
  intro r
  induction r with
  | zero =>
    intro _; unfold d2TailPhrases; simp only [Nat.sub_zero]
    have hg : IsGreedyPhrase (thm2Word 2 m n) (m - 1 + (k - 1) * 2) 1 := by
      apply isGreedyPhrase_of_succ_not (Nat.le_refl 1) (by rw [hlen]; omega) (Or.inl rfl)
      intro hocc; have := hasPrevOcc_le_length hocc; omega
    apply IsLZ77ParseFrom.step (m - 1 + (k - 1) * 2) 1 [] (by rw [hlen]; omega) hg
    have hdone := IsLZ77ParseFrom.done (T := thm2Word 2 m n)
    have hend : m - 1 + (k - 1) * 2 + 1 = (thm2Word 2 m n).length := by rw [hlen]; omega
    rw [hend]; exact hdone
  | succ r' ih =>
    intro hr; unfold d2TailPhrases; dsimp only
    let c := k - (r' + 1)
    have hc1 : 1 <= c := (by omega); have hck : c < k := (by omega)
    have hsub1 : c - 1 = k - 1 - (r' + 1) := (by omega); have hsub2 : k - 1 - r' = c := (by omega)
    have hnext := ih (by omega); rw [hsub2] at hnext; rw [<- hsub1]
    have hrun := isLZ77ParseFrom_fresh_run (thm2Word 2 m n) c
      (m - 1 + (c - 1) * 2) (m - 1 + c * 2) (d2TailPhrases m k r')
      (by omega) (by rw [hlen]; omega)
      (by intro y hy; rw [thm2Word_getElem, hnum]
          have := thm2Char_lt_before 2 m k c y (by omega) hc1 (by omega); simp; omega)
      (by intro y hy1 hy2; rw [thm2Word_getElem, hnum]
          exact thm2Char_run 2 m k c y (by omega) hc1 hck (by omega) (by omega))
      (by intro _hlt y hy; rw [thm2Word_getElem, thm2Word_getElem, hnum]
          have hlt := thm2Char_lt_before 2 m k (c + 1) y (by omega) (by omega) (by omega)
          have hval := d2_thm2Char_run_or_last m k (c + 1) (m - 1 + c * 2)
            (by omega) (by omega) (by omega) (by omega)
          rw [hval]; simp; omega)
      hnext
    have hlen1 : m - 1 + c * 2 - (m - 1 + (c - 1) * 2) - 1 = 1 := (by omega)
    rw [hlen1] at hrun; exact hrun

/-- Exact LZ77 parse size of the Theorem 2 word at `d = 2`: `|LZ77(S)| = 2 * k + 1`
(one less than `2 * k + 2` because the final run of length `d - 1 = 1` takes only one phrase). -/
theorem thm2Word_d2_lz77Size (m k : Nat) (hm : 4 <= m) (hk : 1 <= k) :
    lz77Size (thm2Word 2 m (m + (k - 1) * 2)) = 2 * k + 1 := by
  let n := m + (k - 1) * 2
  have hnum : numSamples n m 2 = k := d2_numSamples m k hk
  have htail := d2TailPhrases_parse m k hm hk (k - 1) (Nat.le_refl _)
  simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at htail
  have hfull : IsLZ77Parse (thm2Word 2 m n)
      ({ start := 0, len := 1 } :: { start := 1, len := m - 2 } :: d2TailPhrases m k (k - 1)) := by
    have hrun := isLZ77ParseFrom_fresh_run (thm2Word 2 m n) 0 0 (m - 1)
      (d2TailPhrases m k (k - 1)) (by omega) (by rw [thm2Word_length]; omega)
      (by intro y hy; omega)
      (by intro y _ hy2; rw [thm2Word_getElem]; exact thm2Char_zero 2 m _ y (by omega))
      (by intro _hlt y hy; rw [thm2Word_getElem, thm2Word_getElem, hnum, thm2Char_zero 2 m _ y (by omega)]
          have hval := d2_thm2Char_run_or_last m k 1 (m - 1) (Nat.le_refl 1) hk (by omega) (by omega)
          rw [hval]; decide)
      htail
    have hsub : m - 1 - 0 - 1 = m - 2 := (by omega); rw [hsub] at hrun; exact hrun
  rw [isLZ77Parse_size hfull, List.length_cons, List.length_cons, d2TailPhrases_length]; omega

/-- Helper: element lookup in `scs (thm2Word 2 m (m + (k - 1) * 2)) m 2`. -/
private theorem d2Scs_getElem (m k j r : Nat)
    (hk : 1 <= k) (hj : j < k) (hr : r < m)
    (hidx : j * m + r < (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2).length) :
    (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2)[j * m + r]'hidx =
      thm2Char 2 m k (j * 2 + r) := by
  let n := m + (k - 1) * 2
  have hlen := thm2Word_length 2 m n; have hnum := d2_numSamples m k hk
  rw [scs_getElem (thm2Word 2 m n) m 2 j r (by omega) (by rw [hlen]; omega)
      (by rw [hlen, hnum]; exact hj) hr hidx, thm2Word_getElem, hnum]
/-- Helper: every position `t < j * m + (m - 1)` in the `d = 2` sampled string has letter `< j + 1`. -/
private theorem d2Scs_lt_before (m k j t : Nat)
    (hm : 4 <= m) (hk : 1 <= k) (hj : j < k) (ht : t < j * m + (m - 1))
    (hidx : t < (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2).length) :
    (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2)[t]'hidx < j + 1 := by
  let q := t / m; let r := t % m
  have hr : r < m := Nat.mod_lt t (by omega)
  have hteq : q * m + r = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t m
  have hqle : q <= j := by
    by_cases hgt : j + 1 <= q
    . have := Nat.mul_le_mul_right m hgt; have := succ_mul_eq_d2 j m; omega
    . omega
  have hget := d2Scs_getElem m k q r hk (by omega) hr (by rw [hteq]; exact hidx)
  have hget' : (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2)[t]'hidx =
      thm2Char 2 m k (q * 2 + r) := by simpa [hteq] using hget
  rw [hget']; apply thm2Char_lt_before 2 m k (j + 1) (q * 2 + r) (by omega) (by omega)
  by_cases hqj : q < j
  . omega
  . have hqeq : q = j := (by omega); rw [hqeq] at hteq |-; omega
/-- Helper: for `1 <= j < k`, the unique position `t < j * m + (m - 3)` in the `d = 2` sampled
string with letter `j` is `t = j * m - 1` (the final letter of sample `j - 1`). -/
private theorem d2Scs_eq_j_unique (m k j t : Nat)
    (hm : 4 <= m) (hk : 1 <= k) (hj1 : 1 <= j) (hj : j < k)
    (ht : t < j * m + (m - 3))
    (hidx : t < (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2).length)
    (heq : (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2)[t]'hidx = j) :
    t = j * m - 1 := by
  let q := t / m; let r := t % m
  have hr : r < m := Nat.mod_lt t (by omega)
  have hteq : q * m + r = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t m
  have hqle : q <= j := by
    by_cases hgt : j + 1 <= q
    . have := Nat.mul_le_mul_right m hgt; have := succ_mul_eq_d2 j m; omega
    . omega
  have hget := d2Scs_getElem m k q r hk (by omega) hr (by rw [hteq]; exact hidx)
  have hval : thm2Char 2 m k (q * 2 + r) = j := by
    have h1 : (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2)[t]'hidx =
        thm2Char 2 m k (q * 2 + r) := by simpa [hteq] using hget
    rw [<- h1, heq]
  have hge : m - 2 + 1 + (j - 1) * 2 <= q * 2 + r := by
    by_cases hlt : q * 2 + r < m - 2 + 1 + (j - 1) * 2
    . have := thm2Char_lt_before 2 m k j (q * 2 + r) (by omega) hj1 hlt; omega
    . omega
  by_cases hqj : q = j
  . rw [hqj] at hteq hge; omega
  . by_cases hqjm1 : q = j - 1
    . rw [hqjm1] at hteq hge; have := mul_sub_one_add_d2 j m hj1; omega
    . omega
/-- Explicit 3-phrase-per-sample LZ77 phrase list for the last `r` samples of the `d = 2` word. -/
private def d2ScsPhrases (m k : Nat) : Nat -> List Phrase
  | 0 => []
  | r + 1 =>
    let j := k - (r + 1)
    if j = 0 then
      { start := 0, len := 1 } :: { start := 1, len := m - 2 } ::
      { start := m - 1, len := 1 } :: d2ScsPhrases m k r
    else
      { start := j * m, len := m - 2 } :: { start := j * m + (m - 2), len := 1 } ::
      { start := j * m + (m - 1), len := 1 } :: d2ScsPhrases m k r
/-- Length of `d2ScsPhrases m k r` is `3 * r`. -/
private theorem d2ScsPhrases_length (m k r : Nat) : (d2ScsPhrases m k r).length = 3 * r := by
  induction r with
  | zero => rfl
  | succ r' ih => unfold d2ScsPhrases; dsimp only; split <;> simp only [List.length_cons] <;> omega
/-- Inductive proof that `d2ScsPhrases` is the exact greedy LZ77 parse of the `d = 2` sampled string. -/
private theorem d2ScsPhrases_parse (m k : Nat) (hm : 4 <= m) (hk : 1 <= k) :
    forall r, r <= k ->
      IsLZ77ParseFrom (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2) ((k - r) * m)
        (d2ScsPhrases m k r) := by
  have hlenS : (thm2Word 2 m (m + (k - 1) * 2)).length = m + (k - 1) * 2 :=
    thm2Word_length 2 m (m + (k - 1) * 2)
  have hnum : numSamples (m + (k - 1) * 2) m 2 = k := d2_numSamples m k hk
  have hlenT : (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2).length = k * m := by
    rw [scs_length _ m 2 (by omega) (by rw [hlenS]; omega), hlenS, hnum]
  intro r
  induction r with
  | zero =>
    intro _; simp only [Nat.sub_zero, d2ScsPhrases]; rw [<- hlenT]; exact IsLZ77ParseFrom.done
  | succ r' ih =>
    intro hrk
    let j := k - (r' + 1)
    have hj_lt : j < k := (by omega); have hj1_eq : j + 1 = k - r' := (by omega)
    have hrest : IsLZ77ParseFrom (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2) ((j + 1) * m)
        (d2ScsPhrases m k r') := by rw [hj1_eq]; exact ih (by omega)
    have hjm_exp := succ_mul_eq_d2 j m
    have hjm_bound : (j + 1) * m <= (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2).length := by
      rw [hlenT]; exact Nat.mul_le_mul_right m (by omega)
    have hval_last : (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2)[j * m + (m - 1)]'(by omega) = j + 1 := by
      rw [d2Scs_getElem m k j (m - 1) hk hj_lt (by omega) (by omega)]
      exact d2_thm2Char_run_or_last m k (j + 1) (j * 2 + (m - 1))
        (by omega) (by omega) (by omega) (by omega)
    have hg_last : IsGreedyPhrase (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2) (j * m + (m - 1)) 1 := by
      apply isGreedyPhrase_of_succ_not (Nat.le_refl 1) (by omega) (Or.inl rfl)
      intro hocc
      match hasPrevOcc_prefix hocc (Nat.le_succ 1) with
      | Exists.intro prev (And.intro hlt hsub) =>
        have heq := (slice_eq_iff _ _ prev (j * m + (m - 1)) 1 hsub.1 hsub.2.1).mp hsub.2.2 0 (by omega)
        simp only [Nat.add_zero] at heq; rw [hval_last] at heq
        have := d2Scs_lt_before m k j prev hm hk hj_lt hlt (by omega); omega
    have htail1 : IsLZ77ParseFrom (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2) (j * m + (m - 1))
        ({ start := j * m + (m - 1), len := 1 } :: d2ScsPhrases m k r') := by
      apply IsLZ77ParseFrom.step (j * m + (m - 1)) 1 _ (by omega) hg_last
      have hadd : j * m + (m - 1) + 1 = (j + 1) * m := (by omega); rw [hadd]; exact hrest
    unfold d2ScsPhrases; dsimp only
    change IsLZ77ParseFrom (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2) (j * m)
      (if j = 0 then
        { start := 0, len := 1 } :: { start := 1, len := m - 2 } ::
        { start := m - 1, len := 1 } :: d2ScsPhrases m k r'
      else
        { start := j * m, len := m - 2 } :: { start := j * m + (m - 2), len := 1 } ::
        { start := j * m + (m - 1), len := 1 } :: d2ScsPhrases m k r')
    by_cases hj0 : j = 0
    . simp only [hj0, ite_true, Nat.zero_mul]
      rw [hj0] at htail1 hjm_bound hjm_exp
      simp only [Nat.zero_mul, Nat.zero_add] at htail1 hjm_bound hjm_exp
      have h0_zero : forall u (_hu : u <= m - 2),
          (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2)[u]'(by omega) = 0 := by
        intro u hu
        have hget := d2Scs_getElem m k 0 u hk hk (by omega) (by omega)
        simp only [Nat.zero_mul, Nat.zero_add] at hget; rw [hget]; exact thm2Char_zero 2 m k u hu
      have h0_last : (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2)[m - 1]'(by omega) = 1 := by
        have hget := d2Scs_getElem m k 0 (m - 1) hk hk (by omega) (by omega)
        simp only [Nat.zero_mul, Nat.zero_add] at hget; rw [hget]
        exact d2_thm2Char_run_or_last m k 1 (m - 1) (Nat.le_refl 1) hk (by omega) (by omega)
      have hg1 : IsGreedyPhrase (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2) 0 1 := by
        apply isGreedyPhrase_of_succ_not (Nat.le_refl 1) (by omega) (Or.inl rfl)
        intro hocc; match hocc with | Exists.intro prev (And.intro hlt _) => omega
      have hg2 : IsGreedyPhrase (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2) 1 (m - 2) := by
        apply isGreedyPhrase_of_succ_not (by omega) (by omega)
        . apply Or.inr
          refine Exists.intro 0 (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
          rw [slice_eq_iff _ _ 0 1 (m - 2) (by omega) (by omega)]
          intro u hu; simp only [Nat.zero_add]; rw [h0_zero u (by omega), h0_zero (1 + u) (by omega)]
        . intro hocc; match hocc with
          | Exists.intro prev (And.intro hlt hsub) =>
            have hp0 : prev = 0 := (by omega)
            have heq := (slice_eq_iff _ _ prev 1 (m - 2 + 1) hsub.1 hsub.2.1).mp hsub.2.2 (m - 2) (by omega)
            simp only [hp0, Nat.zero_add] at heq
            have hi : 1 + (m - 2) = m - 1 := (by omega); simp only [hi] at heq
            rw [h0_zero (m - 2) (Nat.le_refl _), h0_last] at heq; omega
      apply IsLZ77ParseFrom.step 0 1 _ (by omega) hg1
      rw [Nat.zero_add]; apply IsLZ77ParseFrom.step 1 (m - 2) _ (by omega) hg2
      have hadd : 1 + (m - 2) = m - 1 := (by omega); rw [hadd]; exact htail1
    . simp only [hj0, ite_false]
      have hj1 : 1 <= j := (by omega)
      have hprev_eq := mul_sub_one_add_d2 j m hj1; have hjd_eq := mul_sub_one_add_d2 j 2 hj1
      have hjm_ge : 4 <= j * m := by
        have h1 : 1 * m <= j * m := Nat.mul_le_mul_right m hj1; rw [Nat.one_mul] at h1; omega
      have hval_j1 : (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2)[j * m + (m - 3)]'(by omega) = j := by
        rw [d2Scs_getElem m k j (m - 3) hk hj_lt (by omega) (by omega)]
        exact thm2Char_run 2 m k j (j * 2 + (m - 3)) (by omega) hj1 hj_lt (by omega) (by omega)
      have hval_j2 : (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2)[j * m + (m - 2)]'(by omega) = j := by
        rw [d2Scs_getElem m k j (m - 2) hk hj_lt (by omega) (by omega)]
        exact thm2Char_run 2 m k j (j * 2 + (m - 2)) (by omega) hj1 hj_lt (by omega) (by omega)
      have hg1 : IsGreedyPhrase (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2) (j * m) (m - 2) := by
        apply isGreedyPhrase_of_succ_not (by omega) (by omega)
        . apply Or.inr
          refine Exists.intro ((j - 1) * m + 2)
            (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
          have h1 := scs_slice_eq (thm2Word 2 m (m + (k - 1) * 2)) m 2 (j - 1) 2 (m - 2)
            (by omega) (by rw [hlenS]; omega) (by rw [hlenS, hnum]; omega) (by omega)
          have h2 := scs_slice_eq (thm2Word 2 m (m + (k - 1) * 2)) m 2 j 0 (m - 2)
            (by omega) (by rw [hlenS]; omega) (by rw [hlenS, hnum]; exact hj_lt) (by omega)
          simp only [Nat.add_zero] at h2; rw [h1, h2, hjd_eq]
        . intro hocc; match hocc with
          | Exists.intro prev (And.intro hlt hsub) =>
            have heq1 := (slice_eq_iff _ _ prev (j * m) (m - 2 + 1) hsub.1 hsub.2.1).mp
              hsub.2.2 (m - 3) (by omega)
            rw [hval_j1] at heq1
            have hp_eq := d2Scs_eq_j_unique m k j (prev + (m - 3)) hm hk hj1 hj_lt
              (by omega) (by omega) heq1
            have heq2 := (slice_eq_iff _ _ prev (j * m) (m - 2 + 1) hsub.1 hsub.2.1).mp
              hsub.2.2 (m - 2) (by omega)
            have hi : prev + (m - 2) = j * m := (by omega)
            simp only [hi] at heq2; rw [hval_j2] at heq2
            have hcontr := d2Scs_eq_j_unique m k j (j * m) hm hk hj1 hj_lt (by omega) (by omega) heq2
            omega
      have hg2 : IsGreedyPhrase (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2) (j * m + (m - 2)) 1 := by
        apply isGreedyPhrase_of_succ_not (Nat.le_refl 1) (by omega) (Or.inl rfl)
        intro hocc; match hocc with
        | Exists.intro prev (And.intro hlt hsub) =>
          have heq := (slice_eq_iff _ _ prev (j * m + (m - 2)) 2 hsub.1 hsub.2.1).mp hsub.2.2 1 (by omega)
          have hi : j * m + (m - 2) + 1 = j * m + (m - 1) := (by omega)
          simp only [hi] at heq; rw [hval_last] at heq
          have := d2Scs_lt_before m k j (prev + 1) hm hk hj_lt (by omega) (by omega); omega
      apply IsLZ77ParseFrom.step (j * m) (m - 2) _ (by omega) hg1
      apply IsLZ77ParseFrom.step (j * m + (m - 2)) 1 _ (by omega) hg2
      have hadd : j * m + (m - 2) + 1 = j * m + (m - 1) := (by omega); rw [hadd]; exact htail1

/-- Exact LZ77 parse size of the `d = 2` sampled string: `3 * k` (each sample uses 3 phrases
instead of 4 because `d - 2 = 0`). -/
theorem thm2Word_d2_scs_lz77Size (m k : Nat) (hm : 4 <= m) (hk : 1 <= k) :
    lz77Size (scs (thm2Word 2 m (m + (k - 1) * 2)) m 2) = 3 * k := by
  have hparse := d2ScsPhrases_parse m k hm hk k (Nat.le_refl k)
  simp only [Nat.sub_self, Nat.zero_mul] at hparse
  rw [isLZ77Parse_size hparse, d2ScsPhrases_length]

/-- Negative control 2: at stride `d = 2`, the Theorem 2 construction `S = thm2Word 2 m n`
(`n = m + (k - 1) * 2`, `m >= 4`, `k >= 2`) falls short of the Theorem 1 upper bound
`|LZ77(S)| + 2 * ((n - m) / 2)` by exactly `k - 1 >= 1`. -/
theorem neg_control_d2_thm2_shortfall (m k : Nat) (hm : 4 <= m) (hk : 2 <= k) :
    let S := thm2Word 2 m (m + (k - 1) * 2)
    lz77Size S = 2 * k + 1 /\
    lz77Size (scs S m 2) = 3 * k /\
    lz77Size (scs S m 2) + (k - 1) = lz77Size S + 2 * ((S.length - m) / 2) /\
    lz77Size (scs S m 2) < lz77Size S + 2 * ((S.length - m) / 2) := by
  dsimp only
  let S := thm2Word 2 m (m + (k - 1) * 2)
  have hS := thm2Word_d2_lz77Size m k hm (by omega)
  have hScs := thm2Word_d2_scs_lz77Size m k hm (by omega)
  have hdiv : (S.length - m) / 2 = k - 1 := by
    have hlen : S.length = m + (k - 1) * 2 := thm2Word_length 2 m (m + (k - 1) * 2)
    rw [hlen]; have hsub : m + (k - 1) * 2 - m = (k - 1) * 2 := (by omega)
    rw [hsub, Nat.mul_div_cancel (k - 1) (by omega)]
  exact And.intro hS (And.intro hScs (And.intro (by rw [hS, hScs, hdiv]; omega)
    (by rw [hS, hScs, hdiv]; omega)))

/-! ## Section 4: Unified Capstone Atlas (`BilleFG24Atlas`) -/

/-- Unified capstone structure assembling all core lemmas, upper and tight lower bounds,
improved compressibility theorem, computational and symbolic witnesses, and negative controls
for Bille, Fuglsang, and Gortz (CPM 2024). -/
structure BilleFG24Atlas : Prop where
  -- Inline prefix monotonicity of self-overlapping LZ77: `|LZ77(S.take N)| <= |LZ77(S)|`.
  prefix_monotonicity :
    forall {alpha : Type} [DecidableEq alpha] (S : List alpha) (N : Nat),
      lz77Size (S.take N) <= lz77Size S
  -- Lemma 4: any substring with a previous occurrence contains at most one phrase start.
  lemma4 :
    forall {alpha : Type} [DecidableEq alpha] (T : List alpha) (a b : Nat),
      a < b -> b <= T.length -> HasPrevOcc T a (b - a) -> startsIn T a b <= 1
  -- Lemma 5 (0-indexed): every sub-substring of a non-fresh phrase has a previous occurrence.
  lemma5_zero_indexed :
    forall {alpha : Type} [DecidableEq alpha] (T : List alpha) (f : Phrase),
      Membership.mem (lz77Parse T) f -> HasPrevOcc T f.start f.len ->
      forall u len : Nat, u + len <= f.len -> HasPrevOcc T (f.start + u) len
  -- Lemma 5 (1-indexed): exact `p1 + v - 1` start and `p1 - r + v - 1 < p1 + v - 1` previous occurrence.
  lemma5_one_indexed :
    forall {alpha : Type} (T : List alpha) (f : Phrase) (r : Nat),
      0 < r -> r <= f.start -> SubstringEq T (f.start - r) f.start f.len ->
      forall v w : Nat, 1 <= v -> v <= w -> w <= f.len ->
        let p1 := f.start + 1; let start1 := p1 + v - 1; let prev1 := p1 - r + v - 1
        prev1 < start1 /\ SubstringEq T (prev1 - 1) (start1 - 1) (w - v + 1)
  -- Case 1: the first sample `[0, m)` has identical phrase-start count in `SCS(S, m, d)` and `S`.
  case1_first_sample :
    forall {alpha : Type} [DecidableEq alpha] (S : List alpha) (m d : Nat),
      0 < d -> m <= S.length -> startsIn (scs S m d) 0 m = startsIn S 0 m
  -- Case 1 boundary phrase bound handling both fresh-letter (`len = 1`) and repeated phrases.
  case1_last_phrase :
    forall {alpha : Type} [DecidableEq alpha] (S : List alpha) (m d : Nat),
      0 < d -> m <= S.length ->
      forall f : Phrase, Membership.mem (lz77Parse S) f ->
        f.start < m -> m <= f.start + f.len -> startsIn (scs S m d) f.start m <= 1
  -- Case 2: each sample `j >= 1` incurs at most one phrase start in its length-`(m - d)` prefix.
  case2_sample_prefix :
    forall {alpha : Type} [DecidableEq alpha] (S : List alpha) (m d j : Nat),
      0 < d -> 2 * d <= m -> m <= S.length -> 1 <= j -> j < numSamples S.length m d ->
      startsIn (scs S m d) (j * m) (j * m + (m - d)) <= 1
  -- Lemma 6: each phrase part in the length-`d` suffix of sample `j >= 1` incurs at most one start.
  lemma6_phrase_part :
    forall {alpha : Type} [DecidableEq alpha] (S : List alpha) (m d j : Nat),
      0 < d -> 2 * d <= m -> m <= S.length -> 1 <= j -> j < numSamples S.length m d ->
      forall f : Phrase, Membership.mem (lz77Parse S) f ->
        max f.start (m + (j - 1) * d) < min (f.start + f.len) (m + j * d) ->
        startsIn (scs S m d)
          (j * m + (max f.start (m + (j - 1) * d) - j * d))
          (j * m + (min (f.start + f.len) (m + j * d) - j * d)) <= 1
  -- Case 3: the length-`d` suffix of sample `j >= 1` incurs at most `1 + startsIn S L R` starts.
  case3_sample_suffix :
    forall {alpha : Type} [DecidableEq alpha] (S : List alpha) (m d j : Nat),
      0 < d -> 2 * d <= m -> m <= S.length -> 1 <= j -> j < numSamples S.length m d ->
      startsIn (scs S m d) (j * m + (m - d)) ((j + 1) * m) <=
        1 + startsIn S (m + (j - 1) * d) (m + j * d)
  -- Theorem 1 (floored): `|LZ77(SCS(S, m, d))| <= |LZ77(S)| + 2 * ((S.length - m) / d)`.
  theorem1_floored :
    forall {alpha : Type} [DecidableEq alpha] (S : List alpha) (m d : Nat),
      0 < d -> 2 * d <= m -> m <= S.length ->
      lz77Size (scs S m d) <= lz77Size S + 2 * ((S.length - m) / d)
  -- Theorem 1 (unfloored): `d * |LZ77(SCS(S, m, d))| <= d * |LZ77(S)| + 2 * (S.length - m)`.
  theorem1_unfloored :
    forall {alpha : Type} [DecidableEq alpha] (S : List alpha) (m d : Nat),
      0 < d -> 2 * d <= m -> m <= S.length ->
      d * lz77Size (scs S m d) <= d * lz77Size S + 2 * (S.length - m)
  -- Theorem 2: tight matching lower bound for all `d >= 3`, `m >= 2 * d`, `n >= m`.
  theorem2_tight :
    forall d m n : Nat, 3 <= d -> 2 * d <= m -> m <= n ->
      exists S : List Nat, S.length = n /\ lz77Size (scs S m d) = lz77Size S + 2 * ((n - m) / d)
  -- Theorem 3: improved compressibility by `-1` for all `d >= 2`, `m >= 2 * d`, `m % d = 0`.
  theorem3_improved :
    forall d m : Nat, 2 <= d -> 2 * d <= m -> m % d = 0 ->
      exists S : List Nat,
        S.length = 3 * m - d /\ m <= S.length /\ S.length % d = m % d /\
        lz77Size (scs S m d) = lz77Size S - 1
  -- Minimal computational Theorem 3 witness (`m = 4, d = 2`: `6 -> 5`).
  thm3_min_witness :
    thm3Word 2 4 = thm3MinWitness /\ lz77Size thm3MinWitness = 6 /\
    lz77Size (scs thm3MinWitness 4 2) = 5 /\
    lz77Size (scs thm3MinWitness 4 2) = lz77Size thm3MinWitness - 1
  -- Additional computational Theorem 3 witnesses `(2, 6)` and `(3, 6)` (`7 -> 6`).
  thm3_additional_witnesses :
    (lz77Size (thm3Word 2 6) = 7 /\ lz77Size (scs (thm3Word 2 6) 6 2) = 6 /\
     lz77Size (scs (thm3Word 2 6) 6 2) = lz77Size (thm3Word 2 6) - 1) /\
    (lz77Size (thm3Word 3 6) = 7 /\ lz77Size (scs (thm3Word 3 6) 6 3) = 6 /\
     lz77Size (scs (thm3Word 3 6) 6 3) = lz77Size (thm3Word 3 6) - 1)
  -- Fresh-letter Case-1 boundary witness (`[0, 0, 0, 1, 0, 0]`, `m = 4, d = 2`).
  case1_fresh_boundary_witness :
    Membership.mem (lz77Parse case1FreshBoundaryWitness) { start := 3, len := 1 } /\
    Not (HasPrevOcc case1FreshBoundaryWitness 3 1) /\
    startsIn case1FreshBoundaryWitness 0 4 = 3 /\
    startsIn (scs case1FreshBoundaryWitness 4 2) 0 4 = 3 /\
    startsIn (scs case1FreshBoundaryWitness 4 2) 3 4 = 1
  -- Concrete Theorem 2 witnesses at `(3, 6, 6)`, `(3, 6, 9)`, and unaligned `(3, 6, 10)`.
  thm2_concrete_witnesses :
    (numSamples 6 6 3 = 1 /\ lz77Size (thm2Word 3 6 6) = 4 /\
     lz77Size (scs (thm2Word 3 6 6) 6 3) = 4 /\
     lz77Size (scs (thm2Word 3 6 6) 6 3) = lz77Size (thm2Word 3 6 6) + 2 * ((6 - 6) / 3)) /\
    (numSamples 9 6 3 = 2 /\ lz77Size (thm2Word 3 6 9) = 6 /\
     lz77Size (scs (thm2Word 3 6 9) 6 3) = 8 /\
     lz77Size (scs (thm2Word 3 6 9) 6 3) = lz77Size (thm2Word 3 6 9) + 2 * ((9 - 6) / 3)) /\
    (numSamples 10 6 3 = 2 /\ (10 - 6) % 3 = 1 /\ lz77Size (thm2Word 3 6 10) = 6 /\
     lz77Size (scs (thm2Word 3 6 10) 6 3) = 8 /\
     lz77Size (scs (thm2Word 3 6 10) 6 3) = lz77Size (thm2Word 3 6 10) + 2 * ((10 - 6) / 3))
  -- Symbolic unaligned truncation witness `0^m 1` for all `m >= 2, d >= 2`.
  unaligned_truncation_witness :
    forall m d : Nat, 2 <= m -> 2 <= d ->
      let S := List.replicate m 0 ++ [1]
      S.length % d != m % d /\ scs S m d = List.replicate m 0 /\
      lz77Size S = 3 /\ lz77Size (scs S m d) = 2 /\ lz77Size (scs S m d) = lz77Size S - 1
  -- Negative control 1a: non-overlapping LZ77 fails Theorem 2 tightness at `(3, 6, 9)`.
  non_overlap_fails_thm2 :
    let S := thm2Word 3 6 9
    lz77NoSize S = 8 /\ lz77NoSize (scs S 6 3) = 9 /\
    lz77NoSize (scs S 6 3) != lz77NoSize S + 2 * ((9 - 6) / 3)
  -- Negative control 1b: non-overlapping LZ77 fails Theorem 3 improvement at `(2, 4)`.
  non_overlap_fails_thm3 :
    lz77NoSize thm3MinWitness = 7 /\ lz77NoSize (scs thm3MinWitness 4 2) = 7 /\
    lz77NoSize (scs thm3MinWitness 4 2) != lz77NoSize thm3MinWitness - 1 /\
    lz77NoSize thm3MinWitness <= lz77NoSize (scs thm3MinWitness 4 2)
  -- Negative control 2: stride `d = 2` falls short of Theorem 2 by `-(k - 1)` for `k >= 2, m >= 4`.
  d2_thm2_shortfall :
    forall m k : Nat, 4 <= m -> 2 <= k ->
      let S := thm2Word 2 m (m + (k - 1) * 2)
      lz77Size S = 2 * k + 1 /\ lz77Size (scs S m 2) = 3 * k /\
      lz77Size (scs S m 2) + (k - 1) = lz77Size S + 2 * ((S.length - m) / 2) /\
      lz77Size (scs S m 2) < lz77Size S + 2 * ((S.length - m) / 2)

/-- Master capstone theorem inhabiting `BilleFG24Atlas`. -/
theorem billeFG24_atlas : BilleFG24Atlas :=
  { prefix_monotonicity := fun S N => lz77Size_take_le S N
    lemma4 := fun T a b hab hb hocc => lemma4_at_most_one_start T a b hab hb hocc
    lemma5_zero_indexed := fun T f hf hprev u len hsub =>
      lemma5_phrase_sub_prev_occ T f hf hprev u len hsub
    lemma5_one_indexed := fun T f r hr hrle hocc v w hv hvw hw =>
      lemma5_oneIndexed T f r hr hrle hocc v w hv hvw hw
    case1_first_sample := fun S m d hd hm => case1_first_sample_starts S m d hd hm
    case1_last_phrase := fun S m d hd hm f hf hstart hend =>
      case1_last_phrase_bound S m d hd hm f hf hstart hend
    case2_sample_prefix := fun S m d j hd hmd hm hj1 hjk =>
      case2_sample_prefix_starts S m d j hd hmd hm hj1 hjk
    lemma6_phrase_part := fun S m d j hd hmd hm hj1 hjk f hf hnonempty =>
      lemma6_phrase_part_at_most_one_start S m d j hd hmd hm hj1 hjk f hf hnonempty
    case3_sample_suffix := fun S m d j hd hmd hm hj1 hjk =>
      case3_sample_suffix_starts S m d j hd hmd hm hj1 hjk
    theorem1_floored := fun S m d hd hmd hm => theorem1_upper_bound S m d hd hmd hm
    theorem1_unfloored := fun S m d hd hmd hm => theorem1_upper_bound_unfloored S m d hd hmd hm
    theorem2_tight := fun d m n hd hmd hmn => theorem2_tight_lower_bound d m n hd hmd hmn
    theorem3_improved := fun d m hd hmd hdiv => theorem3_improved_compressibility d m hd hmd hdiv
    thm3_min_witness := witness_thm3_min
    thm3_additional_witnesses := witness_thm3_additional
    case1_fresh_boundary_witness := witness_case1_fresh_boundary
    thm2_concrete_witnesses := witness_thm2_concrete
    unaligned_truncation_witness := fun m d hm hd => witness_unaligned_truncation m d hm hd
    non_overlap_fails_thm2 := neg_control_non_overlap_thm2
    non_overlap_fails_thm3 := neg_control_non_overlap_thm3
    d2_thm2_shortfall := fun m k hm hk => neg_control_d2_thm2_shortfall m k hm hk }

end PNP.BilleFG24SubstringSampleCompressionAtlas

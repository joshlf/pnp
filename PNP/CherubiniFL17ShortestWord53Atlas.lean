/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CherubiniFL17NonPermCasesCore

/-!
# The 53-Letter Universal 3-Collapsing Word and Counterexample Atlas (Cherubini et al. 2017)

Pure-Lean (`ml = 0`, `R = 0`) formalization of Section 5 and concrete separation/counterexample
witnesses for:
- Alessandra Cherubini, Achille Frigeri, and Zuhua Liu,
  *"Composing short 3-compressing words on a 2-letter alphabet"*,
  *DMTCS* Vol. 19:1, Article 17 (2017), `doi:10.23638/dmtcs-19-1-17`, `arXiv:1406.1413`.

## Contents

1. **Concrete Words (`w3_53`, `u_11`, `v_9`, `W_16`) and Factor Containment:**
   - The `53`-letter universal `3`-collapsing word `w3_53`, the `11`-letter witness `u_11` in
     `InLSound`, the `9`-letter witness `v_9` with `dualWord v_9` in `InLSound`, and the `16`-word
     witness set `W_16 = W \ {a^2 b^3 a^2, b^2 a^3 b^2}` from Section 5 (p. 33).
   - Constructive proofs of `w3_53_length`, `w3_53_3full`, `u11_in_lSound`, `dual_v9_in_lSound`,
     `w3_53_contains_W16`, `w3_53_contains_u11`, and `w3_53_contains_v9`.
2. **Main Universal `3`-Collapsing Theorem (`Section 5`):**
   - `w3_53_is_3collapsing : IsKCollapsing 3 w3_53`, combining improper short-word compression
     (`w3_53_3full`) with all `25` `(LetterClass, LetterClass)` pairs from Propositions 4, 8--14,
     19, 22, and 25 under `a <-> b` duality (`dualAut`).
   - `w3_53_is_3synchronizing : IsKSynchronizing 3 w3_53` and
     `c32_le_53 : Exists fun w : BinWord => IsKCollapsing 3 w /\ w.length = 53`.
3. **Counterexample and Negative-Control Atlas:**
   - **Length-54 display variant (`w3_underbraced_54`):** misses `ababbba` and `abbbabbba` from
     `W_16`, and Sauer-Stone negative control `w3_no_bbb` missing `bbb` fails to `3`-compress
     `kmp3Aut symB symB symB`.
   - **Proposition 22 `(2.b.iii)` regex analysis (`aut_p22_bad`, `InLUnion`, `InLPaper`):** proper
     `3`-compressible `4`-state `(3, 4)`-automaton showing that reading `a^+ b` as union `a + b`
     (`InLUnion`) admits the length-`8` counterexample `babaaabb` with deficiency `2 < 3`, whereas
     both the literal Kleene-plus language `InLPaper` (`prop22_2biii_lPaper`) and Fig. 35's
     sublanguage `InLSound` (each containing `u_11` and `dualWord v_9`) are sound for all
     `(2.b.iii)` automata and `w3_53` achieves deficiency `3`.
   - **Proposition 22 Case `2.(a)` witness (`aut_p22_2a`):** proper `3`-compressible `4`-state
     `(3, 4)`-automaton on which `bbabb` and `bbaabb` have deficiency `2 < 3`, whereas `bbababb`
     and `w3_53` achieve deficiency `3`.
   - **Figure 44 separation witnesses (`s32`, `s32_bar`, `fig44_1Aut`, `fig44_2Aut`):** exact
     image and deficiency certificates proving `Not (IsKCollapsing 3 s32)` and
     `Not (IsKCollapsing 3 s32_bar)`, recording the exact Fig. 44(2) images
     `Q * s32 = {1, 3, 4}` and `Q * s32_bar = {0, 2, 4}` (`0`-indexed, swapped in the printed
     caption), verifying all shortest length-`12` reset words, and confirming `w3_53` achieves
     deficiency `3` on both `5`-state automata.
-/

set_option autoImplicit false

namespace PNP.CherubiniFL17

/-! ## Section 1: Concrete Words (`w3_53`, `u_11`, `v_9`, `W_16`) and Factor Containment -/

/-- The `53`-letter universal `3`-collapsing binary word `w_3` from Section 5 (`p. 33`). -/
def w3_53 : BinWord :=
  [ symB, symB, symA, symA, symA, symB, symA, symA, symA, symB, symB, symB, symA,
    symB, symA, symA, symB, symA, symB, symA, symA, symB, symA, symA, symB, symB,
    symA, symA, symB, symB, symA, symB, symB, symA, symB, symA, symB, symB, symA,
    symB, symA, symA, symA, symB, symA, symB, symB, symB, symA, symB, symB, symB,
    symA ]

/-- `w3_53` has exact length `53`. -/
theorem w3_53_length : w3_53.length = 53 := rfl

/-- `w3_53` is nonempty. -/
theorem w3_53_ne_nil : Not (w3_53 = []) := by
  intro h
  cases h

/-- The `11`-letter witness factor `u = b^2 a b a^3 b a b^2` of `w3_53`. -/
def u_11 : BinWord :=
  [symB, symB, symA, symB, symA, symA, symA, symB, symA, symB, symB]

/-- The `9`-letter witness factor `v = a^2 b^3 a b a^2` of `w3_53`. -/
def v_9 : BinWord :=
  [symA, symA, symB, symB, symB, symA, symB, symA, symA]

/-- `u_11` has exact length `11`. -/
theorem u11_length : u_11.length = 11 := rfl

/-- `v_9` has exact length `9`. -/
theorem v9_length : v_9.length = 9 := rfl

/-- `u_11` belongs to the sound sublanguage `InLSound` (`pref = []`, `k = 1`, `m = 0`). -/
theorem u11_in_lSound : InLSound u_11 :=
  Exists.intro [] (Exists.intro 1 (Or.inr (Exists.intro 0 rfl)))

/-- `dualWord v_9 = b^2 a^3 b a b^2` belongs to `InLSound` (`pref = []`, `k = 0`, `m = 0`). -/
theorem dual_v9_in_lSound : InLSound (dualWord v_9) :=
  Exists.intro [] (Exists.intro 0 (Or.inr (Exists.intro 0 rfl)))

/-- `u_11` belongs to the DMTCS p. 28 Kleene-plus language `InLPaper` (`mid = []`, `j = 1`, `k = 0`). -/
theorem u11_in_lPaper : InLPaper u_11 :=
  Exists.intro [] (Exists.intro 1 (Exists.intro 0 (Or.inr rfl)))

/-- `dualWord v_9` belongs to the DMTCS p. 28 Kleene-plus language `InLPaper` (`mid = []`, `j = 0`, `k = 0`). -/
theorem dual_v9_in_lPaper : InLPaper (dualWord v_9) :=
  Exists.intro [] (Exists.intro 0 (Exists.intro 0 (Or.inr rfl)))

/-- The `16`-word witness family `W_16 = W \ {a^2 b^3 a^2, b^2 a^3 b^2}` from Section 5 (`p. 33`). -/
def W_16 : List BinWord :=
  [ [symA, symB, symB, symA, symB, symB, symA],
    [symA, symB, symB, symA, symA, symB, symB, symA],
    [symA, symB, symA, symB, symB, symA, symB, symA],
    [symA, symB, symB, symB, symA, symB, symA],
    [symA, symB, symA, symB, symB, symB, symA],
    [symA, symB, symB, symB, symA, symB, symB, symB, symA],
    [symB, symA, symA, symB, symA, symB, symA, symA, symB],
    [symA, symA, symB, symB, symB, symA],
    [symB, symA, symA, symB, symA, symA, symB],
    [symB, symA, symA, symB, symB, symA, symA, symB],
    [symB, symA, symB, symA, symA, symB, symA, symB],
    [symB, symA, symA, symA, symB, symA, symB],
    [symB, symA, symB, symA, symA, symA, symB],
    [symB, symA, symA, symA, symB, symA, symA, symA, symB],
    [symA, symB, symB, symA, symB, symA, symB, symB, symA],
    [symB, symB, symA, symA, symA, symB] ]

/-- `W_16` contains exactly `16` words. -/
theorem W_16_length : W_16.length = 16 := rfl

private theorem all_hasFactor_imp (ws : List BinWord) (w : BinWord)
    (hall : ws.all (fun u => hasFactor u w) = true) :
    forall u : BinWord, LMem u ws -> IsFactor u w := by
  induction ws with
  | nil =>
      intro u hu
      cases hu
  | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hmem
      . exact (hasFactor_eq_true_iff u w).mp hall.1
      . exact ih hall.2 u hmem

/-- Every word of `W_16` occurs as a contiguous factor of `w3_53`. -/
theorem w3_53_contains_W16 : forall u : BinWord, LMem u W_16 -> IsFactor u w3_53 :=
  all_hasFactor_imp W_16 w3_53 (by decide)

/-- `u_11` occurs as a contiguous factor of `w3_53`. -/
theorem w3_53_contains_u11 : IsFactor u_11 w3_53 :=
  (hasFactor_eq_true_iff u_11 w3_53).mp (by decide)

/-- `v_9` occurs as a contiguous factor of `w3_53`. -/
theorem w3_53_contains_v9 : IsFactor v_9 w3_53 :=
  (hasFactor_eq_true_iff v_9 w3_53).mp (by decide)

/-- `w3_53` is `3`-full: all `8` binary words of length `3` occur as factors of `w3_53`. -/
theorem w3_53_3full : Is3Full w3_53 := by
  intro p0 p1 p2
  cases p0 <;> cases p1 <;> cases p2 <;>
    exact (hasFactor_eq_true_iff _ w3_53).mp (by decide)

/-! ## Section 2: Duality and Factor-Witness Reductions for `w3_53` -/

/-- Exact duality identity `(dualAut A).deficiency u = A.deficiency (dualWord u)`. -/
theorem dualAut_deficiency_eq (A : BinSemiAut) (u : BinWord) :
    (dualAut A).deficiency u = A.deficiency (dualWord u) := by
  have h := dualAut_deficiency A (dualWord u)
  rw [dualWord_dualWord] at h
  exact h

/-- Transfer `3 <= A.deficiency u` to `w3_53` whenever `hasFactor u w3_53 = true`. -/
theorem deficiency_ge_3_of_w3_factor (A : BinSemiAut) (u : BinWord)
    (hu : 3 <= A.deficiency u) (hf : hasFactor u w3_53 = true) :
    3 <= A.deficiency w3_53 :=
  Nat.le_trans hu (A.deficiency_le_of_factor ((hasFactor_eq_true_iff u w3_53).mp hf))

/-- Transfer `3 <= (dualAut A).deficiency u` to `w3_53` when `dualWord u` is a factor of `w3_53`. -/
theorem deficiency_ge_3_of_dual_w3_factor (A : BinSemiAut) (u : BinWord)
    (hu : 3 <= (dualAut A).deficiency u) (hf : hasFactor (dualWord u) w3_53 = true) :
    3 <= A.deficiency w3_53 := by
  rw [dualAut_deficiency_eq] at hu
  exact Nat.le_trans hu (A.deficiency_le_of_factor ((hasFactor_eq_true_iff (dualWord u) w3_53).mp hf))

/-- Pad any word of length `<= 3` to a word of length `3` without decreasing deficiency. -/
private theorem exists_len3_ge_3_of_short (A : BinSemiAut) (u : BinWord)
    (hlen : u.length <= 3) (hdf : 3 <= A.deficiency u) :
    Exists fun p0 : Bool => Exists fun p1 : Bool => Exists fun p2 : Bool =>
      3 <= A.deficiency [p0, p1, p2] := by
  match u with
  | [] =>
      refine Exists.intro symA (Exists.intro symA (Exists.intro symA ?_))
      exact Nat.le_trans hdf (A.deficiency_le_append_left [] [symA, symA, symA])
  | [c0] =>
      refine Exists.intro c0 (Exists.intro symA (Exists.intro symA ?_))
      exact Nat.le_trans hdf (A.deficiency_le_append_left [c0] [symA, symA])
  | [c0, c1] =>
      refine Exists.intro c0 (Exists.intro c1 (Exists.intro symA ?_))
      exact Nat.le_trans hdf (A.deficiency_le_append_left [c0, c1] [symA])
  | [c0, c1, c2] =>
      exact Exists.intro c0 (Exists.intro c1 (Exists.intro c2 hdf))
  | _ :: _ :: _ :: _ :: rest =>
      have h1 : rest.length + 3 <= 2 := Nat.le_of_succ_le_succ hlen
      have h2 : rest.length + 2 <= 1 := Nat.le_of_succ_le_succ h1
      have h3 : rest.length + 1 <= 0 := Nat.le_of_succ_le_succ h2
      exact False.elim (Nat.not_succ_le_zero rest.length h3)

/-- Any improper `3`-compressible automaton is `3`-compressed by every `3`-full word. -/
theorem deficiency_ge_3_of_improper (A : BinSemiAut) (w : BinWord)
    (hfull : Is3Full w) (hcomp : IsKCompressible A 3) (hnprop : Not (IsProper3Compressible A)) :
    3 <= A.deficiency w := by
  have hex : Exists fun u : BinWord => u.length <= 3 /\ 3 <= A.deficiency u := by
    apply Classical.byContradiction
    intro hno
    refine hnprop (And.intro hcomp (fun u hu => ?_))
    apply Classical.byContradiction
    intro hnotlt
    exact hno (Exists.intro u (And.intro hu (Nat.le_of_not_lt hnotlt)))
  match hex with
  | Exists.intro u (And.intro hlen hdf) =>
      match exists_len3_ge_3_of_short A u hlen hdf with
      | Exists.intro p0 (Exists.intro p1 (Exists.intro p2 hvdf)) =>
          exact Nat.le_trans hvdf (A.deficiency_le_of_factor (hfull p0 p1 p2))

/-! ## Section 3: Main Universal `3`-Collapsing Theorem (`Section 5`) -/

private theorem w3_53_case_perm_right (A : BinSemiAut) (hprop : IsProper3Compressible A)
    (ha : LetterClass (fun q => A.step q symA)) (hb : IsPerm (fun q => A.step q symB)) :
    3 <= A.deficiency w3_53 := by
  cases ha with
  | perm hap =>
      exact False.elim (not_both_perm_of_3compressible A hprop.1 hap hb)
  | type1 x y z ha1 =>
      have hw := prop8_word A ha1 hb ((prop8_iff A ha1 hb).mp hprop)
      exact deficiency_ge_3_of_w3_factor A _ hw (by decide)
  | type2 x y z v ha2 =>
      have hw := prop9_words A ha2 hb ((prop9_iff A ha2 hb).mp hprop)
      rcases hw with h | h <;> exact deficiency_ge_3_of_w3_factor A _ h (by decide)
  | type3 s1 s2 ha3 =>
      have hw := prop10_words A ha3 hb ((prop10_iff A ha3 hb).mp hprop.1)
      rcases hw with h | h | h | h | h | h | h | h | h <;>
        exact deficiency_ge_3_of_w3_factor A _ h (by decide)
  | type4 s1 s2 s3 ha4 =>
      have hw := prop11_words A ha4 hb ((prop11_iff A ha4 hb).mp hprop.1)
      rcases hw with h | h | h | h | h <;>
        exact deficiency_ge_3_of_w3_factor A _ h (by decide)

private theorem w3_53_case_perm_left (A : BinSemiAut) (hprop : IsProper3Compressible A)
    (ha : IsPerm (fun q => A.step q symA)) (hb : LetterClass (fun q => A.step q symB)) :
    3 <= A.deficiency w3_53 := by
  have hdual := dualAut_isProper3Compressible A hprop
  cases hb with
  | perm hbp =>
      exact False.elim (not_both_perm_of_3compressible A hprop.1 ha hbp)
  | type1 x y z hb1 =>
      have hw := prop8_word (dualAut A) hb1 ha ((prop8_iff (dualAut A) hb1 ha).mp hdual)
      exact deficiency_ge_3_of_dual_w3_factor A _ hw (by decide)
  | type2 x y z v hb2 =>
      have hw := prop9_words (dualAut A) hb2 ha ((prop9_iff (dualAut A) hb2 ha).mp hdual)
      rcases hw with h | h <;> exact deficiency_ge_3_of_dual_w3_factor A _ h (by decide)
  | type3 s1 s2 hb3 =>
      have hw := prop10_words (dualAut A) hb3 ha ((prop10_iff (dualAut A) hb3 ha).mp hdual.1)
      rcases hw with h | h | h | h | h | h | h | h | h <;>
        exact deficiency_ge_3_of_dual_w3_factor A _ h (by decide)
  | type4 s1 s2 s3 hb4 =>
      have hw := prop11_words (dualAut A) hb4 ha ((prop11_iff (dualAut A) hb4 ha).mp hdual.1)
      rcases hw with h | h | h | h | h <;>
        exact deficiency_ge_3_of_dual_w3_factor A _ h (by decide)

private theorem w3_53_case_proper (A : BinSemiAut) (hprop : IsProper3Compressible A) :
    3 <= A.deficiency w3_53 := by
  have ha := prop4_letter_classification A hprop symA
  have hb := prop4_letter_classification A hprop symB
  have hdual := dualAut_isProper3Compressible A hprop
  cases ha with
  | perm hap =>
      exact w3_53_case_perm_left A hprop hap hb
  | type1 s1 s2 s3 ha1 =>
      cases hb with
      | perm hbp =>
          exact w3_53_case_perm_right A hprop (LetterClass.type1 s1 s2 s3 ha1) hbp
      | type1 x y z hb1 =>
          exact False.elim (prop12_t11 A ha1 hb1 hprop)
      | type2 x y z v hb2 =>
          exact False.elim (prop12_t12 A ha1 hb2 hprop)
      | type3 x y hb3 =>
          have hw := prop13_word A ha1 hb3 ((prop13_iff A ha1 hb3).mp hprop)
          exact deficiency_ge_3_of_w3_factor A _ hw (by decide)
      | type4 x y z hb4 =>
          exact False.elim (prop12_t14 A ha1 hb4 hprop)
  | type2 s1 s2 s3 s4 ha2 =>
      cases hb with
      | perm hbp =>
          exact w3_53_case_perm_right A hprop (LetterClass.type2 s1 s2 s3 s4 ha2) hbp
      | type1 x y z hb1 =>
          exact False.elim (prop12_t12 (dualAut A) hb1 ha2 hdual)
      | type2 x y z v hb2 =>
          exact False.elim (prop12_t22 A ha2 hb2 hprop)
      | type3 x y hb3 =>
          have hw := prop14_words A ha2 hb3 ((prop14_iff A ha2 hb3).mp hprop)
          rcases hw with h | h <;> exact deficiency_ge_3_of_w3_factor A _ h (by decide)
      | type4 x y z hb4 =>
          exact False.elim (prop12_t24 A ha2 hb4 hprop)
  | type3 s1 s2 ha3 =>
      cases hb with
      | perm hbp =>
          exact w3_53_case_perm_right A hprop (LetterClass.type3 s1 s2 ha3) hbp
      | type1 x y z hb1 =>
          have hw := prop13_word (dualAut A) hb1 ha3 ((prop13_iff (dualAut A) hb1 ha3).mp hdual)
          exact deficiency_ge_3_of_dual_w3_factor A _ hw (by decide)
      | type2 x y z v hb2 =>
          have hw := prop14_words (dualAut A) hb2 ha3 ((prop14_iff (dualAut A) hb2 ha3).mp hdual)
          rcases hw with h | h <;> exact deficiency_ge_3_of_dual_w3_factor A _ h (by decide)
      | type3 x y hb3 =>
          have hw := prop19_words A ha3 hb3 ((prop19_iff A ha3 hb3).mp hprop)
          rcases hw with h | h | h | h | h | h | h | h | h | h <;>
            exact deficiency_ge_3_of_w3_factor A _ h (by decide)
      | type4 x y z hb4 =>
          have hw := prop22_words A ha3 hb4 ((prop22_iff A ha3 hb4).mp hprop) u_11 u11_in_lSound
          rcases hw with h | h | h | h <;> exact deficiency_ge_3_of_w3_factor A _ h (by decide)
  | type4 s1 s2 s3 ha4 =>
      cases hb with
      | perm hbp =>
          exact w3_53_case_perm_right A hprop (LetterClass.type4 s1 s2 s3 ha4) hbp
      | type1 x y z hb1 =>
          exact False.elim (prop12_t14 (dualAut A) hb1 ha4 hdual)
      | type2 x y z v hb2 =>
          exact False.elim (prop12_t24 (dualAut A) hb2 ha4 hdual)
      | type3 x y hb3 =>
          have hw := prop22_words (dualAut A) hb3 ha4 ((prop22_iff (dualAut A) hb3 ha4).mp hdual)
            (dualWord v_9) dual_v9_in_lSound
          rcases hw with h | h | h | h <;>
            exact deficiency_ge_3_of_dual_w3_factor A _ h (by decide)
      | type4 x y z hb4 =>
          have hw := prop25_words A ha4 hb4 ((prop25_iff A ha4 hb4).mp hprop)
          rcases hw with h | h | h | h <;> exact deficiency_ge_3_of_w3_factor A _ h (by decide)

/-- Main theorem (Section 5): the `53`-letter binary word `w3_53` is `3`-collapsing. -/
theorem w3_53_is_3collapsing : IsKCollapsing 3 w3_53 := by
  refine And.intro w3_53_ne_nil (fun A hcomp => ?_)
  by_cases hprop : IsProper3Compressible A
  . exact w3_53_case_proper A hprop
  . exact deficiency_ge_3_of_improper A w3_53 w3_53_3full hcomp hprop

/-- Corollary: `w3_53` is `3`-synchronizing. -/
theorem w3_53_is_3synchronizing : IsKSynchronizing 3 w3_53 :=
  collapsing_imp_synchronizing 3 w3_53 w3_53_is_3collapsing

/-- Upper bound `c(3, 2) <= 53`: there exists a `3`-collapsing binary word of length `53`. -/
theorem c32_le_53 : Exists fun w : BinWord => IsKCollapsing 3 w /\ w.length = 53 :=
  Exists.intro w3_53 (And.intro w3_53_is_3collapsing w3_53_length)

/-! ## Section 4: Concrete Automata Atlas and Negative Controls -/

/-! ### 4.1 Length-54 Display Variant and Sauer-Stone `3`-Fullness Negative Control -/

/-- Length-`54` variant obtained by expanding the `u`-tail of the Section 5 display with `b^4`. -/
def w3_underbraced_54 : BinWord :=
  [ symB, symB, symA, symA, symA, symB, symA, symA, symA, symB, symB, symB, symA,
    symB, symA, symA, symB, symA, symB, symA, symA, symB, symA, symA, symB, symB,
    symA, symA, symB, symB, symA, symB, symB, symA, symB, symA, symB, symB, symA,
    symB, symA, symA, symA, symB, symA, symB, symB, symB, symB, symA, symB, symB,
    symB, symA ]

/-- `w3_underbraced_54` has length `54`. -/
theorem w3_underbraced_54_length : w3_underbraced_54.length = 54 := rfl

/-- `w3_underbraced_54` omits `ababbba` from `W_16`. -/
theorem w3_underbraced_54_not_ababbba :
    Not (IsFactor [symA, symB, symA, symB, symB, symB, symA] w3_underbraced_54) := by
  intro hf
  have h := (hasFactor_eq_true_iff _ w3_underbraced_54).mpr hf
  cases h

/-- `w3_underbraced_54` omits `abbbabbba` from `W_16`. -/
theorem w3_underbraced_54_not_abbbabbba :
    Not (IsFactor [symA, symB, symB, symB, symA, symB, symB, symB, symA] w3_underbraced_54) := by
  intro hf
  have h := (hasFactor_eq_true_iff _ w3_underbraced_54).mpr hf
  cases h

/-- Negative control obtained from `w3_53` by breaking every `b^3` factor into `bab`. -/
def w3_no_bbb : BinWord :=
  [ symB, symB, symA, symA, symA, symB, symA, symA, symA, symB, symA, symB, symA,
    symB, symA, symA, symB, symA, symB, symA, symA, symB, symA, symA, symB, symB,
    symA, symA, symB, symB, symA, symB, symB, symA, symB, symA, symB, symB, symA,
    symB, symA, symA, symA, symB, symA, symB, symA, symB, symA, symB, symA, symB,
    symA ]

/-- `w3_no_bbb` omits the length-`3` factor `bbb`. -/
theorem w3_no_bbb_not_bbb : Not (IsFactor [symB, symB, symB] w3_no_bbb) := by
  intro hf
  have h := (hasFactor_eq_true_iff [symB, symB, symB] w3_no_bbb).mpr hf
  cases h

/-- `w3_no_bbb` achieves deficiency `2 < 3` on the `4`-state KMP DFA for `bbb`. -/
theorem kmp3Aut_bbb_df_w3_no_bbb : (kmp3Aut symB symB symB).deficiency w3_no_bbb = 2 := rfl

/-- `w3_no_bbb` is not `3`-collapsing (via `collapsing3_imp_full3`). -/
theorem w3_no_bbb_not_3collapsing : Not (IsKCollapsing 3 w3_no_bbb) := by
  intro hcol
  exact w3_no_bbb_not_bbb (collapsing3_imp_full3 w3_no_bbb hcol symB symB symB)

/-! ### 4.2 Concrete `Fin 4` and `Fin 5` Semiautomaton Constructors -/

private abbrev q4_0 : Fin 4 := Fin.mk 0 (by decide)
private abbrev q4_1 : Fin 4 := Fin.mk 1 (by decide)
private abbrev q4_2 : Fin 4 := Fin.mk 2 (by decide)
private abbrev q4_3 : Fin 4 := Fin.mk 3 (by decide)

private abbrev q5_0 : Fin 5 := Fin.mk 0 (by decide)
private abbrev q5_1 : Fin 5 := Fin.mk 1 (by decide)
private abbrev q5_2 : Fin 5 := Fin.mk 2 (by decide)
private abbrev q5_3 : Fin 5 := Fin.mk 3 (by decide)
private abbrev q5_4 : Fin 5 := Fin.mk 4 (by decide)

private def fin4Step (a0 a1 a2 a3 b0 b1 b2 b3 : Fin 4) (q : Fin 4) (c : Bool) : Fin 4 :=
  match c with
  | false =>
      match q with
      | Fin.mk 0 _ => a0
      | Fin.mk 1 _ => a1
      | Fin.mk 2 _ => a2
      | Fin.mk 3 _ => a3
  | true =>
      match q with
      | Fin.mk 0 _ => b0
      | Fin.mk 1 _ => b1
      | Fin.mk 2 _ => b2
      | Fin.mk 3 _ => b3

private def fin5Step (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Fin 5) (q : Fin 5) (c : Bool) : Fin 5 :=
  match c with
  | false =>
      match q with
      | Fin.mk 0 _ => a0
      | Fin.mk 1 _ => a1
      | Fin.mk 2 _ => a2
      | Fin.mk 3 _ => a3
      | Fin.mk 4 _ => a4
  | true =>
      match q with
      | Fin.mk 0 _ => b0
      | Fin.mk 1 _ => b1
      | Fin.mk 2 _ => b2
      | Fin.mk 3 _ => b3
      | Fin.mk 4 _ => b4

private theorem fin4_cases {P : Fin 4 -> Prop}
    (h0 : P q4_0) (h1 : P q4_1) (h2 : P q4_2) (h3 : P q4_3) (q : Fin 4) : P q := by
  match q with
  | Fin.mk 0 _ => exact h0
  | Fin.mk 1 _ => exact h1
  | Fin.mk 2 _ => exact h2
  | Fin.mk 3 _ => exact h3

private theorem fin5_cases {P : Fin 5 -> Prop}
    (h0 : P q5_0) (h1 : P q5_1) (h2 : P q5_2) (h3 : P q5_3) (h4 : P q5_4) (q : Fin 5) : P q := by
  match q with
  | Fin.mk 0 _ => exact h0
  | Fin.mk 1 _ => exact h1
  | Fin.mk 2 _ => exact h2
  | Fin.mk 3 _ => exact h3
  | Fin.mk 4 _ => exact h4

private theorem list_mem_iff_fin5 (xs ys : List (Fin 5))
    (h : xs.all (fun x => ys.contains x) && ys.all (fun y => xs.contains y) = true)
    (q : Fin 5) : LMem q xs <-> LMem q ys := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  exact Iff.intro (fun hx => h.1 q hx) (fun hy => h.2 q hy)

/-! ### 4.3 Proposition 22 `(2.b.iii)` Regex Falsification (`aut_p22_bad`) -/

/-- `4`-state `(3, 4)`-automaton (`a = [2, 2, 3, 1]`, `b = [2, 3, 0, 2]`) witnessing `InLPaper` unsoundness. -/
def aut_p22_bad : BinSemiAut where
  Q := Fin 4
  step := fin4Step q4_2 q4_2 q4_3 q4_1 q4_2 q4_3 q4_0 q4_2

/-- Letter `a` of `aut_p22_bad` has type `3` (`[0, 1] \ 0`). -/
theorem aut_p22_bad_isType3_a :
    IsType3 (fun q => aut_p22_bad.step q symA) q4_0 q4_1 := by
  change IsType3 (fun q : Fin 4 => fin4Step q4_2 q4_2 q4_3 q4_1 q4_2 q4_3 q4_0 q4_2 q symA) q4_0 q4_1
  refine And.intro (by decide) (And.intro rfl (And.intro ?_ ?_))
  . exact fin4_cases (by decide) (by decide) (by decide) (by decide)
  . intro q1 q2
    revert q2; revert q1
    exact fin4_cases
      (fin4_cases (fun _ => Or.inl rfl) (fun _ => Or.inr (by decide))
        (fun h => by cases h) (fun h => by cases h))
      (fin4_cases (fun _ => Or.inr (by decide)) (fun _ => Or.inl rfl)
        (fun h => by cases h) (fun h => by cases h))
      (fin4_cases (fun h => by cases h) (fun h => by cases h)
        (fun _ => Or.inl rfl) (fun h => by cases h))
      (fin4_cases (fun h => by cases h) (fun h => by cases h)
        (fun h => by cases h) (fun _ => Or.inl rfl))

/-- Letter `b` of `aut_p22_bad` has type `4` (`[3, 0] \ 1`, with `1b = 3`). -/
theorem aut_p22_bad_isType4_b :
    IsType4 (fun q => aut_p22_bad.step q symB) q4_3 q4_0 q4_1 := by
  change IsType4 (fun q : Fin 4 => fin4Step q4_2 q4_2 q4_3 q4_1 q4_2 q4_3 q4_0 q4_2 q symB)
    q4_3 q4_0 q4_1
  refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
    (And.intro rfl (And.intro rfl (And.intro ?_ ?_)))))
  . exact fin4_cases (by decide) (by decide) (by decide) (by decide)
  . intro q1 q2
    revert q2; revert q1
    exact fin4_cases
      (fin4_cases (fun _ => Or.inl rfl) (fun h => by cases h)
        (fun h => by cases h) (fun _ => Or.inr (by decide)))
      (fin4_cases (fun h => by cases h) (fun _ => Or.inl rfl)
        (fun h => by cases h) (fun h => by cases h))
      (fin4_cases (fun h => by cases h) (fun h => by cases h)
        (fun _ => Or.inl rfl) (fun h => by cases h))
      (fin4_cases (fun _ => Or.inr (by decide)) (fun h => by cases h)
        (fun h => by cases h) (fun _ => Or.inl rfl))

/-- `aut_p22_bad` is a proper `3`-compressible `(3, 4)`-automaton (via `prop22_iff`). -/
theorem aut_p22_bad_isProper3Comp : IsProper3Compressible aut_p22_bad := by
  refine (prop22_iff aut_p22_bad aut_p22_bad_isType3_a aut_p22_bad_isType4_b).mpr ?_
  have h1_01 : LMem (q4_1 : aut_p22_bad.Q) [q4_0, q4_1] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have h0_30 : LMem (q4_0 : aut_p22_bad.Q) [q4_3, q4_0] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  refine And.intro (And.intro (Or.inr h1_01)
    (And.intro (Or.inl h1_01) (And.intro (Or.inl h0_30) (Or.inl h0_30))))
    (And.intro (fun h => by cases h) (And.intro ?_ (fun h => False.elim (h h1_01))))
  intro _
  refine And.intro (fun h => by cases h) (And.intro ?_ (fun h => False.elim (h h0_30)))
  intro _
  refine Or.inl ?_
  intro hp
  rcases hp with h | h <;> cases h.1

/-- Union-regex variant `L_union = b (a + b)^* (ba)^+ a (ba)^* ab (b + ab^2)` (unsound reading of `a^+ b`). -/
def InLUnion (w : BinWord) : Prop :=
  Exists fun mid : BinWord => Exists fun j : Nat => Exists fun k : Nat =>
    let core := [symB] ++ mid ++ repeatWord [symB, symA] (j + 1) ++ [symA] ++
      repeatWord [symB, symA] k ++ [symA, symB]
    w = core ++ [symB] \/ w = core ++ [symA, symB, symB]

/-- Counterexample word `babaaabb` of length `8` belonging to the union variant `InLUnion`. -/
def w_p22_bad : BinWord :=
  [symB, symA, symB, symA, symA, symA, symB, symB]

/-- `w_p22_bad = babaaabb` satisfies `InLUnion` (`mid = [symA]`, `j = 0`, `k = 0`, left branch). -/
theorem babaaabb_in_lUnion : InLUnion w_p22_bad :=
  Exists.intro [symA] (Exists.intro 0 (Exists.intro 0 (Or.inl rfl)))

/-- `w_p22_bad` achieves deficiency only `2 < 3` on `aut_p22_bad`. -/
theorem aut_p22_bad_df_babaaabb : aut_p22_bad.deficiency w_p22_bad = 2 := rfl

/-- Refutation of the union-regex reading `InLUnion` for Proposition 22 `(2.b.iii)`. -/
theorem not_lUnion_sound_for_prop22_2biii :
    Not (forall w : BinWord, InLUnion w -> 3 <= aut_p22_bad.deficiency w) := by
  intro hall
  have hle := hall w_p22_bad babaaabb_in_lUnion
  rw [aut_p22_bad_df_babaaabb] at hle
  exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hle))

private theorem repeatWord_succ_right (u : BinWord) (n : Nat) :
    repeatWord u (n + 1) = repeatWord u n ++ u := by
  induction n with
  | zero => simp [repeatWord]
  | succ k ih =>
      change u ++ repeatWord u (k + 1) = (u ++ repeatWord u k) ++ u
      rw [ih, List.append_assoc]

/-- Soundness of DMTCS p. 28 Kleene-plus language `InLPaper = b (a^+ b)^* (ba)^+ a (ba)^* ab (b + ab^2)`. -/
theorem prop22_2biii_lPaper (A : BinSemiAut) {s1 s2 x : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsType4 (fun q => A.step q symB) x s1 s2)
    (h2ab : A.step (A.step s2 symA) symB = s1)
    (hxab : A.step (A.step x symA) symB = x)
    (hneq : Not (SetPairEq (A.step s2 symA) (A.step x symA) s2 x))
    (w : BinWord) (hw : InLPaper w) :
    3 <= A.deficiency w := by
  have hax : A.step x symA = s2 := t4_eq_z_of_eq_x hb hxab
  have ha2_ne_x : Not (A.step s2 symA = x) := fun e => hneq (Or.inr (And.intro e hax))
  have ha2_ne_s2 : Not (A.step s2 symA = s2) := fun e => by
    have h1 := (congrArg (fun q => A.step q symB) e).symm.trans h2ab
    exact hb.1 (hb.2.2.2.2.1.symm.trans h1)
  have ha2_ne_s1 : Not (A.step s2 symA = s1) := ha.2.2.1 s2
  have hx_ne_s2 : Not (x = s2) := hb.2.1
  have ha22_ne_s1 : Not (A.step (A.step s2 symA) symA = s1) := ha.2.2.1 _
  have ha22_ne_s2 : Not (A.step (A.step s2 symA) symA = s2) := by
    intro e
    have hp := t3_inj_ne ha (e.trans hax.symm) ha2_ne_x
    rcases mem2_cases hp.1 with h | h
    . exact ha2_ne_s1 h
    . exact ha2_ne_s2 h
  have ha22_ne_a2 : Not (A.step (A.step s2 symA) symA = A.step s2 symA) := by
    intro e
    have hp := t3_inj_ne ha e ha2_ne_s2
    rcases mem2_cases hp.1 with h | h
    . exact ha2_ne_s1 h
    . exact ha2_ne_s2 h
  let p := A.step (A.step (A.step s2 symA) symA) symB
  have hp_ne_s2 : Not (p = s2) := hb.2.2.2.2.2.1 _
  have hp_ne_x : Not (p = x) := fun e => ha22_ne_s2 (t4_eq_z_of_eq_x hb e)
  have hp_ne_s1 : Not (p = s1) := by
    intro e
    have hp := t4_inj_ne hb (e.trans h2ab.symm) ha22_ne_a2
    rcases mem2_cases hp.2 with h | h
    . exact ha2_ne_x h
    . exact ha2_ne_s1 h
  have hstep_a_plus : forall u : BinWord, forall r : Nat,
      PredEq (mRun A MEmpty u) (MSing s2) ->
      PredEq (mRun A MEmpty (u ++ repeatWord [symA] (r + 1))) (MSing s1) := by
    intro u r hu
    induction r with
    | zero =>
        exact mRun_snoc_step A u symA hu (mStep_t3_sing_in ha (Or.inr rfl))
    | succ r ih =>
        rw [repeatWord_succ_right [symA] (r + 1), <- List.append_assoc]
        exact mRun_snoc_step A _ symA ih (mStep_t3_sing_in ha (Or.inl rfl))
  have hstep_abPart : forall mid : List Nat, forall u : BinWord,
      PredEq (mRun A MEmpty u) (MSing s2) ->
      PredEq (mRun A MEmpty (u ++
        mid.foldr (fun r acc => repeatWord [symA] (r + 1) ++ [symB] ++ acc) [])) (MSing s2) := by
    intro mid
    induction mid with
    | nil =>
        intro u hu
        simpa using hu
    | cons r rs ih =>
        intro u hu
        have h1 : PredEq (mRun A MEmpty ((u ++ repeatWord [symA] (r + 1)) ++ [symB])) (MSing s2) :=
          mRun_snoc_step A _ symB (hstep_a_plus u r hu) (mStep_t4_sing_in hb (Or.inr rfl))
        have h2 := ih ((u ++ repeatWord [symA] (r + 1)) ++ [symB]) h1
        simpa [List.foldr_cons, List.append_assoc] using h2
  have hstep_ba_plus : forall u : BinWord, forall j : Nat,
      PredEq (mRun A MEmpty u) (MSing s2) ->
      PredEq (mRun A MEmpty (u ++ repeatWord [symB, symA] (j + 1))) (MPair s1 s2) := by
    intro u j hu
    induction j with
    | zero =>
        have h1 : PredEq (mRun A MEmpty (u ++ [symB])) (MPair s2 x) :=
          mRun_snoc_step A u symB hu
            (predEq_trans (mStep_t4_sing_out hb (Ne.symm hx_ne_s2) (Ne.symm ha.1))
              (predEq_mPair_right hb.2.2.2.2.1))
        have h2 : PredEq (mRun A MEmpty ((u ++ [symB]) ++ [symA])) (MPair s1 s2) :=
          mRun_snoc_step A _ symA h1
            (predEq_trans (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hx_ne_s2))
              (predEq_mPair_right hax))
        simpa [repeatWord, List.append_assoc] using h2
    | succ j ih =>
        rw [repeatWord_succ_right [symB, symA] (j + 1)]
        have h1 : PredEq (mRun A MEmpty ((u ++ repeatWord [symB, symA] (j + 1)) ++ [symB]))
            (MPair s2 x) :=
          mRun_snoc_step A _ symB ih
            (predEq_trans (mStep_t4_pair_hit_left hb (Or.inr rfl) ha.1)
              (predEq_mPair_right hb.2.2.2.2.1))
        have h2 : PredEq (mRun A MEmpty (((u ++ repeatWord [symB, symA] (j + 1)) ++ [symB]) ++ [symA]))
            (MPair s1 s2) :=
          mRun_snoc_step A _ symA h1
            (predEq_trans (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hx_ne_s2))
              (predEq_mPair_right hax))
        simpa [List.append_assoc] using h2
  have hstep_ba_star : forall u : BinWord, forall k : Nat,
      PredEq (mRun A MEmpty u) (MPair s1 (A.step s2 symA)) ->
      PredEq (mRun A MEmpty (u ++ repeatWord [symB, symA] k)) (MPair s1 (A.step s2 symA)) := by
    intro u k hu
    induction k with
    | zero =>
        simpa [repeatWord] using hu
    | succ k ih =>
        rw [repeatWord_succ_right [symB, symA] k]
        have h1 : PredEq (mRun A MEmpty ((u ++ repeatWord [symB, symA] k) ++ [symB]))
            (MPair s1 s2) :=
          mRun_snoc_step A _ symB ih
            (predEq_trans (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm ha2_ne_s1))
              (predEq_trans (predEq_mPair_right h2ab) (predEq_mPair_comm s2 s1)))
        have h2 : PredEq (mRun A MEmpty (((u ++ repeatWord [symB, symA] k) ++ [symB]) ++ [symA]))
            (MPair s1 (A.step s2 symA)) :=
          mRun_snoc_step A _ symA h1
            (predEq_trans (mStep_t3_pair_xy ha) (predEq_mPair_right ha.2.1))
        simpa [List.append_assoc] using h2
  match hw with
  | Exists.intro mid (Exists.intro j (Exists.intro k hbr)) =>
      let abPart := mid.foldr (fun r acc => repeatWord [symA] (r + 1) ++ [symB] ++ acc) []
      let core := [symB] ++ abPart ++ repeatWord [symB, symA] (j + 1) ++ [symA] ++
        repeatWord [symB, symA] k ++ [symA, symB]
      have h_ab : PredEq (mRun A MEmpty ([symB] ++ abPart)) (MSing s2) :=
        hstep_abPart mid [symB] (mStep_t4_empty hb)
      have h_ba1 : PredEq (mRun A MEmpty (([symB] ++ abPart) ++ repeatWord [symB, symA] (j + 1)))
          (MPair s1 s2) :=
        hstep_ba_plus ([symB] ++ abPart) j h_ab
      have h_a : PredEq (mRun A MEmpty ((([symB] ++ abPart) ++
          repeatWord [symB, symA] (j + 1)) ++ [symA])) (MPair s1 (A.step s2 symA)) :=
        mRun_snoc_step A _ symA h_ba1
          (predEq_trans (mStep_t3_pair_xy ha) (predEq_mPair_right ha.2.1))
      have h_bak := hstep_ba_star _ k h_a
      have h_a2 : PredEq (mRun A MEmpty ((((([symB] ++ abPart) ++
          repeatWord [symB, symA] (j + 1)) ++ [symA]) ++ repeatWord [symB, symA] k) ++ [symA]))
          (MPair s1 (A.step (A.step s2 symA) symA)) :=
        mRun_snoc_step A _ symA h_bak
          (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm ha2_ne_s1))
      have h_core : PredEq (mRun A MEmpty core) (MPair s2 p) := by
        have h_b := mRun_snoc_step A _ symB h_a2
          (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm ha22_ne_s1))
        simpa [core, abPart, List.append_assoc] using h_b
      rcases hbr with hshort | hlong
      . rw [hshort]
        exact deficiency_ge_3_of_step A core symB h_core
          (mStep_t4_pair_out hb (Ne.symm hp_ne_s2) (Ne.symm hx_ne_s2) (Ne.symm ha.1) hp_ne_x hp_ne_s1)
      . rw [hlong]
        have hap_ne_s1 : Not (A.step p symA = s1) := ha.2.2.1 p
        have hbap_ne_s2 : Not (A.step (A.step p symA) symB = s2) := hb.2.2.2.2.2.1 _
        have hbap_ne_x : Not (A.step (A.step p symA) symB = x) := by
          intro e
          have hap2 := t4_eq_z_of_eq_x hb e
          have hp' := t3_inj_ne ha (hap2.trans hax.symm) hp_ne_x
          rcases mem2_cases hp'.1 with h | h
          . exact hp_ne_s1 h
          . exact hp_ne_s2 h
        have hbap_ne_s1 : Not (A.step (A.step p symA) symB = s1) := by
          intro e
          by_cases hpa : A.step p symA = A.step s2 symA
          . have hp' := t3_inj_ne ha hpa hp_ne_s2
            rcases mem2_cases hp'.1 with h | h
            . exact hp_ne_s1 h
            . exact hp_ne_s2 h
          . have hp' := t4_inj_ne hb (e.trans h2ab.symm) hpa
            rcases mem2_cases hp'.2 with h | h
            . exact ha2_ne_x h
            . exact ha2_ne_s1 h
        have h1 := mRun_snoc_step A core symA h_core
          (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hp_ne_s2))
        have h2 := mRun_snoc_step A (core ++ [symA]) symB h1
          (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm hap_ne_s1))
        have h3 := deficiency_ge_3_of_step A ((core ++ [symA]) ++ [symB]) symB h2
          (mStep_t4_pair_out hb (Ne.symm hbap_ne_s2)
            (Ne.symm hx_ne_s2) (Ne.symm ha.1) hbap_ne_x hbap_ne_s1)
        have hrew : ((core ++ [symA]) ++ [symB]) ++ [symB] = core ++ [symA, symB, symB] := by
          simp only [List.append_assoc]; rfl
        rw [hrew] at h3
        exact h3

/-- Every word in the literal Kleene-plus language `InLPaper` `3`-compresses `aut_p22_bad`. -/
theorem aut_p22_bad_lPaper_all :
    forall w : BinWord, InLPaper w -> 3 <= aut_p22_bad.deficiency w := by
  refine prop22_2biii_lPaper aut_p22_bad aut_p22_bad_isType3_a aut_p22_bad_isType4_b rfl rfl ?_
  intro hp
  rcases hp with h | h <;> cases h.1

/-- Consequently `w_p22_bad = babaaabb` lies in `InLUnion` but NOT in `InLPaper`. -/
theorem babaaabb_not_in_lPaper : Not (InLPaper w_p22_bad) := by
  intro hin
  have hle := aut_p22_bad_lPaper_all w_p22_bad hin
  rw [aut_p22_bad_df_babaaabb] at hle
  exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hle))

/-- Every word in the repaired sound sublanguage `InLSound` `3`-compresses `aut_p22_bad`. -/
theorem aut_p22_bad_lSound_all :
    forall w : BinWord, InLSound w -> 3 <= aut_p22_bad.deficiency w := by
  refine prop22_2biii_lSound aut_p22_bad aut_p22_bad_isType3_a aut_p22_bad_isType4_b rfl rfl ?_
  intro hp
  rcases hp with h | h <;> cases h.1

/-- `u_11` achieves deficiency `3` on `aut_p22_bad`. -/
theorem aut_p22_bad_df_u11 : aut_p22_bad.deficiency u_11 = 3 := rfl

/-- `w3_53` achieves deficiency `3` on `aut_p22_bad`. -/
theorem aut_p22_bad_df_w3_53 : aut_p22_bad.deficiency w3_53 = 3 := rfl

/-! ### 4.4 Proposition 22 Case `2.(a)` Figure 33 Witness (`aut_p22_2a`) -/

/-- `4`-state `(3, 4)`-automaton (`a = [3, 3, 2, 1]`, `b = [3, 0, 3, 2]`) witnessing Case `2.(a)`. -/
def aut_p22_2a : BinSemiAut where
  Q := Fin 4
  step := fin4Step q4_3 q4_3 q4_2 q4_1 q4_3 q4_0 q4_3 q4_2

/-- Letter `a` of `aut_p22_2a` has type `3` (`[0, 1] \ 0`). -/
theorem aut_p22_2a_isType3_a :
    IsType3 (fun q => aut_p22_2a.step q symA) q4_0 q4_1 := by
  change IsType3 (fun q : Fin 4 => fin4Step q4_3 q4_3 q4_2 q4_1 q4_3 q4_0 q4_3 q4_2 q symA) q4_0 q4_1
  refine And.intro (by decide) (And.intro rfl (And.intro ?_ ?_))
  . exact fin4_cases (by decide) (by decide) (by decide) (by decide)
  . intro q1 q2
    revert q2; revert q1
    exact fin4_cases
      (fin4_cases (fun _ => Or.inl rfl) (fun _ => Or.inr (by decide))
        (fun h => by cases h) (fun h => by cases h))
      (fin4_cases (fun _ => Or.inr (by decide)) (fun _ => Or.inl rfl)
        (fun h => by cases h) (fun h => by cases h))
      (fin4_cases (fun h => by cases h) (fun h => by cases h)
        (fun _ => Or.inl rfl) (fun h => by cases h))
      (fin4_cases (fun h => by cases h) (fun h => by cases h)
        (fun h => by cases h) (fun _ => Or.inl rfl))

/-- Letter `b` of `aut_p22_2a` has type `4` (`[0, 2] \ 1`, with `1b = 0`). -/
theorem aut_p22_2a_isType4_b :
    IsType4 (fun q => aut_p22_2a.step q symB) q4_0 q4_2 q4_1 := by
  change IsType4 (fun q : Fin 4 => fin4Step q4_3 q4_3 q4_2 q4_1 q4_3 q4_0 q4_3 q4_2 q symB)
    q4_0 q4_2 q4_1
  refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
    (And.intro rfl (And.intro rfl (And.intro ?_ ?_)))))
  . exact fin4_cases (by decide) (by decide) (by decide) (by decide)
  . intro q1 q2
    revert q2; revert q1
    exact fin4_cases
      (fin4_cases (fun _ => Or.inl rfl) (fun h => by cases h)
        (fun _ => Or.inr (by decide)) (fun h => by cases h))
      (fin4_cases (fun h => by cases h) (fun _ => Or.inl rfl)
        (fun h => by cases h) (fun h => by cases h))
      (fin4_cases (fun _ => Or.inr (by decide)) (fun h => by cases h)
        (fun _ => Or.inl rfl) (fun h => by cases h))
      (fin4_cases (fun h => by cases h) (fun h => by cases h)
        (fun h => by cases h) (fun _ => Or.inl rfl))

/-- `aut_p22_2a` is a proper `3`-compressible `(3, 4)`-automaton (via `prop22_iff`). -/
theorem aut_p22_2a_isProper3Comp : IsProper3Compressible aut_p22_2a := by
  refine (prop22_iff aut_p22_2a aut_p22_2a_isType3_a aut_p22_2a_isType4_b).mpr ?_
  have h0_01 : LMem (q4_0 : aut_p22_2a.Q) [q4_0, q4_1] := List.mem_cons_self
  have h1_01 : LMem (q4_1 : aut_p22_2a.Q) [q4_0, q4_1] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have h0_02 : LMem (q4_0 : aut_p22_2a.Q) [q4_0, q4_2] := List.mem_cons_self
  refine And.intro (And.intro (Or.inl h0_01)
    (And.intro (Or.inl h1_01) (And.intro (Or.inl h0_02) (Or.inl h0_02))))
    (And.intro (fun h => by cases h) (And.intro ?_ (fun h => False.elim (h h1_01))))
  intro _
  refine And.intro ?_ (And.intro (fun h => by cases h) (fun h => False.elim (h h0_02)))
  intro _
  refine Or.inl ?_
  intro horb
  have h1 : InOrbSet (fun q => aut_p22_2a.step q symA) (MSing q4_1)
      (aut_p22_2a.step q4_1 symA) :=
    inOrbSet_step (inOrbSet_of_mem rfl)
  have hmem := horb _ h1
  rcases hmem with h | h <;> cases h

/-- On `aut_p22_2a`, `b^2 a b^2` achieves deficiency only `2 < 3`. -/
theorem aut_p22_2a_df_bbabb :
    aut_p22_2a.deficiency [symB, symB, symA, symB, symB] = 2 := rfl

/-- On `aut_p22_2a`, `b^2 a^2 b^2` achieves deficiency only `2 < 3`. -/
theorem aut_p22_2a_df_bbaabb :
    aut_p22_2a.deficiency [symB, symB, symA, symA, symB, symB] = 2 := rfl

/-- On `aut_p22_2a`, `b^2 a b a b^2` achieves deficiency `3`. -/
theorem aut_p22_2a_df_bbababb :
    aut_p22_2a.deficiency [symB, symB, symA, symB, symA, symB, symB] = 3 := rfl

/-- `w3_53` achieves deficiency `3` on `aut_p22_2a`. -/
theorem aut_p22_2a_df_w3_53 : aut_p22_2a.deficiency w3_53 = 3 := rfl

/-! ### 4.5 Figure 44 Separation Witnesses (`s32`, `s32_bar`, `fig44_1Aut`, `fig44_2Aut`) -/

/-- Shortest `3`-synchronizing binary word `s_{3,2}` of length `33` from Section 1 (`p. 2`). -/
def s32 : BinWord :=
  [ symA, symB, symB, symA, symB, symA, symA, symA, symB, symB, symA, symA, symB,
    symA, symB, symA, symB, symB, symA, symA, symB, symB, symB, symA, symB, symA,
    symA, symB, symA, symA, symB, symB, symA ]

/-- Dual word `\bar{s}_{3,2} = dualWord s32` of length `33`. -/
def s32_bar : BinWord := dualWord s32

/-- `s32` has exact length `33`. -/
theorem s32_length : s32.length = 33 := rfl

/-- `s32_bar` has exact length `33`. -/
theorem s32_bar_length : s32_bar.length = 33 := rfl

/-- Figure 44(1) `5`-state automaton (`0`-indexed: `a = [0, 3, 4, 2, 1]`, `b = [3, 0, 0, 1, 4]`). -/
def fig44_1Aut : BinSemiAut where
  Q := Fin 5
  step := fin5Step q5_0 q5_3 q5_4 q5_2 q5_1 q5_3 q5_0 q5_0 q5_1 q5_4

/-- `fig44_1Aut` has `5` states. -/
theorem fig44_1Aut_stateCount : fig44_1Aut.stateCount = 5 := rfl

/-- Shortest length-`12` reset word `b a^3 b a b a^2 b a b` for `fig44_1Aut`. -/
def fig44_1_reset : BinWord :=
  [symB, symA, symA, symA, symB, symA, symB, symA, symA, symB, symA, symB]

/-- `fig44_1_reset` has length `12`. -/
theorem fig44_1_reset_length : fig44_1_reset.length = 12 := rfl

/-- `fig44_1_reset` synchronizes `fig44_1Aut` to `{0}` (`deficiency = 4`). -/
theorem fig44_1Aut_reset_df : fig44_1Aut.deficiency fig44_1_reset = 4 := rfl

/-- `fig44_1Aut` is `3`-compressible (witnessed by `fig44_1_reset`). -/
theorem fig44_1Aut_3compressible : IsKCompressible fig44_1Aut 3 :=
  Exists.intro fig44_1_reset (And.intro (by intro h; cases h) (by decide))

/-- Exact image `Q * s32 = {0, 1, 3}` on `fig44_1Aut` (`1`-indexed `{1, 2, 4}`). -/
theorem fig44_1Aut_s32_image (q : Fin 5) :
    LMem q (fig44_1Aut.fullImage s32) <-> LMem q [q5_0, q5_1, q5_3] :=
  list_mem_iff_fin5 (fig44_1Aut.fullImage s32) [q5_0, q5_1, q5_3] (by decide) q

/-- `s32` achieves deficiency only `2 < 3` on `fig44_1Aut`. -/
theorem fig44_1Aut_s32_df : fig44_1Aut.deficiency s32 = 2 := rfl

/-- Exact image `Q * s32_bar = {3}` on `fig44_1Aut` (`1`-indexed `{4}`). -/
theorem fig44_1Aut_s32_bar_image (q : Fin 5) :
    LMem q (fig44_1Aut.fullImage s32_bar) <-> LMem q [q5_3] :=
  list_mem_iff_fin5 (fig44_1Aut.fullImage s32_bar) [q5_3] (by decide) q

/-- `s32_bar` synchronizes `fig44_1Aut` (`deficiency = 4`). -/
theorem fig44_1Aut_s32_bar_df : fig44_1Aut.deficiency s32_bar = 4 := rfl

/-- Exact image `Q * w3_53 = {0, 2}` on `fig44_1Aut` (`deficiency = 3`). -/
theorem fig44_1Aut_w3_53_image (q : Fin 5) :
    LMem q (fig44_1Aut.fullImage w3_53) <-> LMem q [q5_0, q5_2] :=
  list_mem_iff_fin5 (fig44_1Aut.fullImage w3_53) [q5_0, q5_2] (by decide) q

/-- `w3_53` achieves deficiency `3` on `fig44_1Aut`. -/
theorem fig44_1Aut_w3_53_df : fig44_1Aut.deficiency w3_53 = 3 := rfl

/-- `s32` is not `3`-collapsing (`c(3, 2) != s(3, 2)` witnessed by `fig44_1Aut`). -/
theorem s32_not_3collapsing : Not (IsKCollapsing 3 s32) := by
  intro hcol
  have hle := hcol.2 fig44_1Aut fig44_1Aut_3compressible
  rw [fig44_1Aut_s32_df] at hle
  exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hle))

/-- Figure 44(2) `5`-state automaton (`0`-indexed: `a = [1, 3, 4, 1, 2]`, `b = [3, 2, 0, 4, 1]`). -/
def fig44_2Aut : BinSemiAut where
  Q := Fin 5
  step := fin5Step q5_1 q5_3 q5_4 q5_1 q5_2 q5_3 q5_2 q5_0 q5_4 q5_1

/-- `fig44_2Aut` has `5` states. -/
theorem fig44_2Aut_stateCount : fig44_2Aut.stateCount = 5 := rfl

/-- First length-`12` reset word `a b^3 a b^3 a b^2 a` for `fig44_2Aut`. -/
def fig44_2_reset1 : BinWord :=
  [symA, symB, symB, symB, symA, symB, symB, symB, symA, symB, symB, symA]

/-- Second length-`12` reset word `a b^2 a b^4 a b^2 a` for `fig44_2Aut`. -/
def fig44_2_reset2 : BinWord :=
  [symA, symB, symB, symA, symB, symB, symB, symB, symA, symB, symB, symA]

/-- Third length-`12` reset word `a b^3 a b^2 a b^3 a` for `fig44_2Aut`. -/
def fig44_2_reset3 : BinWord :=
  [symA, symB, symB, symB, symA, symB, symB, symA, symB, symB, symB, symA]

/-- Fourth length-`12` reset word `a b^2 a b^3 a b^3 a` for `fig44_2Aut`. -/
def fig44_2_reset4 : BinWord :=
  [symA, symB, symB, symA, symB, symB, symB, symA, symB, symB, symB, symA]

/-- All four length-`12` resets synchronize `fig44_2Aut` to `{1}` (`1`-indexed `{2}`, `df = 4`). -/
theorem fig44_2Aut_resets_df :
    fig44_2Aut.deficiency fig44_2_reset1 = 4 /\
    fig44_2Aut.deficiency fig44_2_reset2 = 4 /\
    fig44_2Aut.deficiency fig44_2_reset3 = 4 /\
    fig44_2Aut.deficiency fig44_2_reset4 = 4 :=
  And.intro rfl (And.intro rfl (And.intro rfl rfl))

/-- All four length-`12` resets map `fig44_2Aut` onto singleton `{1}` (`0`-indexed). -/
theorem fig44_2Aut_resets_image (q : Fin 5) :
    (LMem q (fig44_2Aut.fullImage fig44_2_reset1) <-> LMem q [q5_1]) /\
    (LMem q (fig44_2Aut.fullImage fig44_2_reset2) <-> LMem q [q5_1]) /\
    (LMem q (fig44_2Aut.fullImage fig44_2_reset3) <-> LMem q [q5_1]) /\
    (LMem q (fig44_2Aut.fullImage fig44_2_reset4) <-> LMem q [q5_1]) :=
  And.intro (list_mem_iff_fin5 (fig44_2Aut.fullImage fig44_2_reset1) [q5_1] (by decide) q)
    (And.intro (list_mem_iff_fin5 (fig44_2Aut.fullImage fig44_2_reset2) [q5_1] (by decide) q)
      (And.intro (list_mem_iff_fin5 (fig44_2Aut.fullImage fig44_2_reset3) [q5_1] (by decide) q)
        (list_mem_iff_fin5 (fig44_2Aut.fullImage fig44_2_reset4) [q5_1] (by decide) q)))

/-- `fig44_2Aut` is `3`-compressible (witnessed by `fig44_2_reset1`). -/
theorem fig44_2Aut_3compressible : IsKCompressible fig44_2Aut 3 :=
  Exists.intro fig44_2_reset1 (And.intro (by intro h; cases h) (by decide))

/-- Exact image `Q * s32 = {1, 3, 4}` (`1`-indexed `{2, 4, 5}`, swapped in Fig. 44(2) caption). -/
theorem fig44_2Aut_s32_image (q : Fin 5) :
    LMem q (fig44_2Aut.fullImage s32) <-> LMem q [q5_1, q5_3, q5_4] :=
  list_mem_iff_fin5 (fig44_2Aut.fullImage s32) [q5_1, q5_3, q5_4] (by decide) q

/-- Exact image `Q * s32_bar = {0, 2, 4}` (`1`-indexed `{1, 3, 5}`, swapped in Fig. 44(2) caption). -/
theorem fig44_2Aut_s32_bar_image (q : Fin 5) :
    LMem q (fig44_2Aut.fullImage s32_bar) <-> LMem q [q5_0, q5_2, q5_4] :=
  list_mem_iff_fin5 (fig44_2Aut.fullImage s32_bar) [q5_0, q5_2, q5_4] (by decide) q

/-- `s32` achieves deficiency only `2 < 3` on `fig44_2Aut`. -/
theorem fig44_2Aut_s32_df : fig44_2Aut.deficiency s32 = 2 := rfl

/-- `s32_bar` achieves deficiency only `2 < 3` on `fig44_2Aut`. -/
theorem fig44_2Aut_s32_bar_df : fig44_2Aut.deficiency s32_bar = 2 := rfl

/-- Exact image `Q * w3_53 = {1, 2}` on `fig44_2Aut` (`1`-indexed `{2, 3}`, `deficiency = 3`). -/
theorem fig44_2Aut_w3_53_image (q : Fin 5) :
    LMem q (fig44_2Aut.fullImage w3_53) <-> LMem q [q5_1, q5_2] :=
  list_mem_iff_fin5 (fig44_2Aut.fullImage w3_53) [q5_1, q5_2] (by decide) q

/-- `w3_53` achieves deficiency `3` on `fig44_2Aut`. -/
theorem fig44_2Aut_w3_53_df : fig44_2Aut.deficiency w3_53 = 3 := rfl

/-- `s32_bar` is not `3`-collapsing (witnessed by `fig44_2Aut`). -/
theorem s32_bar_not_3collapsing : Not (IsKCollapsing 3 s32_bar) := by
  intro hcol
  have hle := hcol.2 fig44_2Aut fig44_2Aut_3compressible
  rw [fig44_2Aut_s32_bar_df] at hle
  exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hle))

/-- `fig44_2Aut` is `3`-compressible yet compressed by neither `s32` nor `s32_bar`, unlike `w3_53`. -/
theorem fig44_2Aut_separates_w3_53_from_s32 :
    IsKCompressible fig44_2Aut 3 /\
    Not (3 <= fig44_2Aut.deficiency s32) /\
    Not (3 <= fig44_2Aut.deficiency s32_bar) /\
    3 <= fig44_2Aut.deficiency w3_53 := by
  refine And.intro fig44_2Aut_3compressible (And.intro ?_ (And.intro ?_ (by decide)))
  . intro hle
    rw [fig44_2Aut_s32_df] at hle
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hle))
  . intro hle
    rw [fig44_2Aut_s32_bar_df] at hle
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hle))

end PNP.CherubiniFL17

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BaudruDLMRT22RationallyAdditiveCore
import PNP.Kildall73SemilatticeCFGCore

/-!
# Stack Signatures, Indexed Semirings, and Flat Graded Semiring (Minamide 2016)

Zero-Mathlib formalization of Sections 3-5 and Appendix A of Yasuhiko Minamide,
*"Weighted Pushdown Systems with Indexed Weight Domains"* (*Logical Methods in Computer
Science*, Vol. 12(2:9):1-27, 2016, `doi:10.2168/lmcs-12(2:9)2016`, `arXiv:1603.07790`).

## Main Components

1. **Stack Signatures `M_Gamma` (`Section 3`, `Appendix A`):**
   - `StackSig Gamma` (`proper w1 w2 | top`), compatibility and strict compatibility,
     associative stack signature multiplication `sigMul` (**Lemma A.1**), monoid instance
     `MonoidStr (StackSig Gamma)`, and word submonoid isomorphism `List Gamma ~= {w / eps}`
     (**Proposition 3.2**).
   - Partial order `sigLe` (`Def 3.3`), strict-compatibility decomposition (**Lemma 3.4** and
     **Lemma 3.5**), 5-way associative lifting (**Lemma A.2**), order compatibility
     (**Lemma A.3**), comparability below a proper signature (**Lemma A.4**), join `sigJoin`,
     both right and left distributivity of `sigMul` over `sigJoin` (**Lemma A.5**), and the
     unbounded idempotent semiring `StackSigBot Gamma` (**Proposition 3.6**).
2. **Indexed Semirings (`Section 4`, `Section 5.1`):**
   - `IndexedSemiring` (**Definition 4.1**), `IdempotentIndexedSemiring` with partial orders
     `ile`, submonoid restriction (**Proposition 4.3**) and word-monoid restriction
     `restrictToWords`, and conversion-equipped `ConvIndexedSemiring` (**Definition 5.2**).
3. **Flat Graded Semiring and Counterexamples (`Section 5.4`, `Theorem 5.10`):**
   - Construction `GradedElem` forming `SemiringStr` (**Theorem 5.10**) over any ordered
     monoid with distributive join (`mul` distributing on both sides over `join`), instantiated
     to `StackSig Gamma`, plus the 5-element ordered-monoid non-distributivity witness
     `FiveOM` and Suwimonteerabuth's non-distributive `oplus'` counterexample.
4. **Companion Weight Structure Module:**
   - Section 6 (`WeightStructure`, **Theorem 6.2**, **Lemmas 6.3-6.4**, **Example 6.5**)
     is formalized in `PNP.Minamide16WeightStructureCore`.
-/

set_option autoImplicit false

namespace PNP.Minamide16

open PNP.Baudru21

/-! ## Section 1: List Prefix Utilities and Dependent Cast Helpers -/

/-- Left cancellation for `List.append`. -/
theorem list_append_cancel_left {alpha : Type} :
    forall (p a b : List alpha), p ++ a = p ++ b -> a = b
  | [], _, _, h => h
  | _ :: p, a, b, h => by
    injection h with _ htail
    exact list_append_cancel_left p a b htail

/-- Right cancellation for `List.append`. -/
theorem list_append_cancel_right {alpha : Type} (a b s : List alpha)
    (h : a ++ s = b ++ s) : a = b := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append] at hrev
  have hcan := list_append_cancel_left s.reverse a.reverse b.reverse hrev
  have hrev2 := congrArg List.reverse hcan
  simp only [List.reverse_reverse] at hrev2
  exact hrev2

/-- Equating two concatenations `p1 ++ r1 = p2 ++ r2` yields prefix comparability of `p1` and `p2`. -/
theorem list_prefix_dichotomy {alpha : Type} :
    forall {p1 r1 p2 r2 : List alpha}, p1 ++ r1 = p2 ++ r2 ->
      (Exists fun s => p2 = p1 ++ s /\ r1 = s ++ r2) \/
      (Exists fun s => p1 = p2 ++ s /\ r2 = s ++ r1)
  | [], r1, p2, _, h => Or.inl (Exists.intro p2 (And.intro rfl h))
  | a :: p1, _, [], _, h => Or.inr (Exists.intro (a :: p1) (And.intro rfl h.symm))
  | a :: p1, _, b :: p2, _, h => by
    injection h with hab htail
    subst hab
    rcases list_prefix_dichotomy htail with _hl_1 | _hr_2
    . cases _hl_1 with | intro s _hu_3 =>
      cases _hu_3 with | intro hp hr =>
      exact Or.inl (Exists.intro s (And.intro (congrArg (List.cons a) hp) hr))
    . cases _hr_2 with | intro s _hu_4 =>
      cases _hu_4 with | intro hp hr =>
      exact Or.inr (Exists.intro s (And.intro (congrArg (List.cons a) hp) hr))

/-- Computable prefix stripping: returns `some r` when `ys = p ++ r`. -/
def dropPrefix? {Gamma : Type} [DecidableEq Gamma] :
    List Gamma -> List Gamma -> Option (List Gamma)
  | [], ys => some ys
  | _ :: _, [] => none
  | x :: xs, y :: ys => if x = y then dropPrefix? xs ys else none

/-- Specification of `dropPrefix?`: `dropPrefix? p ys = some r` iff `ys = p ++ r`. -/
theorem dropPrefix?_eq_some_iff {Gamma : Type} [DecidableEq Gamma] :
    forall (p ys r : List Gamma), dropPrefix? p ys = some r <-> ys = p ++ r
  | [], ys, r => by
    simp only [dropPrefix?, List.nil_append]
    exact Iff.intro (fun h => by injection h) (fun h => congrArg some h)
  | _ :: _, [], _ => Iff.intro (fun h => by cases h) (fun h => by cases h)
  | x :: xs, y :: ys, r => by
    simp only [dropPrefix?, List.cons_append]
    by_cases hxy : x = y
    . subst hxy
      simp only [ite_true]
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      . rw [(dropPrefix?_eq_some_iff xs ys r).mp h]
      . injection h with _ htail
        exact (dropPrefix?_eq_some_iff xs ys r).mpr htail
    . simp only [hxy, ite_false]
      refine Iff.intro (fun h => by cases h) (fun h => ?_)
      injection h with hhead _
      exact False.elim (hxy hhead.symm)

/-- Stripping a known prefix recovers the suffix. -/
theorem dropPrefix?_append_self {Gamma : Type} [DecidableEq Gamma] (p s : List Gamma) :
    dropPrefix? p (p ++ s) = some s :=
  (dropPrefix?_eq_some_iff p (p ++ s) s).mpr rfl

/-- Stripping a word from itself yields `some []`. -/
theorem dropPrefix?_self {Gamma : Type} [DecidableEq Gamma] (p : List Gamma) :
    dropPrefix? p p = some [] :=
  (dropPrefix?_eq_some_iff p p []).mpr (List.append_nil p).symm

/-- `dropPrefix? p ys = none` iff `p` is not a prefix of `ys`. -/
theorem dropPrefix?_eq_none_iff {Gamma : Type} [DecidableEq Gamma] (p ys : List Gamma) :
    dropPrefix? p ys = none <-> Not (Exists fun r => ys = p ++ r) := by
  refine Iff.intro (fun hnone hex => ?_) (fun hno => ?_)
  . match hex with
    | Exists.intro r hr =>
      have hsome := (dropPrefix?_eq_some_iff p ys r).mpr hr
      rw [hnone] at hsome
      cases hsome
  . cases h : dropPrefix? p ys with
    | none => rfl
    | some r => exact False.elim (hno (Exists.intro r ((dropPrefix?_eq_some_iff p ys r).mp h)))

/-- Transports an indexed value `x : D m1` along an index equality `h : m1 = m2`. -/
def castD {M : Type} (D : M -> Type) {m1 m2 : M} (h : m1 = m2) (x : D m1) : D m2 :=
  Eq.recOn h x

/-- Transport along reflexivity is the identity. -/
@[simp] theorem castD_rfl {M : Type} (D : M -> Type) {m : M} (x : D m) :
    castD D rfl x = x := rfl

/-- Sequential index transports compose transitively. -/
theorem castD_trans {M : Type} (D : M -> Type) {m1 m2 m3 : M}
    (h1 : m1 = m2) (h2 : m2 = m3) (x : D m1) :
    castD D h2 (castD D h1 x) = castD D (h1.trans h2) x := by
  cases h1; cases h2; rfl

/-- Transport equation equivalence (`castD D h x = y <-> x = castD D h.symm y`). -/
theorem castD_eq_iff {M : Type} (D : M -> Type) {m1 m2 : M}
    (h : m1 = m2) {x : D m1} {y : D m2} :
    castD D h x = y <-> x = castD D h.symm y := by
  cases h; rfl

/-- Any two equality proofs induce the same `castD` map. -/
theorem castD_irrel {M : Type} (D : M -> Type) {m1 m2 : M}
    (h1 h2 : m1 = m2) (x : D m1) : castD D h1 x = castD D h2 x := rfl

/-- Injectivity of `castD` on identical indices. -/
theorem castD_inj {M : Type} (D : M -> Type) {m1 m2 : M}
    (h : m1 = m2) {x y : D m1} (hc : castD D h x = castD D h y) : x = y := by
  cases h; exact hc

/-! ## Section 2: Stack Signatures `M_Gamma` (`Section 3`, `Appendix A`) -/

/-- Elements of the monoid `M_Gamma` of stack signatures (`Section 3`): either a proper
pair `proper pop push` (`w1 / w2`) or the incompatible top element `top`. -/
inductive StackSig (Gamma : Type) : Type where
  | proper : List Gamma -> List Gamma -> StackSig Gamma
  | top : StackSig Gamma
  deriving DecidableEq

/-- Strict compatibility (`sigma1 || sigma2`): both signatures are proper and
`sigma1.push = sigma2.pop`. -/
def StrictCompat {Gamma : Type} : StackSig Gamma -> StackSig Gamma -> Prop
  | .proper _ w1', .proper w2 _ => w1' = w2
  | _, _ => False

/-- Compatibility (`Def 3.1`): both signatures are proper and one's middle word is a
prefix of the other's. -/
def Compat {Gamma : Type} : StackSig Gamma -> StackSig Gamma -> Prop
  | .proper _ w1', .proper w2 _ =>
    (Exists fun r => w1' = w2 ++ r) \/ (Exists fun r => w2 = w1' ++ r)
  | _, _ => False

/-- Strictly compatible signatures are compatible. -/
theorem strictCompat_to_compat {Gamma : Type}
    {s1 s2 : StackSig Gamma} (h : StrictCompat s1 s2) : Compat s1 s2 := by
  cases s1 with
  | top => cases h
  | proper _ w1' =>
    cases s2 with
    | top => cases h
    | proper w2 _ =>
      exact Or.inl (Exists.intro [] (by dsimp only [StrictCompat] at h; rw [h, List.append_nil]))

/-- Stack signature multiplication `sigma1 * sigma2` (`Def 3.1` and `top` extension). -/
def sigMul {Gamma : Type} [DecidableEq Gamma] :
    StackSig Gamma -> StackSig Gamma -> StackSig Gamma
  | .proper w1 w1', .proper w2 w2' =>
    match dropPrefix? w2 w1' with
    | some r => .proper w1 (w2' ++ r)
    | none =>
      match dropPrefix? w1' w2 with
      | some r => .proper (w1 ++ r) w2'
      | none => .top
  | _, _ => .top

/-- Evaluation of `sigMul` when `w1' = w2 ++ r`. -/
theorem sigMul_proper_left {Gamma : Type} [DecidableEq Gamma]
    {w1 w1' w2 w2' r : List Gamma} (h : w1' = w2 ++ r) :
    sigMul (.proper w1 w1') (.proper w2 w2') = .proper w1 (w2' ++ r) := by
  simp only [sigMul, (dropPrefix?_eq_some_iff w2 w1' r).mpr h]

/-- Evaluation of `sigMul` when `w2 = w1' ++ r`. -/
theorem sigMul_proper_right {Gamma : Type} [DecidableEq Gamma]
    {w1 w1' w2 w2' r : List Gamma} (h : w2 = w1' ++ r) :
    sigMul (.proper w1 w1') (.proper w2 w2') = .proper (w1 ++ r) w2' := by
  simp only [sigMul]
  cases hdp : dropPrefix? w2 w1' with
  | some s =>
    have hs := (dropPrefix?_eq_some_iff w2 w1' s).mp hdp
    rw [h, List.append_assoc] at hs
    have hr0 : r ++ s = [] := list_append_cancel_left w1' (r ++ s) [] (by simpa using hs.symm)
    have _hx_5 := List.append_eq_nil_iff.mp hr0
    cases _hx_5 with | intro hr hs0 =>
    subst hr; subst hs0
    simp
  | none =>
    simp only [(dropPrefix?_eq_some_iff w1' w2 r).mpr h]

/-- Evaluation of `sigMul` on strictly compatible proper signatures. -/
theorem sigMul_proper_strict {Gamma : Type} [DecidableEq Gamma] (w1 w w2 : List Gamma) :
    sigMul (.proper w1 w) (.proper w w2) = .proper w1 w2 := by
  simpa using sigMul_proper_left (w1 := w1) (w1' := w) (w2 := w) (w2' := w2) (r := [])
    (List.append_nil w).symm

/-- Evaluation of `sigMul` on incompatible signatures yields `top`. -/
theorem sigMul_eq_top_of_not_compat {Gamma : Type} [DecidableEq Gamma]
    {s1 s2 : StackSig Gamma} (h : Not (Compat s1 s2)) : sigMul s1 s2 = .top := by
  cases s1 with
  | top => rfl
  | proper w1 w1' =>
    cases s2 with
    | top => rfl
    | proper w2 w2' =>
      have h1 : dropPrefix? w2 w1' = none :=
        (dropPrefix?_eq_none_iff w2 w1').mpr (fun hex => h (Or.inl hex))
      have h2 : dropPrefix? w1' w2 = none :=
        (dropPrefix?_eq_none_iff w1' w2).mpr (fun hex => h (Or.inr hex))
      simp [sigMul, h1, h2]

/-- `sigMul s1 s2 != top` iff `Compat s1 s2`. -/
theorem sigMul_ne_top_iff {Gamma : Type} [DecidableEq Gamma]
    (s1 s2 : StackSig Gamma) : Not (sigMul s1 s2 = .top) <-> Compat s1 s2 := by
  refine Iff.intro (fun hne => ?_) (fun hcmp => ?_)
  . by_cases h : Compat s1 s2
    . exact h
    . exact False.elim (hne (sigMul_eq_top_of_not_compat h))
  . cases s1 with
    | top => cases hcmp
    | proper w1 w1' =>
      cases s2 with
      | top => cases hcmp
      | proper w2 w2' =>
        rcases hcmp with _hl_6 | _hr_7
        . cases _hl_6 with | intro r hr =>
          rw [sigMul_proper_left hr]; intro h; cases h
        . cases _hr_7 with | intro r hr =>
          rw [sigMul_proper_right hr]; intro h; cases h

/-- Multiplication of `top` on the left yields `top`. -/
@[simp] theorem sigMul_top_left {Gamma : Type} [DecidableEq Gamma] (s : StackSig Gamma) :
    sigMul .top s = .top := rfl

/-- Multiplication of `top` on the right yields `top`. -/
@[simp] theorem sigMul_top_right {Gamma : Type} [DecidableEq Gamma] (s : StackSig Gamma) :
    sigMul s .top = .top := by
  cases s <;> rfl

/-- Word-signature multiplication `proper u [] * proper v [] = proper (u ++ v) []`. -/
theorem sigMul_word_word {Gamma : Type} [DecidableEq Gamma] (u v : List Gamma) :
    sigMul (.proper u []) (.proper v []) = .proper (u ++ v) [] :=
  sigMul_proper_right (w1 := u) (w1' := []) (w2 := v) (w2' := []) (r := v) rfl

/-- Neutral element law on the left (`proper [] [] * s = s`). -/
theorem sigMul_one_left {Gamma : Type} [DecidableEq Gamma] (s : StackSig Gamma) :
    sigMul (.proper [] []) s = s := by
  cases s with
  | top => rfl
  | proper w1 w2 =>
    rw [sigMul_proper_right (w1 := []) (w1' := []) (w2 := w1) (w2' := w2) (r := w1) rfl]
    simp

/-- Neutral element law on the right (`s * proper [] [] = s`). -/
theorem sigMul_one_right {Gamma : Type} [DecidableEq Gamma] (s : StackSig Gamma) :
    sigMul s (.proper [] []) = s := by
  cases s with
  | top => rfl
  | proper w1 w2 =>
    rw [sigMul_proper_left (w1 := w1) (w1' := w2) (w2 := []) (w2' := []) (r := w2) rfl]
    simp

private theorem not_compat_of_prefix_right {Gamma : Type}
    {w1 w2 b2 w3 b3 r : List Gamma}
    (hnc : Not (Compat (.proper w2 b2) (.proper w3 b3))) :
    Not (Compat (.proper w1 (b2 ++ r)) (.proper w3 b3)) := by
  intro hcmp
  rcases hcmp with _hl_8 | _hr_9
  . cases _hl_8 with | intro u hu =>
    rcases list_prefix_dichotomy hu with _hl_10 | _hr_11
    . cases _hl_10 with | intro s _hu_12 =>
      cases _hu_12 with | intro hs _ =>
      exact hnc (Or.inr (Exists.intro s hs))
    . cases _hr_11 with | intro s _hu_13 =>
      cases _hu_13 with | intro hs _ =>
      exact hnc (Or.inl (Exists.intro s hs))
  . cases _hr_9 with | intro u hu =>
    exact hnc (Or.inr (Exists.intro (r ++ u) (by rw [hu, List.append_assoc])))

private theorem not_compat_of_prefix_left {Gamma : Type}
    {w1 b1 w2 b2 b3 r : List Gamma}
    (hnc : Not (Compat (.proper w1 b1) (.proper w2 b2))) :
    Not (Compat (.proper w1 b1) (.proper (w2 ++ r) b3)) := by
  intro hcmp
  rcases hcmp with _hl_14 | _hr_15
  . cases _hl_14 with | intro u hu =>
    exact hnc (Or.inl (Exists.intro (r ++ u) (by rw [hu, List.append_assoc])))
  . cases _hr_15 with | intro u hu =>
    rcases list_prefix_dichotomy hu with _hl_16 | _hr_17
    . cases _hl_16 with | intro s _hu_18 =>
      cases _hu_18 with | intro hs _ =>
      exact hnc (Or.inl (Exists.intro s hs))
    . cases _hr_17 with | intro s _hu_19 =>
      cases _hu_19 with | intro hs _ =>
      exact hnc (Or.inr (Exists.intro s hs))

private theorem not_compat_cancel_left {Gamma : Type}
    {p u1 r1 r2 v2 : List Gamma}
    (hnc : Not (Compat (.proper u1 r1) (.proper r2 v2))) :
    Not (Compat (.proper u1 (p ++ r1)) (.proper (p ++ r2) v2)) := by
  intro hcmp
  rcases hcmp with _hl_20 | _hr_21
  . cases _hl_20 with | intro u hu =>
    rw [List.append_assoc] at hu
    exact hnc (Or.inl (Exists.intro u (list_append_cancel_left p _ _ hu)))
  . cases _hr_21 with | intro u hu =>
    rw [List.append_assoc] at hu
    exact hnc (Or.inr (Exists.intro u (list_append_cancel_left p _ _ hu)))

/-- **Appendix A Lemma A.1:** Associativity of stack signature multiplication `sigMul`. -/
theorem sigMul_assoc {Gamma : Type} [DecidableEq Gamma] (s1 s2 s3 : StackSig Gamma) :
    sigMul (sigMul s1 s2) s3 = sigMul s1 (sigMul s2 s3) := by
  cases s1 with
  | top => simp
  | proper w1 b1 =>
    cases s2 with
    | top => simp
    | proper w2 b2 =>
      cases s3 with
      | top => simp
      | proper w3 b3 =>
        by_cases hc12 : Compat (.proper w1 b1) (.proper w2 b2)
        . rcases hc12 with _hl_22 | _hr_23
          . cases _hl_22 with | intro r1 hr1 =>
            rw [sigMul_proper_left hr1]
            by_cases hc23 : Compat (.proper w2 b2) (.proper w3 b3)
            . rcases hc23 with _hl_24 | _hr_25
              . cases _hl_24 with | intro r2 hr2 =>
                rw [sigMul_proper_left hr2,
                  sigMul_proper_left (by rw [hr2, List.append_assoc]),
                  sigMul_proper_left hr1, List.append_assoc]
              . cases _hr_25 with | intro r2 hr2 =>
                rw [sigMul_proper_right hr2]
                by_cases hcr : Compat (.proper w1 r1) (.proper r2 b3)
                . rcases hcr with _hl_26 | _hr_27
                  . cases _hl_26 with | intro s hs =>
                    rw [sigMul_proper_left (by rw [hr2, hs, List.append_assoc]),
                      sigMul_proper_left (by rw [hr1, hs, List.append_assoc])]
                  . cases _hr_27 with | intro s hs =>
                    rw [sigMul_proper_right (by rw [hr2, hs, List.append_assoc]),
                      sigMul_proper_right (by rw [hr1, hs, List.append_assoc])]
                . rw [sigMul_eq_top_of_not_compat (by rw [hr2]; exact not_compat_cancel_left hcr),
                    sigMul_eq_top_of_not_compat (by rw [hr1]; exact not_compat_cancel_left hcr)]
            . rw [sigMul_eq_top_of_not_compat hc23, sigMul_top_right,
                sigMul_eq_top_of_not_compat (not_compat_of_prefix_right hc23)]
          . cases _hr_23 with | intro r1 hr1 =>
            rw [sigMul_proper_right hr1]
            by_cases hc23 : Compat (.proper w2 b2) (.proper w3 b3)
            . rcases hc23 with _hl_28 | _hr_29
              . cases _hl_28 with | intro r2 hr2 =>
                rw [sigMul_proper_left hr2, sigMul_proper_left hr2,
                  sigMul_proper_right hr1]
              . cases _hr_29 with | intro r2 hr2 =>
                rw [sigMul_proper_right hr2, sigMul_proper_right hr2,
                  sigMul_proper_right (by rw [hr1, List.append_assoc]), List.append_assoc]
            . rw [sigMul_eq_top_of_not_compat hc23, sigMul_top_right,
                sigMul_eq_top_of_not_compat (by dsimp only [Compat]; exact hc23)]
        . rw [sigMul_eq_top_of_not_compat hc12, sigMul_top_left]
          by_cases hc23 : Compat (.proper w2 b2) (.proper w3 b3)
          . rcases hc23 with _hl_30 | _hr_31
            . cases _hl_30 with | intro r2 hr2 =>
              rw [sigMul_proper_left hr2, sigMul_eq_top_of_not_compat (by dsimp only [Compat]; exact hc12)]
            . cases _hr_31 with | intro r2 hr2 =>
              rw [sigMul_proper_right hr2,
                sigMul_eq_top_of_not_compat (not_compat_of_prefix_left hc12)]
          . rw [sigMul_eq_top_of_not_compat hc23, sigMul_top_right]

/-- **Proposition 3.2 (Monoid of Stack Signatures):** `StackSig Gamma` forms a monoid
under `sigMul` with identity `proper [] []`. -/
instance stackSigMonoid {Gamma : Type} [DecidableEq Gamma] : MonoidStr (StackSig Gamma) where
  one := .proper [] []
  mul := sigMul
  mul_assoc := sigMul_assoc
  one_mul := sigMul_one_left
  mul_one := sigMul_one_right

/-- **Proposition 3.2 (Word Submonoid Embedding):** Projects a word `w : List Gamma` to
its pop-only stack signature `w / eps`. -/
def wordToSig {Gamma : Type} (w : List Gamma) : StackSig Gamma :=
  .proper w []

/-- `wordToSig` is a monoid homomorphism `List Gamma -> StackSig Gamma`. -/
def wordToSigMorphism (Gamma : Type) [DecidableEq Gamma] :
    MonoidMorphism (List Gamma) (StackSig Gamma) where
  toFun := wordToSig
  map_one := rfl
  map_mul a b := (sigMul_word_word a b).symm

/-- `wordToSig` is injective, realizing `List Gamma` as a submonoid of `StackSig Gamma`. -/
theorem wordToSig_injective {Gamma : Type} {u v : List Gamma}
    (h : wordToSig u = wordToSig v) : u = v := by
  injection h

/-! ## Section 3: Order, Lattice Join, Distributivity, and Unbounded Semiring (`Section 3`, `App. A`) -/

/-- Partial order on stack signatures (`Def 3.3`): `w1 / w2 <= w1 w / w2 w` and
`sigma <= top`. -/
def sigLe {Gamma : Type} : StackSig Gamma -> StackSig Gamma -> Prop
  | _, .top => True
  | .top, .proper _ _ => False
  | .proper w1 w2, .proper u1 u2 => Exists fun w : List Gamma => u1 = w1 ++ w /\ u2 = w2 ++ w

/-- Computable boolean decision procedure for `sigLe`. -/
def sigLeB {Gamma : Type} [DecidableEq Gamma] : StackSig Gamma -> StackSig Gamma -> Bool
  | _, .top => true
  | .top, .proper _ _ => false
  | .proper w1 w2, .proper u1 u2 =>
    match dropPrefix? w1 u1, dropPrefix? w2 u2 with
    | some a, some b => decide (a = b)
    | _, _ => false

/-- `sigLeB s1 s2 = true` iff `sigLe s1 s2`. -/
theorem sigLeB_iff {Gamma : Type} [DecidableEq Gamma] (s1 s2 : StackSig Gamma) :
    sigLeB s1 s2 = true <-> sigLe s1 s2 := by
  cases s1 with
  | top =>
    cases s2 with
    | top => simp [sigLeB, sigLe]
    | proper _ _ => simp [sigLeB, sigLe]
  | proper w1 w2 =>
    cases s2 with
    | top => simp [sigLeB, sigLe]
    | proper u1 u2 =>
      simp only [sigLeB, sigLe]
      cases h1 : dropPrefix? w1 u1 with
      | none =>
        refine Iff.intro (fun h => by cases h) (fun hex => ?_)
        match hex with
        | Exists.intro w (And.intro hu1 _) =>
          have hs := (dropPrefix?_eq_some_iff w1 u1 w).mpr hu1
          rw [h1] at hs; cases hs
      | some a =>
        cases h2 : dropPrefix? w2 u2 with
        | none =>
          refine Iff.intro (fun h => by cases h) (fun hex => ?_)
          match hex with
          | Exists.intro w (And.intro _ hu2) =>
            have hs := (dropPrefix?_eq_some_iff w2 u2 w).mpr hu2
            rw [h2] at hs; cases hs
        | some b =>
          have ha := (dropPrefix?_eq_some_iff w1 u1 a).mp h1
          have hb := (dropPrefix?_eq_some_iff w2 u2 b).mp h2
          simp only [decide_eq_true_eq]
          refine Iff.intro (fun hab => Exists.intro a (And.intro ha
            (hb.trans (congrArg (List.append w2) hab.symm)))) (fun hex => ?_)
          match hex with
          | Exists.intro w (And.intro hu1 hu2) =>
            rw [hu1] at ha; rw [hu2] at hb
            exact (list_append_cancel_left w1 a w ha.symm).trans
              (list_append_cancel_left w2 b w hb.symm).symm

/-- Reflexivity of `sigLe`. -/
theorem sigLe_refl {Gamma : Type} (s : StackSig Gamma) : sigLe s s := by
  cases s with
  | top => trivial
  | proper w1 w2 => exact Exists.intro [] (And.intro (List.append_nil w1).symm (List.append_nil w2).symm)

/-- Transitivity of `sigLe`. -/
theorem sigLe_trans {Gamma : Type} {s1 s2 s3 : StackSig Gamma}
    (h12 : sigLe s1 s2) (h23 : sigLe s2 s3) : sigLe s1 s3 := by
  cases s1 with
  | top =>
    cases s2 with
    | top => exact h23
    | proper _ _ => exact False.elim h12
  | proper w1 w2 =>
    cases s3 with
    | top => trivial
    | proper v1 v2 =>
      cases s2 with
      | top => exact False.elim h23
      | proper u1 u2 =>
        cases h12 with | intro d1 _hu_32 =>
        cases _hu_32 with | intro hu1 hu2 =>
        cases h23 with | intro d2 _hu_33 =>
        cases _hu_33 with | intro hv1 hv2 =>
        exact Exists.intro (d1 ++ d2)
          (And.intro (by rw [hv1, hu1, List.append_assoc])
            (by rw [hv2, hu2, List.append_assoc]))

/-- Antisymmetry of `sigLe`. -/
theorem sigLe_antisymm {Gamma : Type} {s1 s2 : StackSig Gamma}
    (h12 : sigLe s1 s2) (h21 : sigLe s2 s1) : s1 = s2 := by
  cases s1 with
  | top =>
    cases s2 with
    | top => rfl
    | proper _ _ => exact False.elim h12
  | proper w1 w2 =>
    cases s2 with
    | top => exact False.elim h21
    | proper u1 u2 =>
      cases h12 with | intro d1 _hu_34 =>
      cases _hu_34 with | intro hu1 hu2 =>
      cases h21 with | intro d2 _hu_35 =>
      cases _hu_35 with | intro hw1 _ =>
      have hlen := congrArg List.length hw1
      rw [hu1, List.append_assoc, List.length_append, List.length_append] at hlen
      have hd0 : d1.length + d2.length = 0 := by
        have : w1.length + (d1.length + d2.length) = w1.length + 0 := by simpa using hlen.symm
        exact Nat.add_left_cancel this
      have _hx_36 := Nat.add_eq_zero_iff.mp hd0
      cases _hx_36 with | intro hd1 _ =>
      have hd1nil : d1 = [] := List.eq_nil_of_length_eq_zero hd1
      subst hd1nil
      simp only [List.append_nil] at hu1 hu2
      rw [hu1, hu2]

/-- `sigLe s top` holds for every stack signature `s`. -/
@[simp] theorem sigLe_top {Gamma : Type} (s : StackSig Gamma) : sigLe s .top := by
  cases s <;> trivial

/-- `sigLe top s` holds iff `s = top`. -/
theorem sigLe_top_iff {Gamma : Type} (s : StackSig Gamma) : sigLe .top s <-> s = .top := by
  cases s with
  | top => exact Iff.intro (fun _ => rfl) (fun _ => trivial)
  | proper _ _ => exact Iff.intro False.elim (fun h => by cases h)

/-- Canonical witness of `sigLe` extending a proper signature by suffix `w`. -/
theorem sigLe_proper_append {Gamma : Type} (w1 w2 w : List Gamma) :
    sigLe (.proper w1 w2) (.proper (w1 ++ w) (w2 ++ w)) :=
  Exists.intro w (And.intro rfl rfl)

/-- **Lemma 3.4:** Compatibility iff extendable on one side to strict compatibility. -/
theorem compat_iff_exists_strictCompat {Gamma : Type} (s1 s2 : StackSig Gamma) :
    Compat s1 s2 <->
      (Exists fun s1' => sigLe s1 s1' /\ StrictCompat s1' s2) \/
      (Exists fun s2' => sigLe s2 s2' /\ StrictCompat s1 s2') := by
  refine Iff.intro (fun hcmp => ?_) (fun hex => ?_)
  . cases s1 with
    | top => cases hcmp
    | proper w1 w1' =>
      cases s2 with
      | top => cases hcmp
      | proper w2 w2' =>
        rcases hcmp with _hl_37 | _hr_38
        . cases _hl_37 with | intro r hr =>
          exact Or.inr (Exists.intro (.proper (w2 ++ r) (w2' ++ r))
            (And.intro (sigLe_proper_append w2 w2' r) hr))
        . cases _hr_38 with | intro r hr =>
          exact Or.inl (Exists.intro (.proper (w1 ++ r) (w1' ++ r))
            (And.intro (sigLe_proper_append w1 w1' r) hr.symm))
  . rcases hex with _hl_39 | _hr_40
    . cases _hl_39 with | intro s1' _hu_41 =>
      cases _hu_41 with | intro hle hsc =>
      cases s1 with
      | top => cases (sigLe_top_iff s1').mp hle; cases hsc
      | proper w1 w1' =>
        cases s1' with
        | top => cases hsc
        | proper u1 u1' =>
          cases s2 with
          | top => cases hsc
          | proper w2 w2' =>
            cases hle with | intro r _hu_42 =>
            cases _hu_42 with | intro _ hu1' =>
            dsimp only [StrictCompat] at hsc
            exact Or.inr (Exists.intro r (by rw [<- hsc, hu1']))
    . cases _hr_40 with | intro s2' _hu_43 =>
      cases _hu_43 with | intro hle hsc =>
      cases s1 with
      | top => cases s2' with | top => cases hsc | proper _ _ => cases hsc
      | proper w1 w1' =>
        cases s2' with
        | top => cases hsc
        | proper u2 u2' =>
          cases s2 with
          | top => cases (sigLe_top_iff (.proper u2 u2')).mp hle
          | proper w2 w2' =>
            cases hle with | intro r _hu_44 =>
            cases _hu_44 with | intro hu2 _ =>
            dsimp only [StrictCompat] at hsc
            exact Or.inl (Exists.intro r (by rw [hsc, hu2]))

/-- **Lemma 3.5 (Left Extension):** If `s1 <= s1'` and `StrictCompat s1' s2`, then
`s1 * s2 = s1' * s2`. -/
theorem sigMul_eq_of_le_strict_left {Gamma : Type} [DecidableEq Gamma]
    {s1 s1' s2 : StackSig Gamma} (hle : sigLe s1 s1') (hsc : StrictCompat s1' s2) :
    sigMul s1 s2 = sigMul s1' s2 := by
  cases s1 with
  | top => cases (sigLe_top_iff s1').mp hle; cases hsc
  | proper w1 w1' =>
    cases s1' with
    | top => cases hsc
    | proper u1 u1' =>
      cases s2 with
      | top => cases hsc
      | proper w2 w2' =>
        cases hle with | intro r _hu_45 =>
        cases _hu_45 with | intro hu1 hu1' =>
        dsimp only [StrictCompat] at hsc
        subst hu1; subst hu1'; subst hsc
        rw [sigMul_proper_right rfl, sigMul_proper_strict]

/-- **Lemma 3.5 (Right Extension):** If `s2 <= s2'` and `StrictCompat s1 s2'`, then
`s1 * s2 = s1 * s2'`. -/
theorem sigMul_eq_of_le_strict_right {Gamma : Type} [DecidableEq Gamma]
    {s1 s2 s2' : StackSig Gamma} (hle : sigLe s2 s2') (hsc : StrictCompat s1 s2') :
    sigMul s1 s2 = sigMul s1 s2' := by
  cases s1 with
  | top => cases s2' with | top => cases hsc | proper _ _ => cases hsc
  | proper w1 w1' =>
    cases s2' with
    | top => cases hsc
    | proper u2 u2' =>
      cases s2 with
      | top => cases (sigLe_top_iff (.proper u2 u2')).mp hle
      | proper w2 w2' =>
        cases hle with | intro r _hu_46 =>
        cases _hu_46 with | intro hu2 hu2' =>
        dsimp only [StrictCompat] at hsc
        subst hu2; subst hu2'; subst hsc
        rw [sigMul_proper_left rfl, sigMul_proper_strict]

/-- Extending the left member of a strictly compatible pair preserves strict compatibility
after extending the right member. -/
theorem strictCompat_extend_left {Gamma : Type}
    {s1 s1' s2 : StackSig Gamma} (hsc : StrictCompat s1 s2) (hle : sigLe s1 s1')
    (hne : Not (s1' = .top)) : Exists fun s2' => sigLe s2 s2' /\ StrictCompat s1' s2' := by
  cases s1 with
  | top => cases hsc
  | proper w1 w1' =>
    cases s2 with
    | top => cases hsc
    | proper w2 w2' =>
      cases s1' with
      | top => exact False.elim (hne rfl)
      | proper u1 u1' =>
        cases hle with | intro r _hu_47 =>
        cases _hu_47 with | intro _ hu1' =>
        dsimp only [StrictCompat] at hsc
        subst hsc; subst hu1'
        exact Exists.intro (.proper (w1' ++ r) (w2' ++ r))
          (And.intro (sigLe_proper_append w1' w2' r) rfl)

/-- Extending the right member of a strictly compatible pair preserves strict compatibility
after extending the left member. -/
theorem strictCompat_extend_right {Gamma : Type}
    {s1 s2 s2' : StackSig Gamma} (hsc : StrictCompat s1 s2) (hle : sigLe s2 s2')
    (hne : Not (s2' = .top)) : Exists fun s1' => sigLe s1 s1' /\ StrictCompat s1' s2' := by
  cases s1 with
  | top => cases hsc
  | proper w1 w1' =>
    cases s2 with
    | top => cases hsc
    | proper w2 w2' =>
      cases s2' with
      | top => exact False.elim (hne rfl)
      | proper u2 u2' =>
        cases hle with | intro r _hu_48 =>
        cases _hu_48 with | intro hu2 _ =>
        dsimp only [StrictCompat] at hsc
        subst hsc; subst hu2
        exact Exists.intro (.proper (w1 ++ r) (w1' ++ r))
          (And.intro (sigLe_proper_append w1 w1' r) rfl)

/-- **Appendix A Lemma A.2 (`lem:cases`):** Whenever `s1 * s2 * s3 != top`, one of five
strict-compatibility alignment patterns holds. -/
theorem sigMul_assoc_cases {Gamma : Type} [DecidableEq Gamma]
    {s1 s2 s3 : StackSig Gamma} (hne : Not (sigMul (sigMul s1 s2) s3 = .top)) :
    (Exists fun s1' => Exists fun s3' =>
      sigLe s1 s1' /\ sigLe s3 s3' /\ StrictCompat s1' s2 /\ StrictCompat s2 s3') \/
    (Exists fun s1' => Exists fun s2' =>
      sigLe s1 s1' /\ sigLe s2 s2' /\ StrictCompat s1' s2 /\ StrictCompat s2' s3) \/
    (Exists fun s3' => Exists fun s2' =>
      sigLe s3 s3' /\ sigLe s2 s2' /\ StrictCompat s2 s3' /\ StrictCompat s1 s2') \/
    (Exists fun s2' => Exists fun s2'' =>
      sigLe s2 s2' /\ sigLe s2' s2'' /\ StrictCompat s1 s2' /\ StrictCompat s2'' s3) \/
    (Exists fun s2' => Exists fun s2'' =>
      sigLe s2 s2' /\ sigLe s2' s2'' /\ StrictCompat s1 s2'' /\ StrictCompat s2' s3) := by
  have h12 : Compat s1 s2 := by
    by_cases hc : Compat s1 s2
    . exact hc
    . exfalso; apply hne; rw [sigMul_eq_top_of_not_compat hc, sigMul_top_left]
  have h23 : Compat s2 s3 := by
    by_cases hc : Compat s2 s3
    . exact hc
    . exfalso; apply hne
      rw [sigMul_assoc, sigMul_eq_top_of_not_compat hc, sigMul_top_right]
  cases s1 with
  | top => cases h12
  | proper w1 b1 =>
    cases s2 with
    | top => cases h12
    | proper w2 b2 =>
      cases s3 with
      | top => cases h23
      | proper w3 b3 =>
        rcases h12 with _hl_49 | _hr_50
        . cases _hl_49 with | intro r1 hr1 =>
          rcases h23 with _hl_51 | _hr_52
          . cases _hl_51 with | intro r2 hr2 =>
            refine Or.inr (Or.inr (Or.inl (Exists.intro (.proper (w3 ++ r2) (b3 ++ r2))
              (Exists.intro (.proper (w2 ++ r1) (b2 ++ r1))
                (And.intro (sigLe_proper_append w3 b3 r2)
                  (And.intro (sigLe_proper_append w2 b2 r1) (And.intro hr2 hr1)))))))
          . cases _hr_52 with | intro r2 hr2 =>
            have hcmp : Compat (.proper w1 (b2 ++ r1)) (.proper w3 b3) :=
              (sigMul_ne_top_iff _ _).mp (by rw [<- sigMul_proper_left hr1]; exact hne)
            rcases hcmp with _hl_53 | _hr_54
            . cases _hl_53 with | intro s hs =>
              rw [hr2, List.append_assoc] at hs
              have hr1' := list_append_cancel_left b2 r1 (r2 ++ s) hs
              subst hr1'
              refine Or.inr (Or.inr (Or.inr (Or.inr (Exists.intro (.proper (w2 ++ r2) (b2 ++ r2))
                (Exists.intro (.proper (w2 ++ (r2 ++ s)) (b2 ++ (r2 ++ s)))
                  (And.intro (sigLe_proper_append w2 b2 r2)
                    (And.intro (by
                      rw [<- List.append_assoc, <- List.append_assoc]
                      exact sigLe_proper_append (w2 ++ r2) (b2 ++ r2) s)
                      (And.intro hr1 hr2.symm))))))))
            . cases _hr_54 with | intro s hs =>
              rw [hr2, List.append_assoc] at hs
              have hr2' := list_append_cancel_left b2 r2 (r1 ++ s) hs
              subst hr2'
              refine Or.inr (Or.inr (Or.inr (Or.inl (Exists.intro (.proper (w2 ++ r1) (b2 ++ r1))
                (Exists.intro (.proper (w2 ++ (r1 ++ s)) (b2 ++ (r1 ++ s)))
                  (And.intro (sigLe_proper_append w2 b2 r1)
                    (And.intro (by
                      rw [<- List.append_assoc, <- List.append_assoc]
                      exact sigLe_proper_append (w2 ++ r1) (b2 ++ r1) s)
                      (And.intro hr1 hr2.symm))))))))
        . cases _hr_50 with | intro r1 hr1 =>
          rcases h23 with _hl_55 | _hr_56
          . cases _hl_55 with | intro r2 hr2 =>
            refine Or.inl (Exists.intro (.proper (w1 ++ r1) (b1 ++ r1))
              (Exists.intro (.proper (w3 ++ r2) (b3 ++ r2))
                (And.intro (sigLe_proper_append w1 b1 r1)
                  (And.intro (sigLe_proper_append w3 b3 r2) (And.intro hr1.symm hr2)))))
          . cases _hr_56 with | intro r2 hr2 =>
            refine Or.inr (Or.inl (Exists.intro (.proper (w1 ++ r1) (b1 ++ r1))
              (Exists.intro (.proper (w2 ++ r2) (b2 ++ r2))
                (And.intro (sigLe_proper_append w1 b1 r1)
                  (And.intro (sigLe_proper_append w2 b2 r2) (And.intro hr1.symm hr2.symm))))))

/-- Left monotonicity of `sigMul` with respect to `sigLe`. -/
theorem sigMul_le_left {Gamma : Type} [DecidableEq Gamma]
    {s1 s1' s2 : StackSig Gamma} (h1 : sigLe s1 s1') :
    sigLe (sigMul s1 s2) (sigMul s1' s2) := by
  by_cases htop : sigMul s1' s2 = .top
  . rw [htop]; exact sigLe_top _
  . have hcmp' := (sigMul_ne_top_iff s1' s2).mp htop
    cases s1' with
    | top => cases hcmp'
    | proper u1 u1' =>
      cases s2 with
      | top => cases hcmp'
      | proper w2 w2' =>
        cases s1 with
        | top => cases (sigLe_top_iff (.proper u1 u1')).mp h1
        | proper w1 w1' =>
          cases h1 with | intro r _hu_57 =>
          cases _hu_57 with | intro hu1 hu1' =>
          subst hu1; subst hu1'
          rcases hcmp' with _hl_58 | _hr_59
          . cases _hl_58 with | intro u hu =>
            rw [sigMul_proper_left hu]
            rcases list_prefix_dichotomy hu with _hl_60 | _hr_61
            . cases _hl_60 with | intro d _hu_62 =>
              cases _hu_62 with | intro hd1 hd2 =>
              rw [sigMul_proper_right hd1, hd2]
              exact Exists.intro u (And.intro (List.append_assoc w1 d u).symm rfl)
            . cases _hr_61 with | intro d _hu_63 =>
              cases _hu_63 with | intro hd1 hd2 =>
              rw [sigMul_proper_left hd1, hd2, <- List.append_assoc]
              exact sigLe_proper_append w1 (w2' ++ d) r
          . cases _hr_59 with | intro u hu =>
            rw [sigMul_proper_right hu, sigMul_proper_right (by rw [hu, List.append_assoc]),
              List.append_assoc]
            exact sigLe_refl _

/-- Right monotonicity of `sigMul` with respect to `sigLe`. -/
theorem sigMul_le_right {Gamma : Type} [DecidableEq Gamma]
    {s1 s2 s2' : StackSig Gamma} (h2 : sigLe s2 s2') :
    sigLe (sigMul s1 s2) (sigMul s1 s2') := by
  by_cases htop : sigMul s1 s2' = .top
  . rw [htop]; exact sigLe_top _
  . have hcmp' := (sigMul_ne_top_iff s1 s2').mp htop
    cases s1 with
    | top => cases hcmp'
    | proper w1 w1' =>
      cases s2' with
      | top => cases hcmp'
      | proper u2 u2' =>
        cases s2 with
        | top => cases (sigLe_top_iff (.proper u2 u2')).mp h2
        | proper w2 w2' =>
          cases h2 with | intro r _hu_64 =>
          cases _hu_64 with | intro hu2 hu2' =>
          subst hu2; subst hu2'
          rcases hcmp' with _hl_65 | _hr_66
          . cases _hl_65 with | intro u hu =>
            rw [sigMul_proper_left hu, sigMul_proper_left (by rw [hu, List.append_assoc]),
              List.append_assoc]
            exact sigLe_refl _
          . cases _hr_66 with | intro u hu =>
            rw [sigMul_proper_right hu]
            rcases list_prefix_dichotomy hu with _hl_67 | _hr_68
            . cases _hl_67 with | intro d _hu_69 =>
              cases _hu_69 with | intro hd1 hd2 =>
              rw [sigMul_proper_left hd1, hd2]
              exact Exists.intro u (And.intro rfl (List.append_assoc w2' d u).symm)
            . cases _hr_68 with | intro d _hu_70 =>
              cases _hu_70 with | intro hd1 hd2 =>
              rw [sigMul_proper_right hd1, hd2, <- List.append_assoc]
              exact sigLe_proper_append (w1 ++ d) w2' r

/-- **Appendix A Lemma A.3 (`lem:ordered`):** `sigMul` is compatible with `sigLe` on both sides. -/
theorem sigMul_le_sigMul {Gamma : Type} [DecidableEq Gamma]
    {s1 s1' s2 s2' : StackSig Gamma} (h1 : sigLe s1 s1') (h2 : sigLe s2 s2') :
    sigLe (sigMul s1 s2) (sigMul s1' s2') :=
  sigLe_trans (sigMul_le_left h1) (sigMul_le_right h2)

/-- **Appendix A Lemma A.4 (`lem:lele`):** Any two signatures below a proper signature are
comparable. -/
theorem sigLe_comparable_of_le_proper {Gamma : Type}
    {s s1 s2 : StackSig Gamma} (hne : Not (s = .top)) (h1 : sigLe s1 s) (h2 : sigLe s2 s) :
    sigLe s1 s2 \/ sigLe s2 s1 := by
  cases s with
  | top => exact False.elim (hne rfl)
  | proper u1 u2 =>
    cases s1 with
    | top => exact False.elim h1
    | proper w1 w1' =>
      cases s2 with
      | top => exact False.elim h2
      | proper w2 w2' =>
        cases h1 with | intro r1 _hu_71 =>
        cases _hu_71 with | intro hr1 hr1' =>
        cases h2 with | intro r2 _hu_72 =>
        cases _hu_72 with | intro hr2 hr2' =>
        have hlen1 : u1 = w1 ++ r1 := hr1
        rw [hr2] at hlen1
        rcases list_prefix_dichotomy hlen1.symm with _hl_73 | _hr_74
        . cases _hl_73 with | intro d _hu_75 =>
          cases _hu_75 with | intro hp hr =>
          refine Or.inl (Exists.intro d (And.intro hp ?_))
          have hlen2 : w1' ++ r1 = w2' ++ r2 := hr1'.symm.trans hr2'
          rw [hr, <- List.append_assoc] at hlen2
          exact (list_append_cancel_right (w1' ++ d) w2' r2 hlen2).symm
        . cases _hr_74 with | intro d _hu_76 =>
          cases _hu_76 with | intro hp hr =>
          refine Or.inr (Exists.intro d (And.intro hp ?_))
          have hlen2 : w2' ++ r2 = w1' ++ r1 := hr2'.symm.trans hr1'
          rw [hr, <- List.append_assoc] at hlen2
          exact (list_append_cancel_right (w2' ++ d) w1' r1 hlen2).symm

/-- Join (least upper bound) on stack signatures `M_Gamma`. -/
def sigJoin {Gamma : Type} [DecidableEq Gamma] (s1 s2 : StackSig Gamma) : StackSig Gamma :=
  if sigLeB s1 s2 then s2
  else if sigLeB s2 s1 then s1
  else .top

/-- Left argument is at most `sigJoin`. -/
theorem le_sigJoin_left {Gamma : Type} [DecidableEq Gamma] (s1 s2 : StackSig Gamma) :
    sigLe s1 (sigJoin s1 s2) := by
  dsimp only [sigJoin]
  by_cases h12 : sigLeB s1 s2 = true
  . simp only [h12, ite_true]; exact (sigLeB_iff s1 s2).mp h12
  . simp only [h12, Bool.false_eq_true, ite_false]
    by_cases h21 : sigLeB s2 s1 = true
    . simp only [h21, ite_true]; exact sigLe_refl s1
    . simp only [h21, Bool.false_eq_true, ite_false]; exact sigLe_top s1

/-- Right argument is at most `sigJoin`. -/
theorem le_sigJoin_right {Gamma : Type} [DecidableEq Gamma] (s1 s2 : StackSig Gamma) :
    sigLe s2 (sigJoin s1 s2) := by
  dsimp only [sigJoin]
  by_cases h12 : sigLeB s1 s2 = true
  . simp only [h12, ite_true]; exact sigLe_refl s2
  . simp only [h12, Bool.false_eq_true, ite_false]
    by_cases h21 : sigLeB s2 s1 = true
    . simp only [h21, ite_true]; exact (sigLeB_iff s2 s1).mp h21
    . simp only [h21, Bool.false_eq_true, ite_false]; exact sigLe_top s2

/-- Least-upper-bound property of `sigJoin`. -/
theorem sigJoin_le {Gamma : Type} [DecidableEq Gamma] {s1 s2 s : StackSig Gamma}
    (h1 : sigLe s1 s) (h2 : sigLe s2 s) : sigLe (sigJoin s1 s2) s := by
  dsimp only [sigJoin]
  by_cases h12 : sigLeB s1 s2 = true
  . simp only [h12, ite_true]; exact h2
  . simp only [h12, Bool.false_eq_true, ite_false]
    by_cases h21 : sigLeB s2 s1 = true
    . simp only [h21, ite_true]; exact h1
    . simp only [h21, Bool.false_eq_true, ite_false]
      cases s with
      | top => exact sigLe_top _
      | proper _ _ =>
        rcases sigLe_comparable_of_le_proper (fun hc => by cases hc) h1 h2 with hle | hle
        . exact False.elim (h12 ((sigLeB_iff s1 _).mpr hle))
        . exact False.elim (h21 ((sigLeB_iff _ s1).mpr hle))

/-- Join with `top` on the left is `top`. -/
@[simp] theorem sigJoin_top_left {Gamma : Type} [DecidableEq Gamma] (s : StackSig Gamma) :
    sigJoin .top s = .top :=
  sigLe_antisymm (sigLe_top _) (le_sigJoin_left .top s)

/-- Join with `top` on the right is `top`. -/
@[simp] theorem sigJoin_top_right {Gamma : Type} [DecidableEq Gamma] (s : StackSig Gamma) :
    sigJoin s .top = .top :=
  sigLe_antisymm (sigLe_top _) (le_sigJoin_right s .top)

/-- Commutativity of `sigJoin`. -/
theorem sigJoin_comm {Gamma : Type} [DecidableEq Gamma] (s1 s2 : StackSig Gamma) :
    sigJoin s1 s2 = sigJoin s2 s1 :=
  sigLe_antisymm
    (sigJoin_le (le_sigJoin_right s2 s1) (le_sigJoin_left s2 s1))
    (sigJoin_le (le_sigJoin_right s1 s2) (le_sigJoin_left s1 s2))

/-- Associativity of `sigJoin`. -/
theorem sigJoin_assoc {Gamma : Type} [DecidableEq Gamma] (s1 s2 s3 : StackSig Gamma) :
    sigJoin (sigJoin s1 s2) s3 = sigJoin s1 (sigJoin s2 s3) :=
  sigLe_antisymm
    (sigJoin_le
      (sigJoin_le (le_sigJoin_left s1 (sigJoin s2 s3))
        (sigLe_trans (le_sigJoin_left s2 s3) (le_sigJoin_right s1 (sigJoin s2 s3))))
      (sigLe_trans (le_sigJoin_right s2 s3) (le_sigJoin_right s1 (sigJoin s2 s3))))
    (sigJoin_le
      (sigLe_trans (le_sigJoin_left s1 s2) (le_sigJoin_left (sigJoin s1 s2) s3))
      (sigJoin_le
        (sigLe_trans (le_sigJoin_right s1 s2) (le_sigJoin_left (sigJoin s1 s2) s3))
        (le_sigJoin_right (sigJoin s1 s2) s3)))

/-- Idempotence of `sigJoin`. -/
theorem sigJoin_idem {Gamma : Type} [DecidableEq Gamma] (s : StackSig Gamma) :
    sigJoin s s = s :=
  sigLe_antisymm (sigJoin_le (sigLe_refl s) (sigLe_refl s)) (le_sigJoin_left s s)

private theorem sigMul_join_right_aux {Gamma : Type} [DecidableEq Gamma]
    {s1 s2 s3 : StackSig Gamma}
    (hne : Not (sigJoin (sigMul s1 s3) (sigMul s2 s3) = .top))
    (hle : sigLe (sigMul s1 s3) (sigMul s2 s3)) :
    sigLe s1 s2 \/ sigLe s2 s1 := by
  have h13 : Not (sigMul s1 s3 = .top) := by
    intro htop; rw [htop, sigJoin_top_left] at hne; exact hne rfl
  have h23 : Not (sigMul s2 s3 = .top) := by
    intro htop; rw [htop, sigJoin_top_right] at hne; exact hne rfl
  have hc13 := (sigMul_ne_top_iff s1 s3).mp h13
  have hc23 := (sigMul_ne_top_iff s2 s3).mp h23
  cases s1 with
  | top => exact False.elim (h13 rfl)
  | proper w1 w1' =>
    cases s2 with
    | top => exact False.elim (h23 rfl)
    | proper w2 w2' =>
      cases s3 with
      | top => simp at h13
      | proper w3 w3' =>
        rcases hc13 with _hl_77 | _hr_78
        . cases _hl_77 with | intro r1 hr1 =>
          rcases hc23 with _hl_79 | _hr_80
          . cases _hl_79 with | intro r2 hr2 =>
            rw [sigMul_proper_left hr1, sigMul_proper_left hr2] at hle
            cases hle with | intro u _hu_81 =>
            cases _hu_81 with | intro hu1 hu2 =>
            have hu2' := list_append_cancel_left w3' (r1 ++ u) r2
              (by rw [<- List.append_assoc]; exact hu2.symm)
            subst hu2'
            refine Or.inl (Exists.intro u (And.intro hu1 ?_))
            rw [hr1, hr2, List.append_assoc]
          . cases _hr_80 with | intro r2 hr2 =>
            rw [sigMul_proper_left hr1, sigMul_proper_right hr2] at hle
            cases hle with | intro u _hu_82 =>
            cases _hu_82 with | intro hu1 hu2 =>
            have hu2' : r1 ++ u = [] := list_append_cancel_left w3' (r1 ++ u) []
              (by simpa [List.append_assoc] using hu2.symm)
            have _hx_83 := List.append_eq_nil_iff.mp hu2'
            cases _hx_83 with | intro hr10 hu0 =>
            subst hr10; subst hu0
            simp only [List.append_nil] at hr1 hu1
            refine Or.inr (Exists.intro r2 (And.intro hu1.symm ?_))
            rw [hr1, hr2]
        . cases _hr_78 with | intro r1 hr1 =>
          rcases hc23 with _hl_84 | _hr_85
          . cases _hl_84 with | intro r2 hr2 =>
            rw [sigMul_proper_right hr1, sigMul_proper_left hr2] at hle
            cases hle with | intro u _hu_86 =>
            cases _hu_86 with | intro hu1 hu2 =>
            have hu2' : r2 = u := list_append_cancel_left w3' r2 u hu2
            subst hu2'
            refine Or.inl (Exists.intro (r1 ++ r2) (And.intro ?_ ?_))
            . rw [hu1, List.append_assoc]
            . rw [hr2, hr1, List.append_assoc]
          . cases _hr_85 with | intro r2 hr2 =>
            rw [sigMul_proper_right hr1, sigMul_proper_right hr2] at hle
            cases hle with | intro u _hu_87 =>
            cases _hu_87 with | intro hu1 hu2 =>
            have hu20 : u = [] := list_append_cancel_left w3' u []
              (by simpa using hu2.symm)
            subst hu20
            simp only [List.append_nil] at hu1
            rcases list_prefix_dichotomy (hr1.symm.trans hr2) with _hl_88 | _hr_89
            . cases _hl_88 with | intro d _hu_90 =>
              cases _hu_90 with | intro hw2' hr1d =>
              refine Or.inl (Exists.intro d (And.intro ?_ hw2'))
              rw [hr1d, <- List.append_assoc] at hu1
              exact list_append_cancel_right w2 (w1 ++ d) r2 hu1
            . cases _hr_89 with | intro d _hu_91 =>
              cases _hu_91 with | intro hw1' hr2d =>
              refine Or.inr (Exists.intro d (And.intro ?_ hw1'))
              rw [hr2d, <- List.append_assoc] at hu1
              exact (list_append_cancel_right (w2 ++ d) w1 r1 hu1).symm

/-- **Appendix A Lemma A.5 (`lem:distrib`, Right Distributivity):**
`(s1 join s2) * s3 = (s1 * s3) join (s2 * s3)`. -/
theorem sigMul_join_right {Gamma : Type} [DecidableEq Gamma] (s1 s2 s3 : StackSig Gamma) :
    sigMul (sigJoin s1 s2) s3 = sigJoin (sigMul s1 s3) (sigMul s2 s3) := by
  refine sigLe_antisymm ?_ (sigJoin_le (sigMul_le_left (le_sigJoin_left s1 s2))
    (sigMul_le_left (le_sigJoin_right s1 s2)))
  by_cases htop : sigJoin (sigMul s1 s3) (sigMul s2 s3) = .top
  . rw [htop]; exact sigLe_top _
  . rcases sigLe_comparable_of_le_proper htop
      (le_sigJoin_left (sigMul s1 s3) (sigMul s2 s3))
      (le_sigJoin_right (sigMul s1 s3) (sigMul s2 s3)) with hle | hle
    . rcases sigMul_join_right_aux htop hle with h12 | h21
      . have hj : sigJoin s1 s2 = s2 := sigLe_antisymm (sigJoin_le h12 (sigLe_refl s2))
          (le_sigJoin_right s1 s2)
        rw [hj]; exact le_sigJoin_right _ _
      . have hj : sigJoin s1 s2 = s1 := sigLe_antisymm (sigJoin_le (sigLe_refl s1) h21)
          (le_sigJoin_left s1 s2)
        rw [hj]; exact le_sigJoin_left _ _
    . have hcomm : Not (sigJoin (sigMul s2 s3) (sigMul s1 s3) = .top) := by
        rw [sigJoin_comm]; exact htop
      rcases sigMul_join_right_aux hcomm hle with h21 | h12
      . have hj : sigJoin s1 s2 = s1 := sigLe_antisymm (sigJoin_le (sigLe_refl s1) h21)
          (le_sigJoin_left s1 s2)
        rw [hj]; exact le_sigJoin_left _ _
      . have hj : sigJoin s1 s2 = s2 := sigLe_antisymm (sigJoin_le h12 (sigLe_refl s2))
          (le_sigJoin_right s1 s2)
        rw [hj]; exact le_sigJoin_right _ _

private theorem sigMul_join_left_aux {Gamma : Type} [DecidableEq Gamma]
    {s1 s2 s3 : StackSig Gamma}
    (hne : Not (sigJoin (sigMul s3 s1) (sigMul s3 s2) = .top))
    (hle : sigLe (sigMul s3 s1) (sigMul s3 s2)) :
    sigLe s1 s2 \/ sigLe s2 s1 := by
  have h31 : Not (sigMul s3 s1 = .top) := by
    intro htop; rw [htop, sigJoin_top_left] at hne; exact hne rfl
  have h32 : Not (sigMul s3 s2 = .top) := by
    intro htop; rw [htop, sigJoin_top_right] at hne; exact hne rfl
  have hc31 := (sigMul_ne_top_iff s3 s1).mp h31
  have hc32 := (sigMul_ne_top_iff s3 s2).mp h32
  cases s1 with
  | top =>
    cases s3 with
    | top => exact False.elim (h31 rfl)
    | proper _ _ => exact False.elim (h31 rfl)
  | proper w1 w1' =>
    cases s2 with
    | top =>
      cases s3 with
      | top => exact False.elim (h32 rfl)
      | proper _ _ => exact False.elim (h32 rfl)
    | proper w2 w2' =>
      cases s3 with
      | top => simp at h31
      | proper w3 w3' =>
        rcases hc31 with _hl_92 | _hr_93
        . cases _hl_92 with | intro r1 hr1 =>
          rcases hc32 with _hl_94 | _hr_95
          . cases _hl_94 with | intro r2 hr2 =>
            rw [sigMul_proper_left hr1, sigMul_proper_left hr2] at hle
            cases hle with | intro u _hu_96 =>
            cases _hu_96 with | intro hu1 hu2 =>
            have hu10 : u = [] := list_append_cancel_left w3 u []
              (by simpa using hu1.symm)
            subst hu10
            simp only [List.append_nil] at hu2
            have h12 : w1 ++ r1 = w2 ++ r2 := hr1.symm.trans hr2
            rcases list_prefix_dichotomy h12 with _hl_97 | _hr_98
            . cases _hl_97 with | intro d _hu_99 =>
              cases _hu_99 with | intro hp hr =>
              refine Or.inl (Exists.intro d (And.intro hp ?_))
              rw [hr, <- List.append_assoc] at hu2
              exact (list_append_cancel_right (w1' ++ d) w2' r2 hu2.symm).symm
            . cases _hr_98 with | intro d _hu_100 =>
              cases _hu_100 with | intro hp hr =>
              refine Or.inr (Exists.intro d (And.intro hp ?_))
              rw [hr, <- List.append_assoc] at hu2
              exact (list_append_cancel_right (w2' ++ d) w1' r1 hu2).symm
          . cases _hr_95 with | intro r2 hr2 =>
            rw [sigMul_proper_left hr1, sigMul_proper_right hr2] at hle
            cases hle with | intro u _hu_101 =>
            cases _hu_101 with | intro hu1 hu2 =>
            have hu1' := list_append_cancel_left w3 r2 u hu1
            subst hu1'
            refine Or.inl (Exists.intro (r1 ++ r2) (And.intro ?_ ?_))
            . rw [hr2, hr1, List.append_assoc]
            . rw [<- List.append_assoc, hu2]
        . cases _hr_93 with | intro r1 hr1 =>
          rcases hc32 with _hl_102 | _hr_103
          . cases _hl_102 with | intro r2 hr2 =>
            rw [sigMul_proper_right hr1, sigMul_proper_left hr2] at hle
            cases hle with | intro u _hu_104 =>
            cases _hu_104 with | intro hu1 hu2 =>
            have hu1' : r1 ++ u = [] := list_append_cancel_left w3 (r1 ++ u) []
              (by simpa [List.append_assoc] using hu1.symm)
            have _hx_105 := List.append_eq_nil_iff.mp hu1'
            cases _hx_105 with | intro hr10 hu0 =>
            subst hr10; subst hu0
            simp only [List.append_nil] at hr1 hu2
            refine Or.inr (Exists.intro r2 (And.intro ?_ hu2.symm))
            rw [hr1, hr2]
          . cases _hr_103 with | intro r2 hr2 =>
            rw [sigMul_proper_right hr1, sigMul_proper_right hr2] at hle
            cases hle with | intro u _hu_106 =>
            cases _hu_106 with | intro hu1 hu2 =>
            have hu1' := list_append_cancel_left w3 (r1 ++ u) r2
              (by rw [<- List.append_assoc]; exact hu1.symm)
            subst hu1'
            refine Or.inl (Exists.intro u (And.intro ?_ hu2))
            rw [hr1, hr2, List.append_assoc]

/-- **Appendix A Lemma A.5 (Symmetric Left Distributivity):**
`s3 * (s1 join s2) = (s3 * s1) join (s3 * s2)`. -/
theorem sigMul_join_left {Gamma : Type} [DecidableEq Gamma] (s3 s1 s2 : StackSig Gamma) :
    sigMul s3 (sigJoin s1 s2) = sigJoin (sigMul s3 s1) (sigMul s3 s2) := by
  refine sigLe_antisymm ?_ (sigJoin_le (sigMul_le_right (le_sigJoin_left s1 s2))
    (sigMul_le_right (le_sigJoin_right s1 s2)))
  by_cases htop : sigJoin (sigMul s3 s1) (sigMul s3 s2) = .top
  . rw [htop]; exact sigLe_top _
  . rcases sigLe_comparable_of_le_proper htop
      (le_sigJoin_left (sigMul s3 s1) (sigMul s3 s2))
      (le_sigJoin_right (sigMul s3 s1) (sigMul s3 s2)) with hle | hle
    . rcases sigMul_join_left_aux htop hle with h12 | h21
      . have hj : sigJoin s1 s2 = s2 := sigLe_antisymm (sigJoin_le h12 (sigLe_refl s2))
          (le_sigJoin_right s1 s2)
        rw [hj]; exact le_sigJoin_right _ _
      . have hj : sigJoin s1 s2 = s1 := sigLe_antisymm (sigJoin_le (sigLe_refl s1) h21)
          (le_sigJoin_left s1 s2)
        rw [hj]; exact le_sigJoin_left _ _
    . have hcomm : Not (sigJoin (sigMul s3 s2) (sigMul s3 s1) = .top) := by
        rw [sigJoin_comm]; exact htop
      rcases sigMul_join_left_aux hcomm hle with h21 | h12
      . have hj : sigJoin s1 s2 = s1 := sigLe_antisymm (sigJoin_le (sigLe_refl s1) h21)
          (le_sigJoin_left s1 s2)
        rw [hj]; exact le_sigJoin_left _ _
      . have hj : sigJoin s1 s2 = s2 := sigLe_antisymm (sigJoin_le h12 (sigLe_refl s2))
          (le_sigJoin_right s1 s2)
        rw [hj]; exact le_sigJoin_right _ _

/-- Stack signatures adjoined with bottom `bot` (`Proposition 3.6`). -/
inductive StackSigBot (Gamma : Type) : Type where
  | bot : StackSigBot Gamma
  | ofSig : StackSig Gamma -> StackSigBot Gamma
  deriving DecidableEq

/-- Join addition on `StackSigBot Gamma`. -/
def StackSigBot.add {Gamma : Type} [DecidableEq Gamma] :
    StackSigBot Gamma -> StackSigBot Gamma -> StackSigBot Gamma
  | .bot, y => y
  | x, .bot => x
  | .ofSig s1, .ofSig s2 => .ofSig (sigJoin s1 s2)

/-- Multiplication on `StackSigBot Gamma` with `bot` as annihilator. -/
def StackSigBot.mul {Gamma : Type} [DecidableEq Gamma] :
    StackSigBot Gamma -> StackSigBot Gamma -> StackSigBot Gamma
  | .bot, _ => .bot
  | _, .bot => .bot
  | .ofSig s1, .ofSig s2 => .ofSig (sigMul s1 s2)

/-- **Proposition 3.6:** `StackSigBot Gamma` forms an idempotent semiring. -/
instance stackSigBotSemiring {Gamma : Type} [DecidableEq Gamma] :
    SemiringStr (StackSigBot Gamma) where
  zero := .bot
  one := .ofSig (.proper [] [])
  add := StackSigBot.add
  mul := StackSigBot.mul
  add_assoc x y z := by
    cases x <;> cases y <;> cases z <;> simp [StackSigBot.add, sigJoin_assoc]
  zero_add _ := rfl
  add_zero x := by cases x <;> rfl
  add_comm x y := by cases x <;> cases y <;> simp [StackSigBot.add, sigJoin_comm]
  mul_assoc x y z := by
    cases x <;> cases y <;> cases z <;> simp [StackSigBot.mul, sigMul_assoc]
  one_mul x := by cases x <;> simp [StackSigBot.mul, sigMul_one_left]
  mul_one x := by cases x <;> simp [StackSigBot.mul, sigMul_one_right]
  zero_mul _ := rfl
  mul_zero x := by cases x <;> rfl
  left_distrib x y z := by
    cases x <;> cases y <;> cases z <;> simp [StackSigBot.add, StackSigBot.mul, sigMul_join_left]
  right_distrib x y z := by
    cases x <;> cases y <;> cases z <;> simp [StackSigBot.add, StackSigBot.mul, sigMul_join_right]

/-- Addition on `StackSigBot Gamma` is idempotent. -/
theorem stackSigBot_add_idem {Gamma : Type} [DecidableEq Gamma] (x : StackSigBot Gamma) :
    StackSigBot.add x x = x := by
  cases x with
  | bot => rfl
  | ofSig s => simp [StackSigBot.add, sigJoin_idem]

/-- Non-boundedness witness (`Section 3`): `eps/eps < g/g < gg/gg < ...` is a strictly
ascending chain in `StackSigBot Gamma` whenever `Gamma` is inhabited. -/
theorem stackSigBot_not_bounded {Gamma : Type} [DecidableEq Gamma] (g : Gamma) :
    let chain : Nat -> StackSigBot Gamma :=
      fun n => .ofSig (.proper (List.replicate n g) (List.replicate n g))
    forall n : Nat,
      StackSigBot.add (chain n) (chain (n + 1)) = chain (n + 1) /\ Not (chain n = chain (n + 1)) := by
  intro chain n
  have hle : sigLe (.proper (List.replicate n g) (List.replicate n g))
      (.proper (List.replicate (n + 1) g) (List.replicate (n + 1) g)) :=
    Exists.intro [g] (And.intro List.replicate_succ' List.replicate_succ')
  have hj : sigJoin (.proper (List.replicate n g) (List.replicate n g))
      (.proper (List.replicate (n + 1) g) (List.replicate (n + 1) g)) =
      .proper (List.replicate (n + 1) g) (List.replicate (n + 1) g) :=
    sigLe_antisymm (sigJoin_le hle (sigLe_refl _)) (le_sigJoin_right _ _)
  refine And.intro (by simp only [chain, StackSigBot.add, hj]) (fun heq => ?_)
  injection heq with hs
  injection hs with hl _
  have hlen := congrArg List.length hl
  simp only [List.length_replicate] at hlen
  exact Nat.ne_of_lt (Nat.lt_succ_self n) hlen

/-! ## Section 4: Ordered Monoids and Indexed Semirings (`Sections 4 and 5.1`) -/

/-- An ordered monoid `(M, *, 1, <=)` with partial order compatible with multiplication. -/
class OrderedMonoid (M : Type) extends MonoidStr M where
  le : M -> M -> Prop
  le_refl : forall a : M, le a a
  le_trans : forall {a b c : M}, le a b -> le b c -> le a c
  le_antisymm : forall {a b : M}, le a b -> le b a -> a = b
  mul_le_mul : forall {a a' b b' : M}, le a a' -> le b b' ->
    le (MonoidStr.mul a b) (MonoidStr.mul a' b')

/-- `StackSig Gamma` forms an `OrderedMonoid` under `sigLe` (**Lemma A.3**). -/
instance stackSigOrderedMonoid {Gamma : Type} [DecidableEq Gamma] :
    OrderedMonoid (StackSig Gamma) where
  le := sigLe
  le_refl := sigLe_refl
  le_trans := sigLe_trans
  le_antisymm := sigLe_antisymm
  mul_le_mul := sigMul_le_sigMul

/-- An ordered monoid equipped with a join operation over which multiplication distributes on
both sides (required for **Theorem 5.10**). -/
class JoinOrderedMonoid (M : Type) extends OrderedMonoid M where
  join : M -> M -> M
  le_join_left : forall a b : M, OrderedMonoid.le a (join a b)
  le_join_right : forall a b : M, OrderedMonoid.le b (join a b)
  join_le : forall {a b c : M}, OrderedMonoid.le a c -> OrderedMonoid.le b c ->
    OrderedMonoid.le (join a b) c
  mul_join_left : forall a b c : M,
    MonoidStr.mul a (join b c) = join (MonoidStr.mul a b) (MonoidStr.mul a c)
  mul_join_right : forall a b c : M,
    MonoidStr.mul (join a b) c = join (MonoidStr.mul a c) (MonoidStr.mul b c)

/-- Commutativity of `JoinOrderedMonoid.join`. -/
theorem joinOrderedMonoid_join_comm {M : Type} [JoinOrderedMonoid M] (a b : M) :
    JoinOrderedMonoid.join a b = JoinOrderedMonoid.join b a :=
  OrderedMonoid.le_antisymm
    (JoinOrderedMonoid.join_le (JoinOrderedMonoid.le_join_right b a)
      (JoinOrderedMonoid.le_join_left b a))
    (JoinOrderedMonoid.join_le (JoinOrderedMonoid.le_join_right a b)
      (JoinOrderedMonoid.le_join_left a b))

/-- Associativity of `JoinOrderedMonoid.join`. -/
theorem joinOrderedMonoid_join_assoc {M : Type} [JoinOrderedMonoid M] (a b c : M) :
    JoinOrderedMonoid.join (JoinOrderedMonoid.join a b) c =
      JoinOrderedMonoid.join a (JoinOrderedMonoid.join b c) :=
  OrderedMonoid.le_antisymm
    (JoinOrderedMonoid.join_le
      (JoinOrderedMonoid.join_le (JoinOrderedMonoid.le_join_left a _)
        (OrderedMonoid.le_trans (JoinOrderedMonoid.le_join_left b c)
          (JoinOrderedMonoid.le_join_right a _)))
      (OrderedMonoid.le_trans (JoinOrderedMonoid.le_join_right b c)
        (JoinOrderedMonoid.le_join_right a _)))
    (JoinOrderedMonoid.join_le
      (OrderedMonoid.le_trans (JoinOrderedMonoid.le_join_left a b)
        (JoinOrderedMonoid.le_join_left _ c))
      (JoinOrderedMonoid.join_le
        (OrderedMonoid.le_trans (JoinOrderedMonoid.le_join_right a b)
          (JoinOrderedMonoid.le_join_left _ c))
        (JoinOrderedMonoid.le_join_right _ c)))

/-- `StackSig Gamma` forms a `JoinOrderedMonoid` under `sigJoin` (**Lemma A.5**). -/
instance stackSigJoinOrderedMonoid {Gamma : Type} [DecidableEq Gamma] :
    JoinOrderedMonoid (StackSig Gamma) where
  join := sigJoin
  le_join_left := le_sigJoin_left
  le_join_right := le_sigJoin_right
  join_le := sigJoin_le
  mul_join_left := sigMul_join_left
  mul_join_right := sigMul_join_right

/-- Semiring indexed by a monoid `M` (**Definition 4.1**). -/
structure IndexedSemiring (M : Type) [MonoidStr M] where
  -- Weight carrier indexed by monoid elements.
  D : M -> Type
  -- Addition at each index `m`.
  add : forall {m : M}, D m -> D m -> D m
  -- Zero at each index `m`.
  zero : forall m : M, D m
  -- Indexed multiplication `D m1 -> D m2 -> D (m1 * m2)`.
  mul : forall {m1 m2 : M}, D m1 -> D m2 -> D (MonoidStr.mul m1 m2)
  -- Multiplicative identity at monoid unit `1_M`.
  one : D MonoidStr.one
  -- Associativity of `add`.
  add_assoc : forall {m : M} (a b c : D m), add (add a b) c = add a (add b c)
  -- Left identity of `add`.
  zero_add : forall {m : M} (a : D m), add (zero m) a = a
  -- Right identity of `add`.
  add_zero : forall {m : M} (a : D m), add a (zero m) = a
  -- Commutativity of `add`.
  add_comm : forall {m : M} (a b : D m), add a b = add b a
  -- Associativity of `mul` modulo `MonoidStr.mul_assoc`.
  mul_assoc : forall {m1 m2 m3 : M} (a : D m1) (b : D m2) (c : D m3),
    castD D (MonoidStr.mul_assoc m1 m2 m3) (mul (mul a b) c) = mul a (mul b c)
  -- Left identity of `mul` modulo `MonoidStr.one_mul`.
  one_mul : forall {m : M} (a : D m),
    castD D (MonoidStr.one_mul m) (mul one a) = a
  -- Right identity of `mul` modulo `MonoidStr.mul_one`.
  mul_one : forall {m : M} (a : D m),
    castD D (MonoidStr.mul_one m) (mul a one) = a
  -- Left distributivity of `mul` over `add`.
  left_distrib : forall {m1 m2 : M} (a : D m1) (b c : D m2),
    mul a (add b c) = add (mul a b) (mul a c)
  -- Right distributivity of `mul` over `add`.
  right_distrib : forall {m1 m2 : M} (a b : D m1) (c : D m2),
    mul (add a b) c = add (mul a c) (mul b c)
  -- Left annihilation by `zero`.
  zero_mul : forall {m1 m2 : M} (b : D m2),
    mul (zero m1) b = zero (MonoidStr.mul m1 m2)
  -- Right annihilation by `zero`.
  mul_zero : forall {m1 m2 : M} (a : D m1),
    mul a (zero m2) = zero (MonoidStr.mul m1 m2)

/-- Transport commutes with `IndexedSemiring.add`. -/
theorem IndexedSemiring.castD_add {M : Type} [MonoidStr M] (S : IndexedSemiring M)
    {m1 m2 : M} (h : m1 = m2) (a b : S.D m1) :
    castD S.D h (S.add a b) = S.add (castD S.D h a) (castD S.D h b) := by
  cases h; rfl

/-- Transport maps `zero m1` to `zero m2`. -/
theorem IndexedSemiring.castD_zero {M : Type} [MonoidStr M] (S : IndexedSemiring M)
    {m1 m2 : M} (h : m1 = m2) : castD S.D h (S.zero m1) = S.zero m2 := by
  cases h; rfl

/-- Transport commutes with `IndexedSemiring.mul` on the left argument. -/
theorem IndexedSemiring.mul_castD_left {M : Type} [MonoidStr M] (S : IndexedSemiring M)
    {m1 m1' m2 : M} (h : m1 = m1') (a : S.D m1) (b : S.D m2) :
    S.mul (castD S.D h a) b =
      castD S.D (congrArg (fun x => MonoidStr.mul x m2) h) (S.mul a b) := by
  cases h; rfl

/-- Transport commutes with `IndexedSemiring.mul` on the right argument. -/
theorem IndexedSemiring.mul_castD_right {M : Type} [MonoidStr M] (S : IndexedSemiring M)
    {m1 m2 m2' : M} (h : m2 = m2') (a : S.D m1) (b : S.D m2) :
    S.mul a (castD S.D h b) =
      castD S.D (congrArg (MonoidStr.mul m1) h) (S.mul a b) := by
  cases h; rfl

/-- Transport commutes with `IndexedSemiring.mul` on both arguments. -/
theorem IndexedSemiring.castD_mul {M : Type} [MonoidStr M] (S : IndexedSemiring M)
    {m1 m1' m2 m2' : M} (h1 : m1 = m1') (h2 : m2 = m2') (a : S.D m1) (b : S.D m2) :
    castD S.D (congr (congrArg MonoidStr.mul h1) h2) (S.mul a b) =
      S.mul (castD S.D h1 a) (castD S.D h2 b) := by
  cases h1; cases h2; rfl

/-- Composition of index map `f : A -> B` with `castD`. -/
theorem castD_comp {A B : Type} (f : A -> B) (D : B -> Type)
    {a1 a2 : A} (h : a1 = a2) (x : D (f a1)) :
    castD (fun a => D (f a)) h x = castD D (congrArg f h) x := by
  cases h; rfl

/-- Idempotent indexed semiring (`Section 4`): addition is idempotent at every index. -/
structure IdempotentIndexedSemiring (M : Type) [MonoidStr M] extends IndexedSemiring M where
  -- Idempotence `a + a = a` at every index `m`.
  add_idem : forall {m : M} (a : D m), add a a = a

/-- Indexed partial order `a <=_m b` defined by `a +_m b = b` (`Section 4`). -/
def ile {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) {m : M}
    (a b : S.D m) : Prop :=
  S.add a b = b

/-- Reflexivity of `ile`. -/
theorem ile_refl {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) {m : M}
    (a : S.D m) : ile S a a :=
  S.add_idem a

/-- Transitivity of `ile`. -/
theorem ile_trans {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) {m : M}
    {a b c : S.D m} (hab : ile S a b) (hbc : ile S b c) : ile S a c := by
  unfold ile at hab hbc; unfold ile
  rw [<- hbc, <- S.add_assoc, hab]

/-- Antisymmetry of `ile`. -/
theorem ile_antisymm {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) {m : M}
    {a b : S.D m} (hab : ile S a b) (hba : ile S b a) : a = b := by
  unfold ile at hab hba
  rw [<- hab, S.add_comm, hba]

/-- Zero is bottom in every `D m`. -/
theorem zero_ile {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) {m : M}
    (a : S.D m) : ile S (S.zero m) a :=
  S.zero_add a

/-- Left summand is below `add a b`. -/
theorem ile_add_left {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) {m : M}
    (a b : S.D m) : ile S a (S.add a b) := by
  unfold ile
  rw [<- S.add_assoc, S.add_idem]

/-- Right summand is below `add a b`. -/
theorem ile_add_right {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) {m : M}
    (a b : S.D m) : ile S b (S.add a b) := by
  rw [S.add_comm]
  exact ile_add_left S b a

/-- `add a b <= c` iff `a <= c` and `b <= c`. -/
theorem add_ile_iff {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M) {m : M}
    {a b c : S.D m} : ile S (S.add a b) c <-> ile S a c /\ ile S b c := by
  refine Iff.intro (fun h => And.intro (ile_trans S (ile_add_left S a b) h)
    (ile_trans S (ile_add_right S a b) h)) (fun h2 => by
      cases h2 with
      | intro hac hbc =>
        unfold ile at hac hbc; unfold ile
        rw [S.add_assoc, hbc, hac])

/-- Left monotonicity of `mul` with respect to `ile`. -/
theorem mul_ile_left {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M)
    {m1 m2 : M} {a a' : S.D m1} (h : ile S a a') (b : S.D m2) :
    ile S (S.mul a b) (S.mul a' b) := by
  unfold ile at h; unfold ile
  rw [<- S.right_distrib, h]

/-- Right monotonicity of `mul` with respect to `ile`. -/
theorem mul_ile_right {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M)
    {m1 m2 : M} (a : S.D m1) {b b' : S.D m2} (h : ile S b b') :
    ile S (S.mul a b) (S.mul a b') := by
  unfold ile at h; unfold ile
  rw [<- S.left_distrib, h]

/-- Two-sided monotonicity of `mul` with respect to `ile`. -/
theorem mul_ile_mul {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M)
    {m1 m2 : M} {a a' : S.D m1} {b b' : S.D m2}
    (ha : ile S a a') (hb : ile S b b') : ile S (S.mul a b) (S.mul a' b') :=
  ile_trans S (mul_ile_left S ha b) (mul_ile_right S a' hb)

/-- Transport preserves `ile`. -/
theorem castD_ile {M : Type} [MonoidStr M] (S : IdempotentIndexedSemiring M)
    {m1 m2 : M} (h : m1 = m2) {a b : S.D m1} (hle : ile S a b) :
    ile S (castD S.D h a) (castD S.D h b) := by
  cases h; exact hle

/-- Finite sum of an indexed family over a list `xs : List alpha`. -/
def finSum {alpha M : Type} [MonoidStr M] (S : IndexedSemiring M) (m : M) :
    List alpha -> (alpha -> S.D m) -> S.D m
  | [], _ => S.zero m
  | x :: xs, f => S.add (f x) (finSum S m xs f)

/-- Every element in `xs` lies below `finSum` in an idempotent indexed semiring. -/
theorem ile_finSum_of_mem {alpha M : Type} [MonoidStr M]
    (S : IdempotentIndexedSemiring M) (m : M) (f : alpha -> S.D m) :
    forall (xs : List alpha) {x : alpha}, Membership.mem xs x ->
      ile S (f x) (finSum S.toIndexedSemiring m xs f)
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    simp only [finSum]
    rcases List.mem_cons.mp h with rfl | hy
    . exact ile_add_left S _ _
    . exact ile_trans S (ile_finSum_of_mem S m f ys hy) (ile_add_right S _ _)

/-- A uniform upper bound on `f` over `xs` bounds `finSum`. -/
theorem finSum_ile {alpha M : Type} [MonoidStr M]
    (S : IdempotentIndexedSemiring M) (m : M) (f : alpha -> S.D m) (u : S.D m) :
    forall (xs : List alpha),
      (forall x, Membership.mem xs x -> ile S (f x) u) ->
      ile S (finSum S.toIndexedSemiring m xs f) u
  | [], _ => zero_ile S u
  | x :: xs, h => by
    simp only [finSum]
    refine (add_ile_iff S).mpr (And.intro (h x (List.mem_cons_self ..)) ?_)
    exact finSum_ile S m f u xs (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Left multiplication distributes over `finSum`. -/
theorem mul_finSum_left {alpha M : Type} [MonoidStr M]
    (S : IndexedSemiring M) {m1 m2 : M} (a : S.D m1) (f : alpha -> S.D m2) :
    forall (xs : List alpha),
      S.mul a (finSum S m2 xs f) = finSum S (MonoidStr.mul m1 m2) xs (fun x => S.mul a (f x))
  | [] => S.mul_zero a
  | x :: xs => by
    simp only [finSum, S.left_distrib, mul_finSum_left S a f xs]

/-- Right multiplication distributes over `finSum`. -/
theorem mul_finSum_right {alpha M : Type} [MonoidStr M]
    (S : IndexedSemiring M) {m1 m2 : M} (f : alpha -> S.D m1) (b : S.D m2) :
    forall (xs : List alpha),
      S.mul (finSum S m1 xs f) b = finSum S (MonoidStr.mul m1 m2) xs (fun x => S.mul (f x) b)
  | [] => S.zero_mul b
  | x :: xs => by
    simp only [finSum, S.right_distrib, mul_finSum_right S f b xs]

/-- Submonoid of a monoid `M`. -/
structure Submonoid (M : Type) [MonoidStr M] where
  mem : M -> Prop
  mem_one : mem MonoidStr.one
  mem_mul : forall {a b : M}, mem a -> mem b -> mem (MonoidStr.mul a b)

/-- Carrier subtype `{ m : M // H.mem m }` inherits a `MonoidStr`. -/
instance submonoidMonoid {M : Type} [MonoidStr M] (H : Submonoid M) :
    MonoidStr (Subtype H.mem) where
  one := Subtype.mk MonoidStr.one H.mem_one
  mul a b := Subtype.mk (MonoidStr.mul a.1 b.1) (H.mem_mul a.2 b.2)
  mul_assoc a b c := Subtype.ext (MonoidStr.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (MonoidStr.one_mul a.1)
  mul_one a := Subtype.ext (MonoidStr.mul_one a.1)

/-- **Proposition 4.3 (`prop:subsemiring`):** Restriction of an `IndexedSemiring M` to any
submonoid `H` of `M` is an `IndexedSemiring` over `Subtype H.mem`. -/
def restrictSubmonoid {M : Type} [MonoidStr M] (S : IndexedSemiring M)
    (H : Submonoid M) : IndexedSemiring (Subtype H.mem) where
  D m := S.D m.1
  add a b := S.add a b
  zero m := S.zero m.1
  mul a b := S.mul a b
  one := S.one
  add_assoc := S.add_assoc
  zero_add := S.zero_add
  add_zero := S.add_zero
  add_comm := S.add_comm
  mul_assoc {m1 m2 m3} a b c := by
    rw [castD_comp Subtype.val S.D]
    exact S.mul_assoc a b c
  one_mul {m} a := by
    rw [castD_comp Subtype.val S.D]
    exact S.one_mul a
  mul_one {m} a := by
    rw [castD_comp Subtype.val S.D]
    exact S.mul_one a
  left_distrib := S.left_distrib
  right_distrib := S.right_distrib
  zero_mul := S.zero_mul
  mul_zero := S.mul_zero

/-- Restricts an `IdempotentIndexedSemiring (StackSig Gamma)` to the word monoid
`List Gamma` via `w -> w / eps` (`Proposition 3.2` + `Proposition 4.3`). -/
def restrictToWords {Gamma : Type} [DecidableEq Gamma]
    (S : IdempotentIndexedSemiring (StackSig Gamma)) :
    IdempotentIndexedSemiring (List Gamma) where
  D w := S.D (.proper w [])
  add a b := S.add a b
  zero w := S.zero (.proper w [])
  mul {w1 w2} a b := castD S.D (sigMul_word_word w1 w2) (S.mul a b)
  one := S.one
  add_assoc := S.add_assoc
  zero_add := S.zero_add
  add_zero := S.add_zero
  add_comm := S.add_comm
  add_idem := S.add_idem
  mul_assoc {w1 w2 w3} a b c := by
    rw [castD_comp (fun w => StackSig.proper w []) S.D]
    simp only [S.mul_castD_left, S.mul_castD_right, castD_trans]
    have hass := S.mul_assoc a b c
    rw [<- hass, castD_trans]
  one_mul {w} a := by
    rw [castD_comp (fun u => StackSig.proper u []) S.D, castD_trans]
    exact S.one_mul a
  mul_one {w} a := by
    rw [castD_comp (fun u => StackSig.proper u []) S.D, castD_trans]
    exact S.mul_one a
  left_distrib {w1 w2} a b c := by
    simp only [S.left_distrib, S.castD_add]
  right_distrib {w1 w2} a b c := by
    simp only [S.right_distrib, S.castD_add]
  zero_mul {w1 w2} b := by
    dsimp only [MonoidStr.mul]
    rw [S.zero_mul]
    exact S.castD_zero (sigMul_word_word w1 w2)
  mul_zero {w1 w2} a := by
    dsimp only [MonoidStr.mul]
    rw [S.mul_zero]
    exact S.castD_zero (sigMul_word_word w1 w2)

/-- Indexed idempotent semiring over an ordered monoid `M` equipped with conversion
functions `ext : D m -> D m'` for `m <= m'` (**Definition 5.2**). -/
structure ConvIndexedSemiring (M : Type) [OrderedMonoid M]
    extends IdempotentIndexedSemiring M where
  -- Conversion map lifting weights along `m1 <= m2`.
  ext : forall {m1 m2 : M}, OrderedMonoid.le m1 m2 -> D m1 -> D m2
  -- Conversion along reflexivity is the identity (`Def 5.2 (1)`).
  ext_refl : forall {m : M} (a : D m), ext (OrderedMonoid.le_refl m) a = a
  -- Conversions compose functorially (`Def 5.2 (2)`).
  ext_trans : forall {m1 m2 m3 : M}
      (h12 : OrderedMonoid.le m1 m2) (h23 : OrderedMonoid.le m2 m3) (a : D m1),
    ext h23 (ext h12 a) = ext (OrderedMonoid.le_trans h12 h23) a
  -- Conversion preserves zero (`Def 5.2 (3)`).
  ext_zero : forall {m1 m2 : M} (h : OrderedMonoid.le m1 m2),
    ext h (zero m1) = zero m2
  -- Conversion distributes over addition (`Def 5.2 (3)`).
  ext_add : forall {m1 m2 : M} (h : OrderedMonoid.le m1 m2) (a b : D m1),
    ext h (add a b) = add (ext h a) (ext h b)
  -- Conversion commutes with multiplication (`Def 5.2 (4)`).
  ext_mul : forall {m1 m1' m2 m2' : M}
      (h1 : OrderedMonoid.le m1 m1') (h2 : OrderedMonoid.le m2 m2')
      (a : D m1) (b : D m2),
    ext (OrderedMonoid.mul_le_mul h1 h2) (mul a b) = mul (ext h1 a) (ext h2 b)

/-- Conversion preserves `ile` ordering. -/
theorem ConvIndexedSemiring.ext_mono {M : Type} [OrderedMonoid M]
    (S : ConvIndexedSemiring M) {m1 m2 : M} (h : OrderedMonoid.le m1 m2)
    {a b : S.D m1} (hle : ile S.toIdempotentIndexedSemiring a b) :
    ile S.toIdempotentIndexedSemiring (S.ext h a) (S.ext h b) := by
  unfold ile at hle; unfold ile
  rw [<- S.ext_add h a b, hle]

/-- Congruence of `ext` under index equalities. -/
theorem ConvIndexedSemiring.ext_congr {M : Type} [OrderedMonoid M]
    (S : ConvIndexedSemiring M) {m1 m1' m2 m2' : M}
    (h1 : m1 = m1') (h2 : m2 = m2')
    (hle : OrderedMonoid.le m1 m2) (hle' : OrderedMonoid.le m1' m2') (a : S.D m1) :
    castD S.D h2 (S.ext hle a) = S.ext hle' (castD S.D h1 a) := by
  cases h1; cases h2; rfl

/-- Conversion distributes over finite sums `finSum`. -/
theorem ConvIndexedSemiring.ext_finSum {alpha M : Type} [OrderedMonoid M]
    (S : ConvIndexedSemiring M) {m1 m2 : M} (h : OrderedMonoid.le m1 m2)
    (f : alpha -> S.D m1) :
    forall (xs : List alpha),
      S.ext h (finSum S.toIndexedSemiring m1 xs f) =
        finSum S.toIndexedSemiring m2 xs (fun x => S.ext h (f x))
  | [] => S.ext_zero h
  | x :: xs => by
    simp only [finSum, S.ext_add, ConvIndexedSemiring.ext_finSum S h f xs]

/-! ## Section 5: Flat Graded Semiring (`Theorem 5.10`) and Counterexamples -/

/-- Elements of the flat graded semiring `D = (U_m {m} x D_m) U {bot}` (**Theorem 5.10**). -/
inductive GradedElem (M : Type) (D : M -> Type) : Type where
  | bot : GradedElem M D
  | elem : (m : M) -> D m -> GradedElem M D

/-- Graded addition using `JoinOrderedMonoid.join` and conversion maps `ext`. -/
def GradedElem.add {M : Type} [JoinOrderedMonoid M] (S : ConvIndexedSemiring M) :
    GradedElem M S.D -> GradedElem M S.D -> GradedElem M S.D
  | .bot, y => y
  | x, .bot => x
  | .elem m1 a, .elem m2 b =>
    .elem (JoinOrderedMonoid.join m1 m2)
      (S.add (S.ext (JoinOrderedMonoid.le_join_left m1 m2) a)
        (S.ext (JoinOrderedMonoid.le_join_right m1 m2) b))

/-- Graded multiplication using monoid product and indexed `S.mul`. -/
def GradedElem.mul {M : Type} [OrderedMonoid M] (S : ConvIndexedSemiring M) :
    GradedElem M S.D -> GradedElem M S.D -> GradedElem M S.D
  | .bot, _ => .bot
  | _, .bot => .bot
  | .elem m1 a, .elem m2 b => .elem (MonoidStr.mul m1 m2) (S.mul a b)

private theorem gradedElem_eq_of_cast {M : Type} {D : M -> Type} {m1 m2 : M}
    (hm : m1 = m2) {a : D m1} {b : D m2} (hv : castD D hm a = b) :
    GradedElem.elem m1 a = GradedElem.elem m2 b := by
  subst hm; cases hv; rfl

/-- **Theorem 5.10 (`thm:semiring`):** `GradedElem M S.D` forms a `SemiringStr` over any
`JoinOrderedMonoid M` (requiring both left and right distributivity of `mul` over `join`). -/
@[instance_reducible]
def gradedSemiring {M : Type} [JoinOrderedMonoid M] (S : ConvIndexedSemiring M) :
    SemiringStr (GradedElem M S.D) where
  zero := .bot
  one := .elem MonoidStr.one S.one
  add := GradedElem.add S
  mul := GradedElem.mul S
  add_assoc x y z := by
    cases x with
    | bot => rfl
    | elem m1 a =>
      cases y with
      | bot => cases z <;> rfl
      | elem m2 b =>
        cases z with
        | bot => rfl
        | elem m3 c =>
          dsimp only [GradedElem.add]
          have hm : JoinOrderedMonoid.join (JoinOrderedMonoid.join m1 m2) m3 =
              JoinOrderedMonoid.join m1 (JoinOrderedMonoid.join m2 m3) :=
            joinOrderedMonoid_join_assoc m1 m2 m3
          refine gradedElem_eq_of_cast hm ?_
          simp only [S.ext_add, S.ext_trans, S.toIndexedSemiring.castD_add]
          have h1L : OrderedMonoid.le m1 (JoinOrderedMonoid.join (JoinOrderedMonoid.join m1 m2) m3) :=
            OrderedMonoid.le_trans (JoinOrderedMonoid.le_join_left m1 m2)
              (JoinOrderedMonoid.le_join_left _ m3)
          have h2L : OrderedMonoid.le m2 (JoinOrderedMonoid.join (JoinOrderedMonoid.join m1 m2) m3) :=
            OrderedMonoid.le_trans (JoinOrderedMonoid.le_join_right m1 m2)
              (JoinOrderedMonoid.le_join_left _ m3)
          have h1 := S.ext_congr rfl hm h1L (JoinOrderedMonoid.le_join_left m1 _) a
          have h2 := S.ext_congr rfl hm h2L
            (OrderedMonoid.le_trans (JoinOrderedMonoid.le_join_left m2 m3)
              (JoinOrderedMonoid.le_join_right m1 _)) b
          have h3 := S.ext_congr rfl hm (JoinOrderedMonoid.le_join_right _ m3)
            (OrderedMonoid.le_trans (JoinOrderedMonoid.le_join_right m2 m3)
              (JoinOrderedMonoid.le_join_right m1 _)) c
          rw [h1, h2, h3]
          simp only [castD_rfl]
          exact S.add_assoc _ _ _
  zero_add _ := rfl
  add_zero x := by cases x <;> rfl
  add_comm x y := by
    cases x with
    | bot => cases y <;> rfl
    | elem m1 a =>
      cases y with
      | bot => rfl
      | elem m2 b =>
        dsimp only [GradedElem.add]
        have hm := joinOrderedMonoid_join_comm m1 m2
        refine gradedElem_eq_of_cast hm ?_
        simp only [S.toIndexedSemiring.castD_add]
        rw [S.ext_congr rfl hm (JoinOrderedMonoid.le_join_left m1 m2)
            (JoinOrderedMonoid.le_join_right m2 m1) a,
          S.ext_congr rfl hm (JoinOrderedMonoid.le_join_right m1 m2)
            (JoinOrderedMonoid.le_join_left m2 m1) b]
        simp only [castD_rfl]
        exact S.add_comm _ _
  mul_assoc x y z := by
    cases x with
    | bot => rfl
    | elem m1 a =>
      cases y with
      | bot => rfl
      | elem m2 b =>
        cases z with
        | bot => rfl
        | elem m3 c =>
          exact gradedElem_eq_of_cast (MonoidStr.mul_assoc m1 m2 m3) (S.mul_assoc a b c)
  one_mul x := by
    cases x with
    | bot => rfl
    | elem m a => exact gradedElem_eq_of_cast (MonoidStr.one_mul m) (S.one_mul a)
  mul_one x := by
    cases x with
    | bot => rfl
    | elem m a => exact gradedElem_eq_of_cast (MonoidStr.mul_one m) (S.mul_one a)
  zero_mul _ := rfl
  mul_zero x := by cases x <;> rfl
  left_distrib x y z := by
    cases x with
    | bot => rfl
    | elem m3 c =>
      cases y with
      | bot =>
        cases z with
        | bot => rfl
        | elem _ _ => rfl
      | elem m1 a =>
        cases z with
        | bot => rfl
        | elem m2 b =>
          dsimp only [GradedElem.add, GradedElem.mul]
          have hm : MonoidStr.mul m3 (JoinOrderedMonoid.join m1 m2) =
              JoinOrderedMonoid.join (MonoidStr.mul m3 m1) (MonoidStr.mul m3 m2) :=
            JoinOrderedMonoid.mul_join_left m3 m1 m2
          refine gradedElem_eq_of_cast hm ?_
          rw [S.left_distrib, S.toIndexedSemiring.castD_add]
          have hl1 := OrderedMonoid.mul_le_mul (OrderedMonoid.le_refl m3)
            (JoinOrderedMonoid.le_join_left m1 m2)
          have hl2 := OrderedMonoid.mul_le_mul (OrderedMonoid.le_refl m3)
            (JoinOrderedMonoid.le_join_right m1 m2)
          have hc1 : S.mul c (S.ext (JoinOrderedMonoid.le_join_left m1 m2) a) =
              S.ext hl1 (S.mul c a) :=
            Eq.trans (congrArg (fun x => S.mul x _) (S.ext_refl c).symm)
              (S.ext_mul (OrderedMonoid.le_refl m3)
                (JoinOrderedMonoid.le_join_left m1 m2) c a).symm
          have hc2 : S.mul c (S.ext (JoinOrderedMonoid.le_join_right m1 m2) b) =
              S.ext hl2 (S.mul c b) :=
            Eq.trans (congrArg (fun x => S.mul x _) (S.ext_refl c).symm)
              (S.ext_mul (OrderedMonoid.le_refl m3)
                (JoinOrderedMonoid.le_join_right m1 m2) c b).symm
          rw [hc1, hc2,
            S.ext_congr rfl hm hl1 (JoinOrderedMonoid.le_join_left _ _) (S.mul c a),
            S.ext_congr rfl hm hl2 (JoinOrderedMonoid.le_join_right _ _) (S.mul c b)]
          simp only [castD_rfl]
  right_distrib x y z := by
    cases x with
    | bot =>
      cases y with
      | bot => rfl
      | elem _ _ => cases z <;> rfl
    | elem m1 a =>
      cases y with
      | bot => cases z <;> rfl
      | elem m2 b =>
        cases z with
        | bot => rfl
        | elem m3 c =>
          dsimp only [GradedElem.add, GradedElem.mul]
          have hm : MonoidStr.mul (JoinOrderedMonoid.join m1 m2) m3 =
              JoinOrderedMonoid.join (MonoidStr.mul m1 m3) (MonoidStr.mul m2 m3) :=
            JoinOrderedMonoid.mul_join_right m1 m2 m3
          refine gradedElem_eq_of_cast hm ?_
          rw [S.right_distrib, S.toIndexedSemiring.castD_add]
          have hr1 := OrderedMonoid.mul_le_mul (JoinOrderedMonoid.le_join_left m1 m2)
            (OrderedMonoid.le_refl m3)
          have hr2 := OrderedMonoid.mul_le_mul (JoinOrderedMonoid.le_join_right m1 m2)
            (OrderedMonoid.le_refl m3)
          have hc1 : S.mul (S.ext (JoinOrderedMonoid.le_join_left m1 m2) a) c =
              S.ext hr1 (S.mul a c) :=
            Eq.trans (congrArg (S.mul _) (S.ext_refl c).symm)
              (S.ext_mul (JoinOrderedMonoid.le_join_left m1 m2)
                (OrderedMonoid.le_refl m3) a c).symm
          have hc2 : S.mul (S.ext (JoinOrderedMonoid.le_join_right m1 m2) b) c =
              S.ext hr2 (S.mul b c) :=
            Eq.trans (congrArg (S.mul _) (S.ext_refl c).symm)
              (S.ext_mul (JoinOrderedMonoid.le_join_right m1 m2)
                (OrderedMonoid.le_refl m3) b c).symm
          rw [hc1, hc2,
            S.ext_congr rfl hm hr1 (JoinOrderedMonoid.le_join_left _ _) (S.mul a c),
            S.ext_congr rfl hm hr2 (JoinOrderedMonoid.le_join_right _ _) (S.mul b c)]
          simp only [castD_rfl]

/-- Specialization of **Theorem 5.10** to `StackSig Gamma` (requires explicit `Subsingleton`
or `ConvIndexedSemiring` behavior on `.top`, automatically satisfied for weight-structure
constructions). -/
@[instance_reducible]
def gradedSemiringSig {Gamma : Type} [DecidableEq Gamma]
    (S : ConvIndexedSemiring (StackSig Gamma)) [Subsingleton (S.D .top)] :
    SemiringStr (GradedElem (StackSig Gamma) S.D) :=
  gradedSemiring S

private theorem sigLe_one_diag {Gamma : Type} [DecidableEq Gamma] (w : List Gamma) :
    OrderedMonoid.le (M := StackSig Gamma) MonoidStr.one (.proper w w) := by
  change sigLe (.proper [] []) (.proper w w)
  exact Exists.intro w (And.intro rfl rfl)

/-- Even when `S` is locally bounded, `GradedElem (StackSig Gamma) S.D` is not bounded
whenever `Gamma` is inhabited (`Section 5.4`): `<eps/eps, 1> < <g/g, ext 1> < ...`. -/
theorem gradedElem_not_bounded {Gamma : Type} [DecidableEq Gamma]
    (S : ConvIndexedSemiring (StackSig Gamma)) (g : Gamma) :
    let chain : Nat -> GradedElem (StackSig Gamma) S.D := fun n =>
      .elem (StackSig.proper (List.replicate n g) (List.replicate n g))
        (S.ext (sigLe_one_diag (List.replicate n g)) S.one)
    forall n : Nat,
      GradedElem.add S (chain n) (chain (n + 1)) = chain (n + 1) /\ Not (chain n = chain (n + 1)) := by
  intro chain n
  have hle : OrderedMonoid.le (StackSig.proper (List.replicate n g) (List.replicate n g))
      (StackSig.proper (List.replicate (n + 1) g) (List.replicate (n + 1) g)) :=
    Exists.intro [g] (And.intro List.replicate_succ' List.replicate_succ')
  have hj : JoinOrderedMonoid.join (StackSig.proper (List.replicate n g) (List.replicate n g))
      (StackSig.proper (List.replicate (n + 1) g) (List.replicate (n + 1) g)) =
      StackSig.proper (List.replicate (n + 1) g) (List.replicate (n + 1) g) :=
    sigLe_antisymm (sigJoin_le hle (sigLe_refl _)) (le_sigJoin_right _ _)
  refine And.intro ?_ (fun heq => ?_)
  . dsimp only [chain, GradedElem.add]
    refine gradedElem_eq_of_cast hj ?_
    rw [S.toIndexedSemiring.castD_add]
    have h1' := S.ext_congr rfl hj (JoinOrderedMonoid.le_join_left
      (StackSig.proper (List.replicate n g) (List.replicate n g))
      (StackSig.proper (List.replicate (n + 1) g) (List.replicate (n + 1) g)))
      (OrderedMonoid.le_trans hle (OrderedMonoid.le_refl _))
      (S.ext (sigLe_one_diag (List.replicate n g)) S.one)
    have h2' := S.ext_congr rfl hj (JoinOrderedMonoid.le_join_right
      (StackSig.proper (List.replicate n g) (List.replicate n g))
      (StackSig.proper (List.replicate (n + 1) g) (List.replicate (n + 1) g)))
      (OrderedMonoid.le_refl _)
      (S.ext (sigLe_one_diag (List.replicate (n + 1) g)) S.one)
    rw [h1', h2']
    simp only [castD_rfl, S.ext_refl, S.ext_trans]
    exact S.add_idem _
  . injection heq with hs _
    injection hs with hl _
    have hlen := congrArg List.length hl
    simp only [List.length_replicate] at hlen
    exact Nat.ne_of_lt (Nat.lt_succ_self n) hlen

/-- Five-element ordered monoid with join `FiveOM = {z, a, b, c, one}` where
`z < a < c < one`, `z < b < c < one`, `a || b`, `one` is unit, `c * c = c`, and all
other products equal `z`. Refutes the Section 5.4 claim that Theorem 5.10 holds without
distributivity of `*` over `join` (`(a join b) * c = c != z = (a * c) join (b * c)`). -/
inductive FiveOM : Type where
  | z | a | b | c | one
  deriving DecidableEq

/-- Partial order on `FiveOM` (`z` bottom, `one` top, `a, b < c`). -/
def FiveOM.le : FiveOM -> FiveOM -> Prop
  | .z, _ => True
  | _, .one => True
  | .a, .a | .b, .b | .c, .c => True
  | .a, .c | .b, .c => True
  | _, _ => False

/-- Associative multiplication on `FiveOM`. -/
def FiveOM.mul : FiveOM -> FiveOM -> FiveOM
  | .one, x => x
  | x, .one => x
  | .c, .c => .c
  | _, _ => .z

/-- Join on `FiveOM` (`a join b = c`). -/
def FiveOM.join : FiveOM -> FiveOM -> FiveOM
  | .z, x => x
  | x, .z => x
  | .one, _ => .one
  | _, .one => .one
  | .c, _ => .c
  | _, .c => .c
  | .a, .a => .a
  | .b, .b => .b
  | .a, .b => .c
  | .b, .a => .c

/-- `FiveOM` is a `MonoidStr`. -/
instance fiveOMMonoid : MonoidStr FiveOM where
  one := .one
  mul := FiveOM.mul
  mul_assoc x y w := by cases x <;> cases y <;> cases w <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl

/-- `FiveOM` is an `OrderedMonoid`. -/
instance fiveOMOrderedMonoid : OrderedMonoid FiveOM where
  le := FiveOM.le
  le_refl x := by cases x <;> trivial
  le_trans {x y w} h1 h2 := by
    cases x <;> cases y <;> cases w <;> simp [FiveOM.le] at h1 h2 <;> simp [FiveOM.le]
  le_antisymm {x y} h1 h2 := by
    cases x <;> cases y <;> simp [FiveOM.le] at h1 h2 <;> rfl
  mul_le_mul {x x' y y'} hx hy := by
    dsimp only [MonoidStr.mul]
    cases x <;> cases x' <;> cases y <;> cases y' <;>
      simp [FiveOM.le] at hx hy <;> simp [FiveOM.le, FiveOM.mul]

/-- `FiveOM.join` satisfies the join upper-bound and least-upper-bound properties. -/
theorem fiveOM_join_spec :
    (forall x y : FiveOM, FiveOM.le x (FiveOM.join x y)) /\
    (forall x y : FiveOM, FiveOM.le y (FiveOM.join x y)) /\
    (forall {x y u : FiveOM}, FiveOM.le x u -> FiveOM.le y u -> FiveOM.le (FiveOM.join x y) u) := by
  refine And.intro (fun x y => by cases x <;> cases y <;> trivial)
    (And.intro (fun x y => by cases x <;> cases y <;> trivial)
      (fun {x y u} h1 h2 => by
        cases x <;> cases y <;> cases u <;>
          simp [FiveOM.le] at h1 h2 <;> simp [FiveOM.le, FiveOM.join]))

/-- Trivial singleton-fiber `ConvIndexedSemiring FiveOM` (`D m := Unit`). -/
def fiveOMConvSemiring : ConvIndexedSemiring FiveOM where
  D _ := Unit
  add _ _ := ()
  zero _ := ()
  mul _ _ := ()
  one := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  mul_assoc {m1 m2 m3} _ _ _ := by cases m1 <;> cases m2 <;> cases m3 <;> rfl
  one_mul {m} _ := by cases m <;> rfl
  mul_one {m} _ := by cases m <;> rfl
  left_distrib _ _ _ := rfl
  right_distrib _ _ _ := rfl
  zero_mul _ := rfl
  mul_zero _ := rfl
  add_idem _ := rfl
  ext _ _ := ()
  ext_refl _ := rfl
  ext_trans _ _ _ := rfl
  ext_zero _ := rfl
  ext_add _ _ _ := rfl
  ext_mul _ _ _ _ := rfl

/-- Counterexample refuting unconditional Theorem 5.10 without `*`-over-`join`
distributivity: on `FiveOM`, `((a join b) * c) = c != z = ((a * c) join (b * c))`. -/
theorem fiveOM_non_distributive_counterexample :
    let addFive : GradedElem FiveOM (fun _ => Unit) -> GradedElem FiveOM (fun _ => Unit) ->
        GradedElem FiveOM (fun _ => Unit) := fun x y =>
      match x, y with
      | .bot, _ => y
      | _, .bot => x
      | .elem m1 _, .elem m2 _ => .elem (FiveOM.join m1 m2) ()
    let mulFive := GradedElem.mul fiveOMConvSemiring
    Not (mulFive (addFive (.elem .a ()) (.elem .b ())) (.elem .c ()) =
      addFive (mulFive (.elem .a ()) (.elem .c ())) (mulFive (.elem .b ()) (.elem .c ()))) := by
  intro addFive mulFive h
  cases h

/-- Suwimonteerabuth's non-distributive `oplus'` addition (`Section 5.4`): yields
`(.top, topEl)` whenever two elements carry distinct stack signatures. -/
def suwimonteerabuthAdd {Gamma : Type} [DecidableEq Gamma]
    (S : IdempotentIndexedSemiring (StackSig Gamma)) (topEl : S.D .top) :
    GradedElem (StackSig Gamma) S.D -> GradedElem (StackSig Gamma) S.D ->
      GradedElem (StackSig Gamma) S.D
  | .bot, y => y
  | x, .bot => x
  | .elem s1 a, .elem s2 b =>
    if h : s1 = s2 then .elem s1 (S.add a (castD S.D h.symm b))
    else .elem .top topEl

/-- Counterexample showing Suwimonteerabuth's `oplus'` violates right distributivity
already on `Gamma = Unit` (`Section 5.4`). -/
theorem suwimonteerabuth_not_right_distrib
    (S : IdempotentIndexedSemiring (StackSig Unit)) (topEl : S.D .top)
    (a : S.D (.proper [] [])) (b c : S.D (.proper [()] [()])) :
    let mulE : GradedElem (StackSig Unit) S.D -> GradedElem (StackSig Unit) S.D ->
        GradedElem (StackSig Unit) S.D := fun x y =>
      match x, y with
      | .bot, _ => .bot
      | _, .bot => .bot
      | .elem s1 u, .elem s2 v => .elem (sigMul s1 s2) (S.mul u v)
    let addS := suwimonteerabuthAdd S topEl
    Not (mulE (addS (.elem (.proper [] []) a) (.elem (.proper [()] [()]) b))
        (.elem (.proper [()] [()]) c) =
      addS (mulE (.elem (.proper [] []) a) (.elem (.proper [()] [()]) c))
        (mulE (.elem (.proper [()] [()]) b) (.elem (.proper [()] [()]) c))) := by
  intro mulE addS heq
  have h1 : Not (StackSig.proper ([] : List Unit) [] = StackSig.proper [()] [()]) := by
    intro h; cases h
  have h2 : sigMul (StackSig.proper ([] : List Unit) []) (.proper [()] [()]) =
      sigMul (.proper [()] [()]) (.proper [()] [()]) := rfl
  simp only [addS, suwimonteerabuthAdd, mulE, h1, h2, dite_false, dite_true, sigMul_top_left] at heq
  cases heq

end PNP.Minamide16

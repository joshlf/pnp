/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.BaudruDLMRT22ConcreteSemiringsCore
import PNP.BaudruDLMRT22KleenePreRationalTheorem

/-!
# Free Inverse Monoids, Munn Bi-Rooted Trees, and Two-Way Weighted Automata (Baudru et al. 2022)

Independent pure-Lean formalization of Section 7 of Nicolas Baudru, Louis-Marie Dando,
Nathan Lhote, Benjamin Monmege, Pierre-Alain Reynier, and Jean-Marc Talbot, *"Weighted Automata
and Expressions over Pre-Rational Monoids"*, *CSL 2022* (`doi:10.4230/LIPIcs.CSL.2022.6`,
full version `arXiv:2110.12395v1`, `doi:10.48550/arXiv.2110.12395`):

1. **Free Group Reduction via Huet (1980) Newman's Lemma:**
   - Signed generator alphabet `SignedLetter A`, involutive word reversal `wordInv`, one-step
     cancellation `FGRed`, termination (`FGRed_noetherian`), local confluence (`FGRed_wcr`),
     confluence via `Huet80AbstractRewritingCore.huet80_newman_lemma`, and decidable word
     equivalence (`fgStepFinder`, `fgReduceRev`, `decideFGConv`).
2. **Canonical Munn Bi-Rooted Trees (`MunnTree A`) and `FIM(A)` Isomorphism (`Definition 20`):**
   - Sorted, duplicate-free, prefix-closed reduced-word trees `(V, fin)`, monoid structure,
     inversion, all four inverse monoid laws, Scheiblich normal form, and constructive
     isomorphism `FIM A <-> MunnTree A` against the `Huet80.Conv` quotient of `FIMStep`.
3. **Finite Prefix Bound (`<= |V| * 2^|V|`) and `Proposition 21`:**
   - Prefix enumeration `munnPrefixes` proving `EffectivePrefixes (MunnTree A)`,
     `EffectivePreRational (MunnTree A)`, `PreRationalMonoid (MunnTree A)`, and
     `PreRationalMonoid (FIM A)`.
4. **Two-Way Weighted Automata, `Figure 1`, and Binary-Fraction Realizations:**
   - Two-way boundary alphabet `TwoWayAlpha A`, Kleene equivalence and ambiguity preservation over
     `MunnTree (TwoWayAlpha A)`, `Figure 1` signed lengths `[1, -1, 0, 3]` over `TropicalInt`,
     and exact binary-fraction series evaluation over `QPlusInfty`.
-/

set_option autoImplicit false

namespace PNP.Baudru21

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Free Group Reduction Confluence (`Huet80`) and Normal Forms -/

/-- Signed generator alphabet `A union A^-1` (`pos a` forward, `neg a` inverse). -/
inductive SignedLetter (A : Type) : Type
  | pos : A -> SignedLetter A
  | neg : A -> SignedLetter A
  deriving DecidableEq

/-- Formal letter involution swapping `pos a` and `neg a`. -/
def SignedLetter.inv {A : Type} : SignedLetter A -> SignedLetter A
  | .pos a => .neg a
  | .neg a => .pos a

/-- Involution is self-inverse on `SignedLetter`. -/
theorem SignedLetter.inv_inv {A : Type} (x : SignedLetter A) : x.inv.inv = x := by
  cases x <;> rfl

/-- Involution is injective on `SignedLetter`. -/
theorem SignedLetter.inv_inj {A : Type} {x y : SignedLetter A} (h : x.inv = y.inv) : x = y := by
  have h2 := congrArg SignedLetter.inv h
  rwa [SignedLetter.inv_inv, SignedLetter.inv_inv] at h2

/-- No signed letter equals its own formal inverse. -/
theorem SignedLetter.inv_ne_self {A : Type} (x : SignedLetter A) : Not (x.inv = x) := by
  cases x <;> intro h <;> cases h

private theorem nodup_map_signed {alpha beta : Type} {f : alpha -> beta}
    (hf : forall x y, f x = f y -> x = y) {xs : List alpha} (hn : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hc := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (ih hc.2))
    match List.mem_map.mp hm with
    | Exists.intro y (And.intro hym heq) => exact hc.1 (Eq.subst (hf y x heq) hym)

/-- `FinAlpha` instance for `SignedLetter A`. -/
instance {A : Type} [FinAlpha A] : FinAlpha (SignedLetter A) where
  univ := (FinAlpha.univ : List A).map SignedLetter.pos ++ (FinAlpha.univ : List A).map SignedLetter.neg
  mem_univ x := by
    cases x with
    | pos a => exact List.mem_append_left _ (List.mem_map.mpr (Exists.intro a (And.intro (FinAlpha.mem_univ a) rfl)))
    | neg a => exact List.mem_append_right _ (List.mem_map.mpr (Exists.intro a (And.intro (FinAlpha.mem_univ a) rfl)))
  nodup_univ := by
    refine List.nodup_append.mpr (And.intro
      (nodup_map_signed (fun _ _ h => by injection h) FinAlpha.nodup_univ)
      (And.intro (nodup_map_signed (fun _ _ h => by injection h) FinAlpha.nodup_univ)
        (fun _ hx _ hy heq => ?_)))
    match List.mem_map.mp hx, List.mem_map.mp hy with
    | Exists.intro _ (And.intro _ h1), Exists.intro _ (And.intro _ h2) =>
      rw [<- h1, <- h2] at heq; cases heq

/-- `CountableType` instance on `SignedLetter A` via parity encoding. -/
instance {A : Type} [CountableType A] : CountableType (SignedLetter A) where
  encode
    | .pos a => 2 * CountableType.encode a
    | .neg a => 2 * CountableType.encode a + 1
  decode k :=
    if k % 2 = 0 then (CountableType.decode (k / 2)).map SignedLetter.pos
    else (CountableType.decode (k / 2)).map SignedLetter.neg
  decode_encode x := by
    cases x with
    | pos a =>
      have hdiv : (2 * CountableType.encode a) / 2 = CountableType.encode a := by omega
      simp [hdiv, CountableType.decode_encode]
    | neg a =>
      have hdiv : (2 * CountableType.encode a + 1) / 2 = CountableType.encode a := by omega
      simp [hdiv, CountableType.decode_encode]

/-- Formal word involution `(u a)^dagger = inv a :: u^dagger` (`Section 7`). -/
def wordInv {A : Type} : List (SignedLetter A) -> List (SignedLetter A)
  | [] => []
  | x :: xs => wordInv xs ++ [x.inv]

/-- `wordInv` reverses concatenation. -/
theorem wordInv_append {A : Type} (u v : List (SignedLetter A)) :
    wordInv (u ++ v) = wordInv v ++ wordInv u := by
  induction u with
  | nil => simp [wordInv]
  | cons x xs ih => simp [wordInv, ih, List.append_assoc]

/-- `wordInv` is an involution on words. -/
theorem wordInv_wordInv {A : Type} (u : List (SignedLetter A)) : wordInv (wordInv u) = u := by
  induction u with
  | nil => rfl
  | cons x xs ih => rw [wordInv, wordInv_append, ih]; simp [wordInv, SignedLetter.inv_inv]

/-- `wordInv` preserves word length. -/
theorem wordInv_length {A : Type} (u : List (SignedLetter A)) : (wordInv u).length = u.length := by
  induction u with
  | nil => rfl
  | cons _ xs ih => simp [wordInv, ih]

/-- Structural reduced-word predicate: no adjacent inverse pair `x, x.inv`. -/
def IsReducedFG {A : Type} : List (SignedLetter A) -> Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => Not (y = x.inv) /\ IsReducedFG (y :: rest)

/-- `IsReducedFG` is preserved by prefixes. -/
theorem isReducedFG_of_append_left {A : Type} {u v : List (SignedLetter A)}
    (h : IsReducedFG (u ++ v)) : IsReducedFG u := by
  induction u with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b ys =>
      simp only [List.cons_append, IsReducedFG] at h
      exact And.intro h.1 (ih h.2)

/-- `IsReducedFG` is preserved by suffixes. -/
theorem isReducedFG_of_append_right {A : Type} {u v : List (SignedLetter A)}
    (h : IsReducedFG (u ++ v)) : IsReducedFG v := by
  induction u with
  | nil => exact h
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases v with
      | nil => trivial
      | cons b bs => exact h.2
    | cons b ys => exact ih h.2

/-- Concatenation of two reduced words is reduced when boundary letters are not inverses. -/
theorem isReducedFG_append {A : Type} {u v : List (SignedLetter A)}
    (hu : IsReducedFG u) (hv : IsReducedFG v)
    (hb : forall (u0 : List (SignedLetter A)) (a b : SignedLetter A) (v0 : List (SignedLetter A)),
      u = u0 ++ [a] -> v = b :: v0 -> Not (b = a.inv)) :
    IsReducedFG (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases v with
      | nil => trivial
      | cons b bs =>
        exact And.intro (hb [] x b bs rfl rfl) hv
    | cons y ys =>
      have ih' := ih hu.2 (fun u0 a b v0 h1 h2 =>
        hb (x :: u0) a b v0 (by rw [h1]; rfl) h2)
      exact And.intro hu.1 ih'

/-- `wordInv` preserves `IsReducedFG`. -/
theorem isReducedFG_wordInv {A : Type} {u : List (SignedLetter A)} (hu : IsReducedFG u) :
    IsReducedFG (wordInv u) := by
  induction u with
  | nil => trivial
  | cons x xs ih =>
    rw [wordInv]
    refine isReducedFG_append (ih (isReducedFG_of_append_right (u := [x]) hu)) trivial ?_
    intro u0 a b v0 h1 h2
    injection h2 with hbv _
    subst hbv
    cases hxs : xs with
    | nil => rw [hxs, wordInv] at h1; cases u0 <;> cases h1
    | cons y ys =>
      rw [hxs] at hu
      rw [hxs, wordInv] at h1
      have hrev := congrArg List.reverse h1
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append] at hrev
      injection hrev with hlast _
      rw [<- hlast, SignedLetter.inv_inv]
      intro heq
      exact hu.1 heq.symm

/-- One-step free-group reduction relation canceling `x :: x.inv` inside a word. -/
inductive FGRed {A : Type} : ARS (List (SignedLetter A))
  | cancel (u : List (SignedLetter A)) (x : SignedLetter A) (v : List (SignedLetter A)) :
      FGRed (u ++ x :: x.inv :: v) (u ++ v)

/-- Free-group reduction strictly decreases word length, hence is `Noetherian`. -/
theorem FGRed_noetherian {A : Type} : Noetherian (FGRed (A := A)) :=
  noetherian_of_measure List.length (fun _ _ h => by
    cases h with | cancel u a v => simp only [List.length_append, List.length_cons]; omega)

private theorem fgRed_cons {A : Type} (a : SignedLetter A) {u v : List (SignedLetter A)}
    (h : FGRed u v) : FGRed (a :: u) (a :: v) := by
  cases h with | cancel p x q => exact FGRed.cancel (a :: p) x q

private theorem fgRedStar_cons {A : Type} (a : SignedLetter A) {u v : List (SignedLetter A)}
    (h : RedStar FGRed u v) : RedStar FGRed (a :: u) (a :: v) := by
  induction h with | refl => exact RedStar.refl _ | tail _ hs ih => exact RedStar.tail ih (fgRed_cons a hs)

private theorem fgRedStar_append_left {A : Type} (w : List (SignedLetter A))
    {u v : List (SignedLetter A)} (h : RedStar FGRed u v) : RedStar FGRed (w ++ u) (w ++ v) := by
  induction w with | nil => exact h | cons a _ ih => exact fgRedStar_cons a ih

private theorem fgRed_append_right {A : Type} (w : List (SignedLetter A))
    {u v : List (SignedLetter A)} (h : FGRed u v) : FGRed (u ++ w) (v ++ w) := by
  cases h with | cancel p x q => simp only [List.append_assoc, List.cons_append]; exact FGRed.cancel p x (q ++ w)

private theorem fgRedStar_append_right {A : Type} (w : List (SignedLetter A))
    {u v : List (SignedLetter A)} (h : RedStar FGRed u v) : RedStar FGRed (u ++ w) (v ++ w) := by
  induction h with | refl => exact RedStar.refl _ | tail _ hs ih => exact RedStar.tail ih (fgRed_append_right w hs)

private theorem fgRed_wcr_nil {A : Type} (u2 : List (SignedLetter A)) (x1 x2 : SignedLetter A)
    (v1 v2 : List (SignedLetter A)) (h : x1 :: x1.inv :: v1 = u2 ++ x2 :: x2.inv :: v2) :
    Joinable FGRed v1 (u2 ++ v2) := by
  cases u2 with
  | nil =>
    simp only [List.nil_append] at h; injection h with _ htl; injection htl with _ hv; subst hv
    exact Joinable.refl _
  | cons a u2' =>
    cases u2' with
    | nil =>
      simp only [List.cons_append, List.nil_append] at h
      injection h with hax htl; injection htl with hx2 hv
      subst hax; subst hx2; subst hv; rw [SignedLetter.inv_inv]; exact Joinable.refl _
    | cons b u2'' =>
      simp only [List.cons_append] at h
      injection h with hax htl; injection htl with hbx hv; subst hax; subst hbx; subst hv
      exact Exists.intro (u2'' ++ v2)
        (And.intro (RedStar.single (FGRed.cancel u2'' x2 v2)) (RedStar.single (FGRed.cancel [] x1 (u2'' ++ v2))))

private theorem fgRed_wcr_aux {A : Type} (u1 u2 : List (SignedLetter A)) (x1 x2 : SignedLetter A)
    (v1 v2 : List (SignedLetter A))
    (h : u1 ++ x1 :: x1.inv :: v1 = u2 ++ x2 :: x2.inv :: v2) :
    Joinable FGRed (u1 ++ v1) (u2 ++ v2) := by
  induction u1 generalizing u2 with
  | nil => exact fgRed_wcr_nil u2 x1 x2 v1 v2 h
  | cons a u1' ih =>
    cases u2 with
    | nil => exact (fgRed_wcr_nil (a :: u1') x2 x1 v2 v1 h.symm).symm
    | cons b u2' =>
      simp only [List.cons_append] at h; injection h with hab htl; subst hab
      match ih u2' htl with
      | Exists.intro w (And.intro h1 h2) =>
        exact Exists.intro (a :: w) (And.intro (fgRedStar_cons a h1) (fgRedStar_cons a h2))

/-- Local confluence (`WCR`) of free-group cancellation `FGRed`. -/
theorem FGRed_wcr {A : Type} : WCR (FGRed (A := A)) := by
  intro w y z hy hz
  cases hy with
  | cancel u1 x1 v1 =>
    have aux : forall w', FGRed w' z -> w' = u1 ++ x1 :: x1.inv :: v1 -> Joinable FGRed (u1 ++ v1) z := by
      intro w' hz' heq; cases hz' with | cancel u2 x2 v2 => exact fgRed_wcr_aux u1 u2 x1 x2 v1 v2 heq.symm
    exact aux _ hz rfl

/-- Full confluence of `FGRed` via Huet's Newman Lemma (`Huet80.huet80_newman_lemma`). -/
theorem FGRed_confluent {A : Type} : Confluent (FGRed (A := A)) :=
  huet80_newman_lemma FGRed_noetherian FGRed_wcr

/-- Convergence of free-group reduction `FGRed`. -/
theorem FGRed_convergent {A : Type} : Convergent (FGRed (A := A)) :=
  And.intro FGRed_noetherian FGRed_confluent

private theorem isReducedFG_not_fgRed {A : Type} {w : List (SignedLetter A)}
    (hred : IsReducedFG w) : IsNormalForm FGRed w := fun _ hy => by
  cases hy with | cancel u _ _ => exact (isReducedFG_of_append_right (u := u) hred).1 rfl

/-- One-step redex search for `FGRed`. -/
def fgStep {A : Type} [DecidableEq A] : List (SignedLetter A) -> Option (List (SignedLetter A))
  | [] => none
  | [_] => none
  | x :: y :: rest => if y = x.inv then some rest else (fgStep (y :: rest)).map (fun r => x :: r)

private theorem fgStep_sound {A : Type} [DecidableEq A] (w w' : List (SignedLetter A))
    (h : fgStep w = some w') : FGRed w w' := by
  match w with
  | [] => cases h
  | [_] => cases h
  | x :: y :: rest =>
    simp only [fgStep] at h
    split at h
    . next heq => injection h with hw; subst hw; subst heq; exact FGRed.cancel [] x rest
    . cases hs : fgStep (y :: rest) with
      | none => rw [hs] at h; cases h
      | some r =>
        rw [hs, Option.map_some] at h; injection h with hw; subst hw
        exact fgRed_cons x (fgStep_sound (y :: rest) r hs)

private theorem fgStep_complete {A : Type} [DecidableEq A] (w : List (SignedLetter A))
    (h : fgStep w = none) : IsReducedFG w := by
  match w with
  | [] => trivial
  | [_] => trivial
  | x :: y :: rest =>
    simp only [fgStep] at h
    split at h
    . cases h
    . next hne =>
      cases hs : fgStep (y :: rest) with
      | some _ => rw [hs] at h; cases h
      | none => exact And.intro hne (fgStep_complete (y :: rest) hs)

/-- Computable `Huet80.StepFinder` for free-group cancellation `FGRed`. -/
def fgStepFinder {A : Type} [DecidableEq A] : StepFinder (FGRed (A := A)) where
  step := fgStep
  step_sound := fgStep_sound
  step_complete w h := isReducedFG_not_fgRed (fgStep_complete w h)

/-- Single-letter push onto an already reduced free-group word. -/
def fgPush {A : Type} [DecidableEq A] (x : SignedLetter A) : List (SignedLetter A) -> List (SignedLetter A)
  | [] => [x]
  | y :: ys => if y = x.inv then ys else x :: y :: ys

/-- Linear right-to-left normalizer for free-group words. -/
def fgReduce {A : Type} [DecidableEq A] : List (SignedLetter A) -> List (SignedLetter A)
  | [] => []
  | x :: xs => fgPush x (fgReduce xs)

private theorem fgPush_isReduced {A : Type} [DecidableEq A] (x : SignedLetter A)
    {r : List (SignedLetter A)} (hr : IsReducedFG r) : IsReducedFG (fgPush x r) := by
  cases r with
  | nil => trivial
  | cons y _ =>
    simp only [fgPush]; split
    . exact isReducedFG_of_append_right (u := [y]) hr
    . next h => exact And.intro h hr

/-- Every output of `fgReduce` is reduced. -/
theorem fgReduce_isReduced {A : Type} [DecidableEq A] (w : List (SignedLetter A)) :
    IsReducedFG (fgReduce w) := by
  induction w with | nil => trivial | cons x _ ih => exact fgPush_isReduced x ih

private theorem fgPush_redStar {A : Type} [DecidableEq A] (x : SignedLetter A)
    (r : List (SignedLetter A)) : RedStar FGRed (x :: r) (fgPush x r) := by
  cases r with
  | nil => exact RedStar.refl _
  | cons y ys =>
    simp only [fgPush]; split
    . next heq => subst heq; exact RedStar.single (FGRed.cancel [] x ys)
    . exact RedStar.refl _

/-- Every word `w` reduces via `FGRed*` to `fgReduce w`. -/
theorem fgReduce_redStar {A : Type} [DecidableEq A] (w : List (SignedLetter A)) :
    RedStar FGRed w (fgReduce w) := by
  induction w with
  | nil => exact RedStar.refl _
  | cons x _ ih => exact RedStar.trans (fgRedStar_cons x ih) (fgPush_redStar x _)

/-- `fgReduce w` equals `Huet80.normalize` for `FGRed`. -/
theorem fgReduce_eq_normalize {A : Type} [DecidableEq A] (w : List (SignedLetter A)) :
    fgReduce w = normalize FGRed_noetherian fgStepFinder w :=
  un_implies_unr (confluent_implies_un FGRed_confluent) w _ _
    (And.intro (fgReduce_redStar w) (isReducedFG_not_fgRed (fgReduce_isReduced w)))
    (normalize_hasNormalForm FGRed_noetherian fgStepFinder w)

/-- Decidable free-group word equivalence via `Huet80.decideConvOfConvergent`. -/
def decideFGConv {A : Type} [DecidableEq A] (u v : List (SignedLetter A)) : Bool :=
  decideConvOfConvergent FGRed_convergent fgStepFinder u v

/-- `decideFGConv u v = true` iff `u` and `v` are `FGRed`-convertible. -/
theorem decideFGConv_eq_true_iff {A : Type} [DecidableEq A] (u v : List (SignedLetter A)) :
    decideFGConv u v = true <-> Conv FGRed u v :=
  decideConvOfConvergent_eq_true_iff FGRed_convergent fgStepFinder u v

/-- A reduced word is its own `fgReduce` normal form. -/
theorem fgReduce_of_isReduced {A : Type} [DecidableEq A] {w : List (SignedLetter A)}
    (hred : IsReducedFG w) : fgReduce w = w :=
  un_implies_unr (confluent_implies_un FGRed_confluent) w _ _
    (And.intro (fgReduce_redStar w) (isReducedFG_not_fgRed (fgReduce_isReduced w)))
    (And.intro (RedStar.refl w) (isReducedFG_not_fgRed hred))

/-- Convertible words under `FGRed` have identical `fgReduce` normal forms. -/
theorem fgReduce_eq_of_conv {A : Type} [DecidableEq A] {u v : List (SignedLetter A)}
    (h : Conv FGRed u v) : fgReduce u = fgReduce v := by
  rw [fgReduce_eq_normalize u, fgReduce_eq_normalize v]
  exact (convergent_conv_iff_normalize_eq FGRed_convergent fgStepFinder u v).mp h

/-- Free-group product on words: `fgMul u v = fgReduce (u ++ v)`. -/
def fgMul {A : Type} [DecidableEq A] (u v : List (SignedLetter A)) : List (SignedLetter A) :=
  fgReduce (u ++ v)

/-- `fgMul u v` is always reduced. -/
theorem fgMul_isReduced {A : Type} [DecidableEq A] (u v : List (SignedLetter A)) :
    IsReducedFG (fgMul u v) := fgReduce_isReduced (u ++ v)

/-- `fgReduce` respects left concatenation congruence. -/
theorem fgReduce_append_left {A : Type} [DecidableEq A] (u v : List (SignedLetter A)) :
    fgReduce (fgReduce u ++ v) = fgReduce (u ++ v) :=
  fgReduce_eq_of_conv (Conv.of_redStar_symm (fgRedStar_append_right v (fgReduce_redStar u)))

/-- `fgReduce` respects right concatenation congruence. -/
theorem fgReduce_append_right {A : Type} [DecidableEq A] (u v : List (SignedLetter A)) :
    fgReduce (u ++ fgReduce v) = fgReduce (u ++ v) :=
  fgReduce_eq_of_conv (Conv.of_redStar_symm (fgRedStar_append_left u (fgReduce_redStar v)))

/-- Associativity of `fgMul`. -/
theorem fgMul_assoc {A : Type} [DecidableEq A] (u v w : List (SignedLetter A)) :
    fgMul (fgMul u v) w = fgMul u (fgMul v w) := by
  dsimp only [fgMul]; rw [fgReduce_append_left, fgReduce_append_right, List.append_assoc]

/-- Left identity for `fgMul` on reduced words. -/
theorem fgMul_nil_left {A : Type} [DecidableEq A] {u : List (SignedLetter A)}
    (hu : IsReducedFG u) : fgMul [] u = u := fgReduce_of_isReduced hu

/-- Right identity for `fgMul` on reduced words. -/
theorem fgMul_nil_right {A : Type} [DecidableEq A] {u : List (SignedLetter A)}
    (hu : IsReducedFG u) : fgMul u [] = u := by
  dsimp only [fgMul]; rw [List.append_nil]; exact fgReduce_of_isReduced hu

/-- `u ++ wordInv u` reduces to `[]`. -/
theorem fgRedStar_wordInv_right {A : Type} (u : List (SignedLetter A)) :
    RedStar FGRed (u ++ wordInv u) [] := by
  induction u with
  | nil => exact RedStar.refl _
  | cons x xs ih =>
    rw [wordInv]; simp only [List.cons_append, <- List.append_assoc]
    have h1 : RedStar FGRed (x :: (xs ++ wordInv xs) ++ [x.inv]) (x :: ([] ++ [x.inv])) :=
      fgRedStar_cons x (fgRedStar_append_right [x.inv] ih)
    exact RedStar.trans h1 (RedStar.single (FGRed.cancel [] x []))

/-- `wordInv u ++ u` reduces to `[]`. -/
theorem fgRedStar_wordInv_left {A : Type} (u : List (SignedLetter A)) :
    RedStar FGRed (wordInv u ++ u) [] := by
  have h := fgRedStar_wordInv_right (wordInv u); rwa [wordInv_wordInv] at h

/-- `fgMul u (wordInv u) = []`. -/
theorem fgMul_inv_right {A : Type} [DecidableEq A] (u : List (SignedLetter A)) :
    fgMul u (wordInv u) = [] := fgReduce_eq_of_conv (Conv.of_redStar (fgRedStar_wordInv_right u))

/-- `fgMul (wordInv u) u = []`. -/
theorem fgMul_inv_left {A : Type} [DecidableEq A] (u : List (SignedLetter A)) :
    fgMul (wordInv u) u = [] := fgReduce_eq_of_conv (Conv.of_redStar (fgRedStar_wordInv_left u))

/-- Left cancellation in the free group: `fgMul (wordInv g) (fgMul g v) = v` for reduced `v`. -/
theorem fgMul_wordInv_cancel_left {A : Type} [DecidableEq A] (g : List (SignedLetter A))
    {v : List (SignedLetter A)} (hv : IsReducedFG v) :
    fgMul (wordInv g) (fgMul g v) = v := by
  rw [<- fgMul_assoc, fgMul_inv_left, fgMul_nil_left hv]

private theorem list_snoc_cases {alpha : Type} (l : List alpha) :
    l = [] \/ Exists fun l' => Exists fun a => l = l' ++ [a] := by
  cases hr : l.reverse with
  | nil => exact Or.inl (List.reverse_eq_nil_iff.mp hr)
  | cons a rev' =>
    refine Or.inr (Exists.intro rev'.reverse (Exists.intro a ?_))
    have h := congrArg List.reverse hr; rw [List.reverse_reverse, List.reverse_cons] at h; exact h

/-- Cancellation decomposition of reduced words `u, v`: `u = r ++ s`, `v = wordInv s ++ t`,
and `fgMul u v = r ++ t` without boundary cancellation. -/
theorem fg_cancel_decomp {A : Type} [DecidableEq A] (u v : List (SignedLetter A))
    (hu : IsReducedFG u) (hv : IsReducedFG v) :
    Exists fun r => Exists fun s => Exists fun t =>
      u = r ++ s /\ v = wordInv s ++ t /\ fgMul u v = r ++ t /\ IsReducedFG (r ++ t) := by
  induction v generalizing u with
  | nil =>
    exact Exists.intro u (Exists.intro [] (Exists.intro [] (And.intro (List.append_nil u).symm (And.intro rfl
      (And.intro (by rw [List.append_nil]; exact fgMul_nil_right hu) (by rw [List.append_nil]; exact hu))))))
  | cons b v' ih =>
    have hv' : IsReducedFG v' := isReducedFG_of_append_right (u := [b]) hv
    cases list_snoc_cases u with
    | inl hunil =>
      subst hunil
      exact Exists.intro [] (Exists.intro [] (Exists.intro (b :: v') (And.intro rfl (And.intro rfl
        (And.intro (fgMul_nil_left hv) hv)))))
    | inr husnoc =>
      match husnoc with
      | Exists.intro u' (Exists.intro a hua) =>
        have hu' : IsReducedFG u' := isReducedFG_of_append_left (by rw [<- hua]; exact hu)
        by_cases hba : b = a.inv
        . have hred : FGRed (u ++ (b :: v')) (u' ++ v') := by
            rw [hua, hba, List.append_assoc]; exact FGRed.cancel u' a v'
          have hmul : fgMul u (b :: v') = fgMul u' v' := fgReduce_eq_of_conv (Conv.of_red hred)
          match ih u' hu' hv' with
          | Exists.intro r (Exists.intro s' (Exists.intro t (And.intro hst1 (And.intro hst2 (And.intro hst3 hst4))))) =>
            refine Exists.intro r (Exists.intro (s' ++ [a]) (Exists.intro t (And.intro
              (by rw [hua, hst1, List.append_assoc]) (And.intro ?_ (And.intro (hmul.trans hst3) hst4)))))
            rw [wordInv_append, wordInv, wordInv, List.nil_append, List.append_assoc, <- hba, <- hst2]; rfl
        . have hred_uv : IsReducedFG (u ++ (b :: v')) := by
            refine isReducedFG_append hu hv (fun u0 a0 b0 v0 hu0 hv0 => ?_)
            injection hv0 with hb0 _; subst hb0
            have hrev := congrArg List.reverse (hua.symm.trans hu0)
            simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.cons_append] at hrev
            injection hrev with ha0 _; rw [<- ha0]; exact hba
          exact Exists.intro u (Exists.intro [] (Exists.intro (b :: v') (And.intro (List.append_nil u).symm
            (And.intro rfl (And.intro (fgReduce_of_isReduced hred_uv) hred_uv)))))

private def listFindPos {alpha : Type} [DecidableEq alpha] : List alpha -> alpha -> Nat
  | [], _ => 0
  | a :: xs, x => if x = a then 0 else listFindPos xs x + 1

private theorem listFindPos_inj {alpha : Type} [DecidableEq alpha] :
    forall {xs : List alpha} {x y : alpha}, Membership.mem xs x -> Membership.mem xs y ->
      listFindPos xs x = listFindPos xs y -> x = y
  | [], _, _, hx, _, _ => by cases hx
  | a :: xs, x, y, hx, hy, heq => by
    simp only [listFindPos] at heq
    by_cases hxa : x = a
    . by_cases hya : y = a
      . exact hxa.trans hya.symm
      . simp [hxa, hya] at heq
    . by_cases hya : y = a
      . simp [hxa, hya] at heq
      . simp only [hxa, hya, ite_false] at heq
        have hx' : Membership.mem xs x := (List.mem_cons.mp hx).resolve_left hxa
        have hy' : Membership.mem xs y := (List.mem_cons.mp hy).resolve_left hya
        exact listFindPos_inj hx' hy' (Nat.succ_inj.mp heq)

private def fgLetterKey {A : Type} [FinAlpha A] [DecidableEq A] (x : SignedLetter A) : Nat :=
  listFindPos (FinAlpha.univ : List (SignedLetter A)) x

private theorem fgLetterKey_inj {A : Type} [FinAlpha A] [DecidableEq A] {x y : SignedLetter A}
    (h : fgLetterKey x = fgLetterKey y) : x = y :=
  listFindPos_inj (FinAlpha.mem_univ x) (FinAlpha.mem_univ y) h

/-- Canonical lexicographic strict order on free-group words over `[FinAlpha A]`. -/
def fgWordLt {A : Type} [FinAlpha A] [DecidableEq A] :
    List (SignedLetter A) -> List (SignedLetter A) -> Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x = y then fgWordLt xs ys else decide (fgLetterKey x < fgLetterKey y)

private theorem fgWordLt_irrefl {A : Type} [FinAlpha A] [DecidableEq A]
    (u : List (SignedLetter A)) : fgWordLt u u = false := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [fgWordLt, ih]

private theorem fgWordLt_trans {A : Type} [FinAlpha A] [DecidableEq A]
    {u v w : List (SignedLetter A)}
    (huv : fgWordLt u v = true) (hvw : fgWordLt v w = true) : fgWordLt u w = true := by
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => cases huv
    | cons _ _ => cases w with | nil => cases hvw | cons _ _ => rfl
  | cons x xs ih =>
    cases v with
    | nil => cases huv
    | cons y ys =>
      cases w with
      | nil => cases hvw
      | cons z zs =>
        simp only [fgWordLt] at huv hvw; simp only [fgWordLt]
        by_cases hxy : x = y
        . subst hxy; simp only [ite_true] at huv
          by_cases hxz : x = z
          . subst hxz; simp only [ite_true] at hvw; simp only [ite_true]; exact ih huv hvw
          . simp only [hxz, ite_false] at hvw; simp only [hxz, ite_false]; exact hvw
        . simp only [hxy, ite_false, decide_eq_true_eq] at huv
          by_cases hyz : y = z
          . subst hyz; simp only [hxy, ite_false, decide_eq_true_eq]; exact huv
          . simp only [hyz, ite_false, decide_eq_true_eq] at hvw
            have hxz : Not (x = z) := fun h => by
              subst h; exact Nat.lt_asymm huv hvw
            simp only [hxz, ite_false, decide_eq_true_eq]
            exact Nat.lt_trans huv hvw

private theorem fgWordLt_total {A : Type} [FinAlpha A] [DecidableEq A]
    {u v : List (SignedLetter A)} (hne : Not (u = v)) :
    fgWordLt u v = true \/ fgWordLt v u = true := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => exact Or.inl rfl
  | cons x xs ih =>
    cases v with
    | nil => exact Or.inr rfl
    | cons y ys =>
      by_cases hxy : x = y
      . subst hxy
        have htl : Not (xs = ys) := fun h => hne (congrArg (List.cons x) h)
        simp only [fgWordLt, ite_true]
        exact ih htl
      . simp only [fgWordLt, hxy, ite_false, decide_eq_true_eq]
        have hxy' : Not (y = x) := fun h => hxy h.symm
        simp only [hxy', ite_false, decide_eq_true_eq]
        rcases Nat.lt_trichotomy (fgLetterKey x) (fgLetterKey y) with h1 | h2 | h3
        . exact Or.inl h1
        . exact False.elim (hxy (fgLetterKey_inj h2))
        . exact Or.inr h3

/-- Insert a word into a strictly `fgWordLt`-sorted list, deduplicating duplicates. -/
def fgInsertSorted {A : Type} [FinAlpha A] [DecidableEq A]
    (u : List (SignedLetter A)) : List (List (SignedLetter A)) -> List (List (SignedLetter A))
  | [] => [u]
  | v :: vs =>
    if u = v then v :: vs
    else if fgWordLt u v then u :: v :: vs
    else v :: fgInsertSorted u vs

private theorem mem_fgInsertSorted {A : Type} [FinAlpha A] [DecidableEq A]
    (u x : List (SignedLetter A)) (vs : List (List (SignedLetter A))) :
    Membership.mem (fgInsertSorted u vs) x <-> x = u \/ Membership.mem vs x := by
  induction vs with
  | nil => simp [fgInsertSorted]
  | cons v vs ih =>
    simp only [fgInsertSorted]
    by_cases huv : u = v
    . subst huv; simp only [ite_true, List.mem_cons]
      exact Iff.intro (fun h => h.elim Or.inl (fun hm => Or.inr (Or.inr hm)))
        (fun h => h.elim Or.inl (fun hm => hm))
    . by_cases hlt : fgWordLt u v = true
      . simp only [huv, ite_false, hlt, ite_true, List.mem_cons]
      . simp only [huv, ite_false, hlt, Bool.false_eq_true, List.mem_cons, ih]
        exact Iff.intro
          (fun h => h.elim (fun hx => Or.inr (Or.inl hx)) (fun h2 => h2.elim Or.inl (fun hm => Or.inr (Or.inr hm))))
          (fun h => h.elim (fun hx => Or.inr (Or.inl hx)) (fun h2 => h2.elim Or.inl (fun hm => Or.inr (Or.inr hm))))

private theorem fgInsertSorted_pairwise {A : Type} [FinAlpha A] [DecidableEq A]
    (u : List (SignedLetter A)) {vs : List (List (SignedLetter A))}
    (hp : vs.Pairwise (fun a b => fgWordLt a b = true)) :
    (fgInsertSorted u vs).Pairwise (fun a b => fgWordLt a b = true) := by
  induction vs with
  | nil => exact List.pairwise_singleton _ _
  | cons v vs ih =>
    have hpc := List.pairwise_cons.mp hp
    simp only [fgInsertSorted]
    by_cases huv : u = v
    . simp [huv, hp]
    . by_cases hlt : fgWordLt u v = true
      . simp only [huv, ite_false, hlt, ite_true]
        refine List.pairwise_cons.mpr (And.intro (fun w hw => ?_) hp)
        rcases List.mem_cons.mp hw with rfl | hm
        . exact hlt
        . exact fgWordLt_trans hlt (hpc.1 w hm)
      . simp only [huv, ite_false, hlt, Bool.false_eq_true, ite_false]
        refine List.pairwise_cons.mpr (And.intro (fun w hw => ?_) (ih hpc.2))
        rcases (mem_fgInsertSorted u w vs).mp hw with rfl | hm
        . exact (fgWordLt_total huv).resolve_left hlt
        . exact hpc.1 w hm

/-- Sort and deduplicate a list of words into canonical `fgWordLt`-increasing order. -/
def fgSortUnique {A : Type} [FinAlpha A] [DecidableEq A] :
    List (List (SignedLetter A)) -> List (List (SignedLetter A))
  | [] => []
  | u :: us => fgInsertSorted u (fgSortUnique us)

/-- Membership in `fgSortUnique xs` coincides with membership in `xs`. -/
theorem mem_fgSortUnique {A : Type} [FinAlpha A] [DecidableEq A]
    (xs : List (List (SignedLetter A))) (x : List (SignedLetter A)) :
    Membership.mem (fgSortUnique xs) x <-> Membership.mem xs x := by
  induction xs with
  | nil => exact Iff.rfl
  | cons u us ih =>
    simp only [fgSortUnique, mem_fgInsertSorted, List.mem_cons, ih]

/-- `fgSortUnique xs` is strictly `fgWordLt`-sorted. -/
theorem fgSortUnique_pairwise {A : Type} [FinAlpha A] [DecidableEq A]
    (xs : List (List (SignedLetter A))) :
    (fgSortUnique xs).Pairwise (fun a b => fgWordLt a b = true) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons _ _ ih => exact fgInsertSorted_pairwise _ ih

/-- Canonical set-extensionality for strictly `fgWordLt`-sorted lists. -/
theorem fgSorted_ext {A : Type} [FinAlpha A] [DecidableEq A]
    {xs ys : List (List (SignedLetter A))}
    (hx : xs.Pairwise (fun a b => fgWordLt a b = true))
    (hy : ys.Pairwise (fun a b => fgWordLt a b = true))
    (hmem : forall u, Membership.mem xs u <-> Membership.mem ys u) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => exact False.elim (by cases (hmem y).mpr (List.Mem.head _))
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (by cases (hmem x).mp (List.Mem.head _))
    | cons y ys =>
      have hpx := List.pairwise_cons.mp hx
      have hpy := List.pairwise_cons.mp hy
      have hxy : x = y := Classical.byContradiction (fun hne => by
        rcases fgWordLt_total hne with h1 | h2
        . have hxmem := (hmem x).mp (List.Mem.head xs)
          rcases List.mem_cons.mp hxmem with rfl | hxs
          . exact hne rfl
          . exact Bool.noConfusion ((fgWordLt_irrefl x).symm.trans (fgWordLt_trans h1 (hpy.1 x hxs)))
        . have hymem := (hmem y).mpr (List.Mem.head ys)
          rcases List.mem_cons.mp hymem with rfl | hys
          . exact hne rfl
          . exact Bool.noConfusion ((fgWordLt_irrefl y).symm.trans (fgWordLt_trans h2 (hpx.1 y hys))))
      subst hxy
      refine congrArg (List.cons x) (ih hpx.2 hpy.2 (fun z => ?_))
      refine Iff.intro (fun hzx => ?_) (fun hzy => ?_)
      . have hz : Membership.mem (x :: ys) z := (hmem z).mp (List.Mem.tail x hzx)
        rcases List.mem_cons.mp hz with rfl | hys
        . exact False.elim (Bool.noConfusion ((fgWordLt_irrefl z).symm.trans (hpx.1 z hzx)))
        . exact hys
      . have hz : Membership.mem (x :: xs) z := (hmem z).mpr (List.Mem.tail x hzy)
        rcases List.mem_cons.mp hz with rfl | hxs
        . exact False.elim (Bool.noConfusion ((fgWordLt_irrefl z).symm.trans (hpy.1 z hzy)))
        . exact hxs

/-! ## Section 2: Canonical Munn Bi-Rooted Trees (`MunnTree A`) and `FIM(A)` Isomorphism (`Def 20`) -/

/-- Canonical Munn bi-rooted tree over alphabet `A`: sorted, duplicate-free, prefix-closed
nonempty set `verts` of reduced words together with marked final vertex `fin in verts`. -/
structure MunnTree (A : Type) [FinAlpha A] [DecidableEq A] : Type where
  verts : List (List (SignedLetter A))
  fin : List (SignedLetter A)
  sorted : verts.Pairwise (fun u v => fgWordLt u v = true)
  reduced : forall u, Membership.mem verts u -> IsReducedFG u
  has_nil : Membership.mem verts []
  pref_closed : forall u v, Membership.mem verts (u ++ v) -> Membership.mem verts u
  fin_mem : Membership.mem verts fin

/-- Structural equality for `MunnTree A` from equal `verts` and `fin`. -/
theorem MunnTree.ext_raw {A : Type} [FinAlpha A] [DecidableEq A]
    {T1 T2 : MunnTree A} (hv : T1.verts = T2.verts) (hf : T1.fin = T2.fin) : T1 = T2 := by
  cases T1; cases T2; simp only at hv hf; subst hv; subst hf; rfl

/-- Set-extensional equality for `MunnTree A`: same vertex set and same final vertex. -/
theorem MunnTree.ext {A : Type} [FinAlpha A] [DecidableEq A]
    {T1 T2 : MunnTree A}
    (hv : forall u, Membership.mem T1.verts u <-> Membership.mem T2.verts u)
    (hf : T1.fin = T2.fin) : T1 = T2 :=
  MunnTree.ext_raw (fgSorted_ext T1.sorted T2.sorted hv) hf

/-- Decidable equality on `MunnTree A`. -/
instance {A : Type} [FinAlpha A] [DecidableEq A] : DecidableEq (MunnTree A) :=
  fun t1 t2 =>
    if hv : t1.verts = t2.verts then
      if hf : t1.fin = t2.fin then isTrue (MunnTree.ext_raw hv hf)
      else isFalse (fun h => hf (congrArg MunnTree.fin h))
    else isFalse (fun h => hv (congrArg MunnTree.verts h))

private theorem fgMul_prefix_decomp {A : Type} [DecidableEq A]
    {g v p q : List (SignedLetter A)}
    (hg : IsReducedFG g) (hv : IsReducedFG v) (hpq : p ++ q = fgMul g v) :
    (Exists fun s => g = p ++ s) \/
    (Exists fun v' => Exists fun q' => v = v' ++ q' /\ fgMul g v' = p) := by
  match fg_cancel_decomp g v hg hv with
  | Exists.intro r (Exists.intro s (Exists.intro t
      (And.intro hgrs (And.intro hvt (And.intro hmul hred))))) =>
  have hpq' : p ++ q = r ++ t := hpq.trans hmul
  match append_prefix_case p q r t hpq' with
  | Or.inl (Exists.intro rem hprem) =>
    refine Or.inl (Exists.intro (rem ++ s) ?_)
    rw [hgrs, <- hprem, List.append_assoc]
  | Or.inr (Exists.intro rem hremp) =>
    have hteq : t = rem ++ q := by
      have heq : r ++ (rem ++ q) = r ++ t := by rw [<- List.append_assoc, hremp]; exact hpq'
      exact (List.append_cancel_left heq).symm
    refine Or.inr (Exists.intro (wordInv s ++ rem) (Exists.intro q (And.intro ?_ ?_)))
    . rw [hvt, hteq, List.append_assoc]
    . have hred_p : IsReducedFG p := isReducedFG_of_append_left (by rw [hpq']; exact hred)
      have hconv : PNP.Huet80AbstractRewritingCore.Conv FGRed (g ++ (wordInv s ++ rem)) p := by
        rw [hgrs, <- hremp]
        have h1 : PNP.Huet80AbstractRewritingCore.RedStar FGRed
            ((r ++ s) ++ (wordInv s ++ rem)) (r ++ ([] ++ rem)) := by
          rw [List.append_assoc, <- List.append_assoc s]
          exact fgRedStar_append_left r (fgRedStar_append_right rem (fgRedStar_wordInv_right s))
        rw [List.nil_append] at h1
        exact PNP.Huet80AbstractRewritingCore.Conv.of_redStar h1
      exact (fgReduce_eq_of_conv hconv).trans (fgReduce_of_isReduced hred_p)

/-- Identity Munn bi-rooted tree `({[]}, [])`. -/
def MunnTree.one {A : Type} [FinAlpha A] [DecidableEq A] : MunnTree A where
  verts := [[]]
  fin := []
  sorted := List.pairwise_singleton _ _
  reduced u hu := by cases List.mem_singleton.mp hu; trivial
  has_nil := List.Mem.head _
  pref_closed u v huv := by
    have hnil := List.mem_singleton.mp huv
    cases u with
    | nil => exact List.Mem.head _
    | cons _ _ => cases hnil
  fin_mem := List.Mem.head _

/-- Product of two Munn trees `T1 * T2 = (T1.V union T1.fin * T2.V, T1.fin * T2.fin)`. -/
def MunnTree.mul {A : Type} [FinAlpha A] [DecidableEq A] (T1 T2 : MunnTree A) : MunnTree A where
  verts := fgSortUnique (T1.verts ++ T2.verts.map (fgMul T1.fin))
  fin := fgMul T1.fin T2.fin
  sorted := fgSortUnique_pairwise _
  reduced u hu := by
    rcases List.mem_append.mp ((mem_fgSortUnique _ u).mp hu) with h1 | h2
    . exact T1.reduced u h1
    . match List.mem_map.mp h2 with
      | Exists.intro v (And.intro _ hveq) =>
        rw [<- hveq]; exact fgMul_isReduced _ _
  has_nil := (mem_fgSortUnique _ []).mpr (List.mem_append_left _ T1.has_nil)
  pref_closed u v huv := by
    apply (mem_fgSortUnique _ u).mpr
    rcases List.mem_append.mp ((mem_fgSortUnique _ (u ++ v)).mp huv) with h1 | h2
    . exact List.mem_append_left _ (T1.pref_closed u v h1)
    . match List.mem_map.mp h2 with
      | Exists.intro w (And.intro hw hweq) =>
        match fgMul_prefix_decomp (T1.reduced _ T1.fin_mem) (T2.reduced w hw) hweq.symm with
        | Or.inl (Exists.intro s hs) =>
          exact List.mem_append_left _ (T1.pref_closed u s (by rw [<- hs]; exact T1.fin_mem))
        | Or.inr (Exists.intro v' (Exists.intro q' (And.intro hwv hmv))) =>
          refine List.mem_append_right _ (List.mem_map.mpr (Exists.intro v' (And.intro ?_ hmv)))
          exact T2.pref_closed v' q' (by rw [<- hwv]; exact hw)
  fin_mem := (mem_fgSortUnique _ _).mpr (List.mem_append_right _
    (List.mem_map.mpr (Exists.intro T2.fin (And.intro T2.fin_mem rfl))))

/-- Membership characterization for `(MunnTree.mul T1 T2).verts`. -/
theorem MunnTree.mem_mul_verts {A : Type} [FinAlpha A] [DecidableEq A]
    (T1 T2 : MunnTree A) (u : List (SignedLetter A)) :
    Membership.mem (MunnTree.mul T1 T2).verts u <->
      Membership.mem T1.verts u \/ Exists fun v => Membership.mem T2.verts v /\ fgMul T1.fin v = u := by
  dsimp only [MunnTree.mul]
  rw [mem_fgSortUnique, List.mem_append, List.mem_map]

/-- Formal inverse of a Munn bi-rooted tree, swapping initial and final roots. -/
def MunnTree.inv {A : Type} [FinAlpha A] [DecidableEq A] (T : MunnTree A) : MunnTree A where
  verts := fgSortUnique (T.verts.map (fgMul (wordInv T.fin)))
  fin := wordInv T.fin
  sorted := fgSortUnique_pairwise _
  reduced u hu := by
    match List.mem_map.mp ((mem_fgSortUnique _ u).mp hu) with
    | Exists.intro _ (And.intro _ heq) => subst heq; exact fgMul_isReduced _ _
  has_nil := (mem_fgSortUnique _ []).mpr (List.mem_map.mpr
    (Exists.intro T.fin (And.intro T.fin_mem (fgMul_inv_left T.fin))))
  pref_closed u v huv := by
    apply (mem_fgSortUnique _ u).mpr
    match List.mem_map.mp ((mem_fgSortUnique _ (u ++ v)).mp huv) with
    | Exists.intro w (And.intro hw hweq) =>
      have hinv_red : IsReducedFG (wordInv T.fin) := isReducedFG_wordInv (T.reduced _ T.fin_mem)
      match fgMul_prefix_decomp hinv_red (T.reduced w hw) hweq.symm with
      | Or.inl (Exists.intro s hs) =>
        have htfin : T.fin = wordInv s ++ wordInv u := by
          have h := congrArg wordInv hs
          rw [wordInv_wordInv, wordInv_append] at h
          exact h
        have hws : Membership.mem T.verts (wordInv s) :=
          T.pref_closed (wordInv s) (wordInv u) (by rw [<- htfin]; exact T.fin_mem)
        have hred_u : IsReducedFG u :=
          isReducedFG_of_append_left (by rw [hweq.symm]; exact fgMul_isReduced _ _)
        have hmul : fgMul (wordInv T.fin) (wordInv s) = u := by
          have hconv : PNP.Huet80AbstractRewritingCore.Conv FGRed (wordInv T.fin ++ wordInv s) u := by
            rw [hs, List.append_assoc]
            have hred_s := fgRedStar_append_left u (fgRedStar_wordInv_right s)
            rw [List.append_nil] at hred_s
            exact PNP.Huet80AbstractRewritingCore.Conv.of_redStar hred_s
          exact (fgReduce_eq_of_conv hconv).trans (fgReduce_of_isReduced hred_u)
        exact List.mem_map.mpr (Exists.intro (wordInv s) (And.intro hws hmul))
      | Or.inr (Exists.intro v' (Exists.intro q' (And.intro hwv hmv))) =>
        exact List.mem_map.mpr
          (Exists.intro v' (And.intro (T.pref_closed v' q' (by rw [<- hwv]; exact hw)) hmv))
  fin_mem := (mem_fgSortUnique _ _).mpr (List.mem_map.mpr
    (Exists.intro [] (And.intro T.has_nil (fgMul_nil_right (isReducedFG_wordInv (T.reduced _ T.fin_mem))))))

/-- Membership characterization for `T.inv.verts`. -/
theorem MunnTree.mem_inv_verts {A : Type} [FinAlpha A] [DecidableEq A]
    (T : MunnTree A) (u : List (SignedLetter A)) :
    Membership.mem T.inv.verts u <-> Exists fun v => Membership.mem T.verts v /\ fgMul (wordInv T.fin) v = u := by
  dsimp only [MunnTree.inv]
  rw [mem_fgSortUnique, List.mem_map]

/-- `MonoidStr` instance on `MunnTree A`. -/
instance {A : Type} [FinAlpha A] [DecidableEq A] : MonoidStr (MunnTree A) where
  one := MunnTree.one
  mul := MunnTree.mul
  mul_assoc T1 T2 T3 := by
    refine MunnTree.ext (fun u => ?_) (fgMul_assoc T1.fin T2.fin T3.fin)
    simp only [MunnTree.mem_mul_verts]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Or.inl (Or.inl h1) => exact Or.inl h1
      | Or.inl (Or.inr (Exists.intro v (And.intro hv2 heq))) =>
        subst heq; exact Or.inr (Exists.intro v (And.intro (Or.inl hv2) rfl))
      | Or.inr (Exists.intro w (And.intro hw3 heq)) =>
        subst heq
        refine Or.inr (Exists.intro (fgMul T2.fin w)
          (And.intro (Or.inr (Exists.intro w (And.intro hw3 rfl))) ?_))
        exact (fgMul_assoc T1.fin T2.fin w).symm
    . match h with
      | Or.inl h1 => exact Or.inl (Or.inl h1)
      | Or.inr (Exists.intro v (And.intro hv23 heq)) =>
        subst heq
        match hv23 with
        | Or.inl hv2 => exact Or.inl (Or.inr (Exists.intro v (And.intro hv2 rfl)))
        | Or.inr (Exists.intro w (And.intro hw3 heq2)) =>
          subst heq2
          exact Or.inr (Exists.intro w (And.intro hw3 (fgMul_assoc T1.fin T2.fin w)))
  one_mul T := by
    refine MunnTree.ext (fun u => ?_) (fgMul_nil_left (T.reduced _ T.fin_mem))
    simp only [MunnTree.mem_mul_verts, MunnTree.one, List.mem_singleton]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Or.inl heq => subst heq; exact T.has_nil
      | Or.inr (Exists.intro v (And.intro hv heq)) =>
        subst heq; rwa [fgMul_nil_left (T.reduced v hv)]
    . exact Or.inr (Exists.intro u (And.intro h (fgMul_nil_left (T.reduced u h))))
  mul_one T := by
    refine MunnTree.ext (fun u => ?_) (fgMul_nil_right (T.reduced _ T.fin_mem))
    simp only [MunnTree.mem_mul_verts, MunnTree.one, List.mem_singleton]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Or.inl h => exact h
      | Or.inr (Exists.intro _ (And.intro heq1 heq2)) =>
        subst heq1; subst heq2; rw [fgMul_nil_right (T.reduced _ T.fin_mem)]; exact T.fin_mem
    . exact Or.inl h

/-- Right-inverse cancellation in the free group: `fgMul g (fgMul (wordInv g) v) = v` for reduced `v`. -/
theorem fgMul_cancel_right_inv {A : Type} [DecidableEq A] (g : List (SignedLetter A))
    {v : List (SignedLetter A)} (hv : IsReducedFG v) :
    fgMul g (fgMul (wordInv g) v) = v := by
  rw [<- fgMul_assoc, fgMul_inv_right, fgMul_nil_left hv]

/-- Involution law `(T.inv).inv = T` for Munn trees. -/
theorem MunnTree.inv_inv {A : Type} [FinAlpha A] [DecidableEq A] (T : MunnTree A) :
    T.inv.inv = T := by
  refine MunnTree.ext (fun u => ?_) (wordInv_wordInv T.fin)
  simp only [MunnTree.mem_inv_verts]
  have hfin : T.inv.fin = wordInv T.fin := rfl
  rw [hfin, wordInv_wordInv]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . match h with
    | Exists.intro _ (And.intro (Exists.intro w (And.intro hw heq1)) heq2) =>
      subst heq1; subst heq2; rwa [fgMul_cancel_right_inv T.fin (T.reduced w hw)]
  . exact Exists.intro (fgMul (wordInv T.fin) u)
      (And.intro (Exists.intro u (And.intro h rfl)) (fgMul_cancel_right_inv T.fin (T.reduced u h)))

/-- First inverse monoid law (`Definition 20`): `T * T.inv * T = T`. -/
theorem munn_mul_inv_mul {A : Type} [FinAlpha A] [DecidableEq A] (T : MunnTree A) :
    MonoidStr.mul (MonoidStr.mul T T.inv) T = T := by
  have hprod : MonoidStr.mul T T.inv =
      { T with fin := [], fin_mem := T.has_nil } := by
    refine MunnTree.ext (fun u => ?_) (fgMul_inv_right T.fin)
    change Membership.mem (MunnTree.mul T T.inv).verts u <-> Membership.mem T.verts u
    rw [MunnTree.mem_mul_verts]
    refine Iff.intro (fun h => ?_) (fun h => Or.inl h)
    match h with
    | Or.inl h => exact h
    | Or.inr (Exists.intro v (And.intro hv heq)) =>
      subst heq
      match (T.mem_inv_verts v).mp hv with
      | Exists.intro w (And.intro hw heq2) =>
        subst heq2; rwa [fgMul_cancel_right_inv T.fin (T.reduced w hw)]
  refine MunnTree.ext (fun u => ?_) ?_
  . rw [hprod]
    change Membership.mem (MunnTree.mul { T with fin := [], fin_mem := T.has_nil } T).verts u <->
      Membership.mem T.verts u
    rw [MunnTree.mem_mul_verts]
    refine Iff.intro (fun h => ?_) (fun h => Or.inl h)
    match h with
    | Or.inl h => exact h
    | Or.inr (Exists.intro v (And.intro hv heq)) =>
      subst heq; rwa [fgMul_nil_left (T.reduced v hv)]
  . rw [hprod]
    exact fgMul_nil_left (T.reduced _ T.fin_mem)

/-- Second inverse monoid law (`Definition 20`): `T.inv * T * T.inv = T.inv`. -/
theorem munn_inv_mul_inv {A : Type} [FinAlpha A] [DecidableEq A] (T : MunnTree A) :
    MonoidStr.mul (MonoidStr.mul T.inv T) T.inv = T.inv := by
  have h := munn_mul_inv_mul T.inv
  rwa [T.inv_inv] at h

/-- Idempotents in `MunnTree A` are precisely trees whose initial and final roots coincide (`fin = []`). -/
theorem munn_idem_iff_fin_nil {A : Type} [FinAlpha A] [DecidableEq A] (E : MunnTree A) :
    MonoidStr.mul E E = E <-> E.fin = [] := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . have hfin : fgMul E.fin E.fin = E.fin := congrArg MunnTree.fin h
    have hcan := congrArg (fgMul (wordInv E.fin)) hfin
    rw [fgMul_wordInv_cancel_left E.fin (E.reduced _ E.fin_mem), fgMul_inv_left] at hcan
    exact hcan
  . refine MunnTree.ext (fun u => ?_)
      (by change fgMul E.fin E.fin = E.fin; rw [h]; exact fgMul_nil_left (A := A) (u := []) trivial)
    change Membership.mem (MunnTree.mul E E).verts u <-> Membership.mem E.verts u
    rw [MunnTree.mem_mul_verts]
    refine Iff.intro (fun hm => ?_) (fun hm => Or.inl hm)
    match hm with
    | Or.inl hm => exact hm
    | Or.inr (Exists.intro v (And.intro hv heq)) =>
      subst heq; rw [h, fgMul_nil_left (E.reduced v hv)]; exact hv

/-- Third/Fourth inverse monoid law (`Definition 20`): idempotents commute (`E1 * E2 = E2 * E1`). -/
theorem munn_idem_comm {A : Type} [FinAlpha A] [DecidableEq A] (E1 E2 : MunnTree A)
    (h1 : MonoidStr.mul E1 E1 = E1) (h2 : MonoidStr.mul E2 E2 = E2) :
    MonoidStr.mul E1 E2 = MonoidStr.mul E2 E1 := by
  have hf1 := (munn_idem_iff_fin_nil E1).mp h1
  have hf2 := (munn_idem_iff_fin_nil E2).mp h2
  refine MunnTree.ext (fun u => ?_) (by change fgMul E1.fin E2.fin = fgMul E2.fin E1.fin; rw [hf1, hf2])
  change Membership.mem (MunnTree.mul E1 E2).verts u <-> Membership.mem (MunnTree.mul E2 E1).verts u
  simp only [MunnTree.mem_mul_verts, hf1, hf2]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . match h with
    | Or.inl h => exact Or.inr (Exists.intro u (And.intro h (fgMul_nil_left (E1.reduced u h))))
    | Or.inr (Exists.intro v (And.intro hv heq)) =>
      subst heq; rw [fgMul_nil_left (E2.reduced v hv)]; exact Or.inl hv
  . match h with
    | Or.inl h => exact Or.inr (Exists.intro u (And.intro h (fgMul_nil_left (E2.reduced u h))))
    | Or.inr (Exists.intro v (And.intro hv heq)) =>
      subst heq; rw [fgMul_nil_left (E1.reduced v hv)]; exact Or.inl hv

/-- Singleton Munn tree generator for `x : SignedLetter A`: vertices `{[], [x]}`, final `[x]`. -/
def munnGen {A : Type} [FinAlpha A] [DecidableEq A] (x : SignedLetter A) : MunnTree A where
  verts := [[], [x]]
  fin := [x]
  sorted := List.pairwise_cons.mpr (And.intro (fun w hw => by
    cases List.mem_singleton.mp hw; rfl) (List.pairwise_singleton _ _))
  reduced u hu := by
    rcases List.mem_cons.mp hu with rfl | hu2
    . trivial
    . cases List.mem_singleton.mp hu2; trivial
  has_nil := List.Mem.head _
  pref_closed u v huv := by
    rcases List.mem_cons.mp huv with hnil | h2
    . cases u with | nil => exact List.Mem.head _ | cons _ _ => cases hnil
    . have hx := List.mem_singleton.mp h2
      cases u with
      | nil => exact List.Mem.head _
      | cons a u' =>
        simp only [List.cons_append] at hx
        injection hx with ha hnil
        have : u' = [] := by cases u' <;> cases hnil; rfl
        subst ha; subst this; exact List.Mem.tail _ (List.Mem.head _)
  fin_mem := List.Mem.tail _ (List.Mem.head _)

/-- Canonical evaluation homomorphism from `(A union A^-1)*` to `MunnTree A`. -/
def evalMunn {A : Type} [FinAlpha A] [DecidableEq A] : List (SignedLetter A) -> MunnTree A :=
  evalWord munnGen

/-- `evalMunn` is a monoid homomorphism (`evalMunn (u ++ v) = evalMunn u * evalMunn v`). -/
theorem evalMunn_append {A : Type} [FinAlpha A] [DecidableEq A]
    (u v : List (SignedLetter A)) :
    evalMunn (u ++ v) = MonoidStr.mul (evalMunn u) (evalMunn v) :=
  evalWord_append munnGen u v

private theorem fgRed_wordInv {A : Type} {u v : List (SignedLetter A)} (h : FGRed u v) :
    FGRed (wordInv u) (wordInv v) := by
  cases h with
  | cancel p x q =>
    rw [wordInv_append, wordInv, wordInv, SignedLetter.inv_inv, wordInv_append]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    have h1 := FGRed.cancel (wordInv q) x (wordInv p)
    simpa only [List.append_assoc] using h1

private theorem fgRedStar_wordInv_map {A : Type} {u v : List (SignedLetter A)}
    (h : RedStar FGRed u v) : RedStar FGRed (wordInv u) (wordInv v) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hs ih => exact RedStar.tail ih (fgRed_wordInv hs)

private theorem fgReduce_wordInv {A : Type} [DecidableEq A] (u : List (SignedLetter A)) :
    fgReduce (wordInv u) = wordInv (fgReduce u) :=
  un_implies_unr (confluent_implies_un FGRed_confluent) (wordInv u) _ _
    (And.intro (fgReduce_redStar (wordInv u)) (isReducedFG_not_fgRed (fgReduce_isReduced _)))
    (And.intro (fgRedStar_wordInv_map (fgReduce_redStar u))
      (isReducedFG_not_fgRed (isReducedFG_wordInv (fgReduce_isReduced u))))

private theorem fgMul_wordInv {A : Type} [DecidableEq A] (u v : List (SignedLetter A)) :
    wordInv (fgMul u v) = fgMul (wordInv v) (wordInv u) := by
  dsimp only [fgMul]
  rw [<- fgReduce_wordInv, wordInv_append]

private theorem munnTree_mul_inv {A : Type} [FinAlpha A] [DecidableEq A] (T1 T2 : MunnTree A) :
    (MonoidStr.mul T1 T2).inv = MonoidStr.mul T2.inv T1.inv := by
  refine MunnTree.ext (fun u => ?_) (fgMul_wordInv T1.fin T2.fin)
  change Membership.mem (MunnTree.mul T1 T2).inv.verts u <->
    Membership.mem (MunnTree.mul T2.inv T1.inv).verts u
  rw [MunnTree.mem_inv_verts, MunnTree.mem_mul_verts]
  simp only [MunnTree.mem_mul_verts, MunnTree.mem_inv_verts]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . match h with
    | Exists.intro w (And.intro hw heq) =>
      subst heq
      have hfin : (MunnTree.mul T1 T2).fin = fgMul T1.fin T2.fin := rfl
      rw [hfin, fgMul_wordInv]
      match hw with
      | Or.inl hw1 =>
        refine Or.inr (Exists.intro (fgMul (wordInv T1.fin) w)
          (And.intro (Exists.intro w (And.intro hw1 rfl)) ?_))
        exact (fgMul_assoc (wordInv T2.fin) (wordInv T1.fin) w).symm
      | Or.inr (Exists.intro v (And.intro hv2 heq2)) =>
        subst heq2
        refine Or.inl (Exists.intro v (And.intro hv2 ?_))
        rw [fgMul_assoc (wordInv T2.fin), fgMul_wordInv_cancel_left T1.fin (T2.reduced v hv2)]
  . match h with
    | Or.inl (Exists.intro v (And.intro hv2 heq)) =>
      subst heq
      refine Exists.intro (fgMul T1.fin v) (And.intro (Or.inr (Exists.intro v (And.intro hv2 rfl))) ?_)
      have hfin : (MunnTree.mul T1 T2).fin = fgMul T1.fin T2.fin := rfl
      rw [hfin, fgMul_wordInv, fgMul_assoc (wordInv T2.fin),
        fgMul_wordInv_cancel_left T1.fin (T2.reduced v hv2)]
    | Or.inr (Exists.intro _ (And.intro (Exists.intro w (And.intro hw1 heq1)) heq2)) =>
      subst heq1; subst heq2
      refine Exists.intro w (And.intro (Or.inl hw1) ?_)
      have hfin : (MunnTree.mul T1 T2).fin = fgMul T1.fin T2.fin := rfl
      have hinv2 : T2.inv.fin = wordInv T2.fin := rfl
      rw [hfin, hinv2, fgMul_wordInv, fgMul_assoc (wordInv T2.fin)]

private theorem munnGen_inv {A : Type} [FinAlpha A] [DecidableEq A] (x : SignedLetter A) :
    (munnGen x).inv = munnGen x.inv := by
  refine MunnTree.ext (fun u => ?_) (by simp [MunnTree.inv, munnGen, wordInv])
  rw [MunnTree.mem_inv_verts]
  simp only [munnGen, List.mem_cons, List.not_mem_nil, or_false, wordInv, List.nil_append]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . match h with
    | Exists.intro v (And.intro hv heq) =>
      subst heq
      rcases hv with heq2 | heq2
      . subst heq2; exact Or.inr rfl
      . subst heq2; have hinvx : [x.inv] = wordInv [x] := rfl
        rw [hinvx, fgMul_inv_left]; exact Or.inl rfl
  . rcases h with rfl | rfl
    . exact Exists.intro [x] (And.intro (Or.inr rfl) (fgMul_inv_left [x]))
    . exact Exists.intro [] (And.intro (Or.inl rfl) (fgMul_nil_right trivial))

/-- `evalMunn` respects formal word involution: `evalMunn (wordInv u) = (evalMunn u).inv`. -/
theorem evalMunn_wordInv {A : Type} [FinAlpha A] [DecidableEq A] (u : List (SignedLetter A)) :
    evalMunn (wordInv u) = (evalMunn u).inv := by
  induction u with
  | nil =>
    refine MunnTree.ext (fun v => ?_) rfl
    rw [MunnTree.mem_inv_verts]
    change Membership.mem (MunnTree.one (A := A)).verts v <-> _
    simp only [MunnTree.one, evalMunn, evalWord, MonoidStr.one, List.mem_singleton, wordInv]
    exact Iff.intro (fun h => Exists.intro [] (And.intro rfl (by rw [h]; rfl)))
      (fun (Exists.intro _ (And.intro hw hmul)) => by subst hw; exact hmul.symm)
  | cons x xs ih =>
    rw [wordInv, evalMunn_append, ih]
    have hx : evalMunn [x] = munnGen x := by simp [evalMunn, evalWord, MonoidStr.mul_one]
    have hxi : evalMunn [x.inv] = munnGen x.inv := by simp [evalMunn, evalWord, MonoidStr.mul_one]
    have hcons : evalMunn (x :: xs) = MonoidStr.mul (munnGen x) (evalMunn xs) := rfl
    have hcons2 : evalMunn (wordInv xs ++ [x.inv]) = MonoidStr.mul (evalMunn (wordInv xs)) (evalMunn [x.inv]) :=
      evalMunn_append _ _
    change MonoidStr.mul (evalMunn xs).inv (evalMunn [x.inv]) = (evalMunn (x :: xs)).inv
    rw [hcons, hxi, <- munnGen_inv, munnTree_mul_inv]

/-- `(evalMunn u).fin` equals the free-group normal form `fgReduce u`. -/
theorem evalMunn_fin {A : Type} [FinAlpha A] [DecidableEq A] (u : List (SignedLetter A)) :
    (evalMunn u).fin = fgReduce u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hc : evalMunn (x :: xs) = MonoidStr.mul (munnGen x) (evalMunn xs) := rfl
    rw [hc]
    change fgMul [x] (evalMunn xs).fin = fgPush x (fgReduce xs)
    rw [ih]
    dsimp only [fgMul]
    exact fgReduce_append_right [x] xs

/-- One-step rewriting generators for the free inverse monoid congruence (`Definition 20`). -/
inductive FIMStep {A : Type} : ARS (List (SignedLetter A))
  | pseudoInv (p x q : List (SignedLetter A)) :
      FIMStep (p ++ x ++ wordInv x ++ x ++ q) (p ++ x ++ q)
  | idemComm (p x y q : List (SignedLetter A)) :
      FIMStep (p ++ x ++ wordInv x ++ y ++ wordInv y ++ q)
              (p ++ y ++ wordInv y ++ x ++ wordInv x ++ q)

/-- Free inverse monoid word congruence `FIMConv := Huet80.Conv FIMStep` (`Definition 20`). -/
abbrev FIMConv {A : Type} : List (SignedLetter A) -> List (SignedLetter A) -> Prop := Conv FIMStep

private theorem fimStep_context {A : Type} (l r : List (SignedLetter A)) {u v : List (SignedLetter A)}
    (h : FIMStep u v) : FIMStep (l ++ u ++ r) (l ++ v ++ r) := by
  cases h with
  | pseudoInv p x q =>
    simpa [List.append_assoc] using FIMStep.pseudoInv (l ++ p) x (q ++ r)
  | idemComm p x y q =>
    simpa [List.append_assoc] using FIMStep.idemComm (l ++ p) x y (q ++ r)

private theorem fimConv_context {A : Type} (l r : List (SignedLetter A)) {u v : List (SignedLetter A)}
    (h : FIMConv u v) : FIMConv (l ++ u ++ r) (l ++ v ++ r) := by
  induction h with
  | refl => exact Conv.refl _
  | tail _ hs ih =>
    rcases hs with hf | hb
    . exact Conv.trans ih (Conv.of_red (fimStep_context l r hf))
    . exact Conv.trans ih (Conv.of_red_symm (fimStep_context l r hb))

private theorem fimConv_context_right {A : Type} (r : List (SignedLetter A))
    {u v : List (SignedLetter A)} (h : FIMConv u v) : FIMConv (u ++ r) (v ++ r) := by
  simpa only [List.nil_append] using fimConv_context [] r h

private theorem fimConv_context_left {A : Type} (l : List (SignedLetter A))
    {u v : List (SignedLetter A)} (h : FIMConv u v) : FIMConv (l ++ u) (l ++ v) := by
  simpa only [List.append_nil] using fimConv_context l [] h

private theorem fimConv_append {A : Type} {u1 u2 v1 v2 : List (SignedLetter A)}
    (hu : FIMConv u1 u2) (hv : FIMConv v1 v2) : FIMConv (u1 ++ v1) (u2 ++ v2) :=
  Conv.trans (fimConv_context_right v1 hu) (fimConv_context_left u2 hv)

/-- Second pseudo-inverse law `x^dagger x x^dagger ~ x^dagger` holds in `FIMConv`. -/
theorem fimConv_pseudoInv_symm {A : Type} (x : List (SignedLetter A)) :
    FIMConv (wordInv x ++ x ++ wordInv x) (wordInv x) := by
  have h := FIMStep.pseudoInv ([] : List (SignedLetter A)) (wordInv x) []
  rw [wordInv_wordInv] at h
  simpa using Conv.of_red h

/-- Soundness of `evalMunn` under `FIMConv`: convertible words map to identical Munn trees. -/
theorem fimConv_sound {A : Type} [FinAlpha A] [DecidableEq A] {u v : List (SignedLetter A)}
    (h : FIMConv u v) : evalMunn u = evalMunn v := by
  have hstep : forall a b : List (SignedLetter A), FIMStep a b -> evalMunn a = evalMunn b := by
    intro a b hab
    cases hab with
    | pseudoInv p x q =>
      simp only [evalMunn_append, evalMunn_wordInv, MonoidStr.mul_assoc]; congr 1
      rw [<- MonoidStr.mul_assoc (evalMunn x) (evalMunn x).inv,
        <- MonoidStr.mul_assoc (MonoidStr.mul (evalMunn x) (evalMunn x).inv), munn_mul_inv_mul (evalMunn x)]
    | idemComm p x y q =>
      simp only [evalMunn_append, evalMunn_wordInv]
      have hid : forall t : MunnTree A,
          MonoidStr.mul (MonoidStr.mul t t.inv) (MonoidStr.mul t t.inv) = MonoidStr.mul t t.inv := fun t => by
        rw [<- MonoidStr.mul_assoc, munn_mul_inv_mul]
      have hc := munn_idem_comm _ _ (hid (evalMunn x)) (hid (evalMunn y))
      simp only [MonoidStr.mul_assoc]; congr 1
      have hre : forall (a b c d e : MunnTree A),
          MonoidStr.mul a (MonoidStr.mul b (MonoidStr.mul c (MonoidStr.mul d e))) =
          MonoidStr.mul (MonoidStr.mul (MonoidStr.mul a b) (MonoidStr.mul c d)) e := fun a b c d e => by
        simp only [MonoidStr.mul_assoc]
      rw [hre, hc, <- hre]
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rcases hs with hf | hb
    . exact ih.trans (hstep _ _ hf)
    . exact ih.trans (hstep _ _ hb).symm

/-- Canonical idempotent product for a list of prefix vertices. -/
def idemProd {A : Type} : List (List (SignedLetter A)) -> List (SignedLetter A)
  | [] => []
  | v :: vs => v ++ wordInv v ++ idemProd vs

/-- Canonical Scheiblich normal-form word representing a Munn bi-rooted tree `T`. -/
def munnToWord {A : Type} [FinAlpha A] [DecidableEq A] (T : MunnTree A) : List (SignedLetter A) :=
  idemProd T.verts ++ T.fin

private theorem fimConv_idem_idem {A : Type} (u : List (SignedLetter A)) :
    FIMConv (u ++ wordInv u ++ u ++ wordInv u) (u ++ wordInv u) := by
  simpa only [List.nil_append, List.append_assoc] using
    Conv.of_red (FIMStep.pseudoInv ([] : List (SignedLetter A)) u (wordInv u))

private theorem fimConv_idem_comm {A : Type} (x y : List (SignedLetter A)) :
    FIMConv (x ++ wordInv x ++ y ++ wordInv y) (y ++ wordInv y ++ x ++ wordInv x) := by
  simpa only [List.nil_append, List.append_nil, List.append_assoc] using
    Conv.of_red (FIMStep.idemComm [] x y [])

private theorem fimConv_idemProd_comm {A : Type} (u : List (SignedLetter A))
    (vs : List (List (SignedLetter A))) :
    FIMConv (idemProd vs ++ u ++ wordInv u) (u ++ wordInv u ++ idemProd vs) := by
  induction vs with
  | nil => simp [idemProd]; exact Conv.refl _
  | cons v vs ih =>
    simp only [idemProd]
    have h1 : FIMConv (v ++ wordInv v ++ idemProd vs ++ u ++ wordInv u)
        (v ++ wordInv v ++ (u ++ wordInv u ++ idemProd vs)) := by
      simpa only [List.append_assoc] using fimConv_context_left (v ++ wordInv v) ih
    have h2 : FIMConv (v ++ wordInv v ++ (u ++ wordInv u ++ idemProd vs))
        (u ++ wordInv u ++ v ++ wordInv v ++ idemProd vs) := by
      simpa only [List.append_assoc] using fimConv_context_right (idemProd vs) (fimConv_idem_comm v u)
    simpa only [List.append_assoc] using Conv.trans h1 h2

private theorem fimConv_idemProd_insert {A : Type} [FinAlpha A] [DecidableEq A]
    (u : List (SignedLetter A)) (vs : List (List (SignedLetter A))) :
    FIMConv (u ++ wordInv u ++ idemProd vs) (idemProd (fgInsertSorted u vs)) := by
  induction vs with
  | nil => simp [fgInsertSorted, idemProd]; exact Conv.refl _
  | cons v vs ih =>
    simp only [fgInsertSorted]
    by_cases huv : u = v
    . subst huv; simp only [ite_true, idemProd]
      simpa only [List.append_assoc] using fimConv_context_right (idemProd vs) (fimConv_idem_idem u)
    . by_cases hlt : fgWordLt u v = true
      . simp only [huv, ite_false, hlt, ite_true, idemProd]
        simpa only [List.append_assoc] using Conv.refl _
      . simp only [huv, ite_false, hlt, Bool.false_eq_true, ite_false, idemProd]
        have h1 : FIMConv ((u ++ wordInv u) ++ (v ++ wordInv v ++ idemProd vs))
            ((v ++ wordInv v) ++ (u ++ wordInv u ++ idemProd vs)) := by
          simpa only [List.append_assoc] using fimConv_context_right (idemProd vs) (fimConv_idem_comm u v)
        simpa only [List.append_assoc] using Conv.trans h1 (fimConv_context_left (v ++ wordInv v) ih)

private theorem fimConv_idemProd_mem {A : Type} {u : List (SignedLetter A)}
    {vs : List (List (SignedLetter A))} (hm : Membership.mem vs u) :
    FIMConv (u ++ wordInv u ++ idemProd vs) (idemProd vs) := by
  induction vs with
  | nil => cases hm
  | cons v vs ih =>
    simp only [idemProd]
    rcases List.mem_cons.mp hm with rfl | htl
    . simpa only [List.append_assoc] using fimConv_context_right (idemProd vs) (fimConv_idem_idem u)
    . have h1 : FIMConv ((u ++ wordInv u) ++ (v ++ wordInv v ++ idemProd vs))
          ((v ++ wordInv v) ++ (u ++ wordInv u ++ idemProd vs)) := by
        simpa only [List.append_assoc] using fimConv_context_right (idemProd vs) (fimConv_idem_comm u v)
      . have h1 : FIMConv ((u ++ wordInv u) ++ (v ++ wordInv v ++ idemProd vs))
            ((v ++ wordInv v) ++ (u ++ wordInv u ++ idemProd vs)) := by
          simpa only [List.append_assoc] using fimConv_context_right (idemProd vs) (fimConv_idem_comm u v)
        simpa only [List.append_assoc] using Conv.trans h1 (fimConv_context_left (v ++ wordInv v) (ih htl))

private theorem fimConv_cancel_step {A : Type} (r : List (SignedLetter A)) (a : SignedLetter A) :
    FIMConv ((r ++ [a]) ++ [a.inv]) (((r ++ [a]) ++ wordInv (r ++ [a])) ++ r) := by
  have h1 : FIMConv (r ++ [a, a.inv]) ((r ++ wordInv r ++ r) ++ [a, a.inv]) := by
    simpa only [List.nil_append, List.append_assoc] using
      Conv.symm (Conv.of_red (FIMStep.pseudoInv [] r [a, a.inv]))
  have h2 : FIMConv ((r ++ wordInv r ++ r) ++ [a, a.inv])
      (r ++ ([a] ++ wordInv [a]) ++ (wordInv r ++ r)) := by
    have hc := Conv.of_red (FIMStep.idemComm r (wordInv r) [a] [])
    rw [wordInv_wordInv] at hc
    simpa only [wordInv, List.nil_append, List.append_nil, List.singleton_append, List.append_assoc] using hc
  have h3 : (r ++ [a]) ++ [a.inv] = r ++ [a, a.inv] := by simp
  have h4 : ((r ++ [a]) ++ wordInv (r ++ [a])) ++ r = r ++ ([a] ++ wordInv [a]) ++ (wordInv r ++ r) := by
    rw [wordInv_append, wordInv, wordInv, List.nil_append, List.singleton_append]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [h3, h4]; exact Conv.trans h1 h2

private theorem list_snoc_ind {alpha : Type} (P : List alpha -> Prop)
    (hnil : P []) (hsnoc : forall u a, P u -> P (u ++ [a])) (w : List alpha) : P w := by
  have hrev : forall (r : List alpha), P r.reverse := by
    intro r; induction r with
    | nil => exact hnil
    | cons a rs ih => rw [List.reverse_cons]; exact hsnoc rs.reverse a ih
  simpa only [List.reverse_reverse] using hrev w.reverse

private theorem fgReduce_snoc_cases {A : Type} [DecidableEq A]
    (r : List (SignedLetter A)) (hr : IsReducedFG r) (a : SignedLetter A) :
    (IsReducedFG (r ++ [a]) /\ fgMul r [a] = r ++ [a]) \/
    (Exists fun r' => r = r' ++ [a.inv] /\ fgMul r [a] = r') := by
  cases list_snoc_cases r with
  | inl hnil => subst hnil; exact Or.inl (And.intro trivial (fgMul_nil_left trivial))
  | inr hsn =>
    match hsn with
    | Exists.intro r' (Exists.intro b hrb) =>
      by_cases hba : b = a.inv
      . refine Or.inr (Exists.intro r' (And.intro (by rw [hrb, hba]) ?_))
        have hred : FGRed (r ++ [a]) r' := by
          rw [hrb, hba, List.append_assoc]
          simpa only [List.cons_append, List.nil_append, List.append_nil, SignedLetter.inv_inv] using
            FGRed.cancel r' a.inv []
        have hr' : IsReducedFG r' := isReducedFG_of_append_left (by rw [<- hrb]; exact hr)
        exact (fgReduce_eq_of_conv (Conv.of_red hred)).trans (fgReduce_of_isReduced hr')
      . have hred : IsReducedFG (r ++ [a]) := by
          refine isReducedFG_append hr trivial (fun u0 a0 b0 v0 hu0 hv0 => ?_)
          injection hv0 with hb0 _; subst hb0
          have hrev := congrArg List.reverse (hrb.symm.trans hu0)
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons_append] at hrev
          injection hrev with ha0 _; rw [<- ha0]; intro heq
          have heq' : a.inv = b := by
            have h2 := congrArg SignedLetter.inv heq; rwa [SignedLetter.inv_inv] at h2
          exact hba heq'.symm
        exact Or.inl (And.intro hred (fgReduce_of_isReduced hred))

/-- Every word `w` is `FIMConv`-convertible to `munnToWord (evalMunn w)`. -/
theorem fimConv_to_munnToWord {A : Type} [FinAlpha A] [DecidableEq A]
    (w : List (SignedLetter A)) : FIMConv w (munnToWord (evalMunn w)) := by
  refine list_snoc_ind (fun u => FIMConv u (munnToWord (evalMunn u))) (Conv.refl []) (fun u a ih => ?_) w
  have ha : evalMunn [a] = munnGen a := by simp [evalMunn, evalWord, MonoidStr.mul_one]
  rw [evalMunn_append, ha]
  let T := evalMunn u
  have hih : FIMConv (u ++ [a]) (idemProd T.verts ++ (T.fin ++ [a])) := by
    simpa only [munnToWord, List.append_assoc] using fimConv_append ih (Conv.refl [a])
  match fgReduce_snoc_cases T.fin (T.reduced _ T.fin_mem) a with
  | Or.inl (And.intro _ hmul) =>
    have hverts : (MonoidStr.mul T (munnGen a)).verts = fgInsertSorted (T.fin ++ [a]) T.verts := by
      refine fgSorted_ext (MonoidStr.mul T (munnGen a)).sorted (fgInsertSorted_pairwise _ T.sorted) (fun z => ?_)
      change Membership.mem (MunnTree.mul T (munnGen a)).verts z <-> _
      rw [MunnTree.mem_mul_verts, mem_fgInsertSorted]
      simp only [munnGen, List.mem_cons, List.not_mem_nil, or_false]
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      . match h with
        | Or.inl h => exact Or.inr h
        | Or.inr (Exists.intro _ (And.intro (Or.inl heq1) heq2)) =>
          subst heq1; subst heq2; rw [fgMul_nil_right (T.reduced _ T.fin_mem)]; exact Or.inr T.fin_mem
        | Or.inr (Exists.intro _ (And.intro (Or.inr heq1) heq2)) =>
          subst heq1; subst heq2; rw [hmul]; exact Or.inl rfl
      . rcases h with rfl | h
        . exact Or.inr (Exists.intro [a] (And.intro (Or.inr rfl) hmul))
        . exact Or.inl h
    have hfin : (MonoidStr.mul T (munnGen a)).fin = T.fin ++ [a] := hmul
    have hps : FIMConv (T.fin ++ [a]) (((T.fin ++ [a]) ++ wordInv (T.fin ++ [a])) ++ (T.fin ++ [a])) := by
      simpa only [List.nil_append, List.append_nil, List.append_assoc] using
        Conv.symm (Conv.of_red (FIMStep.pseudoInv [] (T.fin ++ [a]) []))
    have hstep1 := Conv.trans hih (fimConv_append (Conv.refl (idemProd T.verts)) hps)
    have hstep2 : FIMConv (idemProd T.verts ++ ((T.fin ++ [a]) ++ wordInv (T.fin ++ [a]) ++ (T.fin ++ [a])))
        (idemProd (fgInsertSorted (T.fin ++ [a]) T.verts) ++ (T.fin ++ [a])) := by
      simpa only [List.append_assoc] using fimConv_append
        (Conv.trans (fimConv_idemProd_comm (T.fin ++ [a]) T.verts) (fimConv_idemProd_insert (T.fin ++ [a]) T.verts))
        (Conv.refl (T.fin ++ [a]))
    dsimp only [munnToWord]; rw [hverts, hfin]; exact Conv.trans hstep1 hstep2
  | Or.inr (Exists.intro r' (And.intro hr' hmul)) =>
    have hverts : (MonoidStr.mul T (munnGen a)).verts = T.verts := by
      refine fgSorted_ext (MonoidStr.mul T (munnGen a)).sorted T.sorted (fun z => ?_)
      change Membership.mem (MunnTree.mul T (munnGen a)).verts z <-> Membership.mem T.verts z
      rw [MunnTree.mem_mul_verts]; simp only [munnGen, List.mem_cons, List.not_mem_nil, or_false]
      refine Iff.intro (fun h => ?_) (fun h => Or.inl h)
      match h with
      | Or.inl h => exact h
      | Or.inr (Exists.intro _ (And.intro (Or.inl heq1) heq2)) =>
        subst heq1; subst heq2; rw [fgMul_nil_right (T.reduced _ T.fin_mem)]; exact T.fin_mem
      | Or.inr (Exists.intro _ (And.intro (Or.inr heq1) heq2)) =>
        subst heq1; subst heq2; rw [hmul]
        exact T.pref_closed r' [a.inv] (by rw [<- hr']; exact T.fin_mem)
    have hfin : (MonoidStr.mul T (munnGen a)).fin = r' := hmul
    have hcan : FIMConv (T.fin ++ [a]) ((T.fin ++ wordInv T.fin) ++ r') := by
      rw [hr']; simpa only [SignedLetter.inv_inv] using fimConv_cancel_step r' a.inv
    have hstep1 := Conv.trans hih (fimConv_append (Conv.refl (idemProd T.verts)) hcan)
    have hstep2 : FIMConv (idemProd T.verts ++ ((T.fin ++ wordInv T.fin) ++ r')) (idemProd T.verts ++ r') := by
      simpa only [List.append_assoc] using fimConv_append
        (Conv.trans (fimConv_idemProd_comm T.fin T.verts) (fimConv_idemProd_mem T.fin_mem)) (Conv.refl r')
    dsimp only [munnToWord]; rw [hverts, hfin]; exact Conv.trans hstep1 hstep2

private theorem evalMunn_reduced_verts {A : Type} [FinAlpha A] [DecidableEq A]
    {v : List (SignedLetter A)} (hv : IsReducedFG v) :
    (evalMunn v).fin = v /\
    (forall u, Membership.mem (evalMunn v).verts u <-> Exists fun q => u ++ q = v) := by
  refine list_snoc_ind (fun w => IsReducedFG w ->
      (evalMunn w).fin = w /\
      (forall u, Membership.mem (evalMunn w).verts u <-> Exists fun q => u ++ q = w))
    (fun _ => And.intro rfl (fun u => by
      change Membership.mem (MunnTree.one (A := A)).verts u <-> _
      simp only [MunnTree.one, List.mem_singleton]
      exact Iff.intro (fun h => Exists.intro [] (by rw [h]; rfl))
        (fun h => by cases h with | intro q hq => cases u <;> cases hq; rfl)))
    (fun w a ih hwa => by
      have hw := isReducedFG_of_append_left hwa
      have ihw := ih hw
      have ha : evalMunn [a] = munnGen a := by simp [evalMunn, evalWord, MonoidStr.mul_one]
      rw [evalMunn_append, ha]
      have hfin : (MonoidStr.mul (evalMunn w) (munnGen a)).fin = w ++ [a] := by
        change fgMul (evalMunn w).fin [a] = w ++ [a]
        rw [ihw.1]
        exact fgReduce_of_isReduced hwa
      refine And.intro hfin (fun u => ?_)
      change Membership.mem (MunnTree.mul (evalMunn w) (munnGen a)).verts u <-> _
      rw [MunnTree.mem_mul_verts, ihw.1, ihw.2 u]
      simp only [munnGen, List.mem_cons, List.not_mem_nil, or_false]
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      . match h with
        | Or.inl (Exists.intro q heq) => subst heq; exact Exists.intro (q ++ [a]) (by simp)
        | Or.inr (Exists.intro _ (And.intro (Or.inl heq1) heq2)) =>
          subst heq1; subst heq2; rw [fgMul_nil_right hw]; exact Exists.intro [a] rfl
        | Or.inr (Exists.intro _ (And.intro (Or.inr heq1) heq2)) =>
          subst heq1; subst heq2
          dsimp only [fgMul]; rw [fgReduce_of_isReduced hwa]; exact Exists.intro [] (List.append_nil _)
      . match h with
        | Exists.intro q hq =>
          match append_prefix_case u q w [a] hq with
          | Or.inl (Exists.intro rem hrem) => exact Or.inl (Exists.intro rem hrem)
          | Or.inr (Exists.intro rem hrem) =>
            have hremq : rem ++ q = [a] :=
              List.append_cancel_left (by rw [<- List.append_assoc, hrem]; exact hq)
            cases rem with
            | nil =>
              rw [List.append_nil] at hrem
              exact Or.inr (Exists.intro [] (And.intro (Or.inl rfl) (by rw [<- hrem]; exact fgMul_nil_right hw)))
            | cons b bs =>
              simp only [List.cons_append] at hremq
              injection hremq with hba hnil
              have hbs : bs = [] := by cases bs <;> cases hnil; rfl
              subst hbs
              exact Or.inr (Exists.intro [b] (And.intro (by rw [hba]; exact Or.inr rfl)
                (by rw [<- hrem, hba]; dsimp only [fgMul]; exact fgReduce_of_isReduced hwa)))
      ) v hv

private theorem evalMunn_idemProd {A : Type} [FinAlpha A] [DecidableEq A]
    (vs : List (List (SignedLetter A))) (hred : forall v, Membership.mem vs v -> IsReducedFG v) :
    (evalMunn (idemProd vs)).fin = [] /\
    (forall u, Membership.mem (evalMunn (idemProd vs)).verts u <->
      u = [] \/ Exists fun v => Membership.mem vs v /\ Exists fun q => u ++ q = v) := by
  induction vs with
  | nil =>
    refine And.intro rfl (fun u => ?_)
    change Membership.mem (MunnTree.one (A := A)).verts u <-> _
    simp only [MunnTree.one, List.mem_singleton, List.not_mem_nil, false_and, exists_false, or_false]
  | cons v vs ih =>
    have hv := hred v (List.Mem.head _)
    have ihs := ih (fun w hw => hred w (List.Mem.tail _ hw))
    have hev := evalMunn_reduced_verts hv
    have hidv : (evalMunn (v ++ wordInv v)).fin = [] /\
        (forall u, Membership.mem (evalMunn (v ++ wordInv v)).verts u <-> Exists fun q => u ++ q = v) := by
      rw [evalMunn_append, evalMunn_wordInv]
      have hfin : (MonoidStr.mul (evalMunn v) (evalMunn v).inv).fin = [] := by
        change fgMul (evalMunn v).fin (wordInv (evalMunn v).fin) = []
        exact fgMul_inv_right _
      refine And.intro hfin (fun u => ?_)
      change Membership.mem (MunnTree.mul (evalMunn v) (evalMunn v).inv).verts u <-> _
      rw [MunnTree.mem_mul_verts, hev.2 u]
      refine Iff.intro (fun h => ?_) (fun h => Or.inl h)
      match h with
      | Or.inl h => exact h
      | Or.inr (Exists.intro z (And.intro hz heq)) =>
        subst heq
        rw [MunnTree.mem_inv_verts] at hz
        match hz with
        | Exists.intro w (And.intro hw heq2) =>
          subst heq2
          have hinv : (evalMunn v).fin = v := hev.1
          rw [hinv]
          have hwred : IsReducedFG w := by
            match (hev.2 w).mp hw with
            | Exists.intro q hq => exact isReducedFG_of_append_left (v := q) (by rw [hq]; exact hv)
          rw [fgMul_cancel_right_inv v hwred]
          exact (hev.2 w).mp hw
    have happ : idemProd (v :: vs) = (v ++ wordInv v) ++ idemProd vs := by simp [idemProd]
    rw [happ, evalMunn_append]
    have hfin : (MonoidStr.mul (evalMunn (v ++ wordInv v)) (evalMunn (idemProd vs))).fin = [] := by
      change fgMul (evalMunn (v ++ wordInv v)).fin (evalMunn (idemProd vs)).fin = []
      rw [hidv.1, ihs.1]; rfl
    refine And.intro hfin (fun u => ?_)
    change Membership.mem (MunnTree.mul (evalMunn (v ++ wordInv v)) (evalMunn (idemProd vs))).verts u <-> _
    rw [MunnTree.mem_mul_verts, hidv.1, hidv.2 u]
    simp only [ihs.2]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Or.inl (Exists.intro q hq) =>
        exact Or.inr (Exists.intro v (And.intro (List.Mem.head _) (Exists.intro q hq)))
      | Or.inr (Exists.intro z (And.intro hz heq)) =>
        subst heq
        have hzred : IsReducedFG z := by
          match hz with
          | Or.inl heq2 => subst heq2; trivial
          | Or.inr (Exists.intro w (And.intro hw (Exists.intro q hq))) =>
            exact isReducedFG_of_append_left (v := q) (by rw [hq]; exact hred w (List.Mem.tail _ hw))
        rw [fgMul_nil_left hzred]
        match hz with
        | Or.inl heq2 => subst heq2; exact Or.inl rfl
        | Or.inr (Exists.intro w (And.intro hw (Exists.intro q hq))) =>
          exact Or.inr (Exists.intro w (And.intro (List.Mem.tail _ hw) (Exists.intro q hq)))
    . match h with
      | Or.inl heq =>
        subst heq; exact Or.inr (Exists.intro [] (And.intro (Or.inl rfl) (fgMul_nil_left trivial)))
      | Or.inr (Exists.intro w (And.intro hw (Exists.intro q hq))) =>
        rcases List.mem_cons.mp hw with rfl | htl
        . exact Or.inl (Exists.intro q hq)
        . have hured : IsReducedFG u :=
            isReducedFG_of_append_left (v := q) (by rw [hq]; exact hred w (List.Mem.tail _ htl))
          exact Or.inr (Exists.intro u
            (And.intro (Or.inr (Exists.intro w (And.intro htl (Exists.intro q hq))))
              (fgMul_nil_left hured)))

/-- Evaluating `munnToWord T` recovers `T` identically (`evalMunn (munnToWord T) = T`). -/
theorem evalMunn_munnToWord {A : Type} [FinAlpha A] [DecidableEq A] (T : MunnTree A) :
    evalMunn (munnToWord T) = T := by
  have hid := evalMunn_idemProd T.verts T.reduced
  have hfin := evalMunn_reduced_verts (T.reduced _ T.fin_mem)
  dsimp only [munnToWord]
  rw [evalMunn_append]
  refine MunnTree.ext (fun u => ?_) ?_
  . change Membership.mem (MunnTree.mul (evalMunn (idemProd T.verts)) (evalMunn T.fin)).verts u <->
      Membership.mem T.verts u
    rw [MunnTree.mem_mul_verts, hid.1, hid.2 u]
    simp only [hfin.2]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Or.inl (Or.inl heq) => subst heq; exact T.has_nil
      | Or.inl (Or.inr (Exists.intro _ (And.intro hv (Exists.intro q hq)))) =>
        exact T.pref_closed u q (by rw [hq]; exact hv)
      | Or.inr (Exists.intro z (And.intro (Exists.intro q hq) heq)) =>
        subst heq
        have hzred : IsReducedFG z := isReducedFG_of_append_left (by rw [hq]; exact T.reduced _ T.fin_mem)
        rw [fgMul_nil_left hzred]
        exact T.pref_closed z q (by rw [hq]; exact T.fin_mem)
    . refine Or.inl (Or.inr (Exists.intro u (And.intro h (Exists.intro [] (List.append_nil u)))))
  . change fgMul (evalMunn (idemProd T.verts)).fin (evalMunn T.fin).fin = T.fin
    rw [hid.1, hfin.1]
    exact fgMul_nil_left (T.reduced _ T.fin_mem)

/-- Completeness of `evalMunn` for `FIMConv`: words with equal Munn trees are `FIMConv`-equivalent. -/
theorem fimConv_iff_evalMunn_eq {A : Type} [FinAlpha A] [DecidableEq A]
    (u v : List (SignedLetter A)) : FIMConv u v <-> evalMunn u = evalMunn v := by
  refine Iff.intro fimConv_sound (fun heq => ?_)
  have hu := fimConv_to_munnToWord u; have hv := fimConv_to_munnToWord v
  rw [heq] at hu; exact Conv.trans hu (Conv.symm hv)

/-- Free inverse monoid `FIM(A)` (`Definition 20`) as the `Huet80.Conv FIMStep` quotient of `(A union A^-1)*`. -/
abbrev FIM (A : Type) : Type := Quot (FIMConv (A := A))

/-- Canonical projection from `(A union A^-1)*` into `FIM A`. -/
abbrev FIM.mk {A : Type} (w : List (SignedLetter A)) : FIM A := Quot.mk (FIMConv (A := A)) w

/-- `MonoidStr` instance on `FIM A`. -/
instance {A : Type} : MonoidStr (FIM A) where
  one := FIM.mk []
  mul := Quot.lift (fun u => Quot.lift (fun v => FIM.mk (u ++ v))
      (fun _ _ hb => Quot.sound (fimConv_context_left u hb)))
    (fun _ _ ha => funext (fun y => by
      induction y using Quot.ind with | _ v => exact Quot.sound (fimConv_context_right v ha)))
  mul_assoc a b c := by
    induction a using Quot.ind with | _ u =>
    induction b using Quot.ind with | _ v =>
    induction c using Quot.ind with | _ w =>
    exact Quot.sound (by rw [List.append_assoc]; exact Conv.refl _)
  one_mul a := by induction a using Quot.ind with | _ u => exact Quot.sound (Conv.refl _)
  mul_one a := by
    induction a using Quot.ind with | _ u => exact Quot.sound (by rw [List.append_nil]; exact Conv.refl _)

/-- Forward monoid morphism `FIM A -> MunnTree A` (`Definition 20` / Munn 1974). -/
def fimToMunn {A : Type} [FinAlpha A] [DecidableEq A] : MonoidMorphism (FIM A) (MunnTree A) where
  toFun := Quot.lift evalMunn (fun _ _ h => fimConv_sound h)
  map_one := rfl
  map_mul a b := by
    induction a using Quot.ind with | _ u => induction b using Quot.ind with | _ v => exact evalMunn_append u v

/-- Inverse monoid morphism `MunnTree A -> FIM A`. -/
def munnToFim {A : Type} [FinAlpha A] [DecidableEq A] : MonoidMorphism (MunnTree A) (FIM A) where
  toFun T := FIM.mk (munnToWord T)
  map_one := Quot.sound (Conv.symm (fimConv_to_munnToWord []))
  map_mul T1 T2 := Quot.sound ((fimConv_iff_evalMunn_eq _ _).mpr (by
    rw [evalMunn_append, evalMunn_munnToWord, evalMunn_munnToWord, evalMunn_munnToWord]))

/-- Left inverse `fimToMunn (munnToFim T) = T`. -/
theorem fimToMunn_munnToFim {A : Type} [FinAlpha A] [DecidableEq A] (T : MunnTree A) :
    fimToMunn.toFun (munnToFim.toFun T) = T := evalMunn_munnToWord T

/-- Right inverse `munnToFim (fimToMunn x) = x` (`FIM A ~= MunnTree A` isomorphism). -/
theorem munnToFim_fimToMunn {A : Type} [FinAlpha A] [DecidableEq A] (x : FIM A) :
    munnToFim.toFun (fimToMunn.toFun x) = x := by
  induction x using Quot.ind with | _ w => exact Quot.sound (Conv.symm (fimConv_to_munnToWord w))

/-- Decidable Boolean word-problem solver for `FIMConv` (`Definition 20`). -/
def decideFIMConv {A : Type} [FinAlpha A] [DecidableEq A] (u v : List (SignedLetter A)) : Bool :=
  decide (evalMunn u = evalMunn v)

/-- `decideFIMConv u v = true` iff `FIMConv u v` (`Huet80.Conv FIMStep u v`). -/
theorem decideFIMConv_eq_true_iff {A : Type} [FinAlpha A] [DecidableEq A] (u v : List (SignedLetter A)) :
    decideFIMConv u v = true <-> FIMConv u v := by
  unfold decideFIMConv; rw [decide_eq_true_iff]; exact (fimConv_iff_evalMunn_eq u v).symm

/-! ## Section 3: Finite Prefix Bound (`<= |V| * 2^|V|`) and `Proposition 21` -/

private def isSortedFGBool {A : Type} [FinAlpha A] [DecidableEq A] :
    List (List (SignedLetter A)) -> Bool
  | [] => true
  | u :: us => us.all (fgWordLt u) && isSortedFGBool us

private theorem isSortedFGBool_iff {A : Type} [FinAlpha A] [DecidableEq A]
    (xs : List (List (SignedLetter A))) :
    isSortedFGBool xs = true <-> xs.Pairwise (fun u v => fgWordLt u v = true) := by
  induction xs with
  | nil => exact Iff.intro (fun _ => List.Pairwise.nil) (fun _ => rfl)
  | cons u us ih =>
    simp only [isSortedFGBool, Bool.and_eq_true, List.all_eq_true, List.pairwise_cons, ih]

private def isReducedFGBool {A : Type} [DecidableEq A] : List (SignedLetter A) -> Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => !(decide (y = x.inv)) && isReducedFGBool (y :: rest)

private theorem isReducedFGBool_iff {A : Type} [DecidableEq A] (w : List (SignedLetter A)) :
    isReducedFGBool w = true <-> IsReducedFG w := by
  induction w with
  | nil => exact Iff.intro (fun _ => trivial) (fun _ => rfl)
  | cons x xs ih =>
    cases xs with
    | nil => exact Iff.intro (fun _ => trivial) (fun _ => rfl)
    | cons y ys =>
      simp only [isReducedFGBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ih]
      exact Iff.rfl

private theorem mem_listPrefixes_append {alpha : Type} (u v : List alpha) :
    Membership.mem (listPrefixes (u ++ v)) u := by
  induction u with
  | nil => cases v <;> simp [listPrefixes]
  | cons a u ih =>
    simp only [List.cons_append, listPrefixes, List.mem_cons, List.mem_map]
    exact Or.inr (Exists.intro u (And.intro ih rfl))

private def tryMakeMunnTree {A : Type} [FinAlpha A] [DecidableEq A]
    (S : List (List (SignedLetter A))) (g : List (SignedLetter A)) : Option (MunnTree A) :=
  if h1 : isSortedFGBool S = true then
    if h2 : S.all isReducedFGBool = true then
      if h3 : Membership.mem S [] then
        if h4 : S.all (fun u => (listPrefixes u).all (fun p => decide (Membership.mem S p))) = true then
          if h5 : Membership.mem S g then
            some {
              verts := S
              fin := g
              sorted := (isSortedFGBool_iff S).mp h1
              reduced u hu := (isReducedFGBool_iff u).mp (List.all_eq_true.mp h2 u hu)
              has_nil := h3
              pref_closed u v huv := by
                have hp := List.all_eq_true.mp (List.all_eq_true.mp h4 (u ++ v) huv) u
                  (mem_listPrefixes_append u v)
                exact of_decide_eq_true hp
              fin_mem := h5
            }
          else none
        else none
      else none
    else none
  else none

private theorem tryMakeMunnTree_self {A : Type} [FinAlpha A] [DecidableEq A] (T : MunnTree A) :
    tryMakeMunnTree T.verts T.fin = some T := by
  have h1 : isSortedFGBool T.verts = true := (isSortedFGBool_iff T.verts).mpr T.sorted
  have h2 : T.verts.all isReducedFGBool = true :=
    List.all_eq_true.mpr (fun u hu => (isReducedFGBool_iff u).mpr (T.reduced u hu))
  have h3 : Membership.mem T.verts [] := T.has_nil
  have h4 : T.verts.all (fun u => (listPrefixes u).all (fun p => decide (Membership.mem T.verts p))) = true := by
    refine List.all_eq_true.mpr (fun u hu => List.all_eq_true.mpr (fun p hp => ?_))
    have hsub : forall (x l : List (SignedLetter A)),
        Membership.mem (listPrefixes l) x -> Exists fun q => x ++ q = l := by
      intro x l hxl; induction l generalizing x with
      | nil => cases List.mem_singleton.mp hxl; exact Exists.intro [] rfl
      | cons a l ih =>
        rcases List.mem_cons.mp hxl with rfl | hm
        . exact Exists.intro (a :: l) rfl
        . match List.mem_map.mp hm with
          | Exists.intro y (And.intro hy heq) =>
            subst heq
            match ih y hy with
            | Exists.intro q hq => exact Exists.intro q (by simp [hq])
    match hsub p u hp with
    | Exists.intro q hq => exact decide_eq_true (T.pref_closed p q (by rw [hq]; exact hu))
  have h5 : Membership.mem T.verts T.fin := T.fin_mem
  simp only [tryMakeMunnTree, h1, h2, h3, h4, h5, dite_true]

/-- `CountableType` instance on `MunnTree A` via encoding `(verts, fin)`. -/
instance {A : Type} [FinAlpha A] [DecidableEq A] : CountableType (MunnTree A) where
  encode T :=
    letI : CountableType A := countableOfFinAlpha
    CountableType.encode (T.verts, T.fin)
  decode k :=
    letI : CountableType A := countableOfFinAlpha
    match CountableType.decode (alpha := Prod (List (List (SignedLetter A))) (List (SignedLetter A))) k with
    | some p => tryMakeMunnTree p.1 p.2
    | none => none
  decode_encode T := by
    letI : CountableType A := countableOfFinAlpha
    change (match CountableType.decode (alpha := Prod (List (List (SignedLetter A))) (List (SignedLetter A)))
        (CountableType.encode (T.verts, T.fin)) with
      | some p => tryMakeMunnTree p.1 p.2 | none => none) = some T
    rw [CountableType.decode_encode]
    exact tryMakeMunnTree_self T

/-- Enumerate all sublists of a list (`length = 2 ^ xs.length`). -/
def listSublists {alpha : Type} : List alpha -> List (List alpha)
  | [] => [[]]
  | x :: xs =>
    let rest := listSublists xs
    rest ++ rest.map (fun ys => x :: ys)

/-- Cardinality of `listSublists xs` equals `2 ^ xs.length`. -/
theorem listSublists_length {alpha : Type} (xs : List alpha) :
    (listSublists xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSublists, List.length_append, List.length_map, ih, List.length_cons,
      Nat.pow_succ, Nat.mul_two]

private theorem mem_listSublists_of_sorted_subset {A : Type} [FinAlpha A] [DecidableEq A]
    {xs ys : List (List (SignedLetter A))}
    (hx : xs.Pairwise (fun u v => fgWordLt u v = true))
    (hy : ys.Pairwise (fun u v => fgWordLt u v = true))
    (hsub : forall u, Membership.mem ys u -> Membership.mem xs u) :
    Membership.mem (listSublists xs) ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Mem.head _
    | cons y _ => exact False.elim (by cases hsub y (List.Mem.head _))
  | cons x xs ih =>
    have hpx := List.pairwise_cons.mp hx
    by_cases hxm : Membership.mem ys x
    . cases ys with
      | nil => cases hxm
      | cons y ys' =>
        have hpy := List.pairwise_cons.mp hy
        have hxy : x = y := Classical.byContradiction (fun hne => by
          have hyxs : Membership.mem xs y :=
            (List.mem_cons.mp (hsub y (List.Mem.head _))).resolve_left (fun h => hne h.symm)
          have hxy_lt := hpx.1 y hyxs
          have hxm' : Membership.mem ys' x := (List.mem_cons.mp hxm).resolve_left hne
          have hyx_lt := hpy.1 x hxm'
          exact Bool.noConfusion ((fgWordLt_irrefl x).symm.trans (fgWordLt_trans hxy_lt hyx_lt)))
        subst hxy
        have hsub' : forall u, Membership.mem ys' u -> Membership.mem xs u := fun u hu => by
          have hux : Not (u = x) := fun h => by
            subst h; exact Bool.noConfusion ((fgWordLt_irrefl u).symm.trans (hpy.1 u hu))
          exact (List.mem_cons.mp (hsub u (List.Mem.tail _ hu))).resolve_left hux
        exact List.mem_append_right _ (List.mem_map.mpr (Exists.intro ys' (And.intro (ih hpx.2 hpy.2 hsub') rfl)))
    . have hsub' : forall u, Membership.mem ys u -> Membership.mem xs u := fun u hu =>
        (List.mem_cons.mp (hsub u hu)).resolve_left (fun h => hxm (by rw [<- h]; exact hu))
      exact List.mem_append_left _ (ih hpx.2 hy hsub')

/-- Enumerate all Munn subtrees sharing the initial root (`<= |V| * 2^|V|`). -/
def munnPrefixes {A : Type} [FinAlpha A] [DecidableEq A] (T : MunnTree A) : List (MunnTree A) :=
  T.verts.flatMap (fun g => (listSublists T.verts).filterMap (fun S => tryMakeMunnTree S g))

private theorem length_filterMap_le {alpha beta : Type} (f : alpha -> Option beta) (xs : List alpha) :
    (xs.filterMap f).length <= xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.filterMap]
    cases f x with
    | none => exact Nat.le_trans ih (Nat.le_succ _)
    | some _ => simp only [List.length_cons]; exact Nat.succ_le_succ ih

private theorem length_flatMap_le {alpha beta : Type} (f : alpha -> List beta) (xs : List alpha)
    (k : Nat) (hk : forall a, (f a).length <= k) : (xs.flatMap f).length <= xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (xs.length * k) k]
    exact Nat.add_le_add (hk x) ih

/-- Explicit prefix bound (`Proposition 21`): `(munnPrefixes T).length <= |T.verts| * 2^|T.verts|`. -/
theorem munnPrefixes_length_le {A : Type} [FinAlpha A] [DecidableEq A] (T : MunnTree A) :
    (munnPrefixes T).length <= T.verts.length * 2 ^ T.verts.length := by
  dsimp only [munnPrefixes]
  refine length_flatMap_le _ T.verts (2 ^ T.verts.length) (fun g => ?_)
  exact Nat.le_trans (length_filterMap_le _ _) (Nat.le_of_eq (listSublists_length T.verts))

/-- Every left divisor `P` of `T` (`P * P' = T`) is contained in `munnPrefixes T`. -/
theorem mem_munnPrefixes_of_mul {A : Type} [FinAlpha A] [DecidableEq A]
    (T P P' : MunnTree A) (h : MonoidStr.mul P P' = T) :
    Membership.mem (munnPrefixes T) P := by
  have hsub : forall u, Membership.mem P.verts u -> Membership.mem T.verts u := fun u hu => by
    rw [<- h]
    exact (MunnTree.mem_mul_verts P P' u).mpr (Or.inl hu)
  have hfin : Membership.mem T.verts P.fin := hsub P.fin P.fin_mem
  have hsublist : Membership.mem (listSublists T.verts) P.verts :=
    mem_listSublists_of_sorted_subset T.sorted P.sorted hsub
  refine List.mem_flatMap.mpr (Exists.intro P.fin (And.intro hfin ?_))
  exact List.mem_filterMap.mpr (Exists.intro P.verts (And.intro hsublist (tryMakeMunnTree_self P)))

/-- Effective finite-prefix witness for `MunnTree A`. -/
def munn_effectivePrefixes {A : Type} [FinAlpha A] [DecidableEq A] : EffectivePrefixes (MunnTree A) where
  prefixesOf := munnPrefixes
  mem_prefixesOf := mem_munnPrefixes_of_mul

/-- Finite-prefix property (`Lemma 2`) for `MunnTree A`. -/
theorem munn_finitePrefixes {A : Type} [FinAlpha A] [DecidableEq A] : FinitePrefixes (MunnTree A) :=
  fun T => Exists.intro (munnPrefixes T)
    (fun P h => by cases h with | intro P' hP => exact mem_munnPrefixes_of_mul T P P' hP)

/-- Effective pre-rationality for `MunnTree A` via `prefixDFA`. -/
def munn_effectivePreRational {A : Type} [FinAlpha A] [DecidableEq A] :
    EffectivePreRational (MunnTree A) :=
  lemma2_effectivePrefixes_effectivePreRational munn_effectivePrefixes

/-- **Proposition 21 (Baudru et al. 2022):** Every finitely generated Munn tree monoid
`MunnTree A` is pre-rational. -/
theorem proposition21_munn_preRational {A : Type} [FinAlpha A] [DecidableEq A] :
    PreRationalMonoid (MunnTree A) :=
  lemma2_finitePrefixes_preRational munn_finitePrefixes

/-- **Proposition 21 (Quotient Form):** Every finitely generated free inverse monoid `FIM A`
is pre-rational (`PreRationalMonoid (FIM A)`). -/
theorem proposition21_fim_preRational {A : Type} [FinAlpha A] [DecidableEq A] :
    PreRationalMonoid (FIM A) := by
  intro B _ _ mu x
  let mu' : MonoidMorphism (List B) (MunnTree A) :=
    { toFun := fun w => fimToMunn.toFun (mu.toFun w)
      map_one := by rw [mu.map_one, fimToMunn.map_one]
      map_mul := fun u v => by rw [mu.map_mul, fimToMunn.map_mul] }
  match proposition21_munn_preRational B mu' (fimToMunn.toFun x) with
  | Exists.intro d hd =>
    refine Exists.intro d (fun w => Iff.trans (Iff.intro (fun h => congrArg fimToMunn.toFun h) (fun h => ?_)) (hd w))
    have h1 := congrArg munnToFim.toFun h
    rwa [munnToFim_fimToMunn, munnToFim_fimToMunn] at h1

/-! ## Section 4: Two-Way Automata (`Section 7`), `Figure 1`, and Binary Fractions -/

/-- Two-way input alphabet over `A`: left endmarker `bmark`, right endmarker `emark`, and `letter a`. -/
inductive TwoWayAlpha (A : Type) : Type
  | bmark : TwoWayAlpha A
  | emark : TwoWayAlpha A
  | letter : A -> TwoWayAlpha A
  deriving DecidableEq

/-- `FinAlpha` instance for `TwoWayAlpha A`. -/
instance {A : Type} [FinAlpha A] : FinAlpha (TwoWayAlpha A) where
  univ := TwoWayAlpha.bmark :: TwoWayAlpha.emark :: (FinAlpha.univ : List A).map TwoWayAlpha.letter
  mem_univ x := by
    cases x with
    | bmark => exact List.Mem.head _
    | emark => exact List.Mem.tail _ (List.Mem.head _)
    | letter a =>
      exact List.Mem.tail _ (List.Mem.tail _
        (List.mem_map.mpr (Exists.intro a (And.intro (FinAlpha.mem_univ a) rfl))))
  nodup_univ := by
    refine List.nodup_cons.mpr (And.intro (fun h => ?_) (List.nodup_cons.mpr (And.intro (fun h => ?_)
      (nodup_map_signed (fun _ _ h => by injection h) FinAlpha.nodup_univ))))
    . rcases List.mem_cons.mp h with h1 | h2
      . cases h1
      . match List.mem_map.mp h2 with
        | Exists.intro _ (And.intro _ h3) => cases h3
    . match List.mem_map.mp h with
      | Exists.intro _ (And.intro _ h3) => cases h3

/-- `CountableType` instance for `TwoWayAlpha A`. -/
instance {A : Type} [CountableType A] : CountableType (TwoWayAlpha A) where
  encode
    | .bmark => 0
    | .emark => 1
    | .letter a => CountableType.encode a + 2
  decode
    | 0 => some .bmark
    | 1 => some .emark
    | k + 2 => (CountableType.decode k).map .letter
  decode_encode x := by
    cases x with
    | bmark => rfl
    | emark => rfl
    | letter a => simp [CountableType.decode_encode]

/-- Positive word embedding `a_1 ... a_n -> MunnTree B` for forward-only generator lists. -/
def posWordMunn {B : Type} [FinAlpha B] [DecidableEq B] (u : List B) : MunnTree B :=
  evalMunn (u.map SignedLetter.pos)

private theorem isReducedFG_map_pos {B : Type} [DecidableEq B] (u : List B) :
    IsReducedFG (u.map SignedLetter.pos) := by
  induction u with
  | nil => trivial
  | cons a us ih =>
    cases us with
    | nil => trivial
    | cons b bs =>
      refine And.intro (fun h => by cases h) ih

/-- Final reduced vertex of `posWordMunn u` is identically `u.map SignedLetter.pos`. -/
theorem posWordMunn_fin {B : Type} [FinAlpha B] [DecidableEq B] (u : List B) :
    (posWordMunn u).fin = u.map SignedLetter.pos := by
  dsimp only [posWordMunn]
  rw [evalMunn_fin]
  exact fgReduce_of_isReduced (isReducedFG_map_pos u)

private theorem list_map_inj {alpha beta : Type} {f : alpha -> beta}
    (hf : forall x y, f x = f y -> x = y) {u1 u2 : List alpha}
    (h : u1.map f = u2.map f) : u1 = u2 := by
  induction u1 generalizing u2 with
  | nil => cases u2 <;> simp_all
  | cons a u1s ih =>
    cases u2 with
    | nil => cases h
    | cons b u2s =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf a b h.1, ih h.2]

/-- Positive word embedding `posWordMunn` is injective. -/
theorem posWordMunn_inj {B : Type} [FinAlpha B] [DecidableEq B] {u1 u2 : List B}
    (h : posWordMunn u1 = posWordMunn u2) : u1 = u2 := by
  have hf := congrArg MunnTree.fin h
  rw [posWordMunn_fin, posWordMunn_fin] at hf
  exact list_map_inj (fun _ _ h => by injection h) hf

/-- Bracketed two-way tape word `bmark ++ w ++ emark` as positive signed generators. -/
def twoWayTape {A : Type} (w : List A) : List (TwoWayAlpha A) :=
  [TwoWayAlpha.bmark] ++ w.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]

/-- Canonical two-way word representation inside `MunnTree (TwoWayAlpha A)`. -/
def twoWayWordMunn {A : Type} [FinAlpha A] [DecidableEq A] (w : List A) : MunnTree (TwoWayAlpha A) :=
  posWordMunn (twoWayTape w)

/-- `twoWayWordMunn` is injective on `List A`. -/
theorem twoWayWordMunn_inj {A : Type} [FinAlpha A] [DecidableEq A] {w1 w2 : List A}
    (h : twoWayWordMunn w1 = twoWayWordMunn w2) : w1 = w2 := by
  have ht := posWordMunn_inj h
  dsimp only [twoWayTape] at ht
  injection ht with _ ht2
  exact list_map_inj (fun _ _ h => by injection h) (List.append_cancel_right ht2)

/-- Two-way Kleene equivalence (`Section 7`, via `Theorem 16` + `Proposition 21`): constructive
round-trip between `WExp` and `WAutomaton` over `MunnTree (TwoWayAlpha A)`. -/
theorem twoWay_kleene_equivalence {A K : Type} [FinAlpha A] [DecidableEq A]
    [RationallyAdditiveSemiring K] :
    (forall (W : WExp K (MunnTree (TwoWayAlpha A))) (s : MunnTree (TwoWayAlpha A) -> K),
      W.IsSem s <-> forall m, (wexpToAutomaton W).Sem m (s m)) /\
    (forall (B : WAutomaton K (MunnTree (TwoWayAlpha A))) (s : MunnTree (TwoWayAlpha A) -> K),
      (automatonToWExp B).IsSem s <-> forall m, B.Sem m (s m)) :=
  kleeneTheorem_equivalence proposition21_munn_preRational

/-- Two-way finite-ambiguity equivalence (`Section 7`, via `Repaired Theorem 19` + `Proposition 21`):
for every nontrivial RAS `K`, expressions and zero-pruned automata over `MunnTree (TwoWayAlpha A)`
translate in both directions while preserving exact semantics `s` and ambiguity `amb` (hence `<= k`). -/
theorem twoWay_amb_equivalence {A K : Type} [FinAlpha A] [DecidableEq A]
    [DecidableEq K] [RationallyAdditiveSemiring K]
    (h10 : Not (SemiringStr.one = (SemiringStr.zero : K))) :
    (forall (W : WExp K (MunnTree (TwoWayAlpha A))), Exists fun B : WAutomaton K (MunnTree (TwoWayAlpha A)) =>
      forall (s : MunnTree (TwoWayAlpha A) -> K) (amb : MunnTree (TwoWayAlpha A) -> NatInfty),
        W.AmbSem s amb <-> B.AmbSem s amb) /\
    (forall (B : WAutomaton K (MunnTree (TwoWayAlpha A))), Exists fun W : WExp K (MunnTree (TwoWayAlpha A)) =>
      forall (s : MunnTree (TwoWayAlpha A) -> K) (amb : MunnTree (TwoWayAlpha A) -> NatInfty),
        W.AmbSem s amb <-> B.AmbSem s amb) :=
  repaired_theorem19 proposition21_munn_preRational h10

private theorem trop_add_idem (c : TropicalInt) : SemiringStr.add c c = c := by
  cases c with
  | negInfty => rfl
  | posInfty => rfl
  | finite z =>
    change TropicalInt.add (TropicalInt.finite z) (TropicalInt.finite z) = TropicalInt.finite z
    simp [TropicalInt.add]

private theorem tropicalInt_sumOver_const_or_zero {alpha : Type} [CountableType alpha]
    (p : alpha -> Prop) (f : alpha -> TropicalInt) (c : TropicalInt)
    (hwit : Exists fun x => p x /\ f x = c)
    (hall : forall x, p x -> f x = c \/ f x = SemiringStr.zero) :
    SumOver TropicalInt p f c := by
  classical
  dsimp only [SumOver, HasSum]
  change lubSumOp _ (familyOf p f) = some c
  rw [lubSumOp_eq_some_iff]
  dsimp only [IsLUB]
  have hpref : forall N, finPrefixSum (familyOf p f) N = SemiringStr.zero \/
      finPrefixSum (familyOf p f) N = c := by
    intro N; induction N with
    | zero => exact Or.inl rfl
    | succ k ih =>
      simp only [finPrefixSum]
      have hterm : ((familyOf p f k).getD SemiringStr.zero) = SemiringStr.zero \/
          ((familyOf p f k).getD SemiringStr.zero) = c := by
        dsimp only [familyOf]
        cases CountableType.decode (alpha := alpha) k with
        | none => exact Or.inl rfl
        | some x =>
          dsimp only
          split
          . next hcond => simp only [Option.getD_some]; exact (hall x hcond.2).symm
          . exact Or.inl rfl
      rcases ih with h1 | h1 <;> rcases hterm with h2 | h2
      . rw [h1, h2, SemiringStr.zero_add]; exact Or.inl rfl
      . rw [h1, h2, SemiringStr.zero_add]; exact Or.inr rfl
      . rw [h1, h2, SemiringStr.add_zero]; exact Or.inr rfl
      . rw [h1, h2, trop_add_idem c]; exact Or.inr rfl
  refine And.intro (fun N => ?_) (fun B hB => ?_)
  . rcases hpref N with h0 | hc
    . rw [h0]; exact LUBOrder.zero_le _ c
    . rw [hc]; exact LUBOrder.le_refl _ c
  . cases hwit with
    | intro x0 hx0 =>
    cases hx0 with
    | intro hpx0 hfx0 =>
    have hval : (familyOf p f (CountableType.encode x0)).getD SemiringStr.zero = c := by
      dsimp only [familyOf]
      rw [CountableType.decode_encode]
      dsimp only
      split
      . simp only [Option.getD_some, hfx0]
      . next hno => exact False.elim (hno (And.intro rfl hpx0))
    have hstep : finPrefixSum (familyOf p f) (CountableType.encode x0 + 1) = c := by
      simp only [finPrefixSum, hval]
      rcases hpref (CountableType.encode x0) with h0 | hc
      . rw [h0, SemiringStr.zero_add]
      . rw [hc, trop_add_idem c]
    have hbn := hB (CountableType.encode x0 + 1)
    rwa [hstep] at hbn

/-- `Figure 1` (`monaut.tex`) word `t1 = l` over `Bool` (`false = l`, `true = r`). -/
def fig1T1 : List (SignedLetter Bool) := [.pos false]

/-- `Figure 1` (`monaut.tex`) word `t2 = r^-1` over `Bool`. -/
def fig1T2 : List (SignedLetter Bool) := [.neg true]

/-- `Figure 1` (`monaut.tex`) word `t3 = l^-1 r l^-1 r` over `Bool`. -/
def fig1T3 : List (SignedLetter Bool) := [.neg false, .pos true, .neg false, .pos true]

/-- `Figure 1` (`monaut.tex`) word `t4 = (l l^-1 r)^2 l` over `Bool`. -/
def fig1T4 : List (SignedLetter Bool) :=
  [.pos false, .neg false, .pos true, .pos false, .neg false, .pos true, .pos false]

/-- Signed letter weight (`+1` for forward letter, `-1` for backward letter). -/
def signedLetterLen {A : Type} : SignedLetter A -> Int
  | .pos _ => 1
  | .neg _ => -1

/-- Signed path length of a word over `A union A^-1`. -/
def signedWordLen {A : Type} : List (SignedLetter A) -> Int
  | [] => 0
  | x :: xs => signedLetterLen x + signedWordLen xs

private theorem signedWordLen_append {A : Type} (u v : List (SignedLetter A)) :
    signedWordLen (u ++ v) = signedWordLen u + signedWordLen v := by
  induction u with
  | nil => simp [signedWordLen]
  | cons x xs ih => simp [signedWordLen, ih, Int.add_assoc]

private theorem signedWordLen_fgRed {A : Type} {u v : List (SignedLetter A)} (h : FGRed u v) :
    signedWordLen u = signedWordLen v := by
  cases h with
  | cancel p x q =>
    have hinv : signedLetterLen x + signedLetterLen x.inv = 0 := by cases x <;> rfl
    simp only [signedWordLen_append, signedWordLen]
    omega

/-- Free-group reduction preserves signed path length. -/
theorem signedWordLen_fgReduce {A : Type} [DecidableEq A] (u : List (SignedLetter A)) :
    signedWordLen (fgReduce u) = signedWordLen u := by
  have hgen : forall v, RedStar FGRed u v -> signedWordLen v = signedWordLen u := by
    intro v hr
    induction hr with
    | refl => rfl
    | tail _ hs ih => exact (signedWordLen_fgRed hs).symm.trans ih
  exact hgen (fgReduce u) (fgReduce_redStar u)

/-- Single-step weighted expression computing signed step weight `+1` (`pos`) / `-1` (`neg`)
over `TropicalInt` and `MunnTree Bool`. -/
def fig1SignedStep : WExp TropicalInt (MunnTree Bool) :=
  .add
    (.add (.mul (.const (.finite 1)) (.gen (munnGen (.pos false))))
          (.mul (.const (.finite (-1))) (.gen (munnGen (.neg false)))))
    (.add (.mul (.const (.finite 1)) (.gen (munnGen (.pos true))))
          (.mul (.const (.finite (-1))) (.gen (munnGen (.neg true)))))

/-- `Figure 1` weighted expression `fig1SignedLenWExp := fig1SignedStep*` over `TropicalInt`
evaluating every Munn tree `T` to its signed path length `TropicalInt.finite (signedWordLen T.fin)`. -/
def fig1SignedLenWExp : WExp TropicalInt (MunnTree Bool) :=
  .star fig1SignedStep

private theorem isSem_scaleGen {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] (c : K) (m0 : M) :
    (WExp.mul (WExp.const c) (WExp.gen m0)).IsSem
      (fun m => if m = m0 then c else SemiringStr.zero) := by
  refine WExp.IsSem.mul (WExp.IsSem.const c _ (fun _ => rfl)) (WExp.IsSem.gen m0 _ (fun _ => rfl))
    (fun m => ?_)
  let f : Prod M M -> K := fun p => SemiringStr.mul (if p.1 = MonoidStr.one then c else SemiringStr.zero)
    (if p.2 = m0 then SemiringStr.one else SemiringStr.zero)
  by_cases hm : m = m0
  . subst hm
    simp only [ite_true]
    have hs := sumOver_singleton (K := K) (MonoidStr.one, m) f
    have hval : f (MonoidStr.one, m) = c := by simp [f, SemiringStr.mul_one]
    rw [hval] at hs
    refine (sumOver_support (fun p : Prod M M => MonoidStr.mul p.1 p.2 = m) f c).mpr ?_
    have hs' := (sumOver_support (fun p : Prod M M => p = (MonoidStr.one, m)) f c).mp hs
    exact (sumOver_congr (fun p => by
      refine Iff.intro (fun h => And.intro (by rw [h.1]; exact MonoidStr.one_mul m) h.2)
        (fun h => And.intro ?_ h.2)
      by_cases h1 : p.1 = MonoidStr.one
      . by_cases h2 : p.2 = m
        . cases p; simp_all
        . exfalso; apply h.2; simp [f, h2, SemiringStr.mul_zero]
      . exfalso; apply h.2; simp [f, h1, SemiringStr.zero_mul]) (fun _ _ => rfl)).mp hs'
  . simp only [hm, ite_false]
    refine sumOver_allZero (K := K) (fun p : Prod M M => MonoidStr.mul p.1 p.2 = m) f (fun p hab => ?_)
    by_cases ha : p.1 = MonoidStr.one
    . have hbm : Not (p.2 = m0) := by intro hb; apply hm; rw [<- hab, ha, hb, MonoidStr.one_mul]
      simp [f, ha, hbm, SemiringStr.mul_zero]
    . simp [f, ha, SemiringStr.zero_mul]

private def fig1StepSem (T : MunnTree Bool) : TropicalInt :=
  match T.fin with
  | [x] => if T = munnGen x then TropicalInt.finite (signedLetterLen x) else SemiringStr.zero
  | _ => SemiringStr.zero

private theorem munnGen_inj {A : Type} [FinAlpha A] [DecidableEq A] {x y : SignedLetter A}
    (h : munnGen x = munnGen y) : x = y := by
  have hf := congrArg MunnTree.fin h
  injection hf

private theorem fig1StepSem_isSem : fig1SignedStep.IsSem fig1StepSem := by
  refine WExp.IsSem.add
    (WExp.IsSem.add (isSem_scaleGen _ _) (isSem_scaleGen _ _) (fun _ => rfl))
    (WExp.IsSem.add (isSem_scaleGen _ _) (isSem_scaleGen _ _) (fun _ => rfl)) (fun T => ?_)
  dsimp only [fig1StepSem]
  have hgen : forall x y : SignedLetter Bool, (munnGen x = munnGen y) <-> (x = y) :=
    fun _ _ => Iff.intro munnGen_inj (congrArg munnGen)
  cases hf : T.fin with
  | nil =>
    have hne : forall x, Not (T = munnGen x) := fun x hx => by subst hx; cases hf
    simp [hne (.pos false), hne (.neg false), hne (.pos true), hne (.neg true), SemiringStr.zero_add]
  | cons x xs =>
    cases xs with
    | cons _ _ =>
      have hne : forall y, Not (T = munnGen y) := fun y hy => by subst hy; cases hf
      simp [hne (.pos false), hne (.neg false), hne (.pos true), hne (.neg true), SemiringStr.zero_add]
    | nil =>
      by_cases hT : T = munnGen x
      . subst hT; simp only [hgen]
        cases x with
        | pos b => cases b <;> simp [signedLetterLen, SemiringStr.zero_add, SemiringStr.add_zero]
        | neg b => cases b <;> simp [signedLetterLen, SemiringStr.zero_add, SemiringStr.add_zero]
      . have hne : forall y, Not (T = munnGen y) := fun y hy => by
          have hy' : T.fin = [y] := by rw [hy]; rfl
          rw [hf] at hy'; injection hy' with hxy; subst hxy; exact hT hy
        simp [hT, hne (.pos false), hne (.neg false), hne (.pos true), hne (.neg true), SemiringStr.zero_add]

/-- Semantics of `fig1SignedLenWExp` over `TropicalInt` and `MunnTree Bool`: every Munn tree `T`
receives its signed path length `TropicalInt.finite (signedWordLen T.fin)`. -/
theorem fig1SignedLenWExp_isSem :
    fig1SignedLenWExp.IsSem (fun T : MunnTree Bool => TropicalInt.finite (signedWordLen T.fin)) := by
  classical
  let sn : Nat -> MunnTree Bool -> TropicalInt := fun n T =>
    if Exists fun w : List (SignedLetter Bool) => w.length = n /\ evalMunn w = T
    then TropicalInt.finite (signedWordLen T.fin) else SemiringStr.zero
  have hpow : forall n : Nat, (WExp.pow fig1SignedStep n).IsSem (sn n) := by
    intro n; induction n with
    | zero =>
      refine WExp.IsSem.const SemiringStr.one (sn 0) (fun T => ?_)
      dsimp only [sn]
      by_cases hT : T = MonoidStr.one
      . subst hT
        have hex : Exists fun w : List (SignedLetter Bool) => w.length = 0 /\ evalMunn w = MonoidStr.one :=
          Exists.intro [] (And.intro rfl rfl)
        simp only [ite_true]
        split
        . rfl
        . next hno => exact False.elim (hno hex)
      . have hno : Not (Exists fun w : List (SignedLetter Bool) => w.length = 0 /\ evalMunn w = T) := by
          intro h
          match h with
          | Exists.intro w (And.intro hw hev) =>
            cases w with
            | nil => exact hT hev.symm
            | cons _ _ => cases hw
        simp only [hT, ite_false]
        split
        . next hex => exact False.elim (hno hex)
        . rfl
    | succ k ih =>
      refine WExp.IsSem.mul fig1StepSem_isSem ih (fun T => ?_)
      by_cases hex : Exists fun w : List (SignedLetter Bool) => w.length = k + 1 /\ evalMunn w = T
      . match hex with
        | Exists.intro w (And.intro hlen hev) =>
          cases w with
          | nil => cases hlen
          | cons x xs =>
            have hxlen : xs.length = k := Nat.succ_inj.mp hlen
            have hmul : MonoidStr.mul (munnGen x) (evalMunn xs) = T := by
              have hc : evalMunn (x :: xs) = MonoidStr.mul (munnGen x) (evalMunn xs) := rfl
              rw [<- hc]; exact hev
            have hsn : sn (k + 1) T = TropicalInt.finite (signedWordLen T.fin) := by
              have hex' : Exists fun w : List (SignedLetter Bool) => w.length = k + 1 /\ evalMunn w = T :=
                Exists.intro (x :: xs) (And.intro hlen hev)
              dsimp only [sn]; split; rfl; next hno => exact False.elim (hno hex')
            rw [hsn]
            refine tropicalInt_sumOver_const_or_zero _ _ _ ?_ ?_
            . refine Exists.intro (munnGen x, evalMunn xs) (And.intro hmul ?_)
              have hs1 : fig1StepSem (munnGen x) = TropicalInt.finite (signedLetterLen x) := by
                dsimp only [fig1StepSem]; split <;> simp_all [munnGen]
              have hs2 : sn k (evalMunn xs) = TropicalInt.finite (signedWordLen (evalMunn xs).fin) := by
                dsimp only [sn]; split; rfl
                next hno => exact False.elim (hno (Exists.intro xs (And.intro hxlen rfl)))
              rw [hs1, hs2]
              change TropicalInt.finite (signedLetterLen x + signedWordLen (evalMunn xs).fin) = _
              rw [evalMunn_fin, signedWordLen_fgReduce, <- hev, evalMunn_fin, signedWordLen_fgReduce]
              rfl
            . intro p h12
              cases p with
              | mk T1 T2 =>
              dsimp only [fig1StepSem, sn]
              cases hf1 : T1.fin with
              | nil => exact Or.inr (by dsimp only; exact SemiringStr.zero_mul _)
              | cons y ys =>
                cases ys with
                | cons _ _ => exact Or.inr (by dsimp only; exact SemiringStr.zero_mul _)
                | nil =>
                  dsimp only
                  split
                  . next hy =>
                    split
                    . next he2 =>
                      match he2 with
                      | Exists.intro u (And.intro hulen huev) =>
                        left
                        change TropicalInt.finite (signedLetterLen y + signedWordLen T2.fin) = _
                        rw [<- huev, evalMunn_fin, signedWordLen_fgReduce]
                        have heqT : evalMunn (y :: u) = T := by
                          have hc : evalMunn (y :: u) = MonoidStr.mul (munnGen y) (evalMunn u) := rfl
                          rw [hc, <- hy, huev, h12]
                        rw [<- heqT, evalMunn_fin, signedWordLen_fgReduce]; rfl
                    . exact Or.inr (SemiringStr.mul_zero _)
                  . exact Or.inr (SemiringStr.zero_mul _)
      . have hsn : sn (k + 1) T = SemiringStr.zero := by
          dsimp only [sn]; split; { next h => exact False.elim (hex h) }; rfl
        rw [hsn]
        refine sumOver_allZero (K := TropicalInt) _ _ (fun p h12 => ?_)
        cases p with
        | mk T1 T2 =>
        dsimp only [fig1StepSem, sn]
        cases hf1 : T1.fin with
        | nil => dsimp only; exact SemiringStr.zero_mul _
        | cons y ys =>
          cases ys with
          | cons _ _ => dsimp only; exact SemiringStr.zero_mul _
          | nil =>
            dsimp only
            split
            . next hy =>
              split
              . next he2 =>
                match he2 with
                | Exists.intro u (And.intro hulen huev) =>
                  exfalso; apply hex
                  refine Exists.intro (y :: u) (And.intro (congrArg Nat.succ hulen) ?_)
                  have hc : evalMunn (y :: u) = MonoidStr.mul (munnGen y) (evalMunn u) := rfl
                  rw [hc, <- hy, huev, h12]
              . exact SemiringStr.mul_zero _
            . exact SemiringStr.zero_mul _
  refine WExp.IsSem.star fig1StepSem_isSem hpow (fun T => ?_)
  refine tropicalInt_sumOver_const_or_zero _ _ _ ?_ ?_
  . refine Exists.intro (munnToWord T).length (And.intro trivial ?_)
    dsimp only [sn]; split; rfl
    next hno => exact False.elim (hno (Exists.intro (munnToWord T) (And.intro rfl (evalMunn_munnToWord T))))
  . intro n _
    dsimp only [sn]; split; exact Or.inl rfl; exact Or.inr rfl

/-- `Figure 1` (`monaut.tex`) verification: evaluating `fig1SignedLenWExp` on `t1, t2, t3, t4`
yields exact signed lengths `[1, -1, 0, 3]` over `TropicalInt`. -/
theorem fig1_signedLengths :
    (fun T : MunnTree Bool => TropicalInt.finite (signedWordLen T.fin)) (evalMunn fig1T1) = .finite 1 /\
    (fun T : MunnTree Bool => TropicalInt.finite (signedWordLen T.fin)) (evalMunn fig1T2) = .finite (-1) /\
    (fun T : MunnTree Bool => TropicalInt.finite (signedWordLen T.fin)) (evalMunn fig1T3) = .finite 0 /\
    (fun T : MunnTree Bool => TropicalInt.finite (signedWordLen T.fin)) (evalMunn fig1T4) = .finite 3 := by
  simp only [evalMunn_fin, signedWordLen_fgReduce]
  refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (by decide)))

/-- Positive rational `1/2` in `PosRat`. -/
def halfPosRat : PosRat := { num := 1, den := 2, den_pos := by omega, coprime := by decide }

/-- Exact binary fraction `0.w = sum_{w_i = true} 2^{-(i+1)}` in `PosRat`. -/
def binFracRat : List Bool -> PosRat
  | [] => PosRat.zero
  | false :: ws => PosRat.mul halfPosRat (binFracRat ws)
  | true :: ws => PosRat.add halfPosRat (PosRat.mul halfPosRat (binFracRat ws))

/-- Verified `binFracRat [true, false, true] = 5/8`. -/
theorem binFracRat_101 : binFracRat [true, false, true] =
    { num := 5, den := 8, den_pos := by omega, coprime := by decide } := by
  rfl

/-- Two-way generator `pos bmark` in `MunnTree (TwoWayAlpha Bool)`. -/
abbrev twB : MunnTree (TwoWayAlpha Bool) := munnGen (.pos .bmark)

/-- Two-way generator `pos emark` in `MunnTree (TwoWayAlpha Bool)`. -/
abbrev twE : MunnTree (TwoWayAlpha Bool) := munnGen (.pos .emark)

/-- Two-way generator `pos (letter false)` in `MunnTree (TwoWayAlpha Bool)`. -/
abbrev twL : MunnTree (TwoWayAlpha Bool) := munnGen (.pos (.letter false))

/-- Two-way generator `pos (letter true)` in `MunnTree (TwoWayAlpha Bool)`. -/
abbrev twR : MunnTree (TwoWayAlpha Bool) := munnGen (.pos (.letter true))

/-- Half weight `1/2` inside `QPlusInfty`. -/
def halfQ : QPlusInfty := .finite halfPosRat

/-- Uniform letter-step expression `(c * l) + (c * r)` for Boolean two-way steps. -/
def boolStarStep (c : QPlusInfty) : WExp QPlusInfty (MunnTree (TwoWayAlpha Bool)) :=
  .add (.mul (.const c) (.gen twL)) (.mul (.const c) (.gen twR))

/-- Binary-fraction weighted expression `W_bin` over `QPlusInfty` and `MunnTree (TwoWayAlpha Bool)`
realizing `twoWayWordMunn w -> 0.w` (`Baudru et al. 2022, Section 7`). -/
def binFracWExp : WExp QPlusInfty (MunnTree (TwoWayAlpha Bool)) :=
  .mul (.gen twB) (.mul (.star (boolStarStep halfQ))
    (.mul (.mul (.const halfQ) (.gen twR)) (.mul (.star (boolStarStep SemiringStr.one)) (.gen twE))))

private theorem posWordMunn_append {B : Type} [FinAlpha B] [DecidableEq B] (u v : List B) :
    posWordMunn (u ++ v) = MonoidStr.mul (posWordMunn u) (posWordMunn v) := by
  dsimp only [posWordMunn]; rw [List.map_append, evalMunn_append]

private theorem posWordMunn_cons {B : Type} [FinAlpha B] [DecidableEq B] (a : B) (u : List B) :
    posWordMunn (a :: u) = MonoidStr.mul (munnGen (.pos a)) (posWordMunn u) := by
  have h1 : posWordMunn [a] = munnGen (.pos a) := by
    dsimp only [posWordMunn, evalMunn, evalWord]; exact MonoidStr.mul_one _
  have hc : a :: u = [a] ++ u := rfl
  rw [hc, posWordMunn_append, h1]

private def letterWordMunn (u : List Bool) : MunnTree (TwoWayAlpha Bool) :=
  posWordMunn (u.map .letter)

private theorem letterWordMunn_inj {u1 u2 : List Bool}
    (h : letterWordMunn u1 = letterWordMunn u2) : u1 = u2 :=
  list_map_inj (fun _ _ he => by injection he) (posWordMunn_inj h)

private theorem letterWordMunn_cons (b : Bool) (u : List Bool) :
    letterWordMunn (b :: u) = MonoidStr.mul (munnGen (.pos (.letter b))) (letterWordMunn u) := by
  dsimp only [letterWordMunn]; rw [List.map_cons, posWordMunn_cons]

private theorem letterWordMunn_fin_len (u : List Bool) : (letterWordMunn u).fin.length = u.length := by
  dsimp only [letterWordMunn]; rw [posWordMunn_fin, List.length_map, List.length_map]

private def extractBools : List (SignedLetter (TwoWayAlpha Bool)) -> Option (List Bool)
  | [] => some []
  | .pos (.letter b) :: xs => (extractBools xs).map (fun r => b :: r)
  | _ => none

private theorem extractBools_eq_some (xs : List (SignedLetter (TwoWayAlpha Bool))) (u : List Bool)
    (h : extractBools xs = some u) : xs = (u.map TwoWayAlpha.letter).map SignedLetter.pos := by
  induction xs generalizing u with
  | nil => cases h; rfl
  | cons a xs ih =>
    cases a with
    | neg _ => cases h
    | pos t => cases t with
      | bmark => cases h
      | emark => cases h
      | letter b =>
        simp only [extractBools, Option.map_eq_some_iff] at h
        match h with
        | Exists.intro v (And.intro hv hbv) =>
          subst hbv; simp only [List.map_cons, ih v hv]

private theorem extractBools_letter (u : List Bool) :
    extractBools (letterWordMunn u).fin = some u := by
  dsimp only [letterWordMunn]; rw [posWordMunn_fin]
  induction u with | nil => rfl | cons b us ih => simp only [List.map_cons, extractBools, ih]; rfl

private def extractBoolsWithEmark : List (SignedLetter (TwoWayAlpha Bool)) -> Option (List Bool)
  | [.pos TwoWayAlpha.emark] => some []
  | .pos (.letter b) :: xs => (extractBoolsWithEmark xs).map (fun r => b :: r)
  | _ => none

private theorem extractBoolsWithEmark_eq_some (xs : List (SignedLetter (TwoWayAlpha Bool))) (w : List Bool)
    (h : extractBoolsWithEmark xs = some w) :
    xs = (w.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]).map SignedLetter.pos := by
  induction xs generalizing w with
  | nil => cases h
  | cons a xs ih =>
    cases a with
    | neg _ => cases h
    | pos t => cases t with
      | bmark => cases h
      | emark => cases xs with | nil => cases h; rfl | cons _ _ => cases h
      | letter b =>
        simp only [extractBoolsWithEmark, Option.map_eq_some_iff] at h
        match h with
        | Exists.intro v (And.intro hv hbv) =>
          subst hbv; simp only [List.map_cons, List.cons_append, ih v hv]

private theorem extractBoolsWithEmark_word (w : List Bool) :
    extractBoolsWithEmark (posWordMunn (w.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])).fin = some w := by
  rw [posWordMunn_fin]
  induction w with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.cons_append, extractBoolsWithEmark, ih]; rfl

private def extractTwoWayBools : List (SignedLetter (TwoWayAlpha Bool)) -> Option (List Bool)
  | .pos TwoWayAlpha.bmark :: xs => extractBoolsWithEmark xs
  | _ => none

private theorem extractTwoWayBools_eq_some (xs : List (SignedLetter (TwoWayAlpha Bool))) (w : List Bool)
    (h : extractTwoWayBools xs = some w) : xs = (twoWayTape w).map SignedLetter.pos := by
  cases xs with
  | nil => cases h
  | cons a xs => cases a with | neg _ => cases h | pos t => cases t with
    | bmark =>
      dsimp only [extractTwoWayBools] at h
      have hs := extractBoolsWithEmark_eq_some xs w h
      rw [hs]; rfl
    | emark => cases h | letter _ => cases h

private theorem extractTwoWayBools_word (w : List Bool) :
    extractTwoWayBools (twoWayWordMunn w).fin = some w := by
  dsimp only [twoWayWordMunn, twoWayTape]
  have hw := extractBoolsWithEmark_word w; rw [posWordMunn_fin] at hw
  rw [posWordMunn_fin, List.singleton_append, List.cons_append, List.map_cons]
  exact hw

private theorem sumOver_support_unique {K alpha : Type} [RationallyAdditiveSemiring K] [CountableType alpha]
    (P : alpha -> Prop) (f : alpha -> K) (x0 : alpha) (s : K)
    (hx0 : P x0) (hfx0 : f x0 = s) (hrest : forall x, P x -> Not (f x = SemiringStr.zero) -> x = x0) :
    SumOver K P f s := by
  have hs := sumOver_singleton (K := K) x0 f
  rw [hfx0] at hs
  refine (sumOver_support P f s).mpr ?_
  have hs' := (sumOver_support (fun x => x = x0) f s).mp hs
  refine (sumOver_congr (fun x => Iff.intro
    (fun h => And.intro (by rw [h.1]; exact hx0) h.2)
    (fun h => And.intro (hrest x h.1 h.2) h.2)) (fun _ _ => rfl)).mp hs'

private def boolStarSem (c : QPlusInfty) (T : MunnTree (TwoWayAlpha Bool)) : QPlusInfty :=
  match extractBools T.fin with
  | some u => if T = letterWordMunn u then powK c u.length else SemiringStr.zero
  | none => SemiringStr.zero

private theorem boolStarSem_letter (c : QPlusInfty) (u : List Bool) :
    boolStarSem c (letterWordMunn u) = powK c u.length := by
  dsimp only [boolStarSem]; rw [extractBools_letter u]; simp only [ite_true]

private theorem boolStarSem_nz {c : QPlusInfty} {T : MunnTree (TwoWayAlpha Bool)}
    (h : Not (boolStarSem c T = SemiringStr.zero)) :
    Exists fun u : List Bool => T = letterWordMunn u /\ boolStarSem c T = powK c u.length := by
  cases he : extractBools T.fin with
  | none => exfalso; apply h; simp [boolStarSem, he]
  | some u =>
    by_cases hT : T = letterWordMunn u
    . exact Exists.intro u (And.intro hT (by rw [hT]; exact boolStarSem_letter c u))
    . exfalso; apply h; simp [boolStarSem, he, hT]

private theorem boolStar_isSem (c : QPlusInfty) :
    (WExp.star (boolStarStep c)).IsSem (boolStarSem c) := by
  let stepSem : MunnTree (TwoWayAlpha Bool) -> QPlusInfty := fun T =>
    if T = twL \/ T = twR then c else SemiringStr.zero
  have hstep : (boolStarStep c).IsSem stepSem := by
    refine WExp.IsSem.add (isSem_scaleGen c twL) (isSem_scaleGen c twR) (fun T => ?_)
    dsimp only [stepSem]
    by_cases hl : T = twL
    . subst hl; have hr : Not (twL = twR) := fun h => by have hi := munnGen_inj h; cases hi
      simp [hr, SemiringStr.add_zero]
    . by_cases hr : T = twR
      . subst hr; have hnl : Not (twR = twL) := fun h => by have hi := munnGen_inj h; cases hi
        simp [hnl, SemiringStr.zero_add]
      . simp [hl, hr, SemiringStr.zero_add]
  let powSem : Nat -> MunnTree (TwoWayAlpha Bool) -> QPlusInfty := fun n T =>
    match extractBools T.fin with
    | some u => if u.length = n /\ T = letterWordMunn u then powK c n else SemiringStr.zero
    | none => SemiringStr.zero
  have step_pow_char : forall (n : Nat) (T1 T2 T : MunnTree (TwoWayAlpha Bool)),
      MonoidStr.mul T1 T2 = T -> Not (SemiringStr.mul (stepSem T1) (powSem n T2) = SemiringStr.zero) ->
      Exists fun b : Bool => Exists fun us : List Bool =>
        us.length = n /\ T1 = munnGen (.pos (.letter b)) /\ T2 = letterWordMunn us /\
          T = letterWordMunn (b :: us) := by
    intro n T1 T2 T h12 hnz
    dsimp only [stepSem, powSem] at hnz
    split at hnz
    . next hs1 =>
      cases he2 : extractBools T2.fin with
      | none => rw [he2] at hnz; dsimp only at hnz; exact False.elim (hnz (SemiringStr.mul_zero _))
      | some us =>
        rw [he2] at hnz; dsimp only at hnz
        split at hnz
        . next h2 =>
          rcases hs1 with rfl | rfl
          . refine Exists.intro false (Exists.intro us (And.intro h2.1 (And.intro rfl (And.intro h2.2 ?_))))
            rw [<- h12, h2.2, letterWordMunn_cons]
          . refine Exists.intro true (Exists.intro us (And.intro h2.1 (And.intro rfl (And.intro h2.2 ?_))))
            rw [<- h12, h2.2, letterWordMunn_cons]
        . exact False.elim (hnz (SemiringStr.mul_zero _))
    . exact False.elim (hnz (SemiringStr.zero_mul _))
  have hpow : forall n : Nat, (WExp.pow (boolStarStep c) n).IsSem (powSem n) := by
    intro n; induction n with
    | zero =>
      refine WExp.IsSem.const SemiringStr.one (powSem 0) (fun T => ?_)
      dsimp only [powSem]
      by_cases hT : T = MonoidStr.one
      . subst hT; have hex : extractBools (MonoidStr.one : MunnTree (TwoWayAlpha Bool)).fin = some [] := rfl
        simp [hex]; rfl
      . cases he : extractBools T.fin with
        | none => simp [hT]
        | some u =>
          cases u with
          | nil => have hnil : letterWordMunn [] = MonoidStr.one := rfl; simp [hT, hnil]
          | cons _ _ => simp [hT]
    | succ k ih =>
      refine WExp.IsSem.mul hstep ih (fun T => ?_)
      cases he : extractBools T.fin with
      | none =>
        have hpz : powSem (k + 1) T = SemiringStr.zero := by simp [powSem, he]
        rw [hpz]
        refine sumOver_allZero (K := QPlusInfty) _ _ (fun p h12 => Classical.byContradiction (fun hnz => by
          match step_pow_char k p.1 p.2 T h12 hnz with
          | Exists.intro b (Exists.intro us (And.intro _ (And.intro _ (And.intro _ heq)))) =>
            subst heq
            have hfin := extractBools_letter (b :: us); rw [he] at hfin; cases hfin))
      | some u =>
        dsimp only [powSem]; rw [he]
        by_cases hmatch : u.length = k + 1 /\ T = letterWordMunn u
        . simp only [hmatch]
          cases u with
          | nil => cases hmatch.1
          | cons b us =>
            have hus : us.length = k := Nat.succ_inj.mp hmatch.1
            let xb := munnGen (.pos (TwoWayAlpha.letter b))
            refine sumOver_support_unique _ _ (xb, letterWordMunn us) (powK c (k + 1)) ?_ ?_ ?_
            . dsimp only [xb]; rw [letterWordMunn_cons]
            . have h1 : stepSem xb = c := by cases b <;> simp [stepSem, xb, twL, twR]
              have h2 : powSem k (letterWordMunn us) = powK c k := by
                dsimp only [powSem]; rw [extractBools_letter us]; simp [hus]
              change SemiringStr.mul (stepSem xb) (powSem k (letterWordMunn us)) = powK c (k + 1)
              rw [h1, h2]; rfl
            . intro p h12 hnz
              match step_pow_char k p.1 p.2 (letterWordMunn (b :: us)) h12 hnz with
              | Exists.intro b' (Exists.intro us' (And.intro _ (And.intro hT1 (And.intro hT2 hT)))) =>
                have heq := letterWordMunn_inj hT.symm
                injection heq with hb hus'; subst hb; subst hus'
                cases p; dsimp only at hT1 hT2; rw [hT1, hT2]
        . simp only [hmatch, ite_false]
          refine sumOver_allZero (K := QPlusInfty) _ _ (fun p h12 => Classical.byContradiction (fun hnz => by
            match step_pow_char k p.1 p.2 T h12 hnz with
            | Exists.intro b (Exists.intro us (And.intro hus (And.intro _ (And.intro _ heq)))) =>
              subst heq
              have hfin := extractBools_letter (b :: us); rw [he] at hfin
              injection hfin with hu; apply hmatch; subst hu; exact And.intro (congrArg Nat.succ hus) rfl))
  refine WExp.IsSem.star hstep hpow (fun T => ?_)
  dsimp only [boolStarSem]
  cases he : extractBools T.fin with
  | none =>
    refine sumOver_allZero (K := QPlusInfty) _ _ (fun n _ => ?_)
    dsimp only [powSem]; rw [he]
  | some u =>
    by_cases hT : T = letterWordMunn u
    . simp only [hT, ite_true]
      refine sumOver_support_unique _ _ u.length (powK c u.length) trivial ?_ ?_
      . dsimp only [powSem]; rw [extractBools_letter u]; simp
      . intro n _ hnz
        dsimp only [powSem] at hnz; rw [extractBools_letter u] at hnz; dsimp only at hnz
        split at hnz
        . next hn => exact hn.1.symm
        . exact False.elim (hnz rfl)
    . simp only [hT, ite_false]
      refine sumOver_allZero (K := QPlusInfty) _ _ (fun n _ => ?_)
      dsimp only [powSem]; rw [he]; simp [hT]

private def binMidSem (T : MunnTree (TwoWayAlpha Bool)) : QPlusInfty :=
  match extractBoolsWithEmark T.fin with
  | some (true :: v) =>
    if T = posWordMunn ((true :: v).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])
    then halfQ else SemiringStr.zero
  | _ => SemiringStr.zero

private theorem binMidSem_word (v : List Bool) :
    binMidSem (posWordMunn ((true :: v).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])) = halfQ := by
  dsimp only [binMidSem]; rw [extractBoolsWithEmark_word (true :: v)]; simp only [ite_true]

private theorem binMidSem_nz {T : MunnTree (TwoWayAlpha Bool)} (h : Not (binMidSem T = SemiringStr.zero)) :
    Exists fun v : List Bool => T = posWordMunn ((true :: v).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) /\
      binMidSem T = halfQ := by
  cases he : extractBoolsWithEmark T.fin with
  | none => exfalso; apply h; simp [binMidSem, he]
  | some w =>
    dsimp only [binMidSem] at h; rw [he] at h
    cases w with
    | nil => exact False.elim (h rfl)
    | cons b v =>
      cases b with
      | false => exact False.elim (h rfl)
      | true =>
        by_cases hT : T = posWordMunn ((true :: v).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])
        . exact Exists.intro v (And.intro hT (by rw [hT]; exact binMidSem_word v))
        . simp only [hT, ite_false] at h; exact False.elim (h trivial)

private theorem binMid_isSem :
    (WExp.mul (WExp.mul (.const halfQ) (.gen twR))
      (WExp.mul (.star (boolStarStep SemiringStr.one)) (.gen twE))).IsSem binMidSem := by
  let rSem : MunnTree (TwoWayAlpha Bool) -> QPlusInfty := fun T =>
    match extractBoolsWithEmark T.fin with
    | some v => if T = posWordMunn (v.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])
      then SemiringStr.one else SemiringStr.zero
    | none => SemiringStr.zero
  have rSem_nz : forall {T}, Not (rSem T = SemiringStr.zero) ->
      Exists fun v : List Bool => T = posWordMunn (v.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) /\
        rSem T = SemiringStr.one := by
    intro T h
    cases he : extractBoolsWithEmark T.fin with
    | none => exfalso; apply h; simp [rSem, he]
    | some v =>
      by_cases hT : T = posWordMunn (v.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])
      . exact Exists.intro v (And.intro hT (by dsimp only [rSem]; rw [he]; simp [hT]))
      . exfalso; apply h; dsimp only [rSem]; rw [he]; dsimp only; simp only [hT, ite_false]
  have pow1_eq : forall n : Nat, powK (SemiringStr.one : QPlusInfty) n = SemiringStr.one := by
    intro n; induction n with
    | zero => rfl
    | succ k ih => change SemiringStr.mul SemiringStr.one (powK SemiringStr.one k) = _; rw [SemiringStr.one_mul, ih]
  have hE : twE = posWordMunn [TwoWayAlpha.emark] := by
    dsimp only [posWordMunn, evalMunn, evalWord, twE]; exact (MonoidStr.mul_one _).symm
  have hr : (WExp.mul (.star (boolStarStep SemiringStr.one)) (.gen twE)).IsSem rSem := by
    refine WExp.IsSem.mul (boolStar_isSem SemiringStr.one) (WExp.IsSem.gen twE _ (fun _ => rfl)) (fun T => ?_)
    cases he : extractBoolsWithEmark T.fin with
    | none =>
      have hrz : rSem T = SemiringStr.zero := by simp [rSem, he]
      rw [hrz]
      refine sumOver_allZero (K := QPlusInfty) _ _ (fun p h12 => Classical.byContradiction (fun hnz => by
        cases p with
        | mk T1 T2 =>
        by_cases he2 : T2 = twE
        . have hnz1 : Not (boolStarSem SemiringStr.one T1 = SemiringStr.zero) :=
            fun h0 => hnz (by rw [h0, SemiringStr.zero_mul])
          match boolStarSem_nz hnz1 with
          | Exists.intro v (And.intro hv _) =>
            subst hv
            have hTeq : T = posWordMunn (v.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) := by
              rw [<- h12, he2]; dsimp only [letterWordMunn]; rw [hE, <- posWordMunn_append]
            have hfin := extractBoolsWithEmark_word v; rw [<- hTeq, he] at hfin; cases hfin
        . exact hnz (by simp [he2, SemiringStr.mul_zero])))
    | some v =>
      dsimp only [rSem]; rw [he]
      by_cases hT : T = posWordMunn (v.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])
      . simp only [hT, ite_true]
        refine sumOver_support_unique _ _ (letterWordMunn v, twE) SemiringStr.one ?_ ?_ ?_
        . dsimp only [letterWordMunn]; rw [hE, <- posWordMunn_append]
        . simp [boolStarSem_letter, pow1_eq, SemiringStr.mul_one]
        . intro p h12 hnz
          cases p with
          | mk T1 T2 =>
          by_cases he2 : T2 = twE
          . have hnz1 : Not (boolStarSem SemiringStr.one T1 = SemiringStr.zero) :=
              fun h0 => hnz (by rw [h0, SemiringStr.zero_mul])
            match boolStarSem_nz hnz1 with
            | Exists.intro v' (And.intro hv' _) =>
              subst hv'
              have heq : posWordMunn (v'.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) =
                  posWordMunn (v.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) := by
                rw [<- h12, he2]; dsimp only [letterWordMunn]; rw [hE, <- posWordMunn_append]
              have hv' := list_map_inj (fun _ _ e => by injection e) (List.append_cancel_right (posWordMunn_inj heq))
              rw [hv', he2]
          . exact False.elim (hnz (by simp [he2, SemiringStr.mul_zero]))
      . simp only [hT, ite_false]
        refine sumOver_allZero (K := QPlusInfty) _ _ (fun p h12 => Classical.byContradiction (fun hnz => by
          cases p with
          | mk T1 T2 =>
          by_cases he2 : T2 = twE
          . have hnz1 : Not (boolStarSem SemiringStr.one T1 = SemiringStr.zero) :=
              fun h0 => hnz (by rw [h0, SemiringStr.zero_mul])
            match boolStarSem_nz hnz1 with
            | Exists.intro v' (And.intro hv' _) =>
              subst hv'
              have hTeq : T = posWordMunn (v'.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) := by
                rw [<- h12, he2]; dsimp only [letterWordMunn]; rw [hE, <- posWordMunn_append]
              have hfin := extractBoolsWithEmark_word v'; rw [<- hTeq, he] at hfin
              injection hfin with hvv; rw [hvv] at hT; exact hT hTeq
          . exact hnz (by simp [he2, SemiringStr.mul_zero])))
  refine WExp.IsSem.mul (isSem_scaleGen halfQ twR) hr (fun T => ?_)
  cases he : extractBoolsWithEmark T.fin with
  | none =>
    have hmz : binMidSem T = SemiringStr.zero := by simp [binMidSem, he]
    rw [hmz]
    refine sumOver_allZero (K := QPlusInfty) _ _ (fun p h12 => Classical.byContradiction (fun hnz => by
      cases p with
      | mk T1 T2 =>
      by_cases h1 : T1 = twR
      . have hnz2 : Not (rSem T2 = SemiringStr.zero) := fun h0 => hnz (by rw [h0, SemiringStr.mul_zero])
        match rSem_nz hnz2 with
        | Exists.intro v (And.intro hv _) =>
          subst hv
          have hTeq : T = posWordMunn ((true :: v).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) := by
            rw [<- h12, h1]; dsimp only [twR]; rw [List.map_cons, List.cons_append, <- posWordMunn_cons]
          have hfin := extractBoolsWithEmark_word (true :: v); rw [<- hTeq, he] at hfin; cases hfin
      . exact hnz (by simp [h1, SemiringStr.zero_mul])))
  | some w =>
    cases w with
    | nil =>
      have hmz : binMidSem T = SemiringStr.zero := by simp [binMidSem, he]
      rw [hmz]
      refine sumOver_allZero (K := QPlusInfty) _ _ (fun p h12 => Classical.byContradiction (fun hnz => by
        cases p with
        | mk T1 T2 =>
        by_cases h1 : T1 = twR
        . have hnz2 : Not (rSem T2 = SemiringStr.zero) := fun h0 => hnz (by rw [h0, SemiringStr.mul_zero])
          match rSem_nz hnz2 with
          | Exists.intro v (And.intro hv _) =>
            subst hv
            have hTeq : T = posWordMunn ((true :: v).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) := by
              rw [<- h12, h1]; dsimp only [twR]; rw [List.map_cons, List.cons_append, <- posWordMunn_cons]
            have hfin := extractBoolsWithEmark_word (true :: v); rw [<- hTeq, he] at hfin; cases hfin
        . exact hnz (by simp [h1, SemiringStr.zero_mul])))
    | cons b v =>
      cases b with
      | false =>
        have hmz : binMidSem T = SemiringStr.zero := by simp [binMidSem, he]
        rw [hmz]
        refine sumOver_allZero (K := QPlusInfty) _ _ (fun p h12 => Classical.byContradiction (fun hnz => by
          cases p with
          | mk T1 T2 =>
          by_cases h1 : T1 = twR
          . have hnz2 : Not (rSem T2 = SemiringStr.zero) := fun h0 => hnz (by rw [h0, SemiringStr.mul_zero])
            match rSem_nz hnz2 with
            | Exists.intro v' (And.intro hv' _) =>
              subst hv'
              have hTeq : T = posWordMunn ((true :: v').map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) := by
                rw [<- h12, h1]; dsimp only [twR]; rw [List.map_cons, List.cons_append, <- posWordMunn_cons]
              have hfin := extractBoolsWithEmark_word (true :: v'); rw [<- hTeq, he] at hfin; cases hfin
          . exact hnz (by simp [h1, SemiringStr.zero_mul])))
      | true =>
        dsimp only [binMidSem]; rw [he]
        by_cases hT : T = posWordMunn ((true :: v).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])
        . simp only [hT, ite_true]
          refine sumOver_support_unique _ _ (twR, posWordMunn (v.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]))
              halfQ ?_ ?_ ?_
          . dsimp only [twR]; rw [List.map_cons, List.cons_append, <- posWordMunn_cons]
          . have hrv : rSem (posWordMunn (v.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])) = SemiringStr.one := by
              dsimp only [rSem]; rw [extractBoolsWithEmark_word v]; simp only [ite_true]
            simp [hrv, SemiringStr.mul_one]
          . intro p h12 hnz
            cases p with
            | mk T1 T2 =>
            by_cases h1 : T1 = twR
            . have hnz2 : Not (rSem T2 = SemiringStr.zero) := fun h0 => hnz (by rw [h0, SemiringStr.mul_zero])
              match rSem_nz hnz2 with
              | Exists.intro v' (And.intro hv' _) =>
                subst hv'
                have heq : posWordMunn ((true :: v').map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) =
                    posWordMunn ((true :: v).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) := by
                  rw [<- h12, h1]; dsimp only [twR]; rw [List.map_cons, List.cons_append, <- posWordMunn_cons]
                have hv' := list_map_inj (fun _ _ e => by injection e) (List.append_cancel_right (posWordMunn_inj heq))
                injection hv' with _ hv''; rw [h1, hv'']
            . exact False.elim (hnz (by simp [h1, SemiringStr.zero_mul]))
        . simp only [hT, ite_false]
          refine sumOver_allZero (K := QPlusInfty) _ _ (fun p h12 => Classical.byContradiction (fun hnz => by
            cases p with
            | mk T1 T2 =>
            by_cases h1 : T1 = twR
            . have hnz2 : Not (rSem T2 = SemiringStr.zero) := fun h0 => hnz (by rw [h0, SemiringStr.mul_zero])
              match rSem_nz hnz2 with
              | Exists.intro v' (And.intro hv' _) =>
                subst hv'
                have hTeq : T = posWordMunn ((true :: v').map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) := by
                  rw [<- h12, h1]; dsimp only [twR]; rw [List.map_cons, List.cons_append, <- posWordMunn_cons]
                have hfin := extractBoolsWithEmark_word (true :: v'); rw [<- hTeq, he] at hfin
                injection hfin with hvv; rw [hvv] at hT; exact hT hTeq
            . exact hnz (by simp [h1, SemiringStr.zero_mul])))

private def binBodySem (T : MunnTree (TwoWayAlpha Bool)) : QPlusInfty :=
  match extractBoolsWithEmark T.fin with
  | some w =>
    if T = posWordMunn (w.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])
    then QPlusInfty.finite (binFracRat w) else SemiringStr.zero
  | none => SemiringStr.zero

private theorem binBody_word_sum (w : List Bool) :
    SumOver QPlusInfty
      (fun p : Prod (MunnTree (TwoWayAlpha Bool)) (MunnTree (TwoWayAlpha Bool)) =>
        MonoidStr.mul p.1 p.2 = posWordMunn (w.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]))
      (fun p => SemiringStr.mul (boolStarSem halfQ p.1) (binMidSem p.2))
      (QPlusInfty.finite (binFracRat w)) := by
  induction w with
  | nil =>
    have hz : QPlusInfty.finite (binFracRat []) = SemiringStr.zero := rfl
    rw [hz]
    refine sumOver_allZero (K := QPlusInfty) _ _ (fun p h12 => Classical.byContradiction (fun hnz => by
      have hnz1 : Not (boolStarSem halfQ p.1 = SemiringStr.zero) :=
        fun h0 => hnz (by rw [h0, SemiringStr.zero_mul])
      have hnz2 : Not (binMidSem p.2 = SemiringStr.zero) :=
        fun h0 => hnz (by rw [h0, SemiringStr.mul_zero])
      match boolStarSem_nz hnz1, binMidSem_nz hnz2 with
      | Exists.intro u (And.intro hu _), Exists.intro v (And.intro hv _) =>
        have heq : posWordMunn (((u ++ true :: v).map TwoWayAlpha.letter) ++ [TwoWayAlpha.emark]) =
            posWordMunn ([].map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) := by
          rw [<- h12, hu, hv]; dsimp only [letterWordMunn]
          simp only [List.map_append, List.append_assoc, posWordMunn_append]
        have hlen := congrArg List.length (posWordMunn_inj heq)
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hlen; omega))
  | cons b ws ih =>
    let P1 : Prod (MunnTree (TwoWayAlpha Bool)) (MunnTree (TwoWayAlpha Bool)) -> Prop :=
      fun p => MonoidStr.mul p.1 p.2 = posWordMunn ((b :: ws).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) /\
        p.1 = MonoidStr.one
    let P2 : Prod (MunnTree (TwoWayAlpha Bool)) (MunnTree (TwoWayAlpha Bool)) -> Prop :=
      fun p => MonoidStr.mul p.1 p.2 = posWordMunn ((b :: ws).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) /\
        Not (p.1 = MonoidStr.one)
    let f : Prod (MunnTree (TwoWayAlpha Bool)) (MunnTree (TwoWayAlpha Bool)) -> QPlusInfty :=
      fun p => SemiringStr.mul (boolStarSem halfQ p.1) (binMidSem p.2)
    have h1 : SumOver QPlusInfty P1 f (if b then halfQ else SemiringStr.zero) := by
      cases b with
      | false =>
        refine sumOver_allZero (K := QPlusInfty) P1 f (fun p h =>
          Classical.byContradiction (fun hnz => by
            have hnz2 : Not (binMidSem p.2 = SemiringStr.zero) :=
              fun h0 => hnz (by dsimp only [f]; rw [h0, SemiringStr.mul_zero])
            match binMidSem_nz hnz2 with
            | Exists.intro _ (And.intro hv _) =>
              have h1' : p.1 = MonoidStr.one := h.2
              have h12 : MonoidStr.mul p.1 p.2 =
                  posWordMunn ((false :: ws).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) := h.1
              rw [h1', MonoidStr.one_mul, hv] at h12
              cases posWordMunn_inj h12))
      | true =>
        refine sumOver_support_unique P1 f
          (MonoidStr.one, posWordMunn ((true :: ws).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])) halfQ
          (And.intro (MonoidStr.one_mul _) rfl) ?_ ?_
        . have hb1 : boolStarSem halfQ MonoidStr.one = SemiringStr.one := boolStarSem_letter halfQ []
          dsimp only [f]; rw [hb1, binMidSem_word ws, SemiringStr.one_mul]
        . intro p h _
          cases p with
          | mk T1 T2 =>
          have h1' : T1 = MonoidStr.one := h.2
          have h12 : MonoidStr.mul T1 T2 =
              posWordMunn ((true :: ws).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) := h.1
          subst h1'; rw [MonoidStr.one_mul] at h12; subst h12; rfl
    let xb := munnGen (.pos (TwoWayAlpha.letter b))
    have h2 : SumOver QPlusInfty P2 f (SemiringStr.mul halfQ (QPlusInfty.finite (binFracRat ws))) := by
      let Pws : Prod (MunnTree (TwoWayAlpha Bool)) (MunnTree (TwoWayAlpha Bool)) -> Prop :=
        fun p => MonoidStr.mul p.1 p.2 = posWordMunn (ws.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])
      have hmul := (sumOver_support Pws (fun p => SemiringStr.mul halfQ (f p)) _).mp
        (sumOver_mul_left (K := QPlusInfty) halfQ ih)
      refine (sumOver_support P2 f _).mpr ?_
      let toB : Prod (MunnTree (TwoWayAlpha Bool)) (MunnTree (TwoWayAlpha Bool)) ->
          Prod (MunnTree (TwoWayAlpha Bool)) (MunnTree (TwoWayAlpha Bool)) := fun p => (MonoidStr.mul xb p.1, p.2)
      let toA : Prod (MunnTree (TwoWayAlpha Bool)) (MunnTree (TwoWayAlpha Bool)) ->
          Prod (MunnTree (TwoWayAlpha Bool)) (MunnTree (TwoWayAlpha Bool)) := fun p => (evalMunn p.1.fin.tail, p.2)
      have htail : forall b0 u0, evalMunn (letterWordMunn (b0 :: u0)).fin.tail = letterWordMunn u0 := by
        intro b0 u0; dsimp only [letterWordMunn]; rw [posWordMunn_fin, List.map_cons, List.map_cons]; rfl
      refine (sumOver_bijection toB toA ?_ ?_ _).mp hmul
      . intro p h
        cases p with
        | mk T1 T2 =>
        have hm12 : Pws (T1, T2) := h.1
        have hnz : Not (SemiringStr.mul halfQ (f (T1, T2)) = SemiringStr.zero) := h.2
        have hnz1 : Not (boolStarSem halfQ T1 = SemiringStr.zero) :=
          fun h0 => hnz (by dsimp only [f]; rw [h0, SemiringStr.zero_mul, SemiringStr.mul_zero])
        match boolStarSem_nz hnz1 with
        | Exists.intro u (And.intro hu _) =>
          subst hu
          have hval : f (toB (letterWordMunn u, T2)) = SemiringStr.mul halfQ (f (letterWordMunn u, T2)) := by
            dsimp only [toB, f, xb]; rw [<- letterWordMunn_cons, boolStarSem_letter, boolStarSem_letter]
            change SemiringStr.mul (SemiringStr.mul halfQ (powK halfQ u.length)) (binMidSem T2) =
              SemiringStr.mul halfQ (SemiringStr.mul (powK halfQ u.length) (binMidSem T2))
            exact SemiringStr.mul_assoc _ _ _
          refine And.intro (And.intro (And.intro ?_ ?_) (by rw [hval]; exact hnz)) (And.intro ?_ hval)
          . dsimp only [toB]; rw [MonoidStr.mul_assoc, hm12]
            dsimp only [xb]; rw [List.map_cons, List.cons_append, posWordMunn_cons]
          . intro hnil
            have hf := congrArg (fun T : MunnTree (TwoWayAlpha Bool) => T.fin.length) hnil
            dsimp only [toB, xb] at hf; rw [<- letterWordMunn_cons, letterWordMunn_fin_len] at hf; cases hf
          . dsimp only [toA, toB, xb]; rw [<- letterWordMunn_cons, htail]
      . intro p h
        cases p with
        | mk T1 T2 =>
        have h12 : MonoidStr.mul T1 T2 =
            posWordMunn ((b :: ws).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) := h.1.1
        have hne : Not (T1 = MonoidStr.one) := h.1.2
        have hnz : Not (f (T1, T2) = SemiringStr.zero) := h.2
        have hnz1 : Not (boolStarSem halfQ T1 = SemiringStr.zero) :=
          fun h0 => hnz (by dsimp only [f]; rw [h0, SemiringStr.zero_mul])
        have hnz2 : Not (binMidSem T2 = SemiringStr.zero) :=
          fun h0 => hnz (by dsimp only [f]; rw [h0, SemiringStr.mul_zero])
        match boolStarSem_nz hnz1, binMidSem_nz hnz2 with
        | Exists.intro u (And.intro hu _), Exists.intro v (And.intro hv _) =>
          subst hu; subst hv
          cases u with
          | nil => exact False.elim (hne rfl)
          | cons b' us =>
            have heq : posWordMunn (((b' :: us ++ true :: v).map TwoWayAlpha.letter) ++ [TwoWayAlpha.emark]) =
                posWordMunn (((b :: ws).map TwoWayAlpha.letter) ++ [TwoWayAlpha.emark]) := by
              rw [<- h12]; dsimp only [letterWordMunn]
              simp only [List.map_append, List.append_assoc, posWordMunn_append]
            have heq2 := list_map_inj (fun _ _ e => by injection e) (List.append_cancel_right (posWordMunn_inj heq))
            injection heq2 with hb hus
            have hb' : b' = b := hb
            have hT1eq : letterWordMunn (b' :: us) = letterWordMunn (b :: us) := by rw [hb']
            have hval : SemiringStr.mul halfQ (f (toA (letterWordMunn (b' :: us),
                posWordMunn ((true :: v).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])))) =
                f (letterWordMunn (b' :: us),
                posWordMunn ((true :: v).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])) := by
              rw [hT1eq]; dsimp only [toA, f]; rw [htail, boolStarSem_letter, boolStarSem_letter]
              change SemiringStr.mul halfQ (SemiringStr.mul (powK halfQ us.length) _) =
                SemiringStr.mul (SemiringStr.mul halfQ (powK halfQ us.length)) _
              exact (SemiringStr.mul_assoc _ _ _).symm
            refine And.intro (And.intro ?_ (by rw [hval]; exact hnz)) (And.intro ?_ hval)
            . rw [hT1eq]; dsimp only [Pws, toA]; rw [htail]; dsimp only [letterWordMunn]
              have htmp : us ++ true :: v = ws := hus
              rw [<- htmp]; simp only [List.map_append, List.append_assoc, posWordMunn_append]
            . rw [hT1eq]; dsimp only [toB, toA, xb]; rw [htail, <- letterWordMunn_cons]
    have hdisj : forall p, Not (P1 p /\ P2 p) := fun _ h => h.2.2 h.1.2
    have htot := sumOver_disjoint_union hdisj h1 h2
    have hsum : SemiringStr.add (if b then halfQ else SemiringStr.zero)
        (SemiringStr.mul halfQ (QPlusInfty.finite (binFracRat ws))) =
        QPlusInfty.finite (binFracRat (b :: ws)) := by
      cases b with
      | false => simp [binFracRat, SemiringStr.zero_add]; rfl
      | true => rfl
    rw [hsum] at htot
    refine (sumOver_congr (fun p => Iff.intro (fun hor => by rcases hor with h | h <;> exact h.1) (fun hm => ?_))
      (fun _ _ => rfl)).mp htot
    by_cases h1' : p.1 = MonoidStr.one
    . exact Or.inl (And.intro hm h1')
    . exact Or.inr (And.intro hm h1')

private theorem binBody_isSem :
    (WExp.mul (.star (boolStarStep halfQ))
      (WExp.mul (WExp.mul (.const halfQ) (.gen twR))
        (WExp.mul (.star (boolStarStep SemiringStr.one)) (.gen twE)))).IsSem binBodySem := by
  refine WExp.IsSem.mul (boolStar_isSem halfQ) binMid_isSem (fun T => ?_)
  cases he : extractBoolsWithEmark T.fin with
  | none =>
    have hbz : binBodySem T = SemiringStr.zero := by simp [binBodySem, he]
    rw [hbz]
    refine sumOver_allZero (K := QPlusInfty) _ _ (fun p h12 => Classical.byContradiction (fun hnz => by
      have hnz1 : Not (boolStarSem halfQ p.1 = SemiringStr.zero) :=
        fun h0 => hnz (by rw [h0, SemiringStr.zero_mul])
      have hnz2 : Not (binMidSem p.2 = SemiringStr.zero) :=
        fun h0 => hnz (by rw [h0, SemiringStr.mul_zero])
      match boolStarSem_nz hnz1, binMidSem_nz hnz2 with
      | Exists.intro u (And.intro hu _), Exists.intro v (And.intro hv _) =>
        have hTeq : T = posWordMunn ((u ++ true :: v).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) := by
          rw [<- h12, hu, hv]; dsimp only [letterWordMunn]
          simp only [List.map_append, List.append_assoc, posWordMunn_append]
        have hfin := extractBoolsWithEmark_word (u ++ true :: v); rw [<- hTeq, he] at hfin; cases hfin))
  | some w =>
    dsimp only [binBodySem]; rw [he]
    by_cases hT : T = posWordMunn (w.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])
    . simp only [hT, ite_true]; exact binBody_word_sum w
    . simp only [hT, ite_false]
      refine sumOver_allZero (K := QPlusInfty) _ _ (fun p h12 => Classical.byContradiction (fun hnz => by
        have hnz1 : Not (boolStarSem halfQ p.1 = SemiringStr.zero) :=
          fun h0 => hnz (by rw [h0, SemiringStr.zero_mul])
        have hnz2 : Not (binMidSem p.2 = SemiringStr.zero) :=
          fun h0 => hnz (by rw [h0, SemiringStr.mul_zero])
        match boolStarSem_nz hnz1, binMidSem_nz hnz2 with
        | Exists.intro u (And.intro hu _), Exists.intro v (And.intro hv _) =>
          have hTeq : T = posWordMunn ((u ++ true :: v).map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) := by
            rw [<- h12, hu, hv]; dsimp only [letterWordMunn]
            simp only [List.map_append, List.append_assoc, posWordMunn_append]
          have hfin := extractBoolsWithEmark_word (u ++ true :: v); rw [<- hTeq, he] at hfin
          injection hfin with huw; rw [huw] at hT; exact hT hTeq))

/-- Binary-fraction semantics for `binFracWExp` over `QPlusInfty` and `MunnTree (TwoWayAlpha Bool)`. -/
def binFracSem (T : MunnTree (TwoWayAlpha Bool)) : QPlusInfty :=
  match extractTwoWayBools T.fin with
  | some w => if T = twoWayWordMunn w then QPlusInfty.finite (binFracRat w) else SemiringStr.zero
  | none => SemiringStr.zero

/-- `binFracWExp` realizes `binFracSem` over `QPlusInfty` (`Section 7`). -/
theorem binFracWExp_isSem : binFracWExp.IsSem binFracSem := by
  refine WExp.IsSem.mul (WExp.IsSem.gen twB _ (fun _ => rfl)) binBody_isSem (fun T => ?_)
  have body_nz : forall {T2}, Not (binBodySem T2 = SemiringStr.zero) ->
      Exists fun w : List Bool => T2 = posWordMunn (w.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]) /\
        binBodySem T2 = QPlusInfty.finite (binFracRat w) := by
    intro T2 h
    cases he : extractBoolsWithEmark T2.fin with
    | none => exfalso; apply h; simp [binBodySem, he]
    | some w =>
      by_cases hT : T2 = posWordMunn (w.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])
      . exact Exists.intro w (And.intro hT (by dsimp only [binBodySem]; rw [he]; simp [hT]))
      . exfalso; apply h; simp [binBodySem, he, hT]
  cases he : extractTwoWayBools T.fin with
  | none =>
    have hfz : binFracSem T = SemiringStr.zero := by simp [binFracSem, he]
    rw [hfz]
    refine sumOver_allZero (K := QPlusInfty) _ _ (fun p h12 => Classical.byContradiction (fun hnz => by
      cases p with
      | mk T1 T2 =>
      by_cases h1 : T1 = twB
      . have hnz2 : Not (binBodySem T2 = SemiringStr.zero) := fun h0 => hnz (by rw [h0, SemiringStr.mul_zero])
        match body_nz hnz2 with
        | Exists.intro w (And.intro hw _) =>
          subst hw
          have hTeq : T = twoWayWordMunn w := by
            rw [<- h12, h1]; dsimp only [twoWayWordMunn, twoWayTape, twB]
            rw [List.singleton_append, List.cons_append, <- posWordMunn_cons]
          have hfin := extractTwoWayBools_word w; rw [<- hTeq, he] at hfin; cases hfin
      . exact hnz (by simp [h1, SemiringStr.zero_mul])))
  | some w =>
    dsimp only [binFracSem]; rw [he]
    by_cases hT : T = twoWayWordMunn w
    . simp only [hT, ite_true]
      refine sumOver_support_unique _ _ (twB, posWordMunn (w.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark]))
          (QPlusInfty.finite (binFracRat w)) ?_ ?_ ?_
      . dsimp only [twoWayWordMunn, twoWayTape, twB]
        rw [List.singleton_append, List.cons_append, <- posWordMunn_cons]
      . have hbv : binBodySem (posWordMunn (w.map TwoWayAlpha.letter ++ [TwoWayAlpha.emark])) =
            QPlusInfty.finite (binFracRat w) := by
          dsimp only [binBodySem]; rw [extractBoolsWithEmark_word w]; simp only [ite_true]
        simp [hbv, SemiringStr.one_mul]
      . intro p h12 hnz
        cases p with
        | mk T1 T2 =>
        by_cases h1 : T1 = twB
        . have hnz2 : Not (binBodySem T2 = SemiringStr.zero) := fun h0 => hnz (by rw [h0, SemiringStr.mul_zero])
          match body_nz hnz2 with
          | Exists.intro w' (And.intro hw' _) =>
            subst hw'
            have hTeq : twoWayWordMunn w = twoWayWordMunn w' := by
              rw [<- h12, h1]; dsimp only [twoWayWordMunn, twoWayTape, twB]
              rw [List.singleton_append, List.cons_append, <- posWordMunn_cons]
            rw [twoWayWordMunn_inj hTeq.symm, h1]
        . exact False.elim (hnz (by simp [h1, SemiringStr.zero_mul]))
    . simp only [hT, ite_false]
      refine sumOver_allZero (K := QPlusInfty) _ _ (fun p h12 => Classical.byContradiction (fun hnz => by
        cases p with
        | mk T1 T2 =>
        by_cases h1 : T1 = twB
        . have hnz2 : Not (binBodySem T2 = SemiringStr.zero) := fun h0 => hnz (by rw [h0, SemiringStr.mul_zero])
          match body_nz hnz2 with
          | Exists.intro w' (And.intro hw' _) =>
            subst hw'
            have hTeq : T = twoWayWordMunn w' := by
              rw [<- h12, h1]; dsimp only [twoWayWordMunn, twoWayTape, twB]
              rw [List.singleton_append, List.cons_append, <- posWordMunn_cons]
            have hfin := extractTwoWayBools_word w'; rw [<- hTeq, he] at hfin
            injection hfin with hww; exact hT (hTeq.trans (congrArg twoWayWordMunn hww.symm))
        . exact hnz (by simp [h1, SemiringStr.zero_mul])))

/-- Evaluation identity: on `twoWayWordMunn w`, `binFracSem` equals `0.w = binFracRat w`. -/
theorem binFracSem_twoWay (w : List Bool) :
    binFracSem (twoWayWordMunn w) = QPlusInfty.finite (binFracRat w) := by
  dsimp only [binFracSem]; rw [extractTwoWayBools_word w]; simp only [ite_true]


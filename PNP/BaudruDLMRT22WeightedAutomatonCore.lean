/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BaudruDLMRT22RationallyAdditiveCore
import PNP.BaudruDLMRT22ConcreteSemiringsCore
import PNP.BaudruDLMRT22CountableKleeneCore
import PNP.BaudruDLMRT22RegularLanguageSemiringCore

/-!
# Weighted Automata, Circuit Evaluation, and Glushkov Position Construction (Baudru et al. 2022)

Independent pure-Lean formalization of weighted automata over pre-rational monoids
(`Baudru et al. 2022`, `doi:10.4230/LIPIcs.CSL.2022.6`, `arXiv:2110.12395v1`):

1. Finite-state `K`-weighted automata `WAutomaton K M`, regular accepting-run DFA `runDFA`,
   universal validity over pre-rational monoids (**Theorem 9**), effective circuit evaluation
   (**Proposition 10**), weight mapping (`mapWeight`), and zero-weight pruning (`pruneZero_sem`).
2. Glushkov position automaton (`glushkovWAutomaton`), linear-regex path equivalence
   (`glushkovPath_iff_lang`), and exact semantic equivalence (`glushkovWAutomaton_sem`).
-/

set_option autoImplicit false

namespace PNP.Baudru21

/-! ## Section 1: Weighted Automata, Theorem 9, Proposition 10, and `pruneZero` -/

/-- A finite-state `K`-weighted automaton over monoid `M` (`Definition 6`). -/
structure WAutomaton (K M : Type) where
  Q : Type
  [finQ : FinAlpha Q]
  [decQ : DecidableEq Q]
  E : Type
  [finE : FinAlpha E]
  [decE : DecidableEq E]
  src : E -> Q
  dst : E -> Q
  label : E -> M
  weight : E -> K
  isInit : Q -> Bool
  isFinal : Q -> Bool

attribute [instance] WAutomaton.finQ WAutomaton.decQ WAutomaton.finE WAutomaton.decE

/-- DFA state space recognizing accepting edge-paths of a `WAutomaton`. -/
inductive RunState (Q : Type) : Type
  | start : RunState Q
  | atQ : Q -> RunState Q
  | dead : RunState Q
  deriving DecidableEq

private theorem nodup_map_inj {alpha beta : Type} {f : alpha -> beta}
    (hf : forall x y, f x = f y -> x = y) {xs : List alpha} (hn : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hc := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (ih hc.2))
    match List.mem_map.mp hm with
    | Exists.intro y (And.intro hym heq) => exact hc.1 (Eq.subst (hf y x heq) hym)

/-- `FinAlpha` instance for `RunState Q`. -/
instance {Q : Type} [FinAlpha Q] : FinAlpha (RunState Q) where
  univ := RunState.start :: RunState.dead :: (FinAlpha.univ : List Q).map RunState.atQ
  mem_univ s := by
    cases s with
    | start => exact List.Mem.head _
    | dead => exact List.Mem.tail _ (List.Mem.head _)
    | atQ q =>
      exact List.Mem.tail _ (List.Mem.tail _ (List.mem_map.mpr (Exists.intro q (And.intro (FinAlpha.mem_univ q) rfl))))
  nodup_univ := by
    have hmap : ((FinAlpha.univ : List Q).map RunState.atQ).Nodup :=
      nodup_map_inj (fun _ _ h => by injection h) FinAlpha.nodup_univ
    refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (List.nodup_cons.mpr (And.intro (fun hm2 => ?_) hmap)))
    . cases hm with
      | tail _ h2 =>
        match List.mem_map.mp h2 with
        | Exists.intro _ (And.intro _ he) => cases he
    . match List.mem_map.mp hm2 with
      | Exists.intro _ (And.intro _ he) => cases he

/-- Deterministic finite automaton over edge alphabet `A.E` recognizing accepting runs of `A`. -/
def WAutomaton.runDFA {K M : Type} (A : WAutomaton K M) : FinDFA A.E where
  Q := RunState A.Q
  start := .start
  step
    | .start, e => if A.isInit (A.src e) then .atQ (A.dst e) else .dead
    | .atQ q, e => if A.src e = q then .atQ (A.dst e) else .dead
    | .dead, _ => .dead
  accept
    | .start => (FinAlpha.univ : List A.Q).any (fun q => A.isInit q && A.isFinal q)
    | .atQ q => A.isFinal q
    | .dead => false

/-- Accepting-run predicate `R_A : List A.E -> Prop` (`FinDFA.Accepts A.runDFA`). -/
def WAutomaton.AcceptsRun {K M : Type} (A : WAutomaton K M) (w : List A.E) : Prop :=
  A.runDFA.Accepts w

private theorem runDFA_run_dead {K M : Type} (A : WAutomaton K M) (w : List A.E) :
    A.runDFA.run .dead w = .dead := by
  induction w with | nil => rfl | cons e w ih => exact ih

private theorem runDFA_accept_dead {K M : Type} (A : WAutomaton K M) (w : List A.E) :
    A.runDFA.accept (A.runDFA.run .dead w) = false := by
  rw [runDFA_run_dead]; rfl

private theorem runDFA_atQ_cons {K M : Type} (A : WAutomaton K M) (q : A.Q) (e : A.E) (es : List A.E)
    (ha : A.runDFA.accept (A.runDFA.run (.atQ q) (e :: es)) = true) :
    A.src e = q /\ A.runDFA.accept (A.runDFA.run (.atQ (A.dst e)) es) = true := by
  by_cases hs : A.src e = q
  . refine And.intro hs ?_
    have h1 : A.runDFA.step (.atQ q) e = .atQ (A.dst e) := by dsimp only [WAutomaton.runDFA]; simp [hs]
    change A.runDFA.accept (A.runDFA.run (A.runDFA.step (.atQ q) e) es) = true at ha
    rw [h1] at ha; exact ha
  . have h2 : A.runDFA.step (.atQ q) e = .dead := by dsimp only [WAutomaton.runDFA]; simp [hs]
    change A.runDFA.accept (A.runDFA.run (A.runDFA.step (.atQ q) e) es) = true at ha
    rw [h2, runDFA_accept_dead] at ha; cases ha

/-- Relational semantics of `WAutomaton`: `A.Sem m s` iff `SumOver K (R_A /\ label = m) weight s`. -/
def WAutomaton.Sem {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    (A : WAutomaton K M) (m : M) (s : K) : Prop :=
  letI : CountableType A.E := countableOfFinAlpha
  SumOver K (fun w : List A.E => A.AcceptsRun w /\ evalWord A.label w = m)
    (evalWordMult A.weight) s

/-- Existence of `A.Sem m s` for every `m : M` (`Definition 6` validity). -/
def WAutomaton.Valid {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    (A : WAutomaton K M) : Prop :=
  forall m : M, Exists fun s : K => A.Sem m s

/-- **Theorem 9 (Baudru et al. 2022):** Every weighted automaton over a pre-rational monoid is valid. -/
theorem weightedAutomaton_valid {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    (hpre : PreRationalMonoid M) (A : WAutomaton K M) : A.Valid := by
  intro m
  letI : CountableType A.E := countableOfFinAlpha
  have hreg_run : IsRegular A.AcceptsRun := Exists.intro A.runDFA (fun _ => Iff.rfl)
  have hreg_lbl : IsRegular (fun w : List A.E => evalWord A.label w = m) :=
    hpre A.E (evalWordMorphism A.label) m
  exact lemma8_regular_summable (isRegular_inter hreg_run hreg_lbl) A.weight

/-- Evaluable circuit computation (`Proposition 10`) using `EffectivePreRational M` and `StarOracle K`. -/
def evalAutomaton {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    (so : StarOracle K) (heff : EffectivePreRational M) (A : WAutomaton K M) (m : M) : K :=
  let prodDFA := FinDFA.prod A.runDFA (heff.dfaFor A.label m) Bool.and
  evalKExpr so.star A.weight (dfaToRegex prodDFA)

private theorem finDFA_prod_run {A : Type} (d1 d2 : FinDFA A) (comb : Bool -> Bool -> Bool)
    (q1 : d1.Q) (q2 : d2.Q) (w : List A) :
    (FinDFA.prod d1 d2 comb).run (q1, q2) w = (d1.run q1 w, d2.run q2 w) := by
  induction w generalizing q1 q2 with
  | nil => rfl
  | cons a w ih => exact ih (d1.step q1 a) (d2.step q2 a)

/-- **Proposition 10 (Baudru et al. 2022):** `evalAutomaton` computes the exact semantics of `A`. -/
theorem evalAutomaton_eq_sem {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    (so : StarOracle K) (heff : EffectivePreRational M) (A : WAutomaton K M) (m : M) :
    A.Sem m (evalAutomaton so heff A m) := by
  letI : CountableType A.E := countableOfFinAlpha
  let prodDFA := FinDFA.prod A.runDFA (heff.dfaFor A.label m) Bool.and
  have hlang : forall w : List A.E,
      (dfaToRegex prodDFA).Lang w <-> A.AcceptsRun w /\ evalWord A.label w = m := by
    intro w
    rw [dfaToRegex_spec]
    have hp : prodDFA.Accepts w <-> A.runDFA.Accepts w /\ (heff.dfaFor A.label m).Accepts w := by
      have hpr := finDFA_prod_run A.runDFA (heff.dfaFor A.label m) Bool.and
        A.runDFA.start (heff.dfaFor A.label m).start w
      change (FinDFA.prod A.runDFA (heff.dfaFor A.label m) Bool.and).accept
        ((FinDFA.prod A.runDFA (heff.dfaFor A.label m) Bool.and).run
          (A.runDFA.start, (heff.dfaFor A.label m).start) w) = true <-> _
      rw [hpr]
      exact iff_of_eq (Bool.and_eq_true _ _)
    exact hp.trans (and_congr Iff.rfl (heff.dfaFor_spec A.label m w))
  exact (sumOver_congr hlang (fun _ _ => rfl)).mp (unambigRegex_sum so A.weight (dfaToRegex_unambig prodDFA))

private def subtypeUniv {alpha : Type} (P : alpha -> Prop) [DecidablePred P] :
    List alpha -> List (Subtype P)
  | [] => []
  | a :: xs => if h : P a then Subtype.mk a h :: subtypeUniv P xs else subtypeUniv P xs

private theorem mem_subtypeUniv_iff {alpha : Type} (P : alpha -> Prop) [DecidablePred P]
    (xs : List alpha) (x : Subtype P) :
    Membership.mem (subtypeUniv P xs) x <-> Membership.mem xs x.val := by
  induction xs with
  | nil => refine Iff.intro (fun h => by cases h) (fun h => by cases h)
  | cons a ys ih =>
    simp only [subtypeUniv]
    split
    . next hp =>
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      . cases h with
        | head => exact List.Mem.head ys
        | tail _ ht => exact List.Mem.tail a (ih.mp ht)
      . cases h with
        | head =>
          cases x with | mk xv xp => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail _ (ih.mpr ht)
    . next hnp =>
      refine Iff.intro (fun h => List.Mem.tail a (ih.mp h)) (fun h => ?_)
      cases h with
      | head => exact False.elim (hnp x.property)
      | tail _ ht => exact ih.mpr ht

private theorem nodup_subtypeUniv {alpha : Type} (P : alpha -> Prop) [DecidablePred P]
    {xs : List alpha} (hn : xs.Nodup) : (subtypeUniv P xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a ys ih =>
    have hc := List.nodup_cons.mp hn
    simp only [subtypeUniv]
    split
    . exact List.nodup_cons.mpr (And.intro (fun hm => hc.1 ((mem_subtypeUniv_iff P ys _).mp hm)) (ih hc.2))
    . exact ih hc.2

/-- Construct a `FinAlpha` instance on any decidable predicate subtype `Subtype P`. -/
@[instance_reducible]
def subtypeFinAlpha {alpha : Type} [FinAlpha alpha] (P : alpha -> Prop) [DecidablePred P] :
    FinAlpha (Subtype P) where
  univ := subtypeUniv P FinAlpha.univ
  mem_univ x := (mem_subtypeUniv_iff P FinAlpha.univ x).mpr (FinAlpha.mem_univ x.val)
  nodup_univ := nodup_subtypeUniv P FinAlpha.nodup_univ

/-- Map transition weights of a `WAutomaton` through `f : K1 -> K2`. -/
def WAutomaton.mapWeight {K1 K2 M : Type} (A : WAutomaton K1 M) (f : K1 -> K2) : WAutomaton K2 M where
  Q := A.Q
  E := A.E
  src := A.src
  dst := A.dst
  label := A.label
  weight e := f (A.weight e)
  isInit := A.isInit
  isFinal := A.isFinal

/-- Prune all zero-weight transitions from `A` (`Repaired Theorem 19`). -/
def WAutomaton.pruneZero {K M : Type} [SemiringStr K] [DecidableEq K] (A : WAutomaton K M) :
    WAutomaton K M where
  Q := A.Q
  finQ := A.finQ
  decQ := A.decQ
  E := Subtype (fun e : A.E => Not (A.weight e = SemiringStr.zero))
  finE := subtypeFinAlpha _
  decE := inferInstance
  src e := A.src e.val
  dst e := A.dst e.val
  label e := A.label e.val
  weight e := A.weight e.val
  isInit := A.isInit
  isFinal := A.isFinal

private theorem pruneZero_runDFA_run {K M : Type} [SemiringStr K] [DecidableEq K]
    (A : WAutomaton K M) (s : RunState A.Q) (u : List A.pruneZero.E) :
    A.pruneZero.runDFA.run s u = A.runDFA.run s (u.map Subtype.val) := by
  induction u generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases s with
    | start => exact ih _
    | atQ q => exact ih _
    | dead => exact ih _

private theorem pruneZero_acceptsRun {K M : Type} [SemiringStr K] [DecidableEq K]
    (A : WAutomaton K M) (u : List A.pruneZero.E) :
    A.pruneZero.AcceptsRun u <-> A.AcceptsRun (u.map Subtype.val) := by
  have hr : A.pruneZero.runDFA.run A.pruneZero.runDFA.start u =
      A.runDFA.run A.runDFA.start (u.map Subtype.val) := pruneZero_runDFA_run A .start u
  unfold WAutomaton.AcceptsRun FinDFA.Accepts
  rw [hr]
  cases hq : A.runDFA.run A.runDFA.start (u.map Subtype.val) <;> rfl

private theorem evalWord_map_val {A M : Type} [MonoidStr M] {P : A -> Prop}
    (f : A -> M) (u : List (Subtype P)) :
    evalWord (fun e : Subtype P => f e.val) u = evalWord f (u.map Subtype.val) := by
  induction u with
  | nil => rfl
  | cons e es ih => simp [evalWord, ih]

private theorem evalWordMult_map_val {K A : Type} [SemiringStr K] {P : A -> Prop}
    (f : A -> K) (u : List (Subtype P)) :
    evalWordMult (fun e : Subtype P => f e.val) u = evalWordMult f (u.map Subtype.val) := by
  induction u with
  | nil => rfl
  | cons e es ih => simp [evalWordMult, ih]

private theorem nonzero_mem_of_evalWordMult_ne_zero {K A : Type} [SemiringStr K]
    (f : A -> K) (w : List A) (hne : Not (evalWordMult f w = SemiringStr.zero)) :
    forall x, Membership.mem w x -> Not (f x = SemiringStr.zero) := by
  induction w with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    intro x hx hfx
    cases hx with
    | head =>
      apply hne; dsimp only [evalWordMult]; rw [hfx, SemiringStr.zero_mul]
    | tail _ ht =>
      have hne' : Not (evalWordMult f as = SemiringStr.zero) := fun hz => by
        apply hne; dsimp only [evalWordMult]; rw [hz, SemiringStr.mul_zero]
      exact ih hne' x ht hfx

private def toPruneRun {alpha : Type} (P : alpha -> Prop) [DecidablePred P] :
    List alpha -> List (Subtype P)
  | [] => []
  | a :: as => if h : P a then Subtype.mk a h :: toPruneRun P as else toPruneRun P as

private theorem toPruneRun_map {alpha : Type} (P : alpha -> Prop) [DecidablePred P]
    (w : List alpha) (h : forall x, Membership.mem w x -> P x) :
    (toPruneRun P w).map Subtype.val = w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    simp only [toPruneRun]
    split
    . exact congrArg (List.cons a) (ih (fun x hx => h x (List.Mem.tail a hx)))
    . next hno => exact False.elim (hno (h a (List.Mem.head as)))

private theorem map_val_inj {alpha : Type} {P : alpha -> Prop} {u v : List (Subtype P)}
    (h : u.map Subtype.val = v.map Subtype.val) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => cases h
  | cons a as ih =>
    cases v with
    | nil => cases h
    | cons b bs =>
      simp only [List.map_cons] at h
      injection h with hab htl
      have ha : a = b := Subtype.ext hab
      have hs : as = bs := ih htl
      rw [ha, hs]

/-- Pruning zero-weight transitions preserves automaton semantics (`Repaired Theorem 19`). -/
theorem WAutomaton.pruneZero_sem {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [DecidableEq K] (A : WAutomaton K M) (m : M) (s : K) :
    A.pruneZero.Sem m s <-> A.Sem m s := by
  letI : CountableType A.E := countableOfFinAlpha
  letI : CountableType A.pruneZero.E := countableOfFinAlpha
  dsimp only [WAutomaton.Sem]
  rw [sumOver_support _ _ s, sumOver_support (fun w => A.AcceptsRun w /\ evalWord A.label w = m) _ s]
  let toB : List A.pruneZero.E -> List A.E := List.map Subtype.val
  let toA : List A.E -> List A.pruneZero.E := toPruneRun (fun e : A.E => Not (A.weight e = SemiringStr.zero))
  refine sumOver_bijection toB toA (fun u hu => ?_) (fun w hw => ?_) s
  . have h1 : A.AcceptsRun (toB u) := (pruneZero_acceptsRun A u).mp hu.1.1
    have h2 : evalWord A.label (toB u) = m :=
      (evalWord_map_val (P := fun e : A.E => Not (A.weight e = SemiringStr.zero)) A.label u).symm.trans hu.1.2
    have h3 : Not (evalWordMult A.weight (toB u) = SemiringStr.zero) := by
      have hw : evalWordMult A.pruneZero.weight u = evalWordMult A.weight (toB u) :=
        evalWordMult_map_val (P := fun e : A.E => Not (A.weight e = SemiringStr.zero)) A.weight u
      rw [<- hw]; exact hu.2
    have hall : forall x, Membership.mem (toB u) x -> Not (A.weight x = SemiringStr.zero) :=
      nonzero_mem_of_evalWordMult_ne_zero A.weight (toB u) h3
    exact And.intro (And.intro (And.intro h1 h2) h3)
      (And.intro (map_val_inj (toPruneRun_map _ (toB u) hall))
        (evalWordMult_map_val (P := fun e : A.E => Not (A.weight e = SemiringStr.zero)) A.weight u).symm)
  . have hall : forall x, Membership.mem w x -> Not (A.weight x = SemiringStr.zero) :=
      nonzero_mem_of_evalWordMult_ne_zero A.weight w hw.2
    have hmap : (toA w).map Subtype.val = w := toPruneRun_map _ w hall
    have hacc : A.pruneZero.AcceptsRun (toA w) :=
      (pruneZero_acceptsRun A (toA w)).mpr (by rw [hmap]; exact hw.1.1)
    have hlbl : evalWord A.pruneZero.label (toA w) = m := by
      have hl : evalWord A.pruneZero.label (toA w) = evalWord A.label ((toA w).map Subtype.val) :=
        evalWord_map_val (P := fun e : A.E => Not (A.weight e = SemiringStr.zero)) A.label (toA w)
      rw [hl, hmap]; exact hw.1.2
    have hnz : Not (evalWordMult A.pruneZero.weight (toA w) = SemiringStr.zero) := by
      have hw' : evalWordMult A.pruneZero.weight (toA w) = evalWordMult A.weight ((toA w).map Subtype.val) :=
        evalWordMult_map_val (P := fun e : A.E => Not (A.weight e = SemiringStr.zero)) A.weight (toA w)
      rw [hw', hmap]; exact hw.2
    exact And.intro (And.intro (And.intro hacc hlbl) hnz) (And.intro hmap (by
      have hw' : evalWordMult A.pruneZero.weight (toA w) = evalWordMult A.weight ((toA w).map Subtype.val) :=
        evalWordMult_map_val (P := fun e : A.E => Not (A.weight e = SemiringStr.zero)) A.weight (toA w)
      rw [hw', hmap]))

/-! ## Section 2: Glushkov Position Automaton and Semantic Equivalence -/

private theorem glushkovChain_append {A : Type} [DecidableEq A] {F R : KleeneRegex A}
    (hfol : forall a b, krFollow F a b = true -> krFollow R a b = true)
    {x : A} {xs v : List A} (hch : GlushkovChain F x xs)
    (hjoin : forall a, krLast F a = true -> match v with
      | [] => krLast R a = true | y :: ys => krFollow R a y = true /\ GlushkovChain R y ys) :
    GlushkovChain R x (xs ++ v) := by
  induction xs generalizing x with
  | nil =>
    cases v with
    | nil => exact hjoin x hch
    | cons _ _ => exact hjoin x hch
  | cons z zs ih => exact And.intro (hfol x z hch.1) (ih hch.2)

private theorem glushkovChain_mono {A : Type} [DecidableEq A] {F R : KleeneRegex A}
    (hl : forall a, krLast F a = true -> krLast R a = true)
    (hf : forall a b, krFollow F a b = true -> krFollow R a b = true)
    {x : A} {xs : List A} (hch : GlushkovChain F x xs) : GlushkovChain R x xs := by
  have h := glushkovChain_append hf (v := []) hch (fun a ha => hl a ha)
  simpa using h

private theorem glushkovPath_complete {A : Type} [DecidableEq A] (r : KleeneRegex A) (w : List A)
    (hw : r.Lang w) : GlushkovPath r w := by
  induction r generalizing w with
  | empty => cases hw
  | eps => rw [hw]; rfl
  | atom a => rw [hw]; exact And.intro (decide_eq_true rfl) (decide_eq_true rfl)
  | alt F G ihF ihG =>
    cases w with
    | nil => exact (krNull_iff_lang_nil (.alt F G)).mpr hw
    | cons x xs =>
      cases hw with
      | inl hF =>
        have gp := ihF (x :: xs) hF
        exact And.intro ((Bool.or_eq_true _ _).mpr (Or.inl gp.1))
          (glushkovChain_mono (R := .alt F G) (fun _ h => (Bool.or_eq_true _ _).mpr (Or.inl h))
            (fun _ _ h => (Bool.or_eq_true _ _).mpr (Or.inl h)) gp.2)
      | inr hG =>
        have gp := ihG (x :: xs) hG
        exact And.intro ((Bool.or_eq_true _ _).mpr (Or.inr gp.1))
          (glushkovChain_mono (R := .alt F G) (fun _ h => (Bool.or_eq_true _ _).mpr (Or.inr h))
            (fun _ _ h => (Bool.or_eq_true _ _).mpr (Or.inr h)) gp.2)
  | cat F G ihF ihG =>
    match hw with
    | Exists.intro (u, v) (And.intro hc (And.intro hu hv)) =>
      dsimp only at hc; rw [<- hc]
      have hF : GlushkovPath F u := ihF u hu
      have hG : GlushkovPath G v := ihG v hv
      have hmF : forall a b, krFollow F a b = true -> krFollow (.cat F G) a b = true := fun _ _ h =>
        (Bool.or_eq_true _ _).mpr (Or.inl ((Bool.or_eq_true _ _).mpr (Or.inl h)))
      have hmG : forall a b, krFollow G a b = true -> krFollow (.cat F G) a b = true := fun _ _ h =>
        (Bool.or_eq_true _ _).mpr (Or.inl ((Bool.or_eq_true _ _).mpr (Or.inr h)))
      have hlG : forall a, krLast G a = true -> krLast (.cat F G) a = true := fun a h => by
        dsimp only [krLast]; split <;> first | exact (Bool.or_eq_true _ _).mpr (Or.inr h) | exact h
      cases u with
      | nil =>
        cases v with
        | nil => exact (krNull_iff_lang_nil (.cat F G)).mpr (Exists.intro ([], []) (And.intro rfl (And.intro hu hv)))
        | cons y ys =>
          have hnF : krNull F = true := hF
          exact And.intro (by dsimp only [krFirst]; rw [hnF]; simp [hG.1])
            (glushkovChain_mono hlG hmG hG.2)
      | cons x xs =>
        have hfF : krFirst (.cat F G) x = true := by dsimp only [krFirst]; split <;> simp [hF.1]
        refine And.intro hfF (glushkovChain_append hmF hF.2 (fun a ha => ?_))
        cases v with
        | nil => have hnG : krNull G = true := hG; dsimp only [krLast]; rw [hnG]; simp [ha]
        | cons y ys =>
          exact And.intro ((Bool.or_eq_true _ _).mpr (Or.inr ((Bool.and_eq_true _ _).mpr (And.intro ha hG.1))))
            (glushkovChain_mono hlG hmG hG.2)
  | star F ihF =>
    match hw with
    | Exists.intro xs (And.intro hflat hxs) =>
      rw [<- hflat]; clear hflat
      induction xs with
      | nil => rfl
      | cons u xs ih =>
        have hF := ihF u (hxs u (List.Mem.head _))
        have ih' := ih (fun v hv => hxs v (List.Mem.tail _ hv))
        cases u with
        | nil => exact ih'
        | cons x us =>
          have hm : forall a b, krFollow F a b = true -> krFollow (.star F) a b = true :=
            fun _ _ h => (Bool.or_eq_true _ _).mpr (Or.inl h)
          refine And.intro hF.1 (glushkovChain_append hm hF.2 (fun a ha => ?_))
          cases hf : xs.flatten with
          | nil => exact ha
          | cons y ys =>
            rw [hf] at ih'
            exact And.intro ((Bool.or_eq_true _ _).mpr (Or.inr ((Bool.and_eq_true _ _).mpr (And.intro ha ih'.1)))) ih'.2

private theorem glushkovChain_cat_from_G {A : Type} [DecidableEq A] {F G : KleeneRegex A}
    (hdisj : forall a, krAtomMem F a -> krAtomMem G a -> False)
    {x : A} {xs : List A} (hxG : krAtomMem G x) (hch : GlushkovChain (.cat F G) x xs) :
    GlushkovChain G x xs := by
  induction xs generalizing x with
  | nil =>
    dsimp only [GlushkovChain, krLast] at hch
    dsimp only [GlushkovChain]; split at hch
    . cases (Bool.or_eq_true _ _).mp hch with
      | inl hF => exact False.elim (hdisj x (krLast_mem hF) hxG)
      | inr hG => exact hG
    . exact hch
  | cons y ys ih =>
    cases (Bool.or_eq_true _ _).mp hch.1 with
    | inl h12 =>
      cases (Bool.or_eq_true _ _).mp h12 with
      | inl hF => exact False.elim (hdisj x (krFollow_mem hF).1 hxG)
      | inr hG => exact And.intro hG (ih (krFollow_mem hG).2 hch.2)
    | inr h3 => exact False.elim (hdisj x (krLast_mem ((Bool.and_eq_true _ _).mp h3).1) hxG)

private theorem glushkovChain_cat_from_F {A : Type} [DecidableEq A] {F G : KleeneRegex A}
    (hdisj : forall a, krAtomMem F a -> krAtomMem G a -> False)
    {x : A} {xs : List A} (hxF : krAtomMem F x) (hch : GlushkovChain (.cat F G) x xs) :
    Exists fun u' => Exists fun v => xs = u' ++ v /\ GlushkovChain F x u' /\ GlushkovPath G v := by
  induction xs generalizing x with
  | nil =>
    dsimp only [GlushkovChain, krLast] at hch; split at hch
    . next hnG =>
      cases (Bool.or_eq_true _ _).mp hch with
      | inl hF => exact Exists.intro [] (Exists.intro [] (And.intro rfl (And.intro hF hnG)))
      | inr hG => exact False.elim (hdisj x hxF (krLast_mem hG))
    . exact False.elim (hdisj x hxF (krLast_mem hch))
  | cons y ys ih =>
    cases (Bool.or_eq_true _ _).mp hch.1 with
    | inl h12 =>
      cases (Bool.or_eq_true _ _).mp h12 with
      | inl hF =>
        match ih (krFollow_mem hF).2 hch.2 with
        | Exists.intro u' (Exists.intro v (And.intro hcat (And.intro hcF hpG))) =>
          exact Exists.intro (y :: u') (Exists.intro v (And.intro (by simp [hcat]) (And.intro (And.intro hF hcF) hpG)))
      | inr hG => exact False.elim (hdisj x hxF (krFollow_mem hG).1)
    | inr h3 =>
      have hb := (Bool.and_eq_true _ _).mp h3
      exact Exists.intro [] (Exists.intro (y :: ys) (And.intro rfl
        (And.intro hb.1 (And.intro hb.2 (glushkovChain_cat_from_G hdisj (krFirst_mem hb.2) hch.2)))))

private theorem glushkovChain_star_split {A : Type} [DecidableEq A] {F : KleeneRegex A}
    {x : A} {xs : List A} (hch : GlushkovChain (.star F) x xs) :
    Exists fun u' => Exists fun v => xs = u' ++ v /\ GlushkovChain F x u' /\ (v = [] \/ GlushkovPath (.star F) v) := by
  induction xs generalizing x with
  | nil => exact Exists.intro [] (Exists.intro [] (And.intro rfl (And.intro hch (Or.inl rfl))))
  | cons y ys ih =>
    cases (Bool.or_eq_true _ _).mp hch.1 with
    | inl hF =>
      match ih hch.2 with
      | Exists.intro u' (Exists.intro v (And.intro hcat (And.intro hcF hpS))) =>
        exact Exists.intro (y :: u') (Exists.intro v (And.intro (by simp [hcat]) (And.intro (And.intro hF hcF) hpS)))
    | inr hJ =>
      have hb := (Bool.and_eq_true _ _).mp hJ
      exact Exists.intro [] (Exists.intro (y :: ys) (And.intro rfl (And.intro hb.1 (Or.inr (And.intro hb.2 hch.2)))))

/-- Soundness and completeness of Glushkov paths on linear regexes (`Theorem 16`). -/
theorem glushkovPath_iff_lang {A : Type} [DecidableEq A] {r : KleeneRegex A}
    (hlin : LinearRegex r) (w : List A) : GlushkovPath r w <-> r.Lang w := by
  refine Iff.intro (fun hp => ?_) (glushkovPath_complete r w)
  induction r generalizing w with
  | empty => cases w with | nil => cases hp | cons _ _ => cases hp.1
  | eps => cases w with | nil => rfl | cons _ _ => cases hp.1
  | atom a =>
    cases w with
    | nil => cases hp
    | cons x xs =>
      cases xs with
      | nil => exact congrArg (fun z => [z]) (of_decide_eq_true hp.1)
      | cons _ _ => cases hp.2.1
  | alt F G ihF ihG =>
    cases w with
    | nil => exact (krNull_iff_lang_nil (.alt F G)).mp hp
    | cons x xs =>
      cases (Bool.or_eq_true _ _).mp hp.1 with
      | inl hFx =>
        refine Or.inl (ihF hlin.1 (x :: xs) (And.intro hFx ?_))
        have hm : forall z zs, krAtomMem F z -> GlushkovChain (.alt F G) z zs -> GlushkovChain F z zs := by
          intro z zs; induction zs generalizing z with
          | nil => intro hz hc; cases (Bool.or_eq_true _ _).mp hc with
            | inl h => exact h | inr h => exact False.elim (hlin.2.2 z hz (krLast_mem h))
          | cons y ys ih => intro hz hc; cases (Bool.or_eq_true _ _).mp hc.1 with
            | inl h => exact And.intro h (ih y (krFollow_mem h).2 hc.2)
            | inr h => exact False.elim (hlin.2.2 z hz (krFollow_mem h).1)
        exact hm x xs (krFirst_mem hFx) hp.2
      | inr hGx =>
        refine Or.inr (ihG hlin.2.1 (x :: xs) (And.intro hGx ?_))
        have hm : forall z zs, krAtomMem G z -> GlushkovChain (.alt F G) z zs -> GlushkovChain G z zs := by
          intro z zs; induction zs generalizing z with
          | nil => intro hz hc; cases (Bool.or_eq_true _ _).mp hc with
            | inl h => exact False.elim (hlin.2.2 z (krLast_mem h) hz) | inr h => exact h
          | cons y ys ih => intro hz hc; cases (Bool.or_eq_true _ _).mp hc.1 with
            | inl h => exact False.elim (hlin.2.2 z (krFollow_mem h).1 hz)
            | inr h => exact And.intro h (ih y (krFollow_mem h).2 hc.2)
        exact hm x xs (krFirst_mem hGx) hp.2
  | cat F G ihF ihG =>
    cases w with
    | nil => exact (krNull_iff_lang_nil (.cat F G)).mp hp
    | cons x xs =>
      have hfst : krFirst F x = true \/ (krNull F = true /\ krFirst G x = true) := by
        have h := hp.1; dsimp only [krFirst] at h; split at h
        . next hnF => cases (Bool.or_eq_true _ _).mp h with
            | inl h1 => exact Or.inl h1 | inr h2 => exact Or.inr (And.intro hnF h2)
        . exact Or.inl h
      cases hfst with
      | inl hFx =>
        cases glushkovChain_cat_from_F hlin.2.2 (krFirst_mem hFx) hp.2 with
        | intro u' h1 =>
          cases h1 with
          | intro v h2 =>
            exact Exists.intro (x :: u', v) (And.intro (by simp [h2.1])
              (And.intro (ihF hlin.1 (x :: u') (And.intro hFx h2.2.1)) (ihG hlin.2.1 v h2.2.2)))
      | inr hGx =>
        exact Exists.intro ([], x :: xs) (And.intro rfl (And.intro ((krNull_iff_lang_nil F).mp hGx.1)
          (ihG hlin.2.1 (x :: xs) (And.intro hGx.2 (glushkovChain_cat_from_G hlin.2.2 (krFirst_mem hGx.2) hp.2)))))
  | star F ihF =>
    have hstrong : forall (n : Nat) (w0 : List A),
        w0.length <= n -> GlushkovPath (KleeneRegex.star F) w0 -> (KleeneRegex.star F).Lang w0 := by
      intro n; induction n with
      | zero =>
        intro w0 hw0 _; have h0 : w0 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw0); subst h0
        dsimp only [KleeneRegex.Lang]
        exact Exists.intro ([] : List (List A)) (And.intro rfl (fun _ hm => by cases hm))
      | succ k ih =>
        intro w0 hw0 hp0
        cases w0 with
        | nil =>
          dsimp only [KleeneRegex.Lang]
          exact Exists.intro ([] : List (List A)) (And.intro rfl (fun _ hm => by cases hm))
        | cons x xs =>
          cases glushkovChain_star_split hp0.2 with
          | intro u' h1 =>
            cases h1 with
            | intro v h2 =>
              have hFu : F.Lang (x :: u') := ihF hlin (x :: u') (And.intro hp0.1 h2.2.1)
              cases h2.2.2 with
              | inl hnil =>
                have hxs : xs = u' := by rw [hnil, List.append_nil] at h2; exact h2.1
                rw [hxs]
                exact Exists.intro [x :: u'] (And.intro (List.append_nil _) (fun z hz => by
                  cases hz with | head => exact hFu | tail _ ht => cases ht))
              | inr hpV =>
                have hlen : v.length <= k := by
                  have hc : xs.length = u'.length + v.length := by rw [h2.1, List.length_append]
                  simp only [List.length_cons] at hw0; omega
                cases ih v hlen hpV with
                | intro zs hzs =>
                  refine Exists.intro ((x :: u') :: zs) (And.intro ?_ (fun z hz => ?_))
                  . rw [List.flatten_cons, hzs.1]; change x :: (u' ++ v) = x :: xs; rw [<- h2.1]
                  . cases hz with | head => exact hFu | tail _ ht => exact hzs.2 z ht
    exact hstrong w.length w (Nat.le_refl _) hp

private def glushkovEdgePred {n : Nat} (r : KleeneRegex (Fin n)) (p : Prod (Option (Fin n)) (Fin n)) : Prop :=
  (match p.1 with | none => krFirst r p.2 | some i => krFollow r i p.2) = true

private instance {n : Nat} (r : KleeneRegex (Fin n)) : DecidablePred (glushkovEdgePred r) :=
  fun p => Bool.decEq (match p.1 with | none => krFirst r p.2 | some i => krFollow r i p.2) true

/-- Glushkov position automaton for a `KleeneRegex (Fin n)` with weights `(lam, pi)` (`Theorem 16`). -/
def glushkovWAutomaton {K M : Type} {n : Nat} (r : KleeneRegex (Fin n))
    (lam : Fin n -> M) (pi : Fin n -> K) : WAutomaton K M where
  Q := Option (Fin n)
  E := Subtype (glushkovEdgePred r)
  finE := subtypeFinAlpha _
  src e := e.val.1
  dst e := some e.val.2
  label e := lam e.val.2
  weight e := pi e.val.2
  isInit | none => true | some _ => false
  isFinal | none => krNull r | some i => krLast r i

private def glushkovBuildRun {n : Nat} (r : KleeneRegex (Fin n))
    (q : Option (Fin n)) (p : List (Fin n)) : List (Subtype (glushkovEdgePred r)) :=
  match p with
  | [] => []
  | j :: js =>
    if h : glushkovEdgePred r (q, j) then
      Subtype.mk (q, j) h :: glushkovBuildRun r (some j) js
    else []

private theorem glushkovBuildRun_spec {K M : Type} {n : Nat} (r : KleeneRegex (Fin n))
    (lam : Fin n -> M) (pi : Fin n -> K) (p : List (Fin n)) (hp : GlushkovPath r p) :
    (glushkovWAutomaton r lam pi).AcceptsRun (glushkovBuildRun r none p) /\
    (glushkovBuildRun r none p).map (fun e => e.val.2) = p := by
  have hchain : forall (i : Fin n) (ps : List (Fin n)), GlushkovChain r i ps ->
      (glushkovWAutomaton r lam pi).runDFA.accept
        ((glushkovWAutomaton r lam pi).runDFA.run (.atQ (some i)) (glushkovBuildRun r (some i) ps)) = true /\
      (glushkovBuildRun r (some i) ps).map (fun e => e.val.2) = ps := by
    intro i ps; induction ps generalizing i with
    | nil => intro hc; exact And.intro hc rfl
    | cons j js ih =>
      intro hc
      have hfl : glushkovEdgePred r (some i, j) := hc.1
      have hdef : glushkovBuildRun r (some i) (j :: js) =
          Subtype.mk (some i, j) hfl :: glushkovBuildRun r (some j) js := by
        dsimp only [glushkovBuildRun]; split
        . rfl
        . next hno => exact False.elim (hno hfl)
      rw [hdef]; have ih' := ih j hc.2
      refine And.intro ?_ (congrArg (List.cons j) ih'.2)
      dsimp only [FinDFA.run, WAutomaton.runDFA, glushkovWAutomaton]
      simp only [ite_true]; exact ih'.1
  cases p with
  | nil =>
    refine And.intro ?_ rfl
    dsimp only [WAutomaton.AcceptsRun, FinDFA.Accepts, FinDFA.run, WAutomaton.runDFA]
    exact List.any_eq_true.mpr (Exists.intro none (And.intro (FinAlpha.mem_univ none) hp))
  | cons j js =>
    have hf : glushkovEdgePred r (none, j) := hp.1
    have hdef : glushkovBuildRun r none (j :: js) =
        Subtype.mk (none, j) hf :: glushkovBuildRun r (some j) js := by
      dsimp only [glushkovBuildRun]; split
      . rfl
      . next hno => exact False.elim (hno hf)
    rw [hdef]; have hc' := hchain j js hp.2
    refine And.intro ?_ (congrArg (List.cons j) hc'.2)
    dsimp only [WAutomaton.AcceptsRun, FinDFA.Accepts, FinDFA.run, WAutomaton.runDFA, glushkovWAutomaton]
    exact hc'.1

private theorem glushkovRun_to_path {K M : Type} {n : Nat} (r : KleeneRegex (Fin n))
    (lam : Fin n -> M) (pi : Fin n -> K) (w : List (glushkovWAutomaton r lam pi).E)
    (hw : (glushkovWAutomaton r lam pi).AcceptsRun w) :
    GlushkovPath r (w.map (fun e => e.val.2)) /\ glushkovBuildRun r none (w.map (fun e => e.val.2)) = w := by
  have hchain : forall (i : Fin n) (ws : List (glushkovWAutomaton r lam pi).E),
      (glushkovWAutomaton r lam pi).runDFA.accept
        ((glushkovWAutomaton r lam pi).runDFA.run (.atQ (some i)) ws) = true ->
      GlushkovChain r i (ws.map (fun e => e.val.2)) /\
      glushkovBuildRun r (some i) (ws.map (fun e => e.val.2)) = ws := by
    intro i ws; induction ws generalizing i with
    | nil => intro ha; exact And.intro ha rfl
    | cons e es ih =>
      intro ha
      have hcons := runDFA_atQ_cons (glushkovWAutomaton r lam pi) (some i) e es ha
      have hs : e.val.1 = some i := hcons.1
      have ha' : (glushkovWAutomaton r lam pi).runDFA.accept
          ((glushkovWAutomaton r lam pi).runDFA.run (.atQ (some e.val.2)) es) = true := hcons.2
      have ih' := ih e.val.2 ha'
      have hfl : glushkovEdgePred r (some i, e.val.2) := by
        have hp := e.property
        change (match e.val.1 with | none => krFirst r e.val.2 | some j => krFollow r j e.val.2) = true at hp
        rw [hs] at hp; exact hp
      refine And.intro (And.intro hfl ih'.1) ?_
      have hdef : glushkovBuildRun r (some i) (e.val.2 :: es.map (fun x => x.val.2)) =
          Subtype.mk (some i, e.val.2) hfl :: glushkovBuildRun r (some e.val.2) (es.map (fun x => x.val.2)) := by
        dsimp only [glushkovBuildRun]; split
        . rfl
        . next hno => exact False.elim (hno hfl)
      rw [List.map_cons, hdef, ih'.2]
      exact congrArg (fun z => z :: es) (Subtype.ext (Prod.ext hs.symm rfl))
  cases w with
  | nil =>
    dsimp only [WAutomaton.AcceptsRun, FinDFA.Accepts, FinDFA.run, WAutomaton.runDFA] at hw
    match List.any_eq_true.mp hw with
    | Exists.intro q (And.intro _ hq) =>
      cases q with | none => exact And.intro hq rfl | some _ => cases hq
  | cons e es =>
    cases hsrc : e.val.1 with
    | some _ =>
      have hdead : (glushkovWAutomaton r lam pi).runDFA.accept
          ((glushkovWAutomaton r lam pi).runDFA.run .start (e :: es)) = false := by
        change (glushkovWAutomaton r lam pi).runDFA.accept
          ((glushkovWAutomaton r lam pi).runDFA.run
            (if (glushkovWAutomaton r lam pi).isInit e.val.1 then .atQ (some e.val.2) else .dead) es) = false
        have hni : (glushkovWAutomaton r lam pi).isInit e.val.1 = false := by simp [glushkovWAutomaton, hsrc]
        rw [hni]; exact runDFA_accept_dead _ _
      exact False.elim (Bool.noConfusion (hw.symm.trans hdead))
    | none =>
      have hrun : (glushkovWAutomaton r lam pi).runDFA.run .start (e :: es) =
          (glushkovWAutomaton r lam pi).runDFA.run (.atQ (some e.val.2)) es := by
        change (glushkovWAutomaton r lam pi).runDFA.run
          (if (glushkovWAutomaton r lam pi).isInit e.val.1 then .atQ (some e.val.2) else .dead) es = _
        have hi : (glushkovWAutomaton r lam pi).isInit e.val.1 = true := by simp [glushkovWAutomaton, hsrc]
        rw [hi]; rfl
      have hacc : (glushkovWAutomaton r lam pi).runDFA.accept
          ((glushkovWAutomaton r lam pi).runDFA.run (.atQ (some e.val.2)) es) = true := by
        change (glushkovWAutomaton r lam pi).runDFA.accept
          ((glushkovWAutomaton r lam pi).runDFA.run .start (e :: es)) = true at hw
        rw [hrun] at hw; exact hw
      have ih' := hchain e.val.2 es hacc
      have hf : glushkovEdgePred r (none, e.val.2) := by
        have hp := e.property
        change (match e.val.1 with | none => krFirst r e.val.2 | some j => krFollow r j e.val.2) = true at hp
        rw [hsrc] at hp; exact hp
      refine And.intro (And.intro hf ih'.1) ?_
      have hdef : glushkovBuildRun r none (e.val.2 :: es.map (fun x => x.val.2)) =
          Subtype.mk (none, e.val.2) hf :: glushkovBuildRun r (some e.val.2) (es.map (fun x => x.val.2)) := by
        dsimp only [glushkovBuildRun]; split
        . rfl
        . next hno => exact False.elim (hno hf)
      rw [List.map_cons, hdef, ih'.2]
      exact congrArg (fun z => z :: es) (Subtype.ext (Prod.ext hsrc.symm rfl))

/-- Semantic equivalence of the Glushkov position automaton (`Theorem 16`). -/
theorem glushkovWAutomaton_sem {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] {n : Nat} {r : KleeneRegex (Fin n)} (hlin : LinearRegex r)
    (lam : Fin n -> M) (pi : Fin n -> K) (m : M) (s : K) :
    (glushkovWAutomaton r lam pi).Sem m s <->
      SumOver K (fun p : List (Fin n) => r.Lang p /\ evalWord lam p = m) (evalWordMult pi) s := by
  letI : CountableType (glushkovWAutomaton r lam pi).E := countableOfFinAlpha
  have hlbl : forall w : List (glushkovWAutomaton r lam pi).E,
      evalWord (glushkovWAutomaton r lam pi).label w = evalWord lam (w.map (fun e => e.val.2)) := fun w => by
    induction w with
    | nil => rfl
    | cons e es ih =>
      dsimp only [evalWord, List.map, glushkovWAutomaton]
      exact congrArg (MonoidStr.mul (lam e.val.2)) ih
  have hwt : forall w : List (glushkovWAutomaton r lam pi).E,
      evalWordMult (glushkovWAutomaton r lam pi).weight w = evalWordMult pi (w.map (fun e => e.val.2)) := fun w => by
    induction w with
    | nil => rfl
    | cons e es ih =>
      dsimp only [evalWordMult, List.map, glushkovWAutomaton]
      exact congrArg (SemiringStr.mul (pi e.val.2)) ih
  refine sumOver_bijection (fun w : List (glushkovWAutomaton r lam pi).E => w.map (fun e => e.val.2))
    (glushkovBuildRun r none) (fun w hw => ?_) (fun p hp => ?_) s
  . have hr := glushkovRun_to_path r lam pi w hw.1
    exact And.intro (And.intro ((glushkovPath_iff_lang hlin _).mp hr.1) (by rw [<- hlbl w]; exact hw.2))
      (And.intro hr.2 (hwt w).symm)
  . have hg := (glushkovPath_iff_lang hlin p).mpr hp.1
    have hb := glushkovBuildRun_spec r lam pi p hg
    have hlbl' : evalWord (glushkovWAutomaton r lam pi).label (glushkovBuildRun r none p) = m :=
      ((hlbl (glushkovBuildRun r none p)).trans (congrArg (evalWord lam) hb.2)).trans hp.2
    exact And.intro (And.intro hb.1 hlbl')
      (And.intro hb.2 ((hwt (glushkovBuildRun r none p)).trans (congrArg (evalWordMult pi) hb.2)))
